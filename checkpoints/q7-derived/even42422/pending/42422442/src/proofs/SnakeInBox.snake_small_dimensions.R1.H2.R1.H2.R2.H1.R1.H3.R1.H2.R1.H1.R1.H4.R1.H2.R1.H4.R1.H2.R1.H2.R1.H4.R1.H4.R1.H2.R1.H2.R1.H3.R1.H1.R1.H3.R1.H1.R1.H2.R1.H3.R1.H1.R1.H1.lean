import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29253 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 9298167905236374257692) (lf 130303739125925) (lf 130303739125925)) (node (lf 59929625501773) (lf 1144031961552699446) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 123158389325864) (lf 13624254603) (lf 13624254603)) (node (lf 131953275027628) (lf 1144026463994478632) (lf 131953275027628) (lf 131953275027628)) (node (lf 1098995421161226388) (lf 117661971955796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300533) (lf 7674638259462424887334) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 810733704834072708) (lf 117658683621430) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644571321) (lf 8265060173910305767468) (lf 16644571321) (lf 16644571321)) (node (lf 17114603743) (lf 82472499068936) (lf 17114603743) (lf 17114603743)) (node (lf 16980541676) (lf 129755526299716) (lf 16980541676) (lf 16980541676))) (node (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 9372026949020989390894) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 6789140486433576091660) (lf 16577781927) (lf 16577781927)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 11677319208) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 138551351017536) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 134150351650836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552966797) (lf 1116987276527599660) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 1144031961552699432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917328870719638) (lf 139654083887216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461493) (lf 1359910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117657878806662) (lf 1144019869408149568) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389140541) (lf 9150548925446248644652) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 7674638242969750470664) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 130855843250256) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 1135043456478969976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 8265042163909842763828) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803301) (lf 9076734909961325903884) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 85766403702812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458762415) (lf 1116991671687872552) (lf 131404458762415) (lf 131404458762415)) (node (lf 7584096337) (lf 138551887888456) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107241) (lf 7674674279463350894614) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1006739465) (lf 1008913530592428078) (lf 1006739465) (lf 1006739465)) (node (lf 1098979476296204436) (lf 7895990184446622285868) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827019) (lf 5534653800828964536328) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 129754184122416) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478164998020038557708) (lf 1008918479804039244) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341871) (lf 1080959575597170734) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 114358336749576) (lf 7852630117) (lf 7852630117)) (lf 3490073)) (node (node (lf 57727112224777) (lf 94568469331996) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371954894725486215220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071986469458493610) (lf 82472901722126) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539285))) (node (node (node (lf 13355901063) (lf 107213926793256) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 963875879145439272) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 8560036937906308562980) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 1008905283517022260) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 963864884029079596) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 6789041405042750504968) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988130267192) (lf 127555697705016) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 303139) (lf 16107044931) (lf 303139) (lf 303139)) (node (lf 565315) (lf 131953073193006) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 6493893502061884063756) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 1417261) (lf 1008892084880850972) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1117004865827602486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091621) (lf 7674638246268285353998) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1144037459110920246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 130851414065166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 909820592747806859) (lf 138551552344104) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1466419) (lf 16107044904) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 139652204838996) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 96768163708966) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7822230220957683957892) (lf 136350381572150) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 117659287601196) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 6789140484234552836104) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 8560226107782356140102) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 1117010366271782998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 12080037940) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 6789194529629104635916) (lf 66528037642343) (lf 66528037642343)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 1080959575597105192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 9298167925027583557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707914) (lf 1144021519279570988) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740181) (lf 1144037459110920232) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 101166881374256) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825393673) (lf 13423370312) (lf 3825393673) (lf 3825393673)) (node (lf 4094009373) (lf 9298167914032467279916) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 7231952413996934955016) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 1998964) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241189) (lf 1144052856904466556) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 116560312827956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063176) (lf 135249326424076) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 112155286749224) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 8855401035659521736776) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 101165136543766) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435940873) (lf 1135002774548742190) (lf 5435940873) (lf 5435940873)) (node (lf 65424767508503) (lf 9297942734051098345516) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 6789032397843495747592) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 130853695766576) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120956816359564) (lf 1135019269370642508) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114325167) (lf 105564793733166) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733)) (lf 3473693)) (node (node (lf 57728185999369) (lf 7527055294175667142684) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 918839882200645686) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722662989) (lf 6125057700878335901710) (lf 62129722662989) (lf 62129722662989)) (lf 3539287))) (node (node (node (lf 73733) (lf 107214463729704) (lf 73733) (lf 73733)) (node (lf 4362477613) (lf 1144019866924613672) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 8560081973902582349860) (lf 16577880275) (lf 16577880275))) (node (node (lf 945853788350218387) (lf 1116991674574110772) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639543) (lf 7527136367765052981292) (lf 8120639543) (lf 8120639543)) (node (lf 14832803997) (lf 8781289765007005958152) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238713) (lf 8781695115361749106744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351843) (lf 16643981379) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8265096203806836424750) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 8559928838321111941132) (lf 7986864231) (lf 7986864231)) (lf 3375405)) (node (node (lf 59926672416805) (lf 7822320292945868685340) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 14362001462) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091565) (lf 8781442890692871716878) (lf 139104396091565) (lf 139104396091565)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 1008900880973791272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 1144052852273938486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 82473304375316) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167751181) (lf 810742501865848876) (lf 5167751181) (lf 5167751181)) (node (lf 16308936883) (lf 1008922871206674472) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248573974) (lf 138552827412566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134706483601589) (lf 107763280150566) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 188423) (lf 918841539252813888) (lf 188423) (lf 188423)) (node (lf 1414164371881738282) (lf 138550008840236) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 193520556802128) (lf 6494001586253917896712) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204310388959) (lf 130855172161606) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88859811084653856798556166) (lf 1117015863829921888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 7379562419573154644020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 7674674273965792755724) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 98959670804520) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 8855355999663247949896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 9076545764274534137878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122891) (lf 864786796906020910) (lf 122891) (lf 122891)) (node (lf 101716973625493) (lf 1144050653250650152) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 9150666047623862812768) (lf 778323) (lf 778323)) (node (lf 69827109511283) (lf 107763951239216) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 153935386165268) (lf 1135017070347386952) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362592311) (lf 98967723868206) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9076626821371245559816) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 135255500439656) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174537) (lf 864776894657396764) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 136351522422836) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465800) (lf 6051198666989325418510) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 954870333855924252) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 123151745204264) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430988) (lf 116561923440716) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 114359276273686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219405) (lf 98966985687092) (lf 5436219405) (lf 5436219405)) (node (lf 93694038668630720082395158) (lf 7527082324569524437036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820749) (lf 8559919828922833928200) (lf 6241820749) (lf 6241820749)) (node (lf 1144050661371822294) (lf 8560172056890246201400) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 157236471513102) (lf 14227767363) (lf 157236471513102) (lf 157236471513102)) (node (lf 1441187619047702584) (lf 9371810776238875213870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1114120) (lf 16443613413) (lf 16443613413)) (lf 3408159)) (node (node (lf 3154485291) (lf 9297942725255005323292) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1144019866924613686) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429645) (lf 6494001589552452780046) (lf 68726792429645) (lf 68726792429645)) (lf 3473755))) (node (node (node (lf 4899282953) (lf 105564055535656) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 963880277192015912) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308438262509764628) (lf 9150593979034708475980) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 5704687637) (lf 112161125400630) (lf 5704687637) (lf 5704687637)) (node (lf 8120639541) (lf 8855301941074556616748) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 6051198663690790535176) (lf 1826911) (lf 1826911)) (node (lf 136905574121656) (lf 130854232637496) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8855401021365870575662) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463)) (lf 3506477)) (node (node (lf 90673421238059478307651620) (lf 9371864809538799108124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 16912449590) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 101164599672846) (lf 130307497500845) (lf 130307497500845)) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 810743593928343592) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 96766955749396) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835723) (lf 11543273516) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 1144030862041055272) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 138553498501216) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205973) (lf 8560226090190170095654) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 12752142506) (lf 8855392013067104190508) (lf 12752142506) (lf 12752142506)) (node (lf 843877) (lf 8560036922513145774088) (lf 843877) (lf 843877)) (node (lf 140204243140798) (lf 129756331606096) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 95668720124038) (lf 1117024662070427760) (lf 95668720124038) (lf 95668720124038)) (node (lf 98531217821732469624815622) (lf 7527172400960118521908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 108861046964236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155303) (lf 954862082686615592) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223437) (lf 117661166649416) (lf 6510223437) (lf 6510223437)) (node (lf 111225344864161882050265136) (lf 96767089967126) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9597698182) (lf 11677491246) (lf 9597698182) (lf 9597698182)) (node (lf 828761849185206420) (lf 7084333445201925619756) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827037) (lf 9372081019704308629600) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 114361021104176) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1279055281468375052) (lf 954875282128011340) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228309039) (lf 11677384750) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (lf 3490065)) (node (node (lf 26940786647049) (lf 6420241642551826022428) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 6124994650483552600078) (lf 15906726091) (lf 15906726091)) (lf 3178833))) (node (node (node (lf 10134610055) (lf 1135014318951071772) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 139646432886824) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 136353133035596) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 130851950936086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1225023082331226124) (lf 12080021539) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 5534662808028219293704) (lf 6241755165) (lf 6241755165)) (node (lf 2039929) (lf 8707800052675719594040) (lf 2039929) (lf 2039929))) (node (node (lf 1835164) (lf 14362894422) (lf 1835164) (lf 1835164)) (node (lf 12953575609) (lf 8265060175009817395246) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 135249057988616) (lf 16443547813) (lf 16443547813)) (lf 3522847)) (node (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 13690830902) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 91268994875406) (lf 132507057873069) (lf 132507057873069)) (lf 3408225))) (node (node (node (lf 13422895238) (lf 1597480) (lf 13422895238) (lf 13422895238)) (node (lf 132503030849709) (lf 1144024264971190312) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704470204565) (lf 9372026965513663807564) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867109) (lf 1343524) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117110136283283) (lf 548918) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 109962706092076) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523604055) (lf 9002677715489687502856) (lf 8523604055) (lf 8523604055)) (node (lf 1711436585662906428) (lf 8560226106682844512324) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 88255274378863047984037892) (lf 1008922877850550356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9150593962542034059310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 6789077436038792790028) (lf 16577847527) (lf 16577847527)) (lf 3506479)) (node (node (lf 97318390292645) (lf 136349911810076) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1144030862041055286) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855504637150434525356) (lf 8781541969884674048014) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 9371954881531346681884) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 1080987063388209206) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574827) (lf 130851414065166) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476787339) (lf 131954482479144) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564880044) (lf 14227767336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 131955623329876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 8560081975002093977638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 123156241842230) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261812) (lf 9150503889449974857772) (lf 136352328261812) (lf 136352328261812)) (node (lf 17114587351) (lf 82472499068936) (lf 17114587351) (lf 17114587351)) (node (lf 16980541660) (lf 135253084520516) (lf 16980541660) (lf 16980541660))) (node (node (lf 810742502000967812) (lf 1144030864524427348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 9298276001523035996206) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959)) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 954858784151683112) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 139650862661696) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374702) (lf 1212436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 774704907278172292) (lf 1135001675037114412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 1080987063388209192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 138555109113976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664330421) (lf 127554489745446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14362534022) (lf 1144019866924638272) (lf 14362534022) (lf 14362534022)) (node (lf 4094074925) (lf 9371909854331165917228) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 96766150443016) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 1900648) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 1135043458626453624) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 112162266251316) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388489) (lf 114358605185036) (lf 132506789388489) (lf 132506789388489)) (lf 3178821))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 1135006070465789992) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755400) (lf 139651399532616) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107217) (lf 101165136543766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288457229) (lf 1080959579020197934) (lf 3288457229) (lf 3288457229)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 6051162634893771505672) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 1441840) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10537312397) (lf 1117004868713644108) (lf 10537312397) (lf 10537312397)) (node (lf 1040447) (lf 1116988373153005614) (lf 1040447) (lf 1040447)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 31339370061833) (lf 9150359765465805717532) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 9298239976024551850036) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8559964868217642598414) (lf 1941613) (lf 1941613)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 95668450738216) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 1008911876090232872) (lf 7583703087) (lf 7583703087)) (node (lf 16309215443) (lf 9150539935839179931724) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 1008913530995081268) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 1008900880973873196) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 7674485120582419595272) (lf 15101304989) (lf 15101304989)) (node (lf 136905775554793) (lf 135252279214136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 6789041407241773760524) (lf 7986815079) (lf 7986815079)) (lf 3309863)) (node (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747592) (lf 1135019264605519926) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057823949) (lf 96766553096206) (lf 132507057823949) (lf 132507057823949)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 918828887084204072) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1117024657037197366) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 6124994653782087483412) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155085) (lf 139648916504616) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 16643981352) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 123159664394326) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641320629) (lf 8560118003799113007142) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087519248516) (lf 138549404860470) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 193520556818524) (lf 90169080578056) (lf 193520556818524) (lf 193520556818524)) (node (lf 1720444884563509310) (lf 8707800060372300988486) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8412526040113556504708) (lf 1135024764781297750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1008905279020384308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642341) (lf 7674638245168773726220) (lf 66528037642341) (lf 66528037642341)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 1116988373152940072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 9372062987713613070400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946281) (lf 9076536757075279380502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980775231620) (lf 810743601377476654) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025331) (lf 1135039055815114792) (lf 134702591025331) (lf 134702591025331)) (node (lf 778333) (lf 9298239993616737894484) (lf 778333) (lf 778333)) (node (lf 9150688575524852891828) (lf 8560118009296671146032) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825377289) (lf 954873085252239432) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 9371954890327439704108) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 7674674271766769500168) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 2015350) (lf 3482023) (lf 3482023))) (node (node (lf 31339370061863) (lf 774704900767809564) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 1146892) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293511))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 442408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 9298122893429356281928) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 107762206408726) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219407) (lf 1135014320159031342) (lf 5436219407) (lf 5436219407)) (node (lf 30239992635415) (lf 9371729710346070769708) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 7231754255613330292744) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 134152230699056) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 157234323701774) (lf 1144026466477916236) (lf 157234323701774) (lf 157234323701774)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 89464347826477860678582280) (lf 95667980976156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 12885426230) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 6493992582353198022670) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 335881) (lf 3624206371) (lf 335881) (lf 335881)) (node (lf 62126769446957) (lf 918844280247222312) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 9298122895628379537484) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9002803831672416895012) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 1135006073083625524) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 105564659515436) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 9002650693891923230728) (lf 16980353229) (lf 16980353229)) (node (lf 136905708437736) (lf 127555697705016) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 8707502790911056789516) (lf 7449927751) (lf 7449927751)) (lf 3391789)) (node (node (lf 59926672416781) (lf 112160655638556) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328511995280900106) (lf 15033172022) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057627309) (lf 9076590795872761413646) (lf 132507057627309) (lf 132507057627309)) (lf 3260771)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 1080958476085461032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 109964048269376) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735783) (lf 6789149498030877360148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217805837) (lf 94568939175980) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089970077883973778) (lf 1080980466318344232) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038389123694614) (lf 139652339056726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 7674737338654227218470) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 450583) (lf 12885426211) (lf 450583) (lf 450583)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 15101321425) (lf 6789149491433807593480) (lf 15101321425) (lf 15101321425)) (node (lf 140204310388927) (lf 1622086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120682653817520134) (lf 1135030262339436640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 105565196386356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 101164465455116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 10939293750) (lf 13221568645) (lf 13221568645)) (node (lf 97318524510375) (lf 864790088797028392) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 9298077857433082495048) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 91269531746326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122887) (lf 900827139535339566) (lf 122887) (lf 122887)) (node (lf 134702591025317) (lf 1144052852273938472) (lf 134702591025317) (lf 134702591025317)) (node (lf 778315) (lf 9298240000213807661152) (lf 778315) (lf 778315)) (node (lf 69827109511255) (lf 107763951239216) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 153935386165256) (lf 1144024269602144328) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 130857722298476) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999399) (lf 918820090991149084) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 138550545711156) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449416) (lf 6493920524759159963662) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 963856087936163868) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 131948911968296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429430984) (lf 117661435084876) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789224625) (lf 114359276273686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219401) (lf 864790095440904244) (lf 5436219401) (lf 5436219401)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 8707493781512778776584) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142806) (lf 108863999754296) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1288081174635397134) (lf 14228676692) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1441187619047702576) (lf 109962840309806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933)) (lf 3440927)) (node (node (lf 7181017131) (lf 7084360458003596869660) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 13422362678) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 6789149494732342476814) (lf 68726792233005) (lf 68726792233005)) (lf 3539291))) (node (node (node (lf 9195012228) (lf 109964249595944) (lf 9195012228) (lf 9195012228)) (node (lf 7583703081) (lf 1008916274136809512) (lf 7583703081) (lf 7583703081)) (node (lf 117112149942421) (lf 9298167931624653324364) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306159701) (lf 101166076067876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46732801187861) (lf 112155286855734) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 9298023798844391161900) (lf 4362543145) (lf 4362543145)) (node (lf 6510338135) (lf 6124985639985762959368) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 7674737355146901635140) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 17046986878) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 9298122879135705120814) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 6493920523659648335884) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 90673421184014633310388236) (lf 116558702215196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 17046683702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 9076626824669780443150) (lf 139104127393965) (lf 139104127393965)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 95661135872040) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 117660629778496) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 101165002326036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 13087637548) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 1008923970718318632) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068487) (lf 139653010145376) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 114360350015526) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134634630) (lf 954868679756505152) (lf 10134634630) (lf 10134634630)) (node (lf 4362575925) (lf 9371900847131911159852) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 91268592222216) (lf 942181) (lf 942181)) (node (lf 140203706269886) (lf 135253889826896) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 126455515504802) (lf 1135039058432458864) (lf 126455515504802) (lf 126455515504802)) (node (lf 12027736550504384708614) (lf 109963242962996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 114358605185036) (lf 136905372803303) (lf 136905372803303)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 963869282075574312) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 123158724870216) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510795824) (lf 9076590800270807924758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95667109314694) (lf 13087653934) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098979476296319140) (lf 7527055302971760164908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810643) (lf 9372081032898448162936) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 8560226095687728234544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279072873654419468) (lf 954875284275494988) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516151) (lf 954858784151748654) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522833)) (node (node (lf 57727649128485) (lf 774704901438930972) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 9150548929844295155764) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 6493929531958414721038) (lf 15906726059) (lf 15906726059)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 1144003926019784732) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 900825483422728232) (lf 3288719405) (lf 3288719405)) (node (lf 102158438002440724053245970) (lf 138552156323916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1085498367919390896) (lf 6494001601647080685604) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1225023082331226120) (lf 12080930868) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35737953558581) (lf 864785690750533676) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 6051171642093026263048) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393833) (lf 8781587028970692018232) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1835200) (lf 15033172035) (lf 1835200) (lf 1835200)) (node (lf 12953575601) (lf 116559910174766) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 5460875833932270125068) (lf 15369543845) (lf 15369543845)) (lf 3178789)) (node (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 954875276826345526) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639757) (lf 6789194530728616263694) (lf 139104127639757) (lf 139104127639757)) (lf 3440993))) (node (node (node (lf 13422895236) (lf 116559171977256) (lf 13422895236) (lf 13422895236)) (node (lf 132504104607919) (lf 13690830888) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364932) (lf 9298276018015710412876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867093) (lf 127554355527716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339626117) (lf 1597494) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886417588) (lf 7822320301741961707564) (lf 12886417588) (lf 12886417588)) (node (lf 778327) (lf 6493929528659879837704) (lf 778327) (lf 778327)) (node (lf 1711436585126035516) (lf 8707800059272789360708) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 88255274414891845003001860) (lf 1080980471888609364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 82472767504396) (lf 16040911047) (lf 16040911047)) (lf 3277107)) (node (node (lf 97318390292621) (lf 138548935098396) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1008923970718318646) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368015970476) (lf 114358739402766) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244399))))) (node (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 9298275991627431346204) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1117015860944044086) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574823) (lf 1163278) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624270987) (lf 136350381572136) (lf 13624270987) (lf 13624270987)) (node (lf 131954281685166) (lf 14362001448) (lf 131954281685166) (lf 131954281685166)) (node (lf 1098999269653250196) (lf 136353669906516) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582389300) (lf 9002803832771928522790) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087519248530) (lf 123158389325878) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 139653010940118) (lf 6125057697579801018376) (lf 139653010940118) (lf 139653010940118)) (node (lf 16980476124) (lf 1605700) (lf 16980476124) (lf 16980476124))) (node (node (lf 1026919682631049378) (lf 1144030862041055299) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 9372062977818008420398) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 7305658327697637818380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 963865983540641832) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 9150548936441364922432) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788341934) (lf 130851816718356) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918820095354028164) (lf 1135014320024813612) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 1117015860944044072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 139654620758136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 134705544077493) (lf 130853024677926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675913) (lf 918844288233209928) (lf 1543675913) (lf 1543675913)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1933420) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 1144050655733727352) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 7822338320538517733428) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 918841536836894748) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 1144013269854748712) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556937) (lf 9298113886230101524552) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 8781478923887937257494) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435940877) (lf 1080971124630487086) (lf 5435940877) (lf 5435940877)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060556353738) (lf 6124949611188743929864) (lf 122060556353738) (lf 122060556353738)) (node (lf 140204444672215) (lf 127555160834096) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832345237) (lf 1117004865827602499) (lf 14832345237) (lf 14832345237)) (node (lf 12953575599) (lf 1135002771930923054) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 57728186064937) (lf 9371720694350722990108) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532530700077006856) (lf 9372026952319524274228) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68726792478797) (lf 8781325797102559870990) (lf 68726792478797) (lf 68726792478797)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 107214061027368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703017) (lf 1080969471201902632) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 9298113888429124780108) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 6789194542823244169252) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 1080962877555081268) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 1116987273641377836) (lf 3825655849) (lf 3825655849)) (node (lf 14832804045) (lf 78074452492296) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554745) (lf 1507384) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 352291) (lf 16643981347) (lf 352291) (lf 352291)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 7674485122781442850828) (lf 7047274567) (lf 7047274567)) (lf 3326247)) (node (node (lf 24741897609229) (lf 7527172387765978988572) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 1144026463994478646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 8560081961807954444302) (lf 132507057823917) (lf 132507057823917)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 11543085096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947084) (lf 1135043453861691446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538450182190) (lf 6493929535256949604372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3020136461) (lf 139651063988264) (lf 3020136461) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 16912449576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 131955757547606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576213) (lf 9076626837863919976486) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 139648916504630) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 8560027915313891016712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1720444884026638398) (lf 114362497499206) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1116991671687888948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 96766418878476) (lf 66528037642313) (lf 66528037642313)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 91277957880799342247591950) (lf 1135002771930857512) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 112163608428616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946257) (lf 6494001593950499291158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828892453707908) (lf 95668450803758) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 1144046255204073512) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 9298276022413756923988) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 9076626843361478115376) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1261038683465875464) (lf 1080973874818842696) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107741) (lf 9372026947921477763116) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 101164197019656) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 783712100156768284) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 123157382692916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 129751768203276) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 954852741669879836) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 116553870131240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734856) (lf 9298239987019668127816) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057856721) (lf 108861718052886) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288440841) (lf 1144009973803499566) (lf 3288440841) (lf 3288440841)) (node (lf 65424633258007) (lf 7084360466799689891884) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 7674476113383164837896) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 135251742343216) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 157236471185422) (lf 1144026468625399884) (lf 157236471185422) (lf 157236471185422)) (node (lf 11806208975238779568176) (lf 8855301942174068244526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477)) (lf 3522845)) (node (node (lf 89464347826477860678565896) (lf 8264925057125391384604) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 1008911876090232886) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 6789140487533087719438) (lf 68727060930605) (lf 68727060930605)) (lf 3391835))) (node (node (node (lf 598025) (lf 10939187240) (lf 598025) (lf 598025)) (node (lf 7583703085) (lf 13422362664) (lf 7583703085) (lf 7583703085)) (node (lf 12544200348022960848916) (lf 9371909871923351961676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16309182643) (lf 96768029491236) (lf 16309182643) (lf 16309182643))) (node (node (lf 3557007381) (lf 1144013272338382900) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023605) (lf 7896071249239915102252) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 9076437670186895654920) (lf 14832738461) (lf 14832738461)) (node (lf 136905708437688) (lf 8781713129760258621496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9298113871936450363438) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 78074720927756) (lf 7449927719) (lf 7449927719)) (lf 3440941)) (node (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 16107044918) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 96766553096206) (lf 139104127590605) (lf 139104127590605)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1135001672419213352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 7896107289032050409536) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192058031) (lf 6789194534027151147028) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 1117009263874179112) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 131956428636256) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 108862791794726) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 712727) (lf 12886237248) (lf 712727) (lf 712727)) (node (lf 1564843) (lf 7896161321232462676012) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 7674593206973476683784) (lf 15101305041) (lf 15101305041)) (node (lf 140204243271902) (lf 127556637229126) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88859811120685952352403462) (lf 1144037461594194016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9150449850652492824628) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 101164465455116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 89620666974236) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510351) (lf 900818886352863272) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436448841) (lf 9371864833728054919240) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 6789194535126662774806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 385039) (lf 918829992434565166) (lf 385039) (lf 385039)) (node (lf 134702591025301) (lf 6641611587432091074604) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 9298276029010826690656) (lf 680011) (lf 680011)) (node (lf 69827109511223) (lf 108863462883376) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 153935386148872) (lf 13690830915) (lf 153935386148872) (lf 153935386148872)) (node (lf 532543) (lf 9297969756748374245422) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 135255768875116) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241161) (lf 10469310492) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 139650057355316) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 6789068429939049660430) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 1080953531236483100) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 136347495350312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898653896) (lf 123158993305676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587536) (lf 1228822) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1225005487863463944) (lf 918833290969448500) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93696104730989123407855638) (lf 7896017206044386557996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 9002641686692668473352) (lf 6241820701) (lf 6241820701)) (node (lf 1144050661371723990) (lf 114361557975096) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15101075613) (lf 14362632278) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047669808) (lf 9298059828740921819182) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 129751499767816) (lf 15906676901) (lf 15906676901)) (lf 3473695)) (node (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 963880277192015926) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091627) (lf 7305658328797149446158) (lf 139104396091627) (lf 139104396091627)) (lf 3318163))) (node (node (node (lf 109960357789828) (lf 112163272884264) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834161) (lf 1080973869248479272) (lf 7583834161) (lf 7583834161)) (node (lf 134704470319253) (lf 9371954907919625748556) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329415221) (lf 114360215797796) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626131) (lf 442403) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 9371810775139363586092) (lf 8120705081) (lf 8120705081)) (node (lf 8523620447) (lf 6493920521460625080328) (lf 8523620447) (lf 8523620447)) (node (lf 1711436585663037532) (lf 108864805060676) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 29139809902597) (lf 17046683715) (lf 29139809902597) (lf 29139809902597)) (node (lf 55531042086981) (lf 9371909855430677545006) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 7674512144379207122956) (lf 15638257863) (lf 15638257863)) (lf 3408175)) (node (node (lf 90673421238059478307651596) (lf 117658213859356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1008922871206674486) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 101164599672846) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309929)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 864786790262095912) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 131954281152576) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374758) (lf 114359142055956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112710479093893) (lf 954857689941966892) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 1080981565829988392) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641074869) (lf 127554489745446) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117657878806662) (lf 963875884313002048) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 6789194527430081380360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148553160883421374) (lf 1704016) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1035923583015338118) (lf 1135039060579942512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 7822320306140008218676) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 8707800028486463782924) (lf 132506789404873) (lf 132506789404873)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 810737553593761820) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 1008905279020367912) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 131954818023496) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488242360368) (lf 96767089967126) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11678113930) (lf 954858789453594670) (lf 11678113930) (lf 11678113930)) (node (lf 1098979476296319124) (lf 95669054717996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (node (lf 113038991888536552793096246) (lf 114361021104176) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1279072875734867988) (lf 963882476215304259) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8523341879) (lf 963865983540707374) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 108860778528776) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 31338833158153) (lf 7084324429206577840156) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9150593965840568942644) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 6789077437138304417806) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 1144021518205829148) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688749) (lf 918839882200645672) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 139651667968076) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 6789149506826970382372) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1225023082331209736) (lf 954862087988478004) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 31339772813353) (lf 918828887084285996) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305045) (lf 6124958618387998687240) (lf 15101305045) (lf 15101305045)) (node (lf 1693419988264583224) (lf 9076734934150581715000) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15033958556) (lf 15033983072) (lf 15033958556) (lf 15033958556)) (node (lf 12953526449) (lf 117659421818926) (lf 12953526449) (lf 12953526449)) (node (lf 9003074085041038983332) (lf 6051171644292049518604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195173)) (node (node (lf 15772016811) (lf 918820090991263772) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 1008918473160097846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 7231916388498450808846) (lf 139104127639725) (lf 139104127639725)) (lf 3473761))) (node (node (node (lf 9597722763) (lf 116553870237736) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607917) (lf 1008918473160097832) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 9372062994310682837068) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867061) (lf 9076897052742051069988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525670533) (lf 116559171977270) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261812) (lf 9371846803936382615596) (lf 136352328261812) (lf 136352328261812)) (node (lf 1040479) (lf 6789077433839769534472) (lf 1040479) (lf 1040479)) (node (lf 14020088509751603462204) (lf 114362363281476) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88255274414894044026257412) (lf 1117009266760155220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 9371954891426951331886) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 82472767504396) (lf 16040911015) (lf 16040911015)) (lf 3375413)) (node (node (lf 130304007577771) (lf 139648446742556) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 1080981565829988406) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 9076734911060837531662) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 783720896249823272) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1135030259721961526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 127552879132686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624500363) (lf 138549404860456) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685164) (lf 15033172008) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 9076590809066900946982) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954862087049461892) (lf 131954482479158) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499763) (lf 116559775957036) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (node (lf 139104597410012) (lf 114362497499206) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1026915284114751620) (lf 1080981571400237142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 864790088797044788) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 1008901980485435432) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 134150351650836) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891447050372) (lf 1144008874291871788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 1135030259721961512) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553853078) (lf 139654889193596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513108) (lf 9076897053841562697766) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3825393685) (lf 13422362691) (lf 3825393685) (lf 3825393685)) (node (lf 8389107765) (lf 9150593961442522431532) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 96766150443016) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 1949806) (lf 3416479) (lf 3416479))) (node (node (lf 22542605918217) (lf 1144052854756982908) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9371864822732938641460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803273) (lf 129751768203276) (lf 136905372803273) (lf 136905372803273)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 105557411676200) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579145) (lf 9371900862525073948744) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 9076626829067826954262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288457225) (lf 1116988376039227438) (lf 3288457225) (lf 3288457225)) (node (lf 65424767508519) (lf 9150368781461153497132) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 6493884492663606050824) (lf 1810525) (lf 1810525)) (node (lf 136905775440087) (lf 129754184122416) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14832345229) (lf 1135019267223158860) (lf 14832345229) (lf 14832345229)) (node (lf 17114341567) (lf 7527136368864564609070) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 9076734907762302648328) (lf 6778560549) (lf 6778560549)) (lf 3440925)) (node (node (lf 57727649128457) (lf 6641611578635998052380) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 9372062981116543303732) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 82472901722126) (lf 68726792478765) (lf 68726792478765)) (lf 3490135))) (node (node (node (lf 1122313) (lf 98966985670696) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 1116998268757737512) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929188018558074372242) (lf 9371900864724097204300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 96768029491236) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 1080971125033140276) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 1144008871808253996) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353237) (lf 8559928836122088685576) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 8707908139066776682552) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 417827) (lf 16644333688) (lf 417827) (lf 417827)) (node (lf 680003) (lf 139649654702126) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 78074720927756) (lf 7047274535) (lf 7047274535)) (lf 3457321)) (node (node (lf 59926403964941) (lf 109961632350236) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 14227767350) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 8707655914397899292686) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 963864884028997672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939107644646129676) (lf 1144050653250650166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735787) (lf 7674521155976508391444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5167620109) (lf 783720904101576748) (lf 5167620109) (lf 5167620109)) (node (lf 12148170899) (lf 17046683688) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 136353804124246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576181) (lf 101166210285606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 188435) (lf 918839882200670272) (lf 188435) (lf 188435)) (node (lf 417835) (lf 136350985551916) (lf 417835) (lf 417835)) (node (lf 193520556818512) (lf 90169080578056) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884494345342271550) (lf 127556637229126) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 30239724216359) (lf 1144031961552699459) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 1144013269854765108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 96766418878476) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 1144009971319816232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 7822338331533634011208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 6789149499130388987926) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 107214061092910) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1135043453861691432) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 9372081013107238862932) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 101166881374256) (lf 2023543) (lf 2023543))) (node (node (lf 153933104447496) (lf 1117002671837872200) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 810733698323644444) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 131953475846196) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 5534689832924518449166) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 954848888547205148) (lf 4765048839) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 117653515976744) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 9298276015816687157320) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856689) (lf 108861718052886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435924489) (lf 1144021519413788718) (lf 5435924489) (lf 5435924489)) (node (lf 65424633159703) (lf 7379508371979579588652) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 76974940848136) (lf 6510321693) (lf 6510321693)) (node (lf 1144050661371822310) (lf 7674728341350577111096) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 157236471513110) (lf 14228414548) (lf 157236471513110) (lf 157236471513110)) (node (lf 11806208975238779568176) (lf 9298023799943902789678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 135249057988616) (lf 15638241445) (lf 15638241445)) (lf 3359007)) (node (node (lf 1400875) (lf 8855220867485170778140) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1116998268757737526) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 8560027918612425900046) (lf 62129722466349) (lf 62129722466349)) (lf 3440987))) (node (node (node (lf 4899282953) (lf 13086670888) (lf 4899282953) (lf 4899282953)) (node (lf 4362477609) (lf 954873077803057192) (lf 4362477609) (lf 4362477609)) (node (lf 12544308438262509879316) (lf 8855446073854818779212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1108019665060905138) (lf 101166076067876) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5704491029) (lf 105564055535670) (lf 5704491029) (lf 5704491029)) (node (lf 3825639465) (lf 8265006130714777223212) (lf 3825639465) (lf 3825639465)) (node (lf 16980353181) (lf 78074452492296) (lf 16980353181) (lf 16980353181)) (node (lf 136905708339384) (lf 129754720993336) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 5534689831825006821388) (lf 6912794663) (lf 6912794663)) (lf 3457325)) (node (node (lf 90671650296583557193433100) (lf 9150503880653881835548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 16643981366) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 7674674275065304383502) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1144008871808172072) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 112163071557696) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735727) (lf 96766955749396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112710479093899) (lf 900827139401121836) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579237) (lf 1135023662652096552) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 136354475212896) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 8781541983078813581350) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 12885450816) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 8265096202707324796972) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 91268592222216) (lf 123709958095056) (lf 123709958095056)) (node (lf 140204243271870) (lf 127557308317776) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 127005338427527) (lf 1117024659922944112) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736542807803314182) (lf 9371810779537410097204) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487591464) (lf 107761535320076) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221931) (lf 12080021544) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192781) (lf 116561655005256) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 7674638250666331865110) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95667109314694) (lf 11677319203) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 783720896786710572) (lf 134702322458773) (lf 134702322458773)) (node (lf 1558297154291384394) (lf 9372063005305799114848) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 66528440148023) (lf 108863462883376) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 13691805772) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 900815587817996334) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 31339370061861) (lf 954848888546983964) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874311) (lf 9371900851529957670964) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 81373390077966) (lf 16040960235) (lf 16040960235)) (lf 3539277))) (node (node (node (lf 13355786375) (lf 1116982328255512604) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 138546787041320) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 131955086458956) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 127553416003606) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1225023080049508360) (lf 918833285130903604) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730988573316399126) (lf 8264952087519248678956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 76974940848136) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280365782) (lf 8560226100085774745656) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1573020) (lf 14362001475) (lf 1573020) (lf 1573020)) (node (lf 1441187618913452080) (lf 112161863598126) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 130851011411976) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 11611234443) (lf 7527082315773431414812) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1008916274136809526) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 8560036925811680657422) (lf 132507057873101) (lf 132507057873101)) (lf 3375457))) (node (node (node (lf 109960357789828) (lf 327715) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783085) (lf 1135017065582231592) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 9298239989218691383372) (lf 121510330671253) (lf 121510330671253)) (node (lf 64329148440629) (lf 127554355527716) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117108525670547) (lf 1335350) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 7527172396562072010796) (lf 8120639529) (lf 8120639529)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 1711436585663037500) (lf 114362363281476) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412128261) (lf 8855446057362144362542) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 81373255860236) (lf 15638257831) (lf 15638257831)) (lf 3457327)) (node (node (lf 90673421238059478307602444) (lf 131951865233436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 1135023662652096566) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167084) (lf 8560181040999756775438) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342697)))) (node (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 900815587817930792) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017710) (lf 114359142055956) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835717) (lf 1008900885470511148) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 1117010363385823272) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 138554572243056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 130853024677926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14362534034) (lf 1135012670153392192) (lf 14362534034) (lf 14362534034)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 7231916385199915925512) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 127557308317776) (lf 3187075) (lf 3187075))) (node (node (lf 126455045701766) (lf 1144046259834699888) (lf 126455045701766) (lf 126455045701766)) (node (lf 118210990497927) (lf 7896107282434980642868) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 9002947933666353479692) (lf 136904835915977) (lf 136904835915977)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 89620667088924) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155279) (lf 1080962874132037672) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965257) (lf 136352864600136) (lf 7583965257) (lf 7583965257)) (node (lf 13577312604388730732592) (lf 7305739397988488773654) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11678113926) (lf 1008901984982138926) (lf 11678113926) (lf 11678113926)) (node (lf 1098977826827436180) (lf 7822203208151649861676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 5460866824533992112136) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 127555160834096) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1279072875734867980) (lf 1008918477656555596) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 516143) (lf 1008901980485500974) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 57728185999397) (lf 7379472334386467536924) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9298167918430513791028) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 7305586271203111387150) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 94568939094056) (lf 11208417415) (lf 11208417415)) (node (lf 3288719401) (lf 12885426216) (lf 3288719401) (lf 3288719401)) (node (lf 16309199059) (lf 7896161338824648720460) (lf 16309199059) (lf 16309199059)) (node (lf 1085497268139327664) (lf 91270471270436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 963869287243235380) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 11543167020) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 6493893499862860808200) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988264484920) (lf 114361557975096) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1335331) (lf 16107462768) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 123156980039726) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 6124958620587021942796) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 8633859947400709554314) (lf 10469425180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 1080976068271767606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 7305703364793423233038) (lf 130307900154029) (lf 130307900154029)) (lf 3490145))) (node (node (node (lf 11476770955) (lf 116561319460904) (lf 11476770955) (lf 11476770955)) (node (lf 105564995961004) (lf 1135019264605519912) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364884) (lf 9372081008709192351820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528305913909) (lf 6789194543922755797030) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136348821) (lf 116553870237750) (lf 117110136348821) (lf 117110136348821)) (node (lf 16644513972) (lf 112161729380396) (lf 16644513972) (lf 16644513972)) (node (lf 15101321431) (lf 7674521149379438624776) (lf 15101321431) (lf 15101321431)) (node (lf 139104597410012) (lf 127556503011396) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 99517413499013) (lf 1135023665269669972) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 9150666020136072118318) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 6493992581253686394892) (lf 16577781959) (lf 16577781959)) (lf 3391797)) (node (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1117010363385823286) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007367613317292) (lf 114358739402766) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p29253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1747d25055a0aa1ef2831c6630aae418a7d0c5b90989205e10183188937018c7d04495893612523f3c60b0a3a1fe440b87e6a113139423f4fd989ea3f62843d0770b59421609b90838696055a3fdc80b0ff51e2e414878b062142061ae8286a0bf15d482f507f8cc61b3283ec56b072d41ee29886209f2b00bc03a43a986d615d41e883a8890b05ac7ca4481890212ec242439186d20e4283cc02f00e541de2908620a0eb15cc2d550738986130424f5071805a01ca837c02d00e941ae1b4803920d50aa61548318a0db050c0ab47ab847606723b1c7630f5541ae212838ea0bf153482f4495892a1312834c143006a0292833c23503fa020c0ef50658d7e14ea800c8170fce14723d3d0010bf11c8e39187a6a0c711e415a86aa83f700d40a1807f03f6028a830c5b70bf1417e1e485a880470d84011837aa0bb16dc310505b8c8215c431050598e721d4282bc1dd0631415640e87d90a11414e3d587630321414636886d30af23faa3b1c7d50ec5413e2608426a09b082421280a6a09715e436b90498a62189a823c7a90fe1129e36786190a75129625284bf094d3ede0318fb6a08b117425150438cc6155c29d476186d21d82820c0350286406281fc54b0dd216ba81ec0070006046a81dc003023940e633186e50da50e961b583a4a06f01741d450358d8a047a819cf3d029d3e560318f94824700b4039800d014d047e091800f023d40c60b48037030517fe06f81008bf717fc29085faa05f111426f8430a05b135c0488fef0ba607d4815c8210edf20143b7502983a208ba813c55b031511ce23984c480fb01f40514d9d8122367276dc0df02393b6676b8edb0c563b62812c44108763152811c0df020d408603e80b68dab01f405346d18da214ac36a4411868a104280fc36909ba137c1c9479190620c443d08790a03b0b54416878990261e2280dc20f042a075c052501980fa029280bc45f0cdd405603e80b8a02705b40eb801ea023004429d500f8ade0e5e1b18396a01b05ac2be853aa01701447ff50098c461fc23dcc7a90f71401e0ea824a8f7f204c3df481b8ae216aa393c81b0e4e1f642854811903e1b74394c7291021205619086f686f30d841bc47a9902a1ea20bcc16102f140160298074a0070c9c37b500183fa0c62332c66509893ffe0ea8083016d3ff63518702815b037c08140a9815200140564ffb887203627fcc4e506fa10a27fbc33b0226053a7fac5a7088e197a7f9c3470d7e1c624e1c33313853fc634f868d0a753fbe19585d30df53fb61a385010e3215e427087050b6e3f827f5c5011fd110460ea827704a1102e20584af08213d2e26b85cb1e953fa61a3871a9fcf13ec08a814d1fcb123c3e287529fc713ac3824fe18e061c1433185510a75042e13d8656820b0414003810a80f705a401885590566062203cc07b000601e27efc03d07193f7600a800f01713f6e2de83f2875b01841d64fd98a1a3f5e3868fd59e761f5a39fc7db093b204c39f43ad86d612742bf83ac9fa70d2438e4fd18a9a0e2a7e7c54f0b593f360b5819e833b05ac2bb819c8487020c12180b68a371af428d859493df056c271815693870c841a9435786ae27bc04889c29013117426244238aa6108c1c947238e4620227e5c3c71f813f262ad803f071d3f1e08d8015016d3f1632982848ebb205c3ae4fc3879a3e3e2ba8fc0847308e41198318810b021405c474f9f1e1d3a1d3c36b074d3f061b583a89f6f0dac7db4faf9f5e1d3a7dfc60104a11cc6398874e9f7b02e47ddc01502353ee62db861c9f6f160c1d44fb58b02067a0d0c16b03413ece072811a9f63037c08d4faf90521f5a7d6c0fd01ee007a7d5c13702b13ea629886a89f4f139423e4fa586d60eb27d1cf910a193e861b5858307593e7e0b5858303413e4e2f58f929f3b137c22284289f37180431d4f9989be10a27cbc4e10e091e9640b87a49f2b160c0cf4f93888e10aa3b5c81d0ed51cc639887d70a193e467a487d89f1f20a440c47c78fc21f1a3e2c7290f891d7e3d387d50ebd3e363d288170fe53e2e33e83270df13e260358d069007200c31d4f878f02204c40f4f858e521e2416a4f838af218722d9c1d5049916c62d8851f0b653e0629585310c393dfe28f85210c393df679c88229ef7022c2e18f76904f15e43674803904e20a43ff472b8e56200a7acc3291eb13dc61928f709ef305b40b783189eef07541084f758be61c1a7b9c00501713dc626d867d0df11f9619887e49edf3d441a84f6d8e561cdc06c47458f2e1ce640e87448e5b1cb439c4f6b854a1e5c3bfc81d0efd3da61b6836f09893d9e22c846e9ecb11642474f63854e3d5a400c8010c7d3d8613a83529ebf03ac338847e9ebb0dac2bd806107513d6e2e681f49eb3136c2e686fa9eaf075418c4f5589b604f27a9c2ed0cfa0d3c37b8f519e921e5a7a7c22f061e0b523f2c28b05a91e7e26d86f88ec3155c1c846258eb6188e40a8760817f188c2948624817b02f400680be8e5f1cbc3cf471f8e3e1f9428e4777900a1dda3b9c8290ee53d3622e847e9e9718ec37d880190023d2640e881a9e8f0d4c7a2c1511e871e547a0c8290e9d3cfe0a88f3d905e1d5e3f087569e7720a44134f398e5a1d2a581c745103a1cd21abc08d011e2c0a1aac357060a0d52288c3ed084d143e28884ab0a1d3cde170833106a9) (ReplayFast.packedGroup 6 0x464e7368ec71f0f15540c247878e421e1c16847798eae1de2151cf87054546463b9822ea31f15642aa8706a26713d4899518d8ba6135c37e476d89ae3fba1a7c31d23121e5c1a7830d061607d415287810ed946263b5877f2311462e18781e3054546260fa830f0549461e34b8702a0c3154483051858f7e11ba8c1c0010f9946062f285d90a7545fe19b915f89f2457a8bec3370e1544fe412913ea2f70c9c34186f8891f1f1c24751798c0e1c328bbc4c1085945d62a98390a2e713f489a51719ea21bea8b7c4c3085945b62708702a2d71e243a9516989c245528b3c557071d45962be819aa2c7069c74147c18e9a1f028b0cf490df1457e359870aa2bb08348adc555031145662c782730c7d200640086f4a2af117425042d3831e0b4a890c20306320a4c29191209e9710ec7a551558bd21c128a9c0611f61200e401870ca16f15e485b4f3f86863cfc38551518afe0e928a7c0ed027945367c382a4a2973d247c55149857e0c5c107514788ba11ea8a2c315041d450e269867b0df14506259840ca27f19ec3cf507ba0a215e483d513d8e5220b289dc34504a144e635d870aa26f045c16a5135867a44ce35a870aa2630a6c3c541418646134404980f3028144be7bf912d8ae216b23e3c7c7105d42862bf90a0a25715640c25129903e1ca4370512787e61312892c47f08f6448e01e881ca24314c42fa511f8076060a88ec061074d3fee04880b504b605447fd911b8e6e1d5288cc54f0062061a1d5c3d10755445e07082928f4710ec3d151158a021c62889c05d21314446295907aa21f00dc0c347a38f460de287fc55b21fd43f601d90fca21b199c149510b8076156415b8188a21300e41c651078ab600fc1c9510581023f6a881c5310a421aaa880c2b3031143fe01f83908fbf0f1c3ef50478ac218c48234761807a1d823efc0390fbd1e3e20687b50f1d43f62a790fb8562062287cc0611f1d43de2a38378a1e315d487850f587da1702879c5750b5943c61e69036a1df07e418c5047a08e0e5a7c6c3791f1a164a3d8c7bf0f6143b62ac8188a1bb43743f950eb8972128a405c54f030d0e664058398a1d3156c0c450e7862a0842872c6530b59438e2ad8186a1c308140c343a980ae0ea286fc031030543763ae817aa1b7015c1e88076a1b300c403950d7802a041a218c3cf00e910ae21584bd08614356343853aa1a70d740ad45bb840601fe2dd807ea1a3142c3bd87d8a19f077429d50cd8aa21bc2865c69d0d360e4a864c479072501fe03f81de901b15e440650c78d3a11ea862cf7f1035430e2b885490c8216aa860c5490b5542fe0ab89ef029142f610486548f471e8c3d4900ea177141c0ac50b982262fa285bcf810dad42d627086fea167141c0ad50a980a63b6a84fc57b1f4941f626e847c81f303e40744bd5822a044c5ea5043843e0642816c0331ce315341c748058066015c03a4599900a39c472e81af1cc9165e23e84c3085114662cc85190b2d1d8623c87609fdb015c1d343ab80ae0eaa7e3c3ef01113ef60299005000e04727adcf41029d39862b2839690531bc433186ee9027012c409481d8aa60e3a409d00f0ade087c405480d9f021b32405c7ad0eca0642402c8051cd206ac73048058366071472d43ab8aea0eaa3d3c5510f4d1ff6267850a894f15e425347f78af241f23f7c035213d1fb62b587f68fd70cac81647e980b23f1a3f2c0591f791f861958f5a8fbf0da485447d580a201ca3e9c36920851f467f68fea82fb05840be417b82c205ea3d0c2db0fc906560b1819487330d8c1cc419182c606421cdc36307351d663d087588e9b1e843a6473b8f421cea3c9c7e10fbd1d063f087408e4b1e4c39240018faa00023dac8050f691ebe40287ae8ecf20143b34737900a1cda3c0c8130f011dee40e877a8e43207439047b3903a1eca3c6c8290f191e16414878488b71ff422d428d8ffa0a323e7c7fd10190fae40583ea8a3b1fbc28e47cd8fda14723e5c7eb0a391eee3f4851c896f1f4c25b47b18f9e12da3c7c7d1096d1e363e584b68ef71f3425b445b8f76116a1f5c7b107d50c463c783108e431e34188428d8ef60a32000c72100011c963928000a16315ec1d250af80a641c281bc36b206d409e0b49026a01f013c8074fdb86da3f6a7efc3691fbd108e1b484229fa30da47e850ad80be3f32121c05b0485077e0b681de833705ac0cd43f386da0fca0c5c169031506260b48188830b05a40c2418782d2061a0ccc16b03310e361b4838c87270da41c943ab86d60eaa149c16f0525119e1b78466830705a40c1479f865a1e7a1c7c369071d0e2e1b4838aa157017c7da480f82da203a3d5c05b0f553e7e0318f9e9f930da47e44f7589d63dd2854c41f071d429e22e849ea14b198c36b50a3855e0c62850c0571f81427e0a1909d82020054051509b80ae42662bd8fc0a12f16dc2fa509580aa01ca835c55320d5424e02980728e971d2c18887e10f1d424602a819f82d615f40cf47658f261d92847c3ef085942360398005017541f61b486632086186436b4f739ee601ca823d0470b25419e0b5858103353ed60b58fb48f7b20743de50638dca418a2b1c581207111de104828688e711dc239451b8ac6146a829c163044e06421bdc36106f5064e0b18192901f16ec83347f782c641f411390528a371fdc407851aa117)) (q (ReplayFast.packedGroup 6 0x4a7c6455315867e0542986c4db065a4c3409e42d784520c3c16b53139d36394c1628ede9fcf11647f351c781f6471a988c2e5031e4c3e6ed91851cfd4a7e05a833f253d4c367be879ea617111c2f58654a61327849238bdc8dab408400186d4a60f17940c08212a32307448c89288a60b1dcc3a1530381ea03ec00f53019e86052a97fc74506a54bf627292b0a5f70cd417a920f24b141de28f9076a50f17c494352f9862e433a97bc11517f54bd6148866ea5e70aec15e803b030d4abe2e68b00a5274abc637929316494bc6147801ea5df3d5c7bc82910a754bb6272837d251a11ea8c8d1910e850b2e11482cb02954bae2768148a5d3185c32e52e7893a04ca972d2b9000600cc7d283e2a5c709bc1348a108f3b1cb43ce52e1849a4b6412852df87da0fbc0ef52dd80720f92867cf79219e0c6296dc05d07c14b6602d8fcca5af01ac06d52d584d24a4a95dc25f25754b4e2d3865ca5a30a4418c52cf816a0542966c11902954b2e05a8b78a593148c28f86d2a58f0c647bc81d90a754b1605a8b5ea587060410a52c180d62a9295fc03907254af62108450a577063c74452b987ca0f6c02b8fa4a56f01540cc52b5818a363a959c1d51ec608320aec0a102b94ac61be8426a55f09d41348b24a55b083c955c2a706314aa607f8148a54f186c29d49c384c2270a952c45f08f549ee2e9927aa547076487a52a18f3e03ac3388480a53f13ec0a8529d9e820cd40a8529b8142084294cc0b5252f044c0a552958c3243d2949c3210eda1fac412830d0e5e0d4a948c1d90b81438601b90e0a51f046427d814ea51b130c213528b81fe02840a4519f8b96467a941c26f25054a1607f9284a513136c8e0528786fe1572942c37d09013d667ac84db1efa4702941c2f306a94a061568212a4ff1734763527d842a084c0ea8284a4f702440fa527984f206040ea820ea4ef02448ec51cb8c22185429d504789da472a7fdc33f1ff51e8e21f87a2895f0edc82343f7895e0fda8c5c323231547262ab91c8a2f30d048bc526189d249828fac4fb23e9474627591d09e7f13f479f514f864a453a826c0392099410e024904288b70d9c22d428d82ce0a321f5c36507d549d619491eea4d713f49355139867a44e292ac32d24a943de01590f6a3e315648f8517b89a645ea8c6c32b23193d4e1908f52a4831554920523d855e48f2864c5572191438e01f90e2a4e713bc381502d87ae40b2813c03f204d49c638385ed0bb61314231853aa4df0d0c7a08f3b09fa49ac0a786af021a128a8f7c4d923dd41ae7e4906b041949b607e8148a4d70d0c385526989a603bc196813ca27313e489c526789be112428b5265863a09a41a651c9871613b48e4526389aa4702923c4d9248d498607f925f8d3a11fa3fec4f30ff9497617a83549e9f0cec174811302961d543a987770f123d3a7f2cfe5029d496e0a8911b01b5496627d8115029d3f562858fd50e15495e1909142a4ab136c09f52538bd60842928c43b01b1493e26c808f249b036439987351e821ecc8a08150a497114c21452498be63f8a923c08f027d49161a486170e2d41963619064a4870c3c198834d05870b0c1145241806e082c0c5523f869202f291ec0e12219432601e90c8a47748ec91e81c7036a374291ecde5035a375a91dccdd19be06bc673523999ba068c66d52379b9637440d38cdea46b15ec30e5047809e411a919c0031f8148ae2a3802b24551fb602787ec82f300ac2a38178a46317ac052522f80ba4052916c05b202940460099010a4570de43af8178a45303c40bd52279f461bea910c0372441489601d91a0a44700fc8d052218aaa082c0c3521f8dce41d290ec0312341486e32785490bf14866327854921e5485e2bc8620a343081c8d051018ab24402872c54f21c948563128178a42713f40a8521189b60cb437d520f9e860d42906c4fd22e63cf47fb520b8a9216b2904c08f1415416e2db905aa40f1a1c33752058d0e1c0a7d4cfa90bed46e601d91b8a40714c42fe5201807a17fa806c5b7201947fe1b4836b07c147f60bf820c95ef14a42fe49bf937e023c57b51fb8c8e113a8e1c4f7238547e60d18e74a3ef0cd41a851f5822a05327fec4e71ff947ce07f82faa3e30acc0c251ef812604fa8f6c5d70bc614ea8f5c5530aa211ea8f4c4ef0e061c1434391dea3cf1e243cc45bd8b7a13128f2c16d02d6092a8f1c45d08f946e615b91b8a3c30da41b68426a3bf17842ea853aa3bb1a3c350853aa3b713d48998fd50a15476613291d780d603728eac52b0a3e1aaa8e9c3e507ba15d47d251d18bce10ba8e7c4cf238144ce19e9132a39b3ebc287473b8e761f8a8e5c1490ec210aa8e4c5570ec20e448e3c09d0291471626184c10945470e0a881f79f5e142a0f9c1f7061207ca8e0c329011a04fa77ccef91a860ed478451bf89d246f634a8702a37713bc38251b98ab2062a1fbc4b507ee11b28dbc349236b1b14129c5030e31093e1298315049d3fbe2658fa31fdd46ce2f38426a363185c8d651af8a0246b61a4871aa35713347c540e988ca03a28d4c4bb0945461602d8198903f461440f51a7868613f438651a58b1e099c76251a38a063fa28d0c555030d467e26b86faa33b1ad414587910e15466e3348466a33319ac88b513d8dba44f438551978e1e3cf40a94fbf815e3efa8cac779045d) (ReplayFast.packedGroup 6 0x41e4017800f02050b9e173918584fa03ec924835b02b21e9e27792732376177410487a7055e0522173c0fb02b249cc8dd86970bd24eb4173857d031e0b948c28e7e85cf2df41738b3ea61315dc2d5518581f606340cd9165230a4adc2bb93090afa4f1a984c5e90cad4c1e2b993a50d9d0b9e2be930705ce3aba983c57d067632c45bc818f2635493e21d924e96ef023c09d457d84be09cc5bb40fb8afa03ec1a2815aa4a7134c37a51fd865a491a0e1c1c3038e06b474550338c02469a07dc57d01f60d1c0ad4f55865a3d5207dc0fb02b540962cd86ee81f715f41ac80fa9a3f2df459f920d16f103ee9da90250afa0cbc18a8313193240cc59f8a511812097c05a84fd259e1d443aa87390e6e494c07d8a51065e0c54035925b01aa022c1089307255217ac1c98bdd07fe347c6ee805123f9494e4f0832d24aa494c98452ef88c61b0434592f4a4a7022c9295033950e15f418982e500d6044c72493691a6540961ad857c99d70b94757457d8afa056a440c34309fa40cc8d3457d9102075413b8ceb279e05649bd90250afa065c20890152565409617c827703aa42b47e692e1002601549c584511ec64bbc0c0820f21864d0c8128e75272a06e475e5395a72a354c0dd8d0e9ec716dc9564ceb910209dc0ea85b304964f3c17c8ceb24f2185430893db202202e400c938a99d733ac4404d3b876634ea675c1d502b24dec1258f6300a20164675902588a229445518113204a394a7b1c1d5049616cc8fe8f6319d64d269ce8aa89ec7075405c9015003208340c0934899d701ac7b18ceaa7b714dc9c553d180d6346c69381af1aa54f3e4408bfb84ee0d7a440cbfb279e22040ad82f9256e419c8b2819900be4f4459f8b79241a1c5c5be53d1a7a21c5c5548c0904be01ac0898cfaa7a34f449ce53d9822636ea9cecaa5241a2942440c15b279e2fec4408a8700d64e7459f825f016a4f5e69380511bd94e7603582d902260cec962814b25cf4b9c3a94fff88761032675cd1b1a1e068c693490581164e72460cd271c32049471e4881a79e0be45fd8c9902b222044608a8700d633ac59f825f016a3ffc4828cde9fff41c41068fff1bd933ae64c8bfb279e2a1c0ac888100d60be446082d9257633ac18c8fff26fa4b1491c537da58a337a675c11320f241c415f821502924aa42a884b90d4e198c09987190e7a2df466acf4126e524167ff8318918305fc1598073150e4df412f8b7900d60c647ff81ff25522da433d8ceb01863352440c16f062e0a3c153820d012a026c00f88c1120a4aec4405329865a136c99453d584be063c68853d3904a1bf2100c20106314f4612f937ca46348c410653cf82b62fec1af53cd99be35840678de0a78f4b149e353cb99be331c0628d20a793098c12f8aa2a78f337c98781c91bc94f16029811a8fd3044c1748ddb0fd238d29b7c73924a9434e9b78d1a97f7434c5fd528b89d24a2a9e1ccdb19c206fc67353b399de381c0e48df4a69b4d346ca4bfb97f62a1c9d98b3f180a02d403582f7277737d48468d32903716ac40d85730e2d4ede1968f55227f1d3489f4bfb950e4edc8da811f27762cfc5fd93c1817a4efe05a93bd822a371a9ddc2e52773044c72453b782b609f49daca87275a4ece03593b185ca044c72493791a654eb69d68b3ea75f13ec1a19139023240ca9d6cc0318124e0e19f9382a757289c5518a5115520ce49c153a99dd64e9e9cf81b30362354a9d2c5230b554e8e1568318a743208c79c9268a6d3014c9b48072a73f3a3c68d81bd1cc54e7679c9254a6d305fc9b440fb82fe03ec15c508d80a242329cdcee51caa04a46a853998c021c6a090c05302414e5e016820ca72b349c02a91fda3fa01ca98dc0b5259e181c98d8754a7270d141af5391a2ca419c38b538f84a24244125538d80aa3f328fed07123f94e2e93c86110c2a4bba9c4c58f05ee3bac77885710c3d4d566c693551a454e1e00680a48b2b0ebc2ca53858696056a9c1c607259e3cf48d353818f0a1cf29a4c34926914dfe0358a86a6fb01ac693537ba6320284158820ca6f340f484952798bca49e29bbc755016a1ddc114537582260b52954c4e925514dce27e8ff6a6e3419c7cf819900be1292539c06b00da29ca9b7cd0f0352354a9b6c33105c20d429a9c0eb26a54dae114830f05a14da601782b8a6cf044c603536585e60b845284b7b96f64a646035335a66a301a9b1c317057d4d8619086f8a6bf1a5c939535d8ede1d529adc10d029d46563039194a6b34b3c56153578f2a0d529aac0c11bd94d4e0458138a6a30c241a6534f8af21b5a9a6c0c11a654d2e30d8fd2a693186c30c92eea68f022c048814909da31ca9a2c5eb04294d0e8128c94a49b10ec268924ca68302f46f6533f816a37b2165c0b505954bfe97f9246a67b3da47f04bf596d2063c5fa533b862a084a99cc5e71fc54cde18f9246a66b2a9c0c78b7aa2e745cc5715333890a1292998c39f09494cbe0b792f0a65b09e40ea83490c2e491497085810b654cae551919f14f93efe8d38fbf24254ca637d8f7d24a945de25c9176a64f0c4c15c53258866036a991c1d906314c860c0869b05750b2e7a0877305961e2a8b9d173164d4b3e27e92cea63f1e7406d531d8ce20b0298dc77704614c6605092ea9edb190c1074f4789f63d1a3b8cf6d0ea91cb63968770a62f))) (q (q (ReplayFast.packedGroup 6 0x2dec19580b505961fac69393d7011631d483c92ea997332e4561525395c64aec50851378d6e44da8cac465098946360758134a21f0c741a950478ea6250624e8130927f24fc4a0801e9fcf1a743b7c4e90edd3cf63f4910f057133ae40c86fa98c331845be4cb9867e3cf23f4c2b90ab20af20a2c145259d021e0ad80fb0fd20d1c1af8087050132c63008fe8810f05643f4834706be095c04391bb1ffa4ce432292c51fd21c5c28186af01f632c498b833f0eaa1d4c39b87770f122c2c9928091231932c65b48fe716dd1fa607d8b5f19d64f94043815924e61a5c9f381d1197202d419f930f0eaa1ddc65893ad06b61fa2675c15916be021c9398697237603ec99c8b0b067e170c6754f8580d64f0a675c0b503a2096c98787510eaa1d4c3b587370eee1e24992809103ea0354183806b15522a9452886b502260ba416a42c19e8247d2043c08701f60b041a38cb985020d7a65ac6db05a90c4619f80b506210b0607d808705811dbe07f8f4c8623465496742c1a7b60a041608a2719d62cfa160c0b527564c449d6408785824b1405e917304ae4cd43b780fb010e191465a8fe90512140c08f831103a20cfc5bd8f85262d0c465138b3f02260b946de41458eae0c42043c2c1068e4b148b98257266a1dbc5af81d10ee61da464c833f03a24b1405e815901f60cac93d808705120c443ab929917d5021e15d82bd25e60c648718143028a14842a781df001a021c83c842f276629f2160c76f266a0b04a0180fb196a0a24189835f0c9e32e40e8833f261e2dec7c2c75106561c8265cc6f11a3d32d615d855525e529ce195914285830b0419f93350ede03ec9ed930f0ea21d543a987370eee1e243b580b503a2056407d8b7b065649ec390932505120aec15e90e3028610ac219844714e6036a160c76f01f64f6c5be8a2700d631843aa87530ece127459f8d1f02260b9409680eb05821bc40b88587039931869b98b3e97eb1d4c24e812c8edf05645af8cb517ea0d1c8b982570c8a19449628fe90e2e12e4260933503a2198c7bc85510b8619c419f87730e6620643b7808b01224aa43538c610d86175c3e984288edf1dbc06a806b154d31866308c7309a60cac37e4bf582b219c45af8cb50b863e1465c808b255202d40e8825b067e4c3c5bd87510eaa0cac7a487770dfa08a42698bf4997302d40e8825b067e32e43b7c32b03ea1da43b78f411042054425586fc9f0b2d7c19f80fb16564d643a88f49165232d42e186711e7a1a749298b16996b32d40ac8b5f01f6022c7c2834722e6095c99a809103a24b143b9873318aa13b48238149088e0abc96f842ca66b03ec58552dfa5be0c627c2ccb5266a02445af81d128060564045936b016a0cfc98793490eaa1d4c3bb87891f0a2faa9b5c33f016a4c3c3aa87530e6e1ddc3c4822f0c024c9482385a7088e1952992ca7d1f0a2f72823ca73264a411a99ad40316be0cfc07d8b2b01f64d643a987890eaa1ddc05a8a1115c63e16089818f05ca4daa65acb5f01f632d412b8f85068e4b1458581d10ee61ccc8c6d37f01a93e167c28cb504ae2d7c07d918d19720cac0e882cb816a0cfc1654f85996a095c5af9377196a095c07d8b5f068e46d49628f8503a246d419f93170ee61d5439993349f0b28447c29316a6ef03ec19f918d03a202d498787550e6e4cd63bb80d501b208bc53984330c02169c32a530fa59e326a65cc33f19722a9c96780b51f092dee5bd933526ed463619f8b2b142202d49ac8f8580d6501265acb5f22e60d7c189918d067e4fa46038b7b197232d498781130ea61ad417483071f094fa607d833f1e7a0cac987c0fb067e3cf40e8825b016a0b2e165873301aa01ac9a44c7598ea2f749068c70a31b19c40ac80fb0d36500ca04918d1fea01e45398cc7028602749f4518d83a2502c8c68c07266a2a9c05a930ea8172f7453e80b526214c3e172930ea8130cfc59580b5259e1d5439b80d5280f01ac508407f80fe0c62a02d11b01a9500e07d93daa49b02d49265401905e1d5c92c53ff866e0d4a9fec05902354fee17b806b02694fe60e881eea7ef01ac09653f58b4e1bc265bcf5106a511c626a8470996332dc65883410c0e08ba238c0ef08e14fce0358a26a7e3139421353ef8e8e4fb624e812ea76f03bc9db53eb85ee04ca8c6c32b231a40ac93d53e9830e0ae29ccc339068230223b9c33f1e821dcc0a8822f09e24e62165cf4105964b3c60453e796564e0c59253e584c6096c5925173868e0d7a79ecb2b26b23cf48b942c38ea21d54390877705854f8e0df8e82a7a71d349e953e19a2634140df8d18a7bf033c67053dd8e860d047a092cea7b74f6c12d825f14214f6e513826515854f3e2f491ba8e8b1d141a853c78d6e4ed622c8fe589f63f929c3cb0301b9458e26a93b497eb2fd45484e69a0e200b49c34d079a0e39a48b18d249a0f341c0da81c11cb54ed6077813ca74b065c12a539d80a2015412553979f9a092a07dc0fb02b54e2e0608d1c8dbb1ad436e51458bd20b9e8a2835e81f74e2c17380fb102e05629cac06b27a9205e277927323760ad4155881702910a9e6938e89034e39b2100c2a70401341e68381a91a214e2e1ac82e6a6f70e4c883803904190b9e1738bfb868a2fea9b4c52d0a6618728c2c17f272d1e9e92487a685cf0b9c1a3918506bd0b9e1738a86a687) (ReplayFast.packedGroup 6 0x79603f8bad14c60d2c1438d1f00fe0794a3c8e6d28362a1a0f2c31b1a3e0cdc1a987971e920d2c143807f02b22a8c58581e5154e05cc7369193283e44ac88f81e71d96386414e872083cb3d242e691930dee0a7c14d8e1903ca050c6c74aa386960a1c68f807f15462c946598173252645ec7368ca922563e1c8189027223e4ec2531ca6300fe2eb2531cd1f00fe05646378a63050e309c57781732326170c2e691bb185131be68f807f150e31bc8dd94790b86506c8c9835d27d239ca637ca871616347c03f817318de3bbc0458091268e0d748158c72a68f13b40a4835d223e39b2777c35d283d31be0b9807f27d250247398eef0116447c9a3814909da31ba777ceef1f0e39caa3dcf4124b151e68958f870e0151de83c802f001e041a5facbf5029d51d61048148a8b31734a2c5473844e3a22a38c31b054951be01d820c8543028498c820d01d605c4150546d859e053aa35c2090505515e19086faa29b4534a2b54698d82118c24f54678d821b1c8c0421984320b42a32c43501b9518e9b986b528c31d4ca2fc78926e9517619d83431811516e0e883230e41516633e86f6a53717ac94d537585160b7c9ba5457864e1bf2630d09d259e31823a0c741054950061a1940122bd5156078945385be0a9286bc00521ad50e6187828b28722cfa282c50509894abe04d814885371dac390829b03e131be63785cb255d31be6378b24a3cb005c00891e48f430b6c3d0544989ca10bca24842ca8a308342db85550be9513e00b8011016d02ee00a800f017551363629044a89716f490b544986fa114aa23c2df05a9511627284c50832120aa06c32d281919b63368465052508c613b83450461510e07582a0a6cb0d0c9b25441a87a349c6c780cf1d79429637790a50de150f6a1e8cd781a2034c66b543f9bfe3af40638d48a87b368c0668d489ca70494729543b8a6e00741494fbf802a0292603cf411e763efa601cbdd1806467c603525184c649426f4c607258a02f405f8de8a873098c18852df89f24b7a97fc31f25fd50de193919e9efb04f47be917aa37b139c8de543396be181c64a4783822e1e0a9e1cf411e76484c8d380af286547461b4836d27864742a1ac45f0dad50be275942ea867180412a54318cc61b3aa17c5ed0dff1a4c37f50d589d63f8c38185db0bda4352a16c6950dfd4e6600180baa3df0a2c3a591eea13b4e6459f833d16f9063619d87851e820b440a5818d015e092a4a0c9410e8d407601a909c83c7078c3c54783867a1aec80e91388e831d043c14fa98aa23ea2a15c20d283b1554a0e542983aa3ddca13c20f284b00dca11c54f031150863449016a83f363c8188e6ca83b00c40c4541b82e62c2a118c1d51ef620ac3a88fbe845b08c4186822ca833152c2d5852b0d51505e2a78214a82b4ddc2618ff8a3cf0bbc17b8bbc8f43479c3d046998d321a2430c541389b6453a8f3d1e7069904f619284d501e604f2a08c33106a13dee19684db0e723d247bd4fbf86863efaa07c02f020150368fe8f7d233d4a3e19d928e9ef749547bd86faa81728f416f8a50a81336548188e7281cb039414950e9807e43a2a03c11909f60b548b5814ea80709ec9c953e985ca0bbc5c553e7800e003c03953d38d3214ea9e4c4db065a4f4c92a538b8422083c01b90ec8afb4f242be8a26a54f005c00480a49bdf13042144d919b2234ac0608dee9b1336249c58dda8c33186495353e5823e4ee45f553db8006040a9ebcdfb1b3603046a053cd82863cf29e5c00d0006029a9d5c13527564dca9e1c0190016028a9d9c4fd0686053a909c34324254ec6272842f0986120a87bc3af21ed4d262c7934922854eb681e9004a6cb0d447a19372979b4d945e682e514c54e460d98d1aa69319ec8944c6f8ba631ba03fc07f02b54c3e1ce83e2a4ff076c04b8fc680ff4dfc03f8beb06ba4ec4543407f80fe056a815c5fb24fe31ba03fd02b26fe01fc69393791c7a044c5f540fb8c0202bc127407f85f20b6403f80fb1a3e4c3c30b8fe909e24d2407d940704ca2a1a9a4d39104ca4d2452853ab893a1d4a9c8cae32693044c9738ff6a61f4d24132930ea6fb11749bbc37d1f4d4dae2a885f6a6b30994531518da35a1c5c28185810da540ae8c6815a8fc30cac13685cd0fc240ac37b471d8a061c7299ad2a901fe3cf2992d16b05a148b6128922d0499479605c91e4a62f0ae43f48186a623014480a530f95c62cac9068b26a5e713f492d52eb8aaa17da96fc6bb0e1d4aee22e925389ca0df423d51c78a5217da166cf3b20660cec7a08f3b24260b34057878b039e09428c6d39300fd0b3619e84fd24d60b340a74d8ba02a067a68fcd1f142209b45514d1f84ca09cc592419f84a2067c125480989ca202265cd071005a003405142cb80d6294203fc07f02b5021e9e593cd018203246c5407f8596021c07d835902b213bc8dd9273056a0aac03f814898eb13b48e34b7ba0f241c40a442cb82b2021c07d815b06b20d749ed82cb272231d465c81d11a3e0cfc5bd4d1f83a203ec043815b27b60d6416c832b1a3e294405a806b0ee61ccc39e876901aa49ec0458bdd09da46340a44d1f810e056c1ac9391150e056c1ae92ba9973056c1ae925298eb4f6c513806b167e044c05e92c526fa4de46dd42cb81f6021c0ac815b27b60d7417c93491972347c0e8833f00d6)) (q (ReplayFast.packedGroup 6 0x3c92a3fc07928e951f626e9146942b173c50a54798dc615243808a8ca8eb01b46a8546d89be413c28b5055899213cc82a8f66a8c3044c19d81f6a8ab138c0a4543b89ba3d327d0d1eb1f4217d282ccf5520b2053aa1cd14f20b249623c1c28b0f0550ce135910ea85b0c8413585cd22e2443aa0fc5e71ee5506e1a48716a81715d41d250f58bb643d28bcc34322bd1e460e8879122f15026279850a903f45ec341881e89231acc2484b7789b22dda942c69d25094b3619d92cca52b077494a527189de49c28c4c3232311467619e919ca44f13349135407a6064cbc15f4e998376068c74c4e5f9cbe0a9a7ebc4f51fae142a534ca69275e291a9ffcd37077a352a9f9c2bb0ec20ae29f4c32b0df14f9626684cf10b14f86194813ea7a715fc36b4d219a42069c740531b8a9a4c6a9ddc5570725448605a9120a7530cd492c5315816a4c529d3c087018e030c0658ccca733034c0688cbca713003400180a29d073a0c286537f81a2032c0698cbca6cf0d0c7ec5363a6aa4d369a68ce5019a359a7a2c4251e8942ae855849ea6af07040d38e98a327464c9ab80d319c94d5e8c98dfaa5bf4b7c6a581af1a2d4d3606180c7199d2bd612d8af4959709841348acaa68f005400380a6a657068c0dc8d14a5ef05a497b531f89de1c1a07cc46101f1405e14890169a230f0477b41ab8356344298dc03907214bde0b6820ea5e7133426489808f9f0c849ff46bd8f9e1af2978c0d1199d4b7e0d681c71d393f562a68390984b1ad435d8c249a27217c1348870838b477438341c389ea3f520d5c1c3035606bc0e28d128357070c68c81ab1a5d480e2919202a59f17842f383929cbf397c68b81a31a15397e0dc81ad1cbd4b2e2768426a58b0e3c004853a851f09a4130888e81f30a3c07c4af78a3e2bda960c33506a54afe7e492bea02f1a4480b52bf88fa0adc23d52938e7249d2936cf071e2e0eec6a0524f8aa60e2a7a2c553257d3a0e7d7814e83ef13dc0fb814e9cef0cd47a24d25a7524e9c69281a903824f82692cd09036a397268ecd1d1a4a06a40e08d169a4b342c0da8e5e9a3b39dc6a581a71d39344668e8e7f1d0607246884d1da49e34940d98d1ca49f06d40d88eaaa2d73d049ab501b8a9e152c80d8215041e00d49b14b4b84b62d2a848d09122d530ce21e8c32a3cf3de49788318a327031c0658d40a2d745ac12f825b141145ae55c826514391a9e295851f0d4d32de1908cb726c13dbe92b83211edd399e6c681ed1ccd44ae2868faf02a1448619f91c298cb133426584c918c942766f880c71a594246134826104de281a830d31f06a9089619f8224a0571a249e94f7389ce50b270cd27320c246ea68fc5510bf132562738ff10e05097608a904724b108967a087850f16052c11282d08457181c27e828b067a0974a2d81d110561d441154c2988ba49ba115c7750e1e51b411542cb8516516a03dc15b00fe01ec1a382cb20560bfc8da811f1dde347c64a8a8704e630a46dd92c503aa1044125909126fe33ea614c159059640ac03d834705fe46d468f81e105b202f47ee81d51ee60c6438b8c291c32083410780a12241347e777811f1a3e38f2815c35d059701ec1a3835f04ae40ac84e91b50a063fa438c86010d5e325c89592c5059544ae1a3835f213a140c38c8fe9205608dc18c829d27ce4dfc699509da0564f927a7c4511e390b2e9dd82cb1e9e4fca815d3e928153dce35783471fba0a7418c824703aa3fa45718ad70a060a2c0f28b1c9ddf044c97b4ecb86765182759c2e9026515f6a27857d0a7538661a492730d261a1c7bc8319287618626f4c4ef28ea46ea659c4e908f91e869a68df486630cc43d04ca980a23dca637c005273130a66148f770aaa0624630c005000602e2614c037202a309e0c4800f0a460a4a601c54f10352c96281871a8f470cfc05a924e8afb404400c80b686133f7414942d38bde0a863498700853b19ac14941fd8516079619d940683331544356415385160b7427e83410d760464169916b02a501ee03d8c9a831b044c0c64177a73a01ca03dc07f175a01ec0ad417589d2026c93640e1811e4e1c923407b83ca01fc070807b068a09dc17f835e80f703840f282a1192a05648dd85dd24e61544924807f0afa2c9418491e700d6163c0cc835d1a4e3b1403c807b07ae0f641e893091cda3acc75e8eb71d1205d40bb87a28333163c03593891a663bac303807907b22d6421d8ede81c30794150815924e613bc03f80e103aa0d1413b831915460a7488640e183ca0a848de8c9502b246ec277807f033207f4104835d06b60c640a480e1020e00bc592806b05de34ca150cc9503ca0564613834504ee0d7c16c82a104e601ac601477d80be3eca150c1d5154e29441938c0705161df440c82a12655300e16c8d2726f238f49b381d506320a241938c070efa206415081131805309e05f9433258a02f47044b25a706289a551c14922160832531c1a91a850c4619e92de861307949248c71087609cc5bc834125824b2c979429d801e362a0ccd439213a15f49398671237a066416593f318c20c4498d87510612063c3bf9455152106662be91bb24e613bc03f8a8727d23aa437483590afa079403f829d0292080c1058319221a003c0cc90711a0d0a7603f93e901d60a749d58b3e853b15f46f4429b816a496a0f3c341259d) (ReplayFast.packedGroup 6 0x42ca446d24923a1212e42588e312e121968a587d880df219485984f70a4a002c446827d030e21e413d827d04ae22ec44d80b5067e07447fd94f524b624dc3aa806f0eee24a41148447034e39d2446c4f70032004c05c888d117621e412f80b5067e496c033825f00d6337a446c617248a3ed4127487f899a132c4a4486fa3fe0562434c4ed1ed1219647d87a7267225c42669460908b0be41af47a7887224da267c0ed0261077e26784cb1089054e8ff81df02a50a6e19f829a840f3d0498a41df803214cc92481df040e537c93982ab06b20c62103c0132376002c2779249050201cc29681a10a4a061c1b5801d06d20d7c1a38de9237a4d7c08381490842081c0d583dd2415081e430886910ca21bc441822b1119054e8ff91bb0b8649cc27785330a5a149400e8013001614dc2fc82070f4e052404585bb041622cca7291bd0526068418c832f068e0d640398153264e21fc43288751106098c92641538026002c039801d02360dac37184a5213a004c29681a129e6531c483899f118a239c0a98986a9e709cc153509d8026002c0398019016e21fc434886510ea21bc44182df213a4932a72c52d0026537c1af8347034237a629685250026002c03985ab1a4a37a2a6fc01d0a6e0d641498318a64f004c00c80b72476341c13994c69bd322344329383110522ce8dd84ef0292082c4598359102d22ce993835e8f4f47fc00981430f4e41e41b5836908a20f723d3d1ff237614cc29285f9040e004c00c80b70016115403a8763116624b41318086840f46ec296852506d60074009800b06d237a4103835d06b601cc0d087a7020e46f42d587631a4a0f8443951ff86d6004c0058369267246ec2f491ff04f61944327807307be537a8ffd1bb0bd213bca7281492672004ca79940329be41e48ff54f582a202d445d54dfa9be13c44ae8763112e24947fd88b2a9e749cc8dd85e909de53940a491b90a5a004c005876300e647fc439903f29e301aca5951ff86d60da41ee864d23fd53be2f391baa9db040424154eb8bd21c028d9c4eb236553a69d48115208d539e1758350a9bb0db41b485eb29b93d467a891f6a9cb002c00c9339279e029a659c36906de32caa71c32125f5538627591869f0b02d47c254df89de3da29b6c32126d926062d3865e9087210c4928093112d21464c088e310a1537627680a1085d536e21c850ca3670db41b491b2a9b314b429285aca9af0c7497d54d589c2534e2808516a9a309dc7bb54cf929a1db445454b98ec624a4a5c94c0a99b1d8c49454cb89fe127aa64c6ad0de1531e05a88c4919f02d446754c38376068c74e54bf89fe1282803c345200d52f6270949989fe145a9d0c013003202e26bdc4891af51d8e9d08762a91b140c262476386d20daca47439b8ec60e6aa41c4f706763a0a7c9c0ef06da0da48b1813b0652022c7c988a491c7238c7d5836b06da0da41b7948d0a2a144c26253b1876a352269dc3c11a754e861d791e0a54309d41aa51e18026002c03a497982ca059c3904953867e526249fc2791eed238e4a991e1127e25e47be88e2a3c3002c09b80191252478405292a11b5624dca63840527424842950c00b026e006449491e1014a24fca61893b2542023c2258da2a54350344bd493fa9064a844a988e3052a04dc00e801300160da400c84e5127e47f43a688250f3e19c40808480a5430da41b794bc92a7530c28794c92542531c1b487d90e723d24a5f8f5524aa1e7c90880eb011619c42e193b112a55326a6394c90fb21ce47a49255080a4842a64d4c30a1d4a86a61850f298e0da43ec94bf254224eaa63c3691e0952e628a94b8a3c311148f054c3a98624a2a62c7470f7e11b2a61c43329830da41b583dd0026002c03951e189be4782471c07f11c54a8639c8f4925423d52a5ed4bd08f552fe39c8f491eaa11ac3cf548386d20dbc26e9483297b11f433880eb2619520e1b4836f290547861b6836923c210a42e194bb81164ca2a5cc5131ed14b7601692dca0bb15e4322905ca96f0f6432985b0a96b147c29485f8936f03c407689b6935f28e407789aea967352c68581bb1a4552c619585cd099a1beaa57c47d22ce11faa56c57f0fa5297652e82e1149152ae34e86f0a95302840ac54a780ae4362218c0570861012e0258e60a1f700ec87d54a58c9a16b20b1c1630cc20b3c28e90438eca0652011c53d0782008a312d0ff088a441a0bcc56f0346410c3128178a94711240548daa83d307a46c152278aae50ea88bc2f9280510de21b85cb244d0ab61569116844b0cd418d828b069a08943ca54a181de25048b1549f8c0e3f62a4cc441016a5262a4ec5eb0cb5526e19585cd244d526627b84cd22555046270918685c70b8ca085497868e1c62a47d48f1e25525628a84c4a92735440958e22a73f4e7c0d881a51a1d5236a468f12a92336ac0668ec2a91f35441da8f04a91b3c141d88f1ca9170694744548987ae01e2a43c20521c505f6015817ca90b1b9c772548389ba11eaa40c2e5275551fe26184bd08f551e627f9156a8eb137423d93db897e145a618c43d087230c2792c4e508f529ae535854f0b4a1b9c03c8ee51cf206f46a84a6b8a9a15242d0854f0b4a51e453583f51e4948ae00793da9e4b01e47928a751aa13c9603c8f051e4a39e42e69475245529d60368a7494d751fc53a8a6b0b96)))) (q (q (q (ReplayFast.packedGroup 6 0x2e283800b02b5054e18d94e6803b140438a40198b4e1962009c343239a4962005cd3506d252e44ae84cd098e007400581df002600644a480b9082206847b485030a1e1f5c7a0815311950686a5c895d003a25240d0850e86d709cc96b4369803a002ca5c895d03be004c00c8949017213dc208850d0fae3d04a7a833f067622ba085c341293d01de6f694731d9101be1a282770b65007600e884b003a01dca5c895d00de002ca6e84f7021606863eb8f410016077c0098019017210444bb81e71175042e3d3850c80ef002ca5c895d10fe53749f2401da97221ba005d4b902b2042ca5c91ff0a6e042ca5c91ff00ee114c08584ef0e0a01dc210810b00160dbc00e84ef0292041c9af94b923fe0daa085c1a10216208c3c994b912ba0dbc9798077086642720d0c5990b560dbc03b852d003a004c00584ed088e01d41b484210c9a19440a48107222e0be40d081ab0a650da6276836d06d210bc04585248a6734e4439452580ee21a427894b912ba0dbc97984330a1a1f7439b889b23b221e2085c5330a4a17f42cc85ab29722574037836f25e601dc21981df09ee14343eb87d91e821ce442e8343089a169c08594f48b5752e44ae859906de01dc21987630a1e1f647a485ab088e25ac44d897106561db48a1893a8b57225c498892f14e624aa2ccd4b912ba0dbc979859910d213c403b84330a1a1f7439b836d06d214cc29285f709da10bc0458839113652e44ae807708660dbc42c850f0fb23d24296852510ea16ac4524875a9620cac4bd91431331216642c94b900ee0dbc4ae859910d2077c1b6836909da14cc29285f7085e022c21984f125e614343ee873710724e84127852d00263f3241cc077086652e44ae825723ae20e242cc59900ee52e41b7895d11f621a41b6836909da14cc29285f7085e13c497984330026143481087d71e76381446791a7298e34644674599a97214de228807686df166442c84e91ed2002c00c80a7255252e44ae807708a201bc29985250bfa21fc278843303be14dc1b4836f0a1a1f5c3ec8f410e723d24226847b0d52169c42e810b068653d2430c34324b121662cc8077297247fc228459980ee52e42cc845310b246f42cc836b8a5a14941b5801300160da403985ab07c121662cc84e90a6614941b683690bee10bc0a18cb28b33166403b4851899a4fa22ccc447299906de2cc8851036e06ec0d18e8a90a322340d293e29087169c377483990c2220c27b949b11111e461a08790828b0d0c0a24717868e1c5a388cfa3296101de3888077297225741b6836910ea10a42158ff91086131c27684eb0b8613dc428850b0fb21ce47a488391f26216243ace110e21210e1b683690852267421548398df6484419588388e2324a4a5c895d087a47841b58369129901dea5c895d298226a4a60836b0026002c1b488430e223c2c77d80771a8a0ed443a4711a972530429985250bf217f48ff876300160064055871090eb249444b800b0032029c6ce4843a982077c2e188430caa238c49648438b86077c421865b29825362421d4c10a5a14942d694c12972002c00c80a710ea47fc4214875801614940c38e750026530403b8e5d10e924b644b89250b9e24b272ec27b033a35240d38e9a9c230dac009836920e20f72690c7270df5346630388ba92b339d49958d20926706e40d181bb1a31077e0ef8911a9722572454ce5d1cca06b4684488d9cfe06a4755487590ea22242e9886087ef116407783f70f19077e0ef888d1152132c77e8910915318044548e1126cd210e3b187119086366a0efc9330e2209ec1a28e110a0e22a427a888d00de1804009801903be02e48ff887f0a1a452c7ab89589dfb3844454860109ea0cdc386882f0f26143a708c88d0f4d26a621c843d1249253677e93b11e19238e8f088e291531c44037897690bb2534a6788a9135249d48dd885c934739ec0d78e6292671c4403785330a5a189a462c26502e635fa446c9a307ea1c44314836b06da0da444688c509da24cc96584290c8a3bf47868ebd1e3e38442b28f8d244239d2499c88d0e2223144d184470e22190c8dd806f0c0213dc8f08933099a34e449849338a1a1f5c79d8d39234e24ca69cc36b06d2267a446c711111a212a4cfc06d1a72267c69f4f8d8a7a00ac0dd8f8c93471c441b68369086646cc4d192cb109540ce05a825b1b75268e38885eb0b8610cc8d9806f12ee25c4819882b1e92133437d832b1135267e1d98d52933b14cc292899f0bf122964ce88a513464694444514b8a5a004c18b9396a13b13dc284433386660d4a821d2ad06bd3fee136863a9ec30d0c7eb4f09a0861eb2708c36b06d23bf478683b31e3d1c463888d349bd3045472a4d35a97205624c6c0b51c091c46299852d0e2218724acc7d70fb23cec7a491a7299e26a2388cd3529720dac00e801308a221a42818711023a3c4c7958e5509122562465c98d253e232a69ad4b912ba14b4292836b06d24da447d94cd0b560f6a618c277200d267e27585f683bf077c9b343998ade013c1cc4987866a0c7c7b049638256384248cd3a91e8647da47dc963116624641a391b512b223ec8e6928e92c701bc4a4c44112c524de0358d02920f110461848e386d60da44718ef90766239e1dd8d3491c70dac1b48ef31a763c22462c36d06d2191c32092ca83ef04540fb48b38696) (ReplayFast.packedGroup 6 0x137427488c30906269c4d088eb1216232427a832312f9120e29c852f0d9e23942e9876d1e6a208c4cb8f3924ea215a213c8dd0ce2250c223837d12aa10ac26184830286109a4a1c5390a5e1b3c4c8832b11ca135c2e98f35132e23a448488c7051607444a149978cfa23b435a88d091cb239446a4991934e2684475890b119225fe19184fd12fb07448ce4955888e4ac24a7c67d12cd250e3c58cea924305ac0b48f5691cb19f44a148dd91ba2684475867f12fd109e004801b09ca0df421384c329d9237647288dd0cf623a248fc1af1a19239633e868312f9236e47289970cfa266a461c99111c219f44c948a98be64bda43dc00902da05a400b827d24624bda423c79509fe30a2163c0b5118507960b6816f03ca0b1c41ac35b06310b1e163801b001207940aa810102d600440b4883511ba253c48e886700e601ac67b8cf1034a33ca41ac2c703ca055448e85270a72211c356801b00120404008807310f6213441a894f115121ee004801100e603b4454888710f603b43418e20915305ac0b482ef115238540d18e12858f006c00481e502aa040442382c711b511a61ad8f78858f11a40aa8f79065e0d64163883f1216240426d9438923b0d647bc48df88964b4a234c4dd09fe117448e851711be11f20f2c46903ca13fc49088dd09ba247a490c91505d60c6c0f284ff08d2211c2938011003614e44f789210d5a145c4aa89830d8a046c3758fc3094925569b288fc9243079427f89ef123f247428b845d09fe14d42978011002e3f042229126923b13fc008801b11df046c8ab48df8a5e00447e548d3a6ee050c7fc41e5908e247c0f288d311be4ea47a0879511a64db446841e592aa247408a81e512420d0c9d987530f1223bc458c6bb1f1907964aa891d022a006c008811d0a0223bc705828b03ca1abc38c8349289e22c44c5c0b51b812556423891f064e255248fc8eb1f46247c4c5831b066a4ea47a08795069a33e6137888688d34084004801b08d2041c2938539108e1ab400888db2012247c341807310e201ac67c500992da0cd4804917aa04303c446d495f89ba145a4a7c0ef01e220f2423c8471ef246fc93988db09c2002400d810702aa0524053894f122a19c44af49558ec625524afc2eb01e20c6c197895f204251c24afc77f0f2e0d3413a895ea0430a2c47b40a78012005c8b49339014d211e46d91bd108e40840b6816f02ae0c641ac82c711f94086192816d02de458c3a181571e820c641ac8345068e0b1c45681e71219404e2228516a01b112c28b40a38012005c0519249254d0b1e163801b0022046c9dc5009904a1cbc0a94ff18a065132163c01b0022046c1634e0b85be0b8446942c7803600247f8810102d605b40b7900906320cbc16f82e111a60d141a388ab11da044c27e93731c161d5c163835b105e3834110870ea013049c72a4ff18012006c0b7816905760ae434e81029eb71e542558f5a9fc32284448867d11453eb627b84fd193539de73b83549f4723ac175891e9f270994137825f112a223c1a291e49f1b0a2ca2341fd85b607f27b4c5d51ed21c6c25c87049ed30c5438284bd0b81338e3658d44810f021c9d3939919c603346b24f6788822c324e2c091011e2712128c2511196092a7afd40118213d5e0db885e9e33003400180a49e1725047aa4f01a41e053a77ec4dd06fa3e74261847c9063134c3bd413f866a0c7c415882f10621ce43ab872f027e484c06183529df7077487a4eab887a143a745d1890ea13a1e4d787189d0713cc4bb4e658cfe11ba730c6cb0d9214ea72ec4f726293846190917106a537be27a84c90e4e45ea0c9cf67032649626d3c3190cce1c0a6cec501292d365e23f920108f51e763ce80dc9a8b140c38a4d1f89de46ec93989b71a3d34e6823814e9a6b1ce47a48f551ebe1be2690cfdd2219346628084e10e3226bc38d47458e8a458a659c1152769064e3df8752808b00840d38045242a064a64ac501017d0b2616482c51d0d29ce71d82c71c591ee625c8dee88870edc22187b91cc126de90282d30e0a177429d49af8af21c142db8874935301741d3499d8b6e15ec29d499981aa2c0c09f497b8b4e1baa4bbc4c90a1525c627f90a692d713dc741495d8a9252924a6c0391e8a0e4c2ab8706929316e404083f28017002c962493b8016501a498c00b258d071600581c4925f002c997492d8016479a495c00b192924a60059302924b002c81549198016519a488c00b21a9186600586188d33002c34c48fb8016433a471c00b25f1233e00590649197002c80648bb80164602457c00b24e1229600591ca9137002c8f448978016477a446c00b23d9222600591dc9107002c7d644a78016129a43fc00b202521e60058ff08fa3002c3e8487580163f8229dc00b0a75007e005801e90e73f0429483f288ef193c23b486f8a061b1438a4869899a13d4690481f89a6207a42ec033071921661709364909715dc9c64839a01206423d3c03320091b3628f86cc8ec70bac48c413b81de04ea38ec9c31e86079a2fbc3470e3916ae18b82b88b333ddc87145378b6215cc299ca6b0b5914b60b981f28a4b26dc4d74405800e40ea201c5250806366c1fe8d968807100c2028ef68a4b3c646d383ff1e010dbe137835486db05842a3802b23050da6134910e83bf0c7c171400b801624420d0c2750c7d)) (q (ReplayFast.packedGroup 6 0xb1c34b834b11e2224c04883011b290b1e9069365063a228203bcf7903ca01dc1a4897311ee48344b340778036004408d944f00ee2fb408982c71b8d01de05191bb106a079441b84e10a6a14bc13a86210036004408d8697289e0d2c0b5884d05fa0ad40a4946b1c7a01dc41f484d82d63a3c7788df51c92089c41fc113115920f61308e7680ef098403b4837a4e6028a41ac0a302aa2452051c0a302da05bc41b88350f2120de841891490670c046c4482d8c86194412741e5a82207923c8c16d02d2083400542a386920a8a3a5c16f02d20ae23a2c4cd03ed1a5e17a8696843b19c410e46bda352145a34bc2e1121118262809266890714048d844278f2a3d0479d80fa87a30c841768f511f150b767c89408859313dc7fb42c382264f1a15dc31f0e8903ee90980fb234d0a9e6a88e55024a388a151c617049908ae27b8223899a142a10ec0eb2875057e04681388283112432f40f384b637b205bc29928b502ae277814880173de400583451f26218c12d885e80173de400580b702de05a417c82bb0572050434b80ab068a0d1c197816b01e61b8c0db89211116218c44381d109fa0cac0898ff71c6a02d4161414180223ec205bc0ab1ef20d141a380110036050405b88a6828314e47bc83470a5e1b3c0558345065e05ac008801b0236050427e815f10c6221435a81131c62087c110919682bf05ac0b4815f0d6a044c71581a31c61057e4508259118d05060b5815f02821ad4463818f022638b20afc8850d6a05060898e3a81e703cc0a08a731c69050616782c91cfd03ce75682c91c7502ae0058f79112621b41a288ad04b202ac17c816b02d239b4a458eae81570d14456825902de05a407980ab06b20aea079c1691cd902ae4848539068e14bc3678345115a0964486816b0022006c0b48223035206941538eaf1d9a3b14359903f023624041e884a480173de41a285270a7205a400580ab0de603cc354814111262344456886d04b205cc73541419ef20d141a3815f11da0504453415f8a4e14e405586f301e61aa47bc83470a5e1b3c005834502d2057c44788ab118e218c0b986b51cf9057e29385390de61aa40af885f110a219c27e832b12f9057e0b5818f1d0a3a9c12c86b5114103ce055800b1ef20d141a3832f03ca057c07988a71122223c44f885f064e0a2c27e84cd031e1be411188191e761e2c10e870c81e7057c7bc8345068e03cc4768141919a050444540f381560cac0af81e500163de41a280f31156218c45f828b02e60b74151885081e7057c079818f04b2088e0b58e8881e7057c079886682bf3de41a2816911262344456886d04b205cc73640f39ef20cbc21340ab815603ca0a0c16b02d209640c781731cb503ce7bc8347068a229c4868011003602de08d8113119a004400b80b7206502ae0058f79068a03cc00d8f790022046c1a28017016e02ac0a080b504b64f620a0c009002201cc0b5939510bd02ae0558f79068a004400b80b70012006c0b48893121623440e8825b237a0c8c05a81451b96041c14c8db28157006c7bc801102360d1400b80b7068e0cbc29785390d9e02ac449890911a2096c05a82f106b2376a055c16b016a050412d80ab112105066e88deb059e36ea079c88f068a22b445580110036046c08980f30ea24eca079c345115a0b7c1458323065e1dfc390918b06b238d2055d4631141002e7bc8345068e0cbc055800b1146269c475890b084e2322005c0f31ef20d141a3832f09ee002c47688a7121a233419381d105161c843a88ff680173de41a2800b021322ac1a288ad0022006c08d811305be0d64724400b81e613dc266800b0db23de4197815f0022006c084870b234e19842b486010c120504340811b044620cc3e581f70d79088e0b582231d120b3c71e422382d608840898e3283c7180403b8223044237620a0cf79068a05ac0088017112202dc12d8076821320bc3ab81e681e7002c0f28f79068a0d1c197889f132a240c45f842711c102ae338800b24e6002400b8f790e0613ac05584c7237a0d141a3832f090603cc476890d119a252c42d898306460a2c0e8874b028103ce00d8009021203cc46888d5107a024c11593e081e70c8c079884d117a23f449c81d123dd03ce191816903c622b4478883f03a2050404980f30e8644c46b841e3864605a41458427107622d409e80f301261d0c6b881e31ae5120e7bc8347114e2244449889d106e04f4115ccd50e85002e3388f79068e0cbc005916d0456229c44888a11126227c35a913328be20b2115c00b1ef20d1c1a2832f045623a44d28909118e109e145945b0ea2079a115c67122da0d141a3832f04561c0c26384e7084e13d424188d10d6a070a241c3230cfe22f44be88fc884f23b433f89828457265448188bf12fe2382005cf79068a0d1c7f089910016170c1a3832b10ae08ac33e88ed09fa44d44158f490df64844266883d02aa230a115c94f11d1002e29c83470a5e1b3c1a2800b11b608ac19588570b9a3cd44cb88e9134a231c14584fd0f2108ae4d388eb121608ac464400b868e0d14197800b1322120c4618857084e23b433e89a490af242433e88d0890714d429784490c4e196a213c4cd129e476c474400b8906109c46e86710a6a14bc29385390016451c4b685390a5e1b3c47285d31e6a265c4d289090d762622241c8dd09ca) (ReplayFast.packedGroup 6 0xaee15d849312de1f0c26e85170a0225d23e1c7c712ae1f0c42784db11c91f0e27d836706ca20c43e147c789c6055428b84f10a0226144c7892309a6045419a890089270aec249811512ad124e27e834312de240426d8493109112de02b9070892713f49d987530f8a0aec4b783431202136c26b84c70a2e12fc26084b71082124c3ab882f22be055446987c7121d210642988d31279124e1b383630d76124a3e3c763128a23cc46b44b792de13f41a1890127663d043ca84d309b61c2442781550f8d0aee27f851709c6131c42d896f057621244a8896911f203bc17481131e150aee4b7836706ca0aec43e878d096e1d0c3ac8ff7108249a447f42bb821246d419789171092254447c82e1057524061b38365096e1d640a7448b86c6122c47248f3a50a23ca47ec32123ed23961b3836509f61dec3e1c7c311c923de17a8f6e91e309d403b48ed89be404a475c9350876258243ec4fd12e91f3e33892ba8f8f261448d887d04de1f3a245c48b0f8e45e2474c4fb11ca1f243ac886091cb0d9c1b181150919238e03582ef0269238605a8b6091bb050ca37810691b7530c4d148d58ce24fa2468d2a901fe4cd40ff82b8919f19c437048cd9dd6354c0d88ea2903f30cc63946df811e4c5405a82630ee1122e25684ab0d66122a2cbc4e5261a1e7c0758823120a165a2a2c5db0a5d12c62d3844707c9072e8bd881f104612c43c9897682c70b7c1708b94806b00d47df8102808f163c03582f704e6456431e813301b607340e586e10dbe16d430280470a8a058a0f6c26d0e561d9c39b858f00d6476417b915903da0732004c34709d60022464c2f9237a0412463c07f1741230e01d942280ef172c03b48bf809e3c2480742a3854603b407889e8854727540778b9c8013002415144278012109a2fac0090be9187e004861e917b00244ce48bb8012398245ac009135d22be00489b6915b002468f48ab80123462454c0092959229e004893a838b00240e248a5801224aa451c0091251226e0048924912f002448c488d8012244230cc0090c311a6600486989113002499e48838012233a43cc009117521d600488ae90db002445248638012226a41fc009112d1fde004888c8fa7002444447d18012220a324c0090fed129e00484a68afb00243e9453b801221e229cc0090fa114d600488748a5f002429d401f8012007a005d239035a06e46e4400980160024761452789fe3e92234c64f23750b1e7fb8f431e6d089e9cf8e8f1ce6069c699416f834a3a8a0b4ceeb1d1e06a4739407789ae3842004c07702d20c84004897310b223da0b5c4ff24cd01de03b896c82d311a448a401b89ee227a004c0090692002429785270a7205bc47d400988d2002414240119e6e044c98040098a72149c29a852f0afa0024008801b00e6046c41f8169058e21b20b4c06b02d605a48698d1b19de19241138d56907f004400d811b10c620fc49b48a189ba403244fc441293522761458720912b0c8442c4893890a42aa448d16520ce1c52447c65d0b6e197a445c3c90ec1221e1599240910b156c87d487b898212fc7fc935326ed020604084171fb52046266867d10223e2a438c44527e120d6178867d225220d2433c33528663d6ca16449189f21242161c33b05851d8e18d87628277135409d485f877a34ea42dc4dd2931215e017909280970edc025417d8a8e05f242ac31511c5106e20d894890a3177c951484d879e426a16bc33905ad20ee1839242906f0d248c6483586465162198c31b066120ce19d94628f230ba489b474b865649ea34bc33b26e9187e2818fd31df639822fac5031cc21c62213c503068e0a8a1b4c0a306d24ce42558a890882143c3eb8f411fee292a1b4c4cb14f50a8e7438fe8851f3dd42f980a12632442c93e422188822a220f1c33506d104261a391b481471334546401783aa4a6a005c00b0146042403b801682db095c0f18e09043e3a9200bc25725ee05b40b4820d084e028400b828f02d6004400d81550236513c30f8221121a23c448183410545088619c822102d6269c4a389930547132c15142218b86044c19c8221099a13dc0a787511e9217d434b88d4844305ac4ca80b5110208846dc4697864e1bea30fc8c9116a22b441f88bf09ae17d621c9482802f109c12b816d02d20834050801720d224743a54427884e232443d82631335109e12b816d02d2083404592f70b864ca441d887b04c62152084c0a3021209841378862858f044c4c542a384ae10e40d1c1e31fb1028e005816b02da00440b482570146401c80a820c8147028c084c87102d60024008806b00e604240d18d1a821305a468740a38016028c17982e110d9028e12b85350a4e01dc84192f702da05a410680a10bea04242e180a3064233e20f2c3490631028e0b591f703ca1e5c4a589a71e92135ca2b400b84ae002c05141e5884e47da084c16b02da0a8a03bcf79058e079429a852f02d6004400d8169002e01dc1ac835b068a45143c888a9289e187c834874b023604240f1884d1cb2049c7124109868a0422163c077051f0d1c7bc41e59ef201dc1ad800a814f0c9492340a39a2609bc132889480ef056c0518077267213848b480a7029220d41a581e50d2e0b1c241828f289e09fc008907910650b1e00d801102361a5c1a582c7121a229c4a5811301220c046bc42c78d2e))) (q (q (ReplayFast.packedGroup 6 0x260c0ab81d506920c641448483064224e419a83510f2a264c12b8275031a2fb24c9c9950b86264a4cac34903aa0ab24c9c3351c222646255898f858e2fa2156d31901420ab4109852325a2262601d818893070d2428081d5069644548d686bf0c3217c40ab82ad81424c6418c82ad042525862458927044625844c7879526da2fa24bfc35312db263c3ca49618906245c19a832106a61e5c7a48c8d233e314a48bc2751919088e48b848a808f088c023436d84460db2392c2230e491eee11187ba8f9b088c3e649438446400228ec2230a391f2e11187ca8e3f088c38f40018446000249cc2f505c22ffa48dc44b29a5245e5ae89c313121e5234cc08f1295122e493896112da27d434c848b0906265c48b8483132e246a48bc9912512245c591491ba22e264426d914f25122b52245c983124e1a6424589f48b7f1a7493384bf2111122e2df8939091618244bf894325121d0c7a0891a92ff112413e80bd12b6264c6ff8ded0ea203449b7494396424edc58a49398b7e18244a1844904fa17ac32d865f0ae2189c29085ae8b7f16fc4b3848b1242256c4c987510e724a249348b14924309f449045bf8892137c49c85bf1287256c4c987510e724a2458445bf817a09f42f5865b0cbe047c2b88627074a066c03c85bf0a220194043820f013e0264a1290ff01f2007a49ccd9d206a02f403c895b12fd1a66493898313ea265434c899b1fd6367430d8943068a0754369866b06311a6634c848b12711a6634c899b9286265e1188c928d3332342808ff31fd618646ce8a6b22a224e434c83870de20d7403c948f128a29c249cc9391902240c7be8baa932b02f44ad8e049327484c64949918e86263e7a0898e93171044037857725b1260e6298983124e27d44c591fd0e863d04241898f99264dcc5f4498b98a647f43a189899e82262248dc91b18022dd419d92989313256c5ae8be9067e4a5a4c2c5cb1ffd260e4fa8c53281a32324bfcdc719de01b45ea497d8122074412d81f492eb09f48b94973889626023a5c25b03a21d2a4b7c06d28c925b64b0815692d70cec089896981de41624b3c4df088a534a245c4450915258649381551835256e05a8b5c92af484c88d80d68ee31dc490949558bd602848bb495181a235b24a7c3db0afe4ae24a6cc031e45252e05a80d90e661cd47a087b322824c52258c37d0961252613c8016928f02849a2440986e21022117d351045d251603582731a4d250e49c89f4920709dc481493d8872314a49dcf910a1d24e66468f59161120461788810926f2a7c8ed8a4e886f0c9c21b4935950a05cc5d547e784fa2112203c4070df11506111832b068613342868fd90fae1f6479d8f4924d64fa437d86610ad215042e387e6925709a45a5492981425342493cc8b19221334a308be8924b293c19d811312d5248e2669120924317ac7fa491d8882323248dc1e726e62cf248cc11317fd245e570920d164121962668865045524567368911a1be349a487c90f15820994512490f84b6097c507490d8ca63342390c6c3003908663a887530e421e2410c490b9d963fda484c0f11cc91c9e3938f8a920b450c7c8897692070be49c949019086169c32f88290cba15e443c48ff81ee4dda47cc8b5117a127a479c4e70e0923ae2d1865e91cb1b1c360852e9173118c97a48999112131443ec5b90e091f063078f6888e31f042384759883e214a310c86f237615ec437888d10c616dc4564367917617d46a283490af6188204ec097013a007a1b1c54b0a924c7a15dd47f0851088e43e822306c621f415d896f11ca1d641b384c912a11d6699c91bd12d20d0c27a83670eb2258428793830fae1f7445c8f411e76484c38680af0c02104444c88e983da0da2472c93509960d9a46bc41b23750d8e1b1887c907746ec93985d50a76184c671436386c60d9c263883b12de0aec213897491a713bc22e86a301fe11fa1b1c36312ad20ee111887c86cf13dc41d43658c2621ba111c4f704450b8e19082e284470d941b384cd0ef61f641114363822a0d8a16ec4cd05ba3e2a15dc2bb02b520ee1b3836521a11f2641d82d486c70d8c43e4759888225821b1c36306ce13cc24687c90eb24a3c47c487d8576256a429c4ef129a02ac01e90c90726154c98f4361816a494210ecf490e723d5410e879e85770aec493806d05760d82427c4ff20891f1e343886c86c30d841b187c6909313f41634847874a0e9c28f8003071d21061c7947c8f630e948a887b09063137428b84bf0d2a3dcca3a912308fd1f1e6a88f05100a3c4a3e1c57f206d1ec6309801c8ccb138c27f9273237615442ea88bb003a184c41f87d30cca106c1f990d70155165e3d8846c8663045c198448b86fa165c33892ed28fe170ca5d8ff8880f19c437d85c325d90aee15d848b080e14e448b448b8576101ca6a844b091602d445c87b7869222aa245c33512c209d400888f8880f25d4203848b088a24d2245c2bb09c2122a249d38923a5101e15d84e1080e112c245c51709fe23a44ab440787ea23ac4b084fd0576101c48b8f970b86122c0aa884889170d9c1b284d9011e1e3a203c34304ea4bfc424840709a225448df8969091649744238956880f13f41a18901022623e215dc2bb088a24d415d844b086625bc1b0836509ae258447c85cb080e1edc397874d23fa21240aa936d122d) (ReplayFast.packedGroup 6 0x1f263e488cc9027204c06580c31b45204e95a8ebc835f3c4c7618ea11e4606bc40949c3857e1b9415c446f8cf611ba4dbc4410872315a3f6cdff1e423c343f68e9a808301e402048e78dd60ad4377485f9df2217c4738ef2935f10f462149a7887a10e461a49a58b3e169429749a388c6128a0e5c0f10395264e2208ca0931f43a4876847a90e721cc26249838bd6114a4bfc4cd0992321a4b0c45d113623941c38f2492b721fc7e3493d887a10e461645b39f6e444c2d9466f8cde14ba49bc09b125700bc0554095820e007c04a80aa8cdf118c3374925802a11948934917994644cc5f8428f92920a3a47dc09511f5221e2f786aa8d9f1324443453187e614c429486ce921f075413c820c910f132c63348838872316240bc18f05a111d61ea847a855f0e7c1ee42038a0e056408ec18d09de0ecc0aa82032672455408e82af127a11d2157c817023a063410183b309de1c14939915526720554441812308ea243ca0191f104ae175499c82ff1ffa1f4c4ce82af124a19342bb895891070ecc0c684ef0406455408e9273121e500c40b80ab056a0bfa40bc3b3031a080c99c8155102e24f4645481784060634431859b023a0ecc9af91bd09de1c148aa933902aa205c055924102460aba40bc203031a218c2cd811d07664d7c8de927309de455499c815523721c5c83c82af855e11d654d826516390abe12b899d124a099423a94b2823b063410183b309de1c14939915526720554157811d04f6500c40b8887024624ac48b411d855e063410183b309de1c148aa933902aa205c0a193cb268e1b549108123023a24dc4958b6f016a220a49bd3390baa0d7490d892b15363e145b7492ba67224f240bc2af031a0ecc101927309de455499c8155015646e449b892b127a205a49bd1b926720d74495893d17722a6c58e8c6905de05cc0488d80925724f403f491780fe2ee454d8b1d02e63e22441cdb31b76049466f42af84060ecc44182ae902f2ee454d8b1d102e31a2441c27b1d85205e0b980911afd1c5e0078003020d141644186130e2d0abe4b0818d040613bc38286511e39080e1d98155122e06341d984ef0e0a49cc2a88505055e02ac49589971306080c5fd83451b4e0c6440b8d2104a124ae0c683b30a0a13bc38282af0156055495e8ebc901f049470d4505876605540c682af01560d7412b808b122e01ec28787dd0e6e037403382d288eb01ac50742d3a9263b92157c3b3031a13bc0a1892b24e60abc48e89971d850abe1d98155122e063493981431256256c16983b302aa01ec1ae84ef0e0a0abc40784751e3a24dc20a8504926f0ecc0aa8450901f0ecc0c684ef0e0a48949398551068a51dc3558667101e369a157d22524e60abc11c8ee51cf23a840d28aa106d224da4adc3b31256050c0c684ef237a4d7c939891d132e51dc761870522160d141ae923d0632203e11c880f044e1e8452782df1475247613b81d515450b4e1d9892b031a0b4c48e818d09de0ecc3819173056a0b4c17f491d89de1c0c0a1891d23720d14382855106ba206c73c8f231dca06fc542491d89de1c0c13b81d512390b4e27782d2925724ac05e895b031a49244c982811bd924ae05e895b0766055448b84511bfd24762778aa28e7f1cfc4714917923a322a351c86d0cb50ece0c689a32672055c0c6815b134645a460d83b30d450d3e176834e8d4725fc4c743b3831a056c4d19169090624ac4ad80bd134a306c8dd83b3122e0bf46ed865129a90ece0c6815b1346120c4ad80bd0a0246ec2ea92730d461f4c42986130e2a15fc2b9818d02b6047c8b4848312560ecc13f865c8767112c3288dbb1bba37946ef83b317a9269660d818d02b6268c8b489a512ff09bc4bf49a5831a46fca0892730ce246ec2e19169066a2c245d582eb24ca314c6408797012203c48c449a3991a306c0c6815b13461edc13a898f992613f44c749a392b602f460d8275050a37b237fc6171ed246c425c92450d861afc4d0883f0dfd2686441941a933b13242658c5e91f7026c00f42d385a60d249af899d24e646ec3438693296a23ec91e8293268e02aa4ced273285e2234343899c85a70b4c4579205133b1864361941a91ff1afc30c446188c223fa0fac0910b9e07d24cdc06b05de04ca2e4c5ef0bba14ba2c5c58b0b9218fa4bfca0f04d22982495c92b12fd265e4cb8a0f04da2a724cbc27304ca2c7a4c9c99316e209b4560499384c6096c58f4991949e2a7c35a8aa09307260c512827316e1260e131825f153925fe560826115d914de37685370de125b678c9014926b24d458447cd80021f324b0c0bd12b637b216bd0e9085d08b60c7822d05ae180435787168e6337646fa873103620f6467747c983924e42398cdf51bb206cc7034661a7ba47f2305c4f70e6239722e8c0ed064a057a117c5d102961abc3aa8f41003a1ddc3ca8601045d174619a82e10226052c3aa87531e821ddc3c487950f91004619a8010831b063464845c580f23492111c4fd066a23c426b83211c2232dc1a985d10b8a1e5479d917d234e15a4330860a831b0634111848b124e258419a8b0904d225b48874961890632341908b0904d24b043cb8f490b9a2644a2b493989a6515a3fdc5b50ad219842e8860b8c161fec3dd491785ea0bac5dd418d924e122c1118961031a420c19a89490642245c4bf418d8696)) (q (ReplayFast.packedGroup 6 0x35a03ac45d15da29bc03a4aed806600bc23e4a6f80a6015c8ab48838872317444189a7a41a2f6249bd03d1e32269a46dc8db126d28ee05a8b64944702d45b34a1ba84e084250cc8cd0de127566a08d9b019a3ae214ec3190cda0a7425149a79f7e046a49bce891d8a06a4736491d902637fa466c3db119a0f8a2acc6ef0ab21bc200bc017217514ce3638532919b00cc9dd416f82d205bc0d981bf1cc51f2646687c91a6606d47474901918607e49d1416f82de39ea40fc27703aa4574a6845f1a1b20832274c4411942238479f44758442283a22ad0f30949042e78c906e802f005c8de924924e613bc42991bb14761a1c45785dd021626941ce83e1126e1292085c01724924f3c22a4017a166042c13e80170b4e11d488b84e90fca17c444b86eb094a260c48e839f202917c61a281d529a2083c04d8ceb202a01744ea44e9868a075413e819f0822000c9ce839f07c627547b64475a166042c00b892104fa11d47f382f9120210cc63285b288eb42cc08580170b4e09f423a835f10861bc418a8897271511d6859810b017a005c49085a704fa04249b8881f09d205d423a89a70be22754219891f141f028c2d9491f80d6247a2f8c17509d211741cf839d078e11ec23e889b01ee17c24d3c5a707c60e7416b447588ba169c849807300ae129444b86e508ea197a40fc5a718ca2bb416b84330b67182c63941a38682068a16bc65d111e189a00bd0b3021609f42838017222e1f9c05e83152536113449e8079287d005e03c90b3021609f400b835f062a4a6c49e8507089a500c05e943e802f42cc085827d0a0e01e400b817505ae113440f80bd068a1f942d984a5112e217e373865e85af05d427480a12632251c16b910b110a51fa40fc4e908ba1134043814308fa459c7a64017a166042c13e80790212141c40f8017089a24f442f806b1a91217e511806d1a81207e16c90b304fa207c2f593192536251c87d81d921fa147c507481f817a01e4859827d0a0e113449e8c6518660e3440f8a1b14323e7c0cd857710bd207e632850714de10e44d3881f173237bc6174a6f8c16518459b49339052532248fcd071266247c6824a1b89ee288c284806d0fae1f6c7a0849d026639740898a1a944728d453c8a771bde29ba50ccc33010e2564a12915b0cbd031e7618d51018e38124adcec31aa206b4750488b9c2e3aa40938e388ab3156447245f183b2007c1f88088885f38747298d40821742cc08582f925de240c084850702ee0284276931918ea03d405f80bd10a2256c217888b08a62c8c2f8496191ca1bba445d3d7150a0e7c4d283e2885f01e40298b2311ca10ba2f8c8e5134a1bba0bbc507136e3d3a085d0b302ee028498c810b03aa09dc5fd816d841a335487d410ba166042c0bb8109017e214405e931909da0284283816d02ea03dc4b0895b0be20d7c3768315154517c608480bf10a225845c684c1289217c41ac937105ae317c1068087062e114ca10839f202226942c2416da166042405e80bf26e251dc9aa816d143209cc5b0410ba16605dc1ad835d021202fc42880bd263213b40508507021605d407b896112b61bb43778b8d0d1211e44d284c12495042e8599371021202fc42885070e2e3ec421786c70d82324447285df014628645118a6b02161bc4219857d085510be21791c50dda1bbc25283cd111610a221bc0bb18de041a0bbd0b30212141c21b81d504ee0d144db8451191605d418c81771d7a3524a1e80c7245a37fc7c0830899d74e748384cd58422155410644378a0e26dc22880bd086e37fa65bce9b035a3522648d477233243bc1134c8b98ca26dc859834504ee075408484f70a1a1f5c7a08c0719033fdc5f9466d8cda0c6221bc8e1016a13dc5b28b31086e2d5a044c01f11f60222639c4f70a1a1f5c7a08c699fee2ce2498c4630cda24c262fc00f00a6015c25288e5053a4c8a50cca231432072c5164c33813631bc0434a3f8fae3d0472e410b947e072c555810b156528fe51f810b148930a63e088bb0a5e184c6a24c1b851603b4a29473f81e21cfc2844b1f91362c7a601c45d218d30061ed803307c52ffe28191b09777197432d859b10f12ee625d928c97431a6c2d086f0815b40f40564b9d8afe15cc1f14b95917635125c6c45d093e01848224b7584ea2dbe130826f14512c7e36286eb0b4e2c7a5a5cc89190a44cc5f34b3d84c22d9a591c1810d36169494341c589d60712590c67b196d0cce13083329113186430f487d90fa222258fc45d0a061b147f88d451eba127a58ec0b5169125863638960962b43fc10a48878976118c38188870e092bb6295851f0d8e1ab43754ae19d7a37b40648d2688ab141c22a4ad59dbe387c0958d4895830a740f2495b92b6026400f490787c60f742a6839283cb07540f2445588aa241c78e4aa189ee44aa511ca23152e254c5494a9f816a2d6a54ecda11a8e03046fe4a85888210f461e4a678bba440c98f4163950a058c5338bce9537485c38d4a8582c60bd41758b8c94e70b845f74a6785e22e1a530ca6705d2291a51dc4ef0d8e22ba49bc93721250a4e149852b1f99289618c932303aa189a4c1c4bb21d5058e17481628ec30c5c940442fa38a1bb43b08429130610ba2efc5f10bbe14ba4adc95b003d0b5e8ad82d6941f189c32b49e987de1f424ead42321d20f82257c53f095d) (ReplayFast.packedGroup 6 0x2b7a47ac2ef1dbd0db650f80fb002e0db420648cf8fb61ca43ee872b22b2163c17b85c3119d103621c87dd0e6e2c4c93b8a8e86db1f5c79d8017234e49ac2b487d71e82484c05893b3021e044427b8ff70fb22bd430184390f661dac5f7836d15bd03ee26584f729b6103485d84c70a0e056c27b87d71e823fdc3ee8737002e09ec21c80fb10c61b1c47a8ae724ee296247acf3b18c903ee21c8f3b1e8213dc61393b324d603ec08686af2665103650f850702b610e485d87d71e8213dc7fb84c718ee2fcc27787050b86500c3eb8f4109ee3fdc3ec87b31e76005c26593b32426469c9358111021e02c460d856916962fbc49588f50d620244206840b07d217d263bc7d91e92005c4a84c739e7649ac3578c659e8203ec9d9810d2665309e6088fef15cd306e7fe82fe937702444dd48bf8c2a22fa59bc197049d2c7ea2180aa919f233c98f451d8c06147257ac7d71e823fdc5f64a1f89ee132c28549b9a32a007a1a0c11305d234e2165c341059516ce2778426898f16cc5ab9121099a131c2d990b313722bd450f84410956473498a4a0f941e316a57ad38318ad26e685985b32242133426484c71372314462d825b237a3ff405e8c59174602d41788ded06ba37d255cca1f09de31da551c32b1209287e63b842718f1283e8de8c509373316c8aa8afe930b31648ed8bd88b6710e426585b292a3132c4a8876d12552546a308bf09257518456f490f8bca4b0a0d7c1af1a65240602f811a91a30d7411348bf8b3a1972267c2f1099d22c655e9277144122b6047809113710db6358809104da173c0f9836d0815022643f8088910f117444341f584da07d22d4c4d71309002e00592368317062c2d445338a6616c2438c32518351416294850489171bcc245484d8ade22fa407c31711a120161be88708e770cf439d47ed802e080a16dc3cb1009089616d82248f9b0cd4780473b822e22c2398c8631159189e313886e8e3703b482c46c98fa61c0a313c3650c1e2c7a2fac37706ea1f322f8c1130992520a2d4c5a9169a09b455c45a984c6096c57844e995ea2d4223ad2ef0d3614ba0c5c27504c209a4562403b914602aa01bc18b007600dc0554363805a24aa0d1c277068a0d7c0ea81a2855b309c0cf4201806200bc2d59184828f051c73a41f980660e4a0e4c39d0b3e0722074c8fb028603a20e4c6c70b0902067e4906b041d01661b185a8802f42cc040834517f601640ea801703920bfc5fd834504ee075493c9043040221b4916890e83934b4417f4059a16602045fd827703aa141c02c81a382b205b698c80a102d90166859808104ee141c22889b7068a068c0e494411a92410480a8e1f00b2394a0d1c1d5273a068a0e4c0812166141c22882771239068e0ea8ceb0be105de3078c90810302f42838081034607e40bb8447055905de04081a30a0e42cc00b81c903f213a4219924902b213b40508b7b00aa17d41af8315068e2a8c23a92bb0e6225fc0bb45f58392141c04081a302b213b45bd8055263200bc0fc84e907b249242fa9477257611d488088da8beb0ac446d847489d3141c156d4a9102507e603c81c882ef05dc59b41c9817a068c040850729524d8a0d1c50702b242cc13e80812492141c00b81a3055a02f41ae81c908ea0ebc276931906b62dec42b839f00aa07e40b794b7094a17d435784e883f307e49d1910b257651da2facdff1d363c34989856f016a22fa156c081216609f4283835d249211d41ad815926324dc43e48901044d072613e8503068e1c6438d905d242e05640ec82ac835f203c72441a3a16609f4542850708a60d7476f8a850a0e114c00b85b11e3e020492480791a92072450f4177944613d40d1850d0fae3cec8998b38818f52446a84081a16605dc28381590102468c00b80bd1106031c03c92b7075e17d49e78a0f0c4e0f3c1ec81ae8c4f196c4098ebd1d36082c8fc40c782ee02f406345f5817a141c22889b7123a204c6ff8ebd20e2238402b805504e61fb2129ccb71d79081605e891c833b01540ce41bd816a2d8a0bbd0b302ee423413e850708a2005c1ae89b71bfe3b7c05a8a2105ee2d8a0bbc0bd21660d7413e89b70a0e11449eb8dff1a923b7c10280b51cea06f45104081817a02020a3ce9912a10206040857120b605dc00b90b304a6191c0a38c730c4e07641078211006e24749bc90db0949051e1a391730c1e17d4632854f0a960bfc8a48143203502060bb80172166094c0408c73028e21340bcd3790949051e2838159002e42cc0bb825322ca4f3c48e843327a2283a040d0b3002e05dc129916503c2141c281834722e61c64309860f0bea0bfc36488790302197c956821508661134040831703ae022c83482bf0aae05640a38cf1092a019c73c873b1d423c4c76181791e0933c60a3849507c1094e05f834706be094c17f81d91ec532461a385f4909b2134645c57b05ad31ce413857920912b866e58de5035237424a8ce8103523aea48ed43f15c2034c0658cee9027204c48e89511bd9000605980b1000106be0d78e0482ef42cc13e817684a702fc90b825298c7132c2648c6298cb1524a0b4c5f873a15cc2524c338972413a59bc60b16c528aea308be4943f16c40518a1f1456143c03687d71a863d042c68e5d14512c8e0948e5095db2d9c8ed8b38943f182c50f4a2b8c1628aa39dc50f0e76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6aa4b7c43d173523ae71e8eb709123b323fec44711d51f2e546896f17e11eee1d686ee8dbb0ba436e445ba5fa08247fc43eb8f961eec22d83eb21a11e1e0eb8fc6843f2c448e789fa8387070c606421b9d563a0c3fe8b5516da4a144e84219822608640a5821f04361e1a0dac1b51b9130969ff8d40983700f41c74be5a22241dc35645af8ae216ba5f1c5790a5d2f8620285fe8d3f17bc34f931e899713e42654bdf8a6a16041274bdb86861acc6594a2b94563f025d3c5d50bc220fc472851a974b1174a464b4b96be063c54349a196fa30240c78aa8917311746cb41cd8ece0732444c11305d25282383c1dd1f05187e30f85db0bda222445d868f1171187e2758707252a0714350861b0c3d1de63bc9028911b053c7a0879528651f06a17888d0a52186c4d0434d85d63dac1a6403789de463c01b45358f8249148d884b90a690d3e2528983117a1c12135c26b069d1e3622e878c963f18648d6416791e61774452416582ca059c3c5446f88b211ba1a7c67f069d1b0e30b92450d864b82398c4fd0e6249ba57ac4dd08fd0c46188928e95bb16842f2865e95730cb469a4a8193de534a517c68f107d20ee51783a48e43184c3904665907619920fec6bb03f925b6208922d150117a60ea834504fa17a4a75904327151d2e0f3935d0e9509468b68f970aa213841a2827703aa2fec18c8da702aa0aac128896d1503318440f4a2f935228aa04acfdd012928ae2bd8fb7049d1a6626c8698913b0c9c44e49ed8a9e0afa4dbc6c500392676086884e902f045440b914e92a300ac4a0d0bb127b0474458c11f1bd11b3e49e84ad28c1123e24789d701e227b2247c0ed01de2e9219ec33f28f5070e27a833d0d76123c25681c28a5b0fec45890bb0a5a133463f86cf237e31f40158c6d095a04545f2893d86761adc7f248b1916214b426484ad21760fec015893d237e267408a83431fca1aec5ed493da17600ac1fd811d275e50045f048b18a5a133425688b0891f44e408b848e916300ac1fd8c6b022a0d0c7f286bb17c5165e9c081108a5b14b41fd8a2a8a5b14b485d43ff811a2b721fcc1db003d0d36175831b06990fde1fb813b07fe0fe42cb43f78e860fdc3a3481781da25023dfc28b0fcd1426451814884b309649fc44cb822e1aec7b243f78f7e0fda188c757105e0c4221cc275193d00ee0028003013600ea1fdc50702b6132c4a8843909e614243ee87370fae3d041fd802b0a0e205c49e8f4f02b249cc94f91f5015e22c430b924504f6500c2b1824e92a300ac101493d902e00ac0c684cb087213cc28487d91e922542495d3cf02b1205e1fd84390a0e205c7a748e980d64faa40bc4cb0fda10e427985090fae3d04996929f18d106e60dc8e788fcf0ce440b41ad835a38ca146c28d0f950fee85983fb11d200ac85d811d08721f9c495935f217600ac49e811c91d3132c01590bb023a13cc21c85090fb612743ee87370fce23a4540492b899613cca308c2691d349dc035892b165d1f9e01590bb023a132c4db8439127a240c01587e7023a13cc28587dd0e6e23a45178a2306d524f6265893c8fcf047449e87e7065e07da49ec4f30a161f6c24e8a8100d625bc49e8b8e902f0b9440b49b7805642ec08e84cb136e132c540d46114b128be1b68a2e936f13cc28587db093a01ac4b7892b181d25be08b811092570bdc495493d85de24ae08a813287f70fec85d452d805614b247ac0f120a914b6263811c891f1aec24743fb8056047426584c684cf0fec23641f18646099c17781730a5a07c4045830f163d14b6133852c91d30db45c04883984a1acc5e744c7868607da1b6c33f03ed00ae283802b02b5044603582e5026500ae08888e90212005c441802b0a0e31e4582844109ee227c63f91bd06da1b3c6338ba70e7e2a02088d0bb098e00ac44188e918ae13d400b8507136e114457a949b18b604449af835d174623d453d48e98056220c00b88e9217624f427b89b70a1e1f5c7a08ff712de2f9444f892a927b2ae4266946117bd23a60158883136e315c49e8af518b2143c47487dc95eb005c57f493d8056220c62b89b709ea005c2868c5915fe1f740f68a7a925716cc5f148839256131c0158883222e09ec00b8433127a2bd42d38f870cbd220e49584c717fe220a57acaff174629ec50fc173130b0994736492b898e24ac13d8017222e2ffc0158a1f174e2c144c28a80943f24ac0158a1f099213345074a1f89ea14343eb8f411fee2f624c2c06b04ca05cc48a496f9fee2b72495c4c717fe00ac49584f70a1e1f5c7a08ff717c924ae26390bb280600ac49584c912de2614631920d17b5261646982fe92df133463d920d17c524ae01589848f1b139c8f588f28e63115c3c647018aa6155c380451b88c6481a1b6d35f02b104461a28159237649cca5a86930d0e1cc442a85b725c100ae283815b09ee132c21c850d0fba1cac0158503098e04441b685cf04da32c431d436d802e0db2206c5b302b10db627b84cb087224aa088c5032362132c27b843915ea143207dc10902b500ae07d89b70056005c26584f7081a1432015c36d01f6132c27b850d0fae3d0490980b11e764ecc087811124d63fdc3ee872b0e6e1f643d9876b0db2121c50f809124ee2a242e7826d081618fc0f9896f0a3605840158724943f005c26584f7125714343eb8f411fee) (ReplayFast.packedGroup 6 0xa540a883451ffa03fc95481b9038a48b418b81c7049e1f544ad41c7a02e121402d909511d631e435282bf0a9e31aa0e2d0c51efe061c46d909529e1028e283937d08a62a1403c85b11d7a3c7c6a481c714ea028c3198f6104da285a0d9c4e508ba140ca46944507da1a9434888bb0c3217da032c50702b231d4119806503660714283815b06ba3b940ac811d052a05441a481b90442506c964881b030e3c8c0df8e7884430d2411b823d0c364b4436986a315a90716283815b04660d740d98ee502b2047463a829502a201941a48fe324e617b48d086710d1e047c40d8e790c3239547918837037e3a8411082c5024e415452641b3852a0544119850702b60d740328349164a187c11e81c51dca3a840d281b3129a39e2119c507052a0544032815b02b20d241af8ab3046a07141198ec2846b0d247f185b324e617b434782b510361864055941b084210944a7423384e609945f68b191ece17c20dcc0a3044204540dc41c5941a182c54641b9a906292a032c50702b601944a041ad822a04720a6c6b314b1019685d8c75052a05440328345035a02bc11d82350faa053411392ab11a1053627b82210a1e1f5c7a093c3029a044c52c41ada1760a540a8927f18ea01941ae81ad212a06e40e282330a1e09140d78dc71a06050c0608d7c84671f647a486c9035e050c3d082f705ca2b9460594b11819071602f877d1f624c5a0dcc23318ea0d140dc892c835b01941ae8ab3075e42ec63a84ed052a054410b81c526f201cc02b82ab073208841228e491c9e06b4719439980e6015c9bc829502a2143c3ed849d0d92019c1cc80eb026a0bdc1728bee87330d1498b8317052209542528f7f094d0aae9bc8fe30e0646842ed86710fa6317c0b782210a1e1f6c39486dc838b01941ae8ab3217631d414a8151044e1b241ae927f18ea13b41a282171fc61c0c8d085db0fa60e740e285ab0842109486283de838b0ebc24383990f4106e61a2823d0466065c0e241ad85ca2132032c50702b231d403287e5035a1f540dc848500b6094e7da84a48373256c36441ad852a05441a280650fca141c0ac8c750faa13b41af80af1fc61c0c15a82ab01560c642108243037223041298245035a340a0e2d2d11df60712122c11308822fb20dcc4f70442143c3eb8f411fee484c52c4065852a05441a2835f00ca44ec12781dd0a0e056463a9095052a05441228ab318ea13b436488a7101606e2559c50716fd229e24294f10562061c975855b0292147c1ef808b215a10cc460850f0fae1f747a08f3b0e6e229c4a291d91659229e27a8ff7234e2fb4319862f1e591b260519461149509162768fe30e061b2415a819701562dec210891c80cb0a540a8834506be141c0ac8c7b00ca09149c792ab218a53c427b8a8312ee1f5c6038aad1566006c50b4065852a05441a2824b03ba0c5c1af850702b231ec93f8c7505b231f48628f7f0c3a061c2bd88a7057e236c07584f7150625dc3ed849d026a04c4033810d00c931f61a2824b03ba1a9c30e4c7b8c0213b47f18703116a17b434782b5015610841a7810d1e3a11044408ca098f344ec127819710a91b765458a8f0dba292a63bc3b91e1d31b625d916e82db07540b64c6b98ce071c634cd591a7e12246814c679e623c542448e5698cb09a450941b983723b0a56acea1036235421cccd511d423c4c0d883988ffb01e42298a8515a91a8e849807300ae2db20dcc1b91aa10fe622388bf0fee1ff4351419f87f2067a59bce5109123c1a497c615166d16ae0a193cd0b564e9449747c99dca049c71142278f92202c1134b7f88a62a1478e4b73818236aa5b6ce551e2612247954b419e06122472541c5838a17b42974a7385ea29ca4b1c5230a3e1b5a46ac9631a01054646a8150956f4a6c0ac48d5890e22c20e1c8d5038632ea46ac6cf1ebd0fee71e835d1c91080e1fa83fa82a30544101460b899a13dc28587d91e9252c410fd46117d90546859821b02a2086c5a0802b2672005c27b93150ea23d0439c87d70c161334755821f188203fc9be460b89ee4c543a88f4900564ce400b85070c1610f455b845d26fa422462088d515f12d0610d802b26722cea576c25b20510546576850702a2056259dc97f2241054605e802b0a0e054407f937d150a114c05a8dfe95db141c0ac88d315da44842648c8327063222576c02b0a0e05642818aed08ba202495480ff08323e9a576c02b0a0600240a8c151099a0cfc4a988e12385054619f84f7016a05447a087d712ee321a55bc0ff02b1249e97786c506ca21bc30784750a5e1684375446f899a13246554427a672254210dcb31084e141c0ac8951124e13dca70846f0fae25dc10d8b6d1fce2dca237cf4105922d12213d0b312a2109c2378927899a518459c446fa6722d92213c9512176109c2378b7f170613dc220889f099a143456387d70fda3d049478b4288df249c3f6928b263213cc57680eb0a161f5c3ec8f410f7a4a3c5a2846f1675249e2838b41124e1b3c55b4c63899a2d92367c1150d9d2d065a080ff26fa2adc54291cd05912d065769461156d2bb626684c916d92ade5a28ab700362d02213cb630a0e05647fe84f7084e25dc287844116d5109e3eb8f410592109c2648b3a884f2bb427584271279309e08f8e5495a3023c0468ad093a311045d741afa92606ba0dbc1b721be)) (q (ReplayFast.packedGroup 6 0x4ce416ec1eb16c209141a181eb05ba1fb419e8c6308822a8451d801b15790cf6283815906da0cf422081eb237a2d8c28788cf06d10db622084f70a1a1f740f5833d05ba1fb455e91bd16c607b4510433d83d6110410d84f716b6129c51042dd8882004c122c1eb044300245b341eb816a02f470241a3822a0eca004d0b300ca00240f589d10a1e1f5c7a0815185922e22079c01b15a500264a880f300121f040f581510442143c3eb8f4105922fba0a8c95101e642ec2d9811d022a49240f582f10d9e047c5f68adf04da0fea079c9510012141c0d180f30212063427b82450882143c3ed849d02a2227c08a899b141909160798109031a07ac64f84cd28121f6c24e811513362a22079c0f30882091416e801b161d09160798ca31622110428787dd03da2a320a8c11513362a32079c1eb0bc6195a00bc1d504ee25b2004c0f30436005c0f5850712a2019400481590a0604744e8850f067a1f5a079c01712a213ac38186710012140c0f58507017a03cc8de8159023a047c0a88bed08824efc47a8b5a82a3045c72a40f392a20a5400b924903d60a0417f9172802f005c10d815103d6248c2828bc2802f03cc00b818d048a1334a0487db093a04541b6899b1441091600b818d09e6045435487531e8212743eb899b06d2142a079c0f30212063435f84cd0d861334279824512a62af2361c1eb28121f5c7a08e5d16c11afe32b84410a1e1f5c7a086a99cba2d9232bc1eb193d178e4328c9c8457208c3c9822a8a0b110451f850e85bb24ec8d541eba1760b74282932d017a07ac4a8450585ba0d1c28286a9248a185c13d94030d861afc37381dd0a5e195c2f189508d5342ec16e8109023a019405e895109da1a8c08f86a9277e086a354c6dd14421aa455e46dd823e4f0216ec42705ba42ec99680bd12ea0b6413e8951263217ac4a380a101d643f432f86dd1c0a1f6c6d5849d018204d216ec06505ba1a3e17f940285bb42ec03280f304360b748d186010d1e2b4a16ec11d0dbe2eca079d0bb068e03cc8d185030c021c6435782dd102213dc380890b16851c0627b868f12162b9216ed0bb01e60d1c28187190d5e1c0451d82dc8e0313dc4858c0c85bb019405e82f105fe37d2079c0bd023a03cc5b182dd16c903ce0798ca30dbf13341b640f385e20b7405a8df506ba03cc58846dd8866143a347c25b0d1d1b4e3eb8f41251e2fb208cc11904591b263fb8447085912c604888c488c3169c22384b106fa11841ed8057013a3fe44f494148d5305cc73c46a3a062447c0a4468f9cba02d419f87788cf3098c1368273140d15769478bee814b083c10a855d03ae00e420f80a48b2f165c3f341eb84fa2484050807926c506e60dc81ea8ccb3a7474883c11a2d15668da83130a361b14437834f13061a4c38143658c221562150c365236a0c4c28d8ba7054230a230dc61b18561adc5e8461f937a274c0b989b08c37121c44144e9959613a2237c4c108dd182e21d86de8bef507c41845dba9de19922e3c64113150b1619a82c48a371b0428d45058a3e14122e0c21b1665054614a81508b5702643c3454189fa15022bbc8f90e090ab618b82ac897b237408244a789921cfa237c4bd10f9114e2698b2087ff226438a43df976e05cc54c41f7a6721c041c541eb937627720f4ce6703d607a202dc05b03ed0e662a886a8858b0d0c19f8b50855735d414f8d9e8523111c203428d95d2172c57942538afe422a122c4410e2108f642a85c0847700e48bb4235815608cc9e590148467185c5ef941a844f19448dd42218882327210fc26f04d228320fbc4851f9a15dc1f141c7890a094a0e1caf70ca906e604783fe80cb141c0ad8065052a05444a88507034503e69e580aa80cb254485981b9099a13dc28587d91e921f5c7a090bb09da019414a815104f6445c0e381c3255203fc10f811d023e07dc8fa80f9060a02bc04e86f90ce211fc240845f070e21b463c421fa8c22ffc5f941c3899a518427b81c3181e2fe45518ae6838f1334a30827b068a2b7c5f784cd09ee142c3eb8f3b24d61ac43ec8f4928c20cac9f488690cf2171c79d8f410686301c9d991a724d6073c087856912f20a343c541b980ca42ec14a81510372070e5ff893c83734ce414a8151222e06e40e380ff038604749be8bf10592087c7a08c4f0fae3aaa10fd20d194d06e626481b8838f32b45fb920d195d06e627b93390a1651843eb8c111e76245a032c951217606e403281c70442133410f4221843e11bc9428bed189a0b247d78eaa838f42ec0e3811d04421334a0494610fb23d24a588ade844342ec0e3811d0372110428787db093a1f2a0e3d0bb037201947f381c708de087a0e3c221099a071c00d8ade844325fc5f881c782261104a4141c585922fc20dcc95129c201960328950836712149c685810949028e010817a812f144430e406580ca0a540a8850702b6056495480ff18ea3ff404b835d1e7a0a440e281b3023a071c0dc8227014601e20e3c23d106d0716283815900ca4aa463a80ff02b60a540a8809706ba203c7fe81c5023e141c0ac811d02b60d741a281b9035e42543ea82551efe4314870816e838b141c9be87fc812f141c0ac8065052a054407f809716fe028e1be9377090212fc22f86a5163d025e283815b00ca3ff40ac92a9012e31d407f80a3023a1b4408f80f9003e) (ReplayFast.packedGroup 6 0x1afe0048bdc8d5300245eb469980123012340c009181119fe0048b688ceb002456b465780122ef231cc009177d187e0048bc08c17002457145f180122ca22f1c009161516d60048b008a83002458b452d80122c9a287c009147914360048a268a170024508450780122a9a282c009140513de00489da89eb00244ff44f380122aa2275c009152113360048a7c8993002455244c780122a1a253c00916b1122e00489cc888300245af443d80122de2213c0091759107e0048c96880f00245be43fb80122caa130c0091875057e194815e845f0b84089833504c202d411743f7868613f410e882b0ea249ac0a786af13390fae95c839f07b50db602892da86d327ac21a89e6867b0754a288f768593177c4ca42af9e4e203479541b18d964d2a0cdc37d26fa037c7d893c5055d063e07784d508b213ec1fb4185a4563b6a08cc59f0b4a0b240cd89670b4e0cf408c941105ba14e4a6a8369050e4244054818507b22c7405e8dcb1ac2002c1b6861e823304641f5833d0b3e1694164819b12ce14042d38587031e3fac0aa81090c0206345ab8b65036223842e58a21139609cc8fe87490e5610ec31c41b1a59a1d4439c91fd1395063e05e85a7050a287458e8b47169a2d3c1398dd10876172c6f08de707b2416c66f871503621b9c6ed411987d6167c2d282c90336169c08c80b5017a2a2412f818f1ba20a146ce86e705ca374a08cc3fb07d60cf42cf85a50592066c4b385a7016a098c05e84070212063427d92cd0eaa1d4c3bb8789023229ec30589b4880f02d413182851ba2063c52f43fb84c60cf42d282c90b4e0554271828529a60f6405e8b1d19be01ac52f43eb867a0fac0aa8bca87d716942d38bed05922ce44b3826317b2277c5f8843b0b961a621efc36d135602444d9436d811a48221b4c50105ba49cc70c86e30e290cf62d282c90b4e0cf45b7833d0b4a0b242d3834b050a0da44708dec86d3169416480bc867b169416485a704ea0d2c1428ec285930b2416642dd89c222ba166c34922290b2647f91ae85230f8c3ac83e0851f107c884422b80124b8a110cc2504423c5c1df8efe84430f0c688421b80124d64577420384062a5c33e8a38840719ec33f8a4283e321fc47d820c83d700245528aa90d6a29420f4c6411435072e0048c98838b098499f407f801201fa03dc00900f505464cf8d2514b503ce04885cf03e501fe8aa807a80cb002403f402b80122faa00dc32312f900660048c9a8027095c7bd4009a176006401580090a5a006c4a486290026019410b80f302a2133456988d906561504219896f0456101a079c01300ca00245da401980ca004c00c8ba909ee00ac004852d00362524009806512ee1f8c39781e315a5006601580090a5a006c4a486290026019410b84f701e60d0c0a884cd17522e4c56988d904f60cac2a08fd710d22414219896f0c02170c00c8bb082a3006c0098065084e2eca079c009002601945db84c928c22e3a00dc507270a054400d84cd00260194079401b82a2004c03280090a5a00ac5cb8bc500360a3c56c40f3898e1fb40798bae82a305440098065176646f4032801313a2072c2874151838a13d40328013175225dc3eb8f41002601940a841cb9762019400989d1175e233c51b41c5802601940048bc5176e11042f88b8e808f09d455640139166011c19381e903d6072c26690b30056004c13d8427001214b44a4834509da0194263811d038a07c42308c7300f21f5c7558a6d15f201ac1328d2683e318a4004852d0056085c587896517de1504166843d103208820e2cb070d46287c54140478026002429690b3005609ec213894909da01943518b11143e2a32009c013064e072c26681e909ea142c43487d91e921be43408675008e13d428587d71e763d04101834324264ecc8d3926b02ca02c408785690b6a0faa023c1e906da004e00981e9008e2fb40e2920d193907168de8c9e808f004c220850f0fae3d0402391bd0389011e0f484410a1e1f6c394849d0fba1cac3b387370fae3d04015821705922fbc0238a4a802707a427a80130fda07c464180f112ee1f6c24e88e3151107c60f480090a5a13b4220850f0fae1f647a0876b0efe0b2410d82910e0a170c0f88a4a852313d464384a71519086e27a8b07094e2832009c4c70026218408a84c908821d4c24e899b152507a6004852d09da0194015821b099a072c19382dd129242cc13d829109160cf435183df08c20fec1b487d91e921be437d86711e9a1fbc0f443df80122c6c54c83df13090cf6004886519490a46266829128110b7610d84cd001242cc16e87ed09ee0cf41b4c00928c22b9a16ec327099a13cca0487d91e921bec2e182dd113e1b4a16ec02b001214b449482dc867b227c65042dd80122c4a10dc21b0012109c653421b8436143c00487d71e820b245f942918fb61274004811513362a3a147c1d52632028413b820d19aa2622122c0a1051e17cca684221994630fc2668290843700244c941eb899a13d4393402ba1760cf41b482dd0c5207ac2758221023a00ac122821b08c22d9455e88b716a610f42a0421b84362d944328b62844308841a189510a0a11843a28b55087a004a282c4c7280213345c144eb867a07ac3f68221275e0db45a243fb801226bc287436d899a131a1b4c33d06d22d6c10d81cb16c90da659d833d92a2))) (q (q (ReplayFast.packedGroup 6 0x2a403686651a9e333c68082cf037107f605481050546101c6bb41b782ae054600d86f3001250440aa82fa80371bcc00491692822006c224844b03fa0cc48dd886310a6089c326872102aa1bbc2c086c70afe06dc1d98079133e0542198c01b03fa1bcc004844b089245a4a088f9722da07dc2f085d50c9a1a1c03c852f0dde1b1c8a8899f006d07f634a8f730c9a1bc20a8cbd314b629e40fe8a34806f0414054811f17aa0a8c2038d6e80371bcc00494bd22d25044a6a811f267212c441b85f700f2006c7cb81551f0e0414245401b8de60024a6a94bd267212c441b807922d2504416883b302ae00dc431801b0b360e9c32e86ef0442095c357858117a617140a88331146912c63798009282245a481394bd09c2145c08f84bf0962122c864803d216a4fd489292ce896340b416d80790de21a5450c448b82522154258443d822a044c527441585de0b945c342d18de600247cb86450bce1784245841509c252f48b4941109ea17dc858852d076e45b434382d1119622d4377853502aa2324151843c8a6b0edca088157006e42446838a6c8a5b01e427acf970bce45b434a8687106220fa245c6411f2d10f620380a900f232fc6b980d31ae910867068e0f019636ba20ac643081b1bcc7cb8008880f21044df42d18d261f1a165c3b3056b113ca5e42a586920a864558c4085231b1443789270c8e099e17d86ee81c7138ca698501282249cc8df91bb0d0e113c20a8421098a02ac071871708ce046c2ac424da1fe4fca11ac22f17a508ce1c79227071908ae540815a843701cc03c805707b501be13b94292186152403741818bca0604352914883b713643de80ef08b2099c3bd41cb898e109c0e3c1730bc5017602e909e8223439c12540f995ba21b45dd407f8456086a00dd1bd29de1c5c07c400980f6056c0e58009267201fc03281110036109c49584fd038e3fdc3a88739237a122c3b3867e838f13f416f828b1fee1d4c3c487510efe1ce408991bd26720b2c3df85b50a82029c07882a51381006e35f86cf0d86079c3a887390ed6029c36593cf2376182c2e1801a8223002403f806509fa4ce40158ff70ea21ce4088843d0da6195c16580a70a5a4f3c27a41119066109a03fc06502b249cca0182d904f60d142f4821700124ce434791bd10c61ba4429807f0c2a044405593472796046c886831903b602e41278485038e0a444cf811d0d521e0c38a411182b2050c38b90d701724d8a004c00902b208cc34080650222187a119c15923761784939940304f60d142f493390dfe2ffc30b9245046614d411a86630ac615cc83182b5049a197435581db089a0db43e84009801210341508065080d0a8636c802b05d202f4032822d05fe36f40ac85b3023d002600481130e221a04150869880130194203822d001200aa116c0b50881002619d806502961d543a987770f1200242e0850f04be08b2004c33b05160b7c00482d0880f1c0434084070c3e1c9c0a5828b05be4c92206c1130e2210343404407816a101a037d30900dd0ede93687ed076e34f2101c20310ca2aba42ac11512691b3629186cc8e0f092c383824e8993215417782f10991215642a850e90cb1bcc1018a950d06290242ac2f70cad21364268855142a29fa42ac5cd0b96282a426cc571426174c555446983c211a2420c1e10bda02344f248378896169c1ed86ef10524f4a418c5a7089615ec2bc882b919a25ea411c823108115b62b69052904751f401e943a8f931f2472a41299c5239bc0948d0a9023393476981291a7915ae408856b0ada3a52408cf110ade3a7a2b2c5610aca159c74b480f84ea4182405c35d19ed01067c380408bdb023c04889c089171704245813d0cfd15162f685448e9303c43a442139f42084a31aced910163bb431a8ee890173b6440586311dcd203608f8bd50961202e3168ed8836b06d46738dd7034e373a0dac1b519ba06a466d41b5838206d21dbc3b71a951ff673a935714c634523f6c3c318ed1f5e3eb8c568fcf046489647e38b7a0d9a35bca7314c1053635b814c8fbb0bcc17b82e5179d1f6e52e82f305ca2f223ecc55721691f5e62e860716ad1f4e178825c8f9b4f141f047cb8a020c540ea81d9153644523e0c45d08ca041a3acc32111fa1f343ac87968f431a74a1d47938c0e2fca298c4990a6213123c5d24f16291e1e7f5907b1b391df619a8f468ef313f41a192e7029d089608982248e070bac07894e88df3110413d807a8ca30374581813881c310ec070453b915a02344e4450d8a3e471a277cffd175d12c646a8e42812f3ee404b4469938a02344f8407f86c601949f381230156041c01b84ef16f61f5403f807b0e0a1c0c2ea853b125e143437c85c10962129a03fc4ef00f601fc3828703267211a4328812316f601e4055805721920f6a0f5cdcd06ba372a088cfad02263fdc4858753093a1d9c08881eb237a13aa3b3c28b02260cec16f8ff70ea21dfc0788bf500d60a96277807f0e0619c415283230a151d6625591608e930b7c14586832299020e451808305511d1601582df084d13ee27d811512d11cfe05a833f23824c14576400980122d2a393c00913411c5600488c688870024221471180123bba380c00928b91bee0048bcc8df3002456146df8012280236ec00918a91b4e0048c708d9f002459f46cb80122782361c0091715) (ReplayFast.packedGroup 6 0x101a1cdc2f327ed03e613c80f8809f15bc0274353a2121e2a079c26d01e50d462738352859715d41654049809215b21a6d16d00c906c628181b08673504403242198672086218dc31b06990ae626d8ab8855b0c4c156422391a2397a0cac71d0445013e027839b03290a46179818b85d60b8451841099fda502c11040fb876614e40c640e38d8a04240c580fb136e46dc1a882910c12259c15c911120ee038c35682fb0dd90a4607d835109c646d418991b7136e140c1488417237a49cc8dd855901c6188428d86930aee214c82d84650f990a4607d850306a2138c28b81090521105e07d91b7136e062c36284170026046437582b917c9105e07d850306a2138c28b83af089d0d460848156857303ec8db89b70a061b1431384dd12e2117483b87e28317062c03242b386a23b520c5c6c50316239c08c89b70ae2249c8db908683170acc28184df0a2e259c00986c5021246dc49391b506260a143d089b70a5a1bac0ab807928aa4c648e484170316267c262849711810ace3628109236e249c8da8313050a0c544db9411057214b437586ef0d360acc84b820f031514b608c85710b5a1a6c4f642b9a36a0c541898927236e26dca0885030a5a0afc15c869b0dd2425c448820f1d82236c426452da36a0c4c49389b70d8a0acc3f487e70ddd0ace15986eb023215c47e745278e0a063227ac6c11345133e0ea8345063112c642b87bb099e1bc2056c0ad10ae12c48a984cf87c207f422290c889631bc417c84f4815b12c43718155099e047c05684dd10b60f4c60144f582aa133e0828be109ba22e2258c155023e02b442d83cd12e1122e05a8a2080db01b4009447d8a7617b455d44698b06018c29343e581963362066c3e501a603346cd440788d22c121f2d2f113a900de5688036844f364411393df1ac50ede137827304be2d321b9c60713f90d4e34692a486a32c8c6a0422184420f940094331903a1f641c742cb879a4392150c25b232109862d3882a84871f7435b422781920314664407180e2004a0fec3e3076e004a0fbc99f002506de1b98012827b01446fa4013827a004a0afc5eb089251b209ec261054214e409e91bd059504f613082a1048606dc0fe89e703ee2ddc0af822724922bec09e8ace85970b2c62142e981da1f4a150c243173606dc0fe89e728263102121c243036e09840fe89e7054214e41748c4701de498c5bb8afd249230d2174c26109c2461c16542a1848607f44f381b7188249a461b424383fa279c0db824301d63d547fe8c4084872f4c19d826105420ba47fe818d251e1d5c41782431886457c61f42e985420984a1d869d09ba117423e943b09fe216c19894310afe0ba48ab433190b6137422e847d09fe213c174d03d0466104c40442a184c213742808d9d1fd6090c150943b08ba1a942de88ba8543367426e90510d2219a423f424389ba1a7417c8f4d00f220320dbc1b71736098415084e10a721d1c24e87431e76461c7fe8c3f05d2090c93542e9987e07f44f38c4714f203bc9fd42cf84c61e8a150cc410e9a20940fe89e70f3e0a843a18f41059e30e2150c67104c20cc41508c3f0e8e1274a1d8bd301d60ba40898130866330dc0fe89e706620a8489f8c3e86630a8461f8747093a07f44f38c4501de4fec53b42a58d4e0b42150c7431e820b3c3a18f41031a04241508bd2836f1d0c7a082a5036e0634167d28f17a506de16782a50e863d041308539188621840db8a70859f0a941308747093a30fc1a883310a72310c3a18f41059d0d463a6882503fa3dc44f3433183fa279c6258115099d0a960fe89e70e8e1e045e982a5187e21c413086710cfa45b462042a582122f4c3a18f4105434dcc6214235817a33820fec01302aa09820efc2f72691004e60981fd1886077c0098b5283bf08d49c240138026077c1989385090630f4433811317a5077e198834905424e12009caf9270a0cc4241801313ce30f49c283491156310413a8335064223c41a987951e8230b40f29385069214040ea834b263202840ef92d10ec24ea42ef81b10765077e9c2850123321c62009d38506620d2445584830696077c1d98335063e4ea43a88f410f2a261c1a980131899077e9c291b7187e077c3cb8351043a0a920efc1df17a50d469c291b7187e1e5c7a482a524ae30da198cc4303fb07f419842718bd605020fec1fd267209c461e4331988222545e9427194da09c44248bd283fb4e140fe82ca85a33ca479186db1e550b3e4308c38859730fc9068bd2854713f41a18f411e764ecc3859179021a1abc42783b284871ad45e9423b8b9e10ec7fd41fd866e0d2c0fe831b05d60d443ca8f41003649641654227973204f461741fda8222e6a0dbd411036e0d0c03581fd182a2e4408a82ef0ef107f603580792822006c8de81f703fa04746248b9f020a09cc177880b19e907f692c811527da1d4a0fbc155054506de1a583b3068649643ab882f22722f4a0cfc0ef27de458a0cbc38b072208ec933415189764f6a020c4ff0d7900de2f689d680371bcc00482d1003606dc01b835d11bd00de379800909c2006c0db916d1f2e1a1c41f815122d24ce405486e50dd2175446491bd28220b440fb8079008200dc27f892506b244340cf835d032e0c620cfc58503fa0e8c08d4197a6e2090c0cb819e806f01e408f803703fa12144cf41fd83fa)) (q (ReplayFast.packedGroup 6 0x79e10f8a5f04ca2baa0e8c3e519fd071e22581be822320b40ea8110808f29a413a8047275e294a0dfc1bf04ea09bc54441bf94be09cc60e41a7891609bc58e41a5945e0d320cecb75076d060e33c8183158a0994514418384b6097c509417f82fe09bc139826515e105fe0bf826d04ea28220bfcc6514c905360a68a550d762ac20b9c4ff101105260a894be828b000c1c8413d9c863b4c2448ee282572ebc075925e824b32a49c74123889652f2081c21b044100c60928123016a02dc018933904f6140427f8b6702060632092c03124ce02da091c0b7024605ac018412384f600c499c818d022a047c05e8dc081ab01e40368cee816f035413e80b7038e131a05bc25704fa1be406a80b7064e056401884ed02460d6c0a4808b06ba0a54351827b024a142c0e880b503de1da47a08773242613ca092c06b05de34248468172824703ac13e815901aa0a5401884ed0d4602dc19386f904f604aca3b8437024a01b41ae812309920bbc28584eb067e02d40e884d30d06064c66d811d052e038c0a284f2824701b4091412581aa0a5413d812b086e51dc13e8031088e04941ae813c824b049406a413d8fde089a095c0eb02b2035414a80310df209ec07b812b088e1184264835d027a0cfc0bf825d023905fe1be83dd017a0e7c04e822682e708b46e6413d82b241e4095835d01aa0a54018846109921be405a813c825701b403c80d50df209ec1ae8123024b0bbc2634123816a08d206ac065084d02de13e8031267209ec2f885070df2095c03580b709da02d403286a30c720bbc0b9832301aa022c0a4835d03d610dc07e87d51a11035606a872d04b102de7d586de806309f40bf80b7015209ec0918031024a069c09585ed091606746ae921d22321952095c18302560496018818304fa05fc05b827b034a192c09241a5824609f40bf80b70bda02a413d81a5037e368c064840321c60c520dfc031030609f40bf80b704f61914092cfeb02490696091827d02fe02dc2f680a9198633348718ccb07fa334c3278220806309f40bf80b70bda02a40358ccf04fa06948718183223200c403c844b0435069e13d908c834b048c73c4183816e0562091c27d016e02a40bf827b0246060c05e819d1fd6131a0cec48b0bda1804322864b1ad635942008a21136a1cfc5064183824609f40bf80b704f60492095c44b00f104962f68a21136a2a3c50684d927ba4f82091c27d02fe02dc2f680a9024601ac092812b0c963fac0c1412582460494035817104fa05fc05b85ed015209ec0c187090a7214047f5851b13962af4450864502e6174c5988cd327920d749a1931c8307049413e817f016e17b413d89cb16ce2af426c93e10e863d049b98b38825701e421a8ccc824b01ac13e817f016e17b4054835d024a01e421a8cc9199a06fc486412584f605fc05b827d015217b4035835d024a33240df81a505ee334466285a70f5606f465e41258bda423405a8d63037e06946b4819d1abd048e13e817f016e095c37c8065067e02d409181a70bc607440b9822909ee4a4c3ba41238df209f405a80b702fe17b412b80d50e661cd47a0873903ce0d6c091877303a2178a091c50524ea0fea05bc17f04fa095c0aa86f900ca02d405b84c90036048c3aa8737098e01ac17780d5012219d2091c33f00ca079c92c811d01c6048c177861e82470af428540b782aa09f4095827b02fe1be41ae8183017a02d419f80651ac61fbc0918db519c20494035814b0a16143c05b8750830709f404885e2825709f40aa85e302aa1be413e806506ba02d40bf827b01220844818818321be447c6378cbd1ab604ac6b1421182fe02440aa86f904fa01941ae80b504f608441268315817a357215ec4f30e96141a126c6d50fde048c6d8812b19b508466e686d51b01081e17b8df482ff081c13e82570dba29ec57f806b02aa27ac194808d02fd081e13d8b5682ff02d406a89990e6612ac103410390c21d4439c811502aa13f41a1827d04f605fc03582bd04222b2438d8f55049a040a15ec27b02aa272a126c0eb10c21d5c41787510e7203bc1088abf159245e48fe8ac70b7e2aea108c7550e6e1d4439c8257011a4a2451d80d482ff28b44d69289140d040e4e38b3525122ad205dc6f10dde156432e403580ca445c17c827d108a0c4c990831512ea05542be807901760b9c873803509ba1a7437886ed0b36040c4119435257d040e224816b2096196a01ac24d02be00d205dc0790bd60af405d869d221600d410640bb80f20af42f591230de21934a3a807902b209340af80350422083415e817f2216040c37880bb0c9a021a15ec2bd035e1a2c2c6811e806b24dc01a81ae8b1b225c81288788afb237c9fa89730b6e15644214579887e105c0d0456f865a0cac4e0456d888a3fe22b1c07903f9150683e854115e915663318be28a8315e42be453b862a50ac8734535849e4e3c38990b686df0dbc137879c8a5b172493e451b994e120c5b245198876172c8ac450389ba52ba273cb411de90ede27383b704c62872273c3b714c90ebe1d78590892f0ebc2c9437b875e0dea1bcc3af06f10e5e1d78396878b0ebc28c4013878a004a1e0c3c1002510d621a8012887f10fc00943bf877e004a1dec3bd00250eee1dd801287730ee400943b5876a004a1d8c3b100250f0e1e18012882f16340094407938a) (ReplayFast.packedGroup 6 0x2062f68aff011a27aa01bc01700f2052c0158449010202a401b80af00624d8a040c007005611240a5803701aa02bc00b81331e32042c04040d5816a288c4e58b5716724dcc04787510e7249d492a8abd22d228ea01bc01700da001c219803712ae035c3998f4117e6034e19d9296806f03540a58017005611240368007011604cc20385ed09fa484c3a9849d034e06e407d8357222e00dc16f890b0f064eac357818d01d6123c22e80d3109d069e0a5808b0266005c015844900da069c07d81b881ab02f400b80d4834f45a400d8356806b02340478c5915fe006c01a8c5b28262e8a0c9ca23016a4eac59c414b82aa00aa040c031002e075489d8a2b0102191c0fb4133a80624fc321824c81a740f4281402b80ca001c03f8fad0062005c21980090e0201b4099875101a62adc0e781d5045a496c0d3889d0055034e06985e282673fdc01540d381a6005c036806500620862003c00709060024379801702b609ec5ff91730e22063416c82970e7a3d04947802a8203045468040078326001c0aa80bd002e040407185db029629cc099414b80da2c745e5811319ca370402983fa826704cc5b1822f17dd04ce03681330226263459c4133866a04cc39e849d1e821e640a580b514760b8c59c41018326001c08e8115002e055405e806d03b602d458e93a90ea6127414b82e1167103ee0898eb2800f055c0c981011fd6183c00b800701c632440df8079002e01b40188feb05fe25d407d41bf802e11240368feb0c8e184c018807901f60d4c48781f71e323f0207dc44907be528a003c193089204047f5860f1b3a140407d8005000e0fcc8cd949481f7064c22480fb022a005c3d881011fd6191c1c681f7200a3952080c1931fd6183c2248017020206fc07d410189ba36747f5850108ba32444928ba50a820fcc1db80050d4a04020dfc1bf002e10cc036811504ba47d43aa87530e6e127406b82970bda0b644ba425d822a06fc0c98539002e02d451d89cb23fa023c3a394a3093a25d416c829683b737047de8ce4837f064c26e8feb0c0200c429c80bd0a02112400b89eb16ae316c19f80b505422bfc4ba82d9037e03ec94f81150ea6127414b41bf974a01d48829362832706fc11680bd02b609746f6402789aa03bc22c84f9022a0d0c43094391966064c3a887530d721ce43de849d0f8a04ec236812f091a076c2a18027076a0de43918684884f0d0c27d401388d6004a20fc031002e169c9748711023e02f41168dc685230a440f7441580521fcc208c7a50eba48a41bd43df87be11f40dc916527a9100e26f908e803b15c42d885ad225e29ac00e440194762c747b78a9e87fb354478283b51e250fee7ca906f28a90f9677b8d41076a3c1a1e8c49522a1007600e82cd20ed0bb617691f707a21e54255929c87bb147c1dec2b3001a3f021ddd26f18b90ede22e84ff104651f428f82b3001a3f047d884a0870b0edc1c283bf077a34ba1dbcecf1a560f0476b43859a520f0c768434d8c5a2202191ce4d1ca20ee4680431f863e4b0218ac55d191d0c2627f8485112652fa15ec5cd0b962bfa15dc14d13210ace290838707e50ab67588eb9077e348a152cf8f054a3f0214bc06d02650a2e08b859684fb005c969425d806201ea12ccd511e260eec791424d84ee0d140ea8411245a31847bb820d2556456a100c41308e5071e20b8f1e8137139415d407f889a005e225806500fe00c400b8201038e026c0c582199222072c736409b8432190c04d4019883e0064906802a838f08b49a041a78b82097c287401780fe112c0328009034e071c2208345098e005c13285e284330d1400b4201889605620e3c02b084e1d1414583270431069e22581a7037f131c12f8440834f01fc321844b04ae056403284c704ca178c04dd4d103aa026c267820f03120ab42918308831701ac263416d8bc6034e13284c680ff112c0ad4047808e08440e3815a808f056c023807f20e241e4a2a815680ff011c9f3807f02420ecc540821104ae000c028805701a60bec180815d12c61b9c0a8894f02ae49841c9816d1bf603446b38f450142217c0bf416d84ae069c0b681e682bb4ef40658127966e3c6a069c04700a2084412b80d3049a049c0df40d380fe0ecc540824302b901fe27f89ef0a2d011e10882572326011c03f830101a605fc0ce84ff12be1f940ea830109fe010437388ed0a2e08849bd84e3070a406466a40d389fe169c4b987e510b601044478517044223941c28422808f464c10883b300fe0c043f2804701a6034402d8c69245e333a02dcb9d0dce422c0fe404784ae08448c9807f0602062c02d82fb008e1f944ac82b1085d062e2d388df00ba07f2023c3b31502011a03fd19300fe1f94159415d8da205746f980cb1db905760a6826f0c3503360a181ae80ff335c066807f0866033412c82430452093203fc15d00fd049e2d388df27ea1bbc56e888f0ab1033606580d10866095c12e86fb0316090c066824d040201cc3ea80531ace3c646e08127028636da126c21104ae42440f5817e819b10cc12b9193019a4104126425d8196034412c8df12622364a12cc0d31a5909363f281ae846b43c4323824e845302840ab421b85ca2f2a108c07900da35420c5c1ef04de062a0f7c415148e0b7c51941eb8036120c46f85a727ea22fc4b98611214a20a423a889b0331)))) (q (q (q (ReplayFast.packedGroup 6 0x6268b6800882f318940044175a8aa00220b6d267001105a68b4800882b74144004414da03e002209ed02f001104a629c8008822f3fac00441119f3a0022083c4ff001103f626e800881d3140400440df88920022066c4450011025e28b8008812b145400440858a26002203dc4e30011017e270800880b3137c004405590b60022024c00909be15c404b4045a9960022017c00909c60554024804516f600bca2a82fb023e0332017c15505f605541488049008a3b6c0aa83b3005e126c7da813c808b01ec0aa802f05220bec02a805f00c6003c02483b3008a04f402c9199047101ee017805500be055417d81ae80930024017815509c60124a2a92af212a01ec02f82fb008901ee00488fb08ca0c22024c009005e0124001806300be1f04a5f4049805e012447d8059052608e202cc1d502f203f425e4049805e003c23280df00923f32028c00909fe128a024c00909fe16042c184a8808b41b40d7402f82aa00bc17e81631dc900be017805105a60024042903d2046016427f8fb1171a0144017804502aa0754271851720da012403d815a810b0144017939a8093002413c844b010a1f9463081af00920252042c009089609e40b581d5105a093c10791fb06c901ee02c805103aa1b1c36091990bbe0c640c5933a80b3047c0aa83b300a200bc0d7807b035a016404293af00d6291c3b18a30810b01ac522876314d101ee00482cd2332079202cc29119f901460aa82fa80930024289906d022220ec3f287c30f82128a017c00902aa138c9bc802f076601ec13c82fb27ce2dec001804300a2015c148813d15820bec02c8079076604f485b89630312045471f856b027a38bc7228dbd072e1eb43b28049290a05a203dc15526f2075417d81250a7641b4023888a80ef015c84f405982c60212017c00926f2138c27f8059005e1f0425084310a2d0166004937900ce01140aa81d528aa4c64045805904ae09e48388057297e19b41978009094a1abc17d8149086601ec03b8ee480f72fb45d780dd0e661e1434b407783de1f6c17982eb00ee290a02cc00928aa138c988931909fe4de4022815503aa093c125910506260d2407484c500ae29bc23184a5104e0bec03c800902920f642258f7f1265011603d804500b200241b1937900e6015c44394be80b300241b1815505fa058c3db807300ae0212022c009008a055403d82fd02c609143db80590109025600484ff034e06bc8ab8106810b0ecc08f86d102790166004916909fe01649838887093d016600484ff09c6072c429897128f214c40068fba808b00240aa807b05fa058c12287b722d207842718059012a214c82f8383078e43a4692804509fe0e7c22e84c5010a045c7d894550836441431a8a88822f0334113404585fa058c1d9811f0da20aec0228ee10ace3a3204ac00900b2055403d82fd02c61edc0f080950abe147c2ba857f073a0ecc08f8045835e26247708d250252053429f8e471a623a3408b8044812b002402c815500f60bf412284e3012a13fc1cf816d14ce249408d814a82db002427f84e30d3e11741a891e3098a14bc1f887d0812b00248b4811f1f4a06bc00187170d3e0d440c4906d0a590166004815500f60bf40b1824522d202540ba805902d905d6004809505fa058c8b4857502d90256004885302ea0cc203dc07b00120b742bf857502aa099a03dc00905ba14a412291bf10a6138c902916d22d2055403d81cb0dd215cc4d28095056a047a04ac4a510220ecc63483b509cd01ee00482dd0a5246ec8df916902aa075404a82fb00f251dc2cf807b28aa1bbc1048534812b0d8c8df80510129074621d8a8883970f840fb418b9186442c378417983aa45747bb416d889e0e120adc00909c613fc3e0898f042505560aa800882b30d1c42240b78d3a494a03fc6311d9101ee866896080cb0ae43a8402b8442438c68340199a460ee475a400980f6056c0048065016e05640c581cb02da2452004c07b02b6019400482ff12ea0062004c15900f6056c05b81d101c607642ec85e5112e002400b85a70dde19743758359005614bc45e8179261d00ae2958667144900260e8807b03b2225c0ad80b7040a1bac03d815b016e01940ec820500f217ac2f280090de600ac0cc817500fe0e3c110402b82b601ec05b81d9040a01e42f5868906a600ac110420580f2166c4ae85c7040907660e8815b00f6019405b825d049a166c2d086e70dd2286c18b81d90cdd09360ad807b016e093212ec15b00ca01ec05b835f05ce439ca12824d8056197a0e8c15b031601ec05b8711023e0744126820d802e26020e8c07b02b61c4408f825d002e019405b818b03a250741068e790b4e197430085eb0b86047413d9071028601542108c31083e1c0492c87511e920a2c30f83110d850a2e004832705320a7c37e84d7099a129c14586be84f7047403d815b016e062c388811f04ba0744032853b06be0b6420f870125ce4962106d00b262208320e8c0170b4e19740e8805d07c509760ad818b049b01e4680422d80da10fc06e418b82aa062a03fc07f08a108660aa86f3001107460e88cfa83b700c40ab41cfa80a484a0dfc06d24b506e69c39254834f1194a5f414ba2da1c142e48663134504ce6a88f0507823c8a085c03105f22e842be40fb866a223205dc88f0175035e2168c6d085647141f688a9297d) (ReplayFast.packedGroup 6 0x2042e185d501aa0da44f589f9024627d408a88610d662f6c3a887531fca27cc3d987c5096a12b44528491081e16741ca837107b5035602f806522aa006c1a180d515fe2c3c21a81231612063c1748b071ffa2b4a06ac06500be04fc1f8915501021034018843301aa054ca014139a48e04e40768ba282a7019400d843305fe069445f807900da10d4663826514f5035602f83f122aa02040188709017a021c03380d50652484c0e7875104b61ce49238b56827f04fc03d81070866025a09fc155023a13e42198065027e305c21a815302a2218408a83430ea612743e281d124c22e4c4cd8a5e83a3045460c845919661234357839504c1054ea008c1e827f047427c80650c520cdc09f811527521d447a087571e921e54417917f18b225940e88ca302d22c3c1219264827f019408e843310c23d043ca8151066e04fc930821d02a62e8a10ec8610eae20bc7a087950ea23d2408a801b066e13e4314815311b22ecc0e8c4d70e3a515c9b088810ff645f209fc8610eae20bc09f913917cd04fe21988610ea61f1408a833709f21164659848d0d5e0e54130835f07623c12032c43300ca04fc0f78ca103a227dc10c8317043a3234a008c9d067246fc5d78703190508760328433053d074609f843300ca017c0e882031919074609f8c5709b210cc03281ef1942063c1a18c83287213ba09fc43b00ca10cc0e889eb04320c5c13a81ef027e13f41638bd883a304dc0e88c5d041704a40ab41d180be1bcc1018c532802009c5078c58827f10ec62e406580ca10ec09f80650866327c4fb832d248e1d0c7a081d1031a063c4308c83194203f412b41d180ca327c09f89f7065a491c3a18f41086607440f4cca126e62fb20e8c0e3193a01545f68889190504fe219807b03d204fc0aa8317193e4ea47a0879511fa0bcc0e8413f8876019609f831700ca316462d8433041608740aa89ea843b0cb402a8bd911123142105c8b10319019662d843302aa05444f5820b18a203f402a8257031a317403288608417316c19691630e863d04105818d23ea0454064819e8417041c07183ba827f315c62d843304ea0c8409f807b066a4b043ca8f4124b207a6101818c827f315c62d832104ea27ac09f833525821e5c39c9255018a1df40c680e3043a0c642298c5083a3074453d413f887609d419a89eb18b6317426d84fd1c2204fc316870c82771164077813b09aa53120d7c11502262ff20c5c43518b905f660e8c210b9a2baa00fc3ed07de14bc1d1801e823305f41a2827703aa48b42b8818b285207a47dc920b0232430a0c5c1d504ee0d144818bfb21864ab20bec0bd18c2207c13b834525662fea037c29500b216c4066820324920fd40f082b5035a063408f84c101d2430408893070aea082c2738e7921ee1d7c0be400b8b620334924941900160df40c5400b80de16c4066800b07ae055408282d3017a0d7448e400b80b216c4066800b06a60442005d249014201642d880cd04060634005810500de4c1c08f81ad035e02f410483ab02ba222a005d24900b216c4066820300160632101c107012d002e05081052492506400585250406389a005c06f284a01ac16c8115001609cc12f87791701002e08a809f0b6203340d6854904124c2405e83f70016424c6dd43f7837a288c5ed8a9e871b01e41eb859f0623177c0d640b9817231841c640b998c2405405c917506210506018814087e742f414243f1a672455405443e5806219721f1d0b10cb90f865888b0f1612538c57543df80f6016478c43dd80b21534a058f8f020e000c1c881730826025a1e8c06d1a990efe02c841307a105161d383a50a3e051200cc0191d710ede78e8d5107723c4a1dad22b085d0e3e20282a687170e3c1c2838a871f0e14796438b9e6618cc7634385870a18ac31b8ec8870b3cbc3178ec4870727d435d89de86f3088442381fc86cb041c1b1c9ef012d00161af884708ba041c07e84c507ba0e3c60d800300090d7e7e8838b10ba0e3428f923303f906de0db8ef680eb041c07e807486af016421483538982025a19dc07907ca0cec69b83b11a790d4654786bb14950cee1f283b9077e3bd211ec52f10da08f2198ca4914b2291c52b80470329069e2d88533034e1152171c0b516ad001607e82e3000a21ca18ccc5919463274a0689f8862f305c21d8c1c8627117416e41b58ffa06d406280c919a2330c0d48cc48057424401541a78a9629ac3764009834e00220a5c14b0011042e085800881af035c00440d581aa0022188c4030011007600e800886130c2400442fda8f200220a4c1490011057e0af80088247048c00442eba97e0022173c56d00110b8e281800885bb41f4004417382e600220f5c1eb00110b362348008815b02b400442a3854600220b5c16b00110aee258800885733e6400442b591da0022138c271001105460a88008832f065c004423384660022020c04100110a864af8008853f52f400442998f96002214bc8ab001105060a0800885271e1c004411982320022117c22f00110a461fb800885170b74004427b8e420022128c2510011099e48d800884bb1edc004421d843a002212bd4d300110936427800884972014004423991420022113c4830011084e77e8008841f36740044205992a00220fbd47d001107bea6a800883b350ec00441ada8da00220c5d4750011)) (q (ReplayFast.packedGroup 6 0x1b421981690176036c6118b67194e1cdc19080cf8f360cca05dc007009600dc59e8c228097001c01b82c501be005c03680bd086613f402580cf12ae06fc04580ba819f05a405a8b1d147622dc5ab819504de122a025c4fd000e00dc16280df002e01b42199091053606fc45b8b1d157a2d5c0ca80911476037400d873700961e6c93240bb802e01e49a64077802e01e2002c221000a07f202ec1070319007603c807700ba007429b83fd21020d747e28fb721e20b2c90c81d504aa08a499d407782661ba40d390f907f9017603c813280b7307c9068bca809706f417a8b1c8087045448c4041802e03a404b89ef008603a411c8227002e045c10786130c8202f483380970082012c2aa8e050062236c245404d953e03bc07880b5138d010e074801706c603a402185a30096089c11c80170062045c0aa8097017a204c02c83df1cd2427c8e98039120d012e00b820313de05dc08b4043802e197c018822a804b005c2d3802501d2038c13d826705420104130820c80834b9421192b8804b07440128041054e005c101807b00aa04140858156808301040e88017004a05ac09c810709ea03e4101807b0152169c0408da48083074400b802502d604e408384f501f2080c03d80a903b6083413e886d0aaa01047368e7501a2360a020c01702720744012816b040601ec08384f501f2076c0f58081002e01043728149079605ac08384f501f2080c03d80a9073e01542d3804306b22114081907918c236340dd8a370a4a0aac0658d5a8087005c1b2402583a204e410b85a70db2005c314805d12c6253c03b83f502da0df41c0805b006209e487180bb019e0f2c03990951cf2010c0a08295009645dc0128645024e01342b2814c809b3c5c0628df7009a370a0a6c53f075e06a43f887a9072e37540628e92824f36940d48d86809741b47a289c30caa19ac436402582da0fd42d386d9002e18a48bb8645004a366c6b38da5078a15943f886230f5206440258d84804b00940938f170a7e43741e24141803608f44994127818a096c0268df91bee05346ea40cf802e169c09c81d100ba253c03b838112c6016c05d827921c605b4018801b031a085c36c862903fa2e7424d8fa5214a40e436b8043047a19ac15f906d22ee19140da81270282033c0628ce919ba339c0a6c56110720f120a0c01727ad049e6b693d70192045466040bb84a61f540fe405b8b4e005c02e894f041a09f405d84251026091c124812500b5030e06180d11bf501de2d380170272074402e894f12c6054403b810b024e22fc972839324c2055a093c0770b4e005c09c81d100ba253c4b18151003609e409390a520721b5c9729203029a0e4c32a847f048208dc15441278c2a070a03bc5a7002e04e40e8805d129e258c00d807704f208f49fa90a50c92070a03bc5a7002e006c106827d111e17f4436802f0cd6133c0ab405d8b4e005c4bd86ef00ee155c0fc92e5029a025c260805d2776432c44d823d111d01760fc897b0aae169c377801b031a005c10e868b0282109411e827d04ca017409388eb01a236a46bd8d9884cb021c1e5815d11d508f601882fa8283169c0a082fa843b1fdc11e41f98b4e1bbc00d80170a56185407c83e50caa2bdc17d842511ce42fa03bc5a70036005c11083db2572015c03b852b0caa03e48388af702da130408841d1823e169c00b81d1075a300484981fc83a3005c2d381d126f208820e8c01712f601540b5903d277504e62d3801703a2087413281f903fa0ba4018813906ca047a09cc017043a02f4020801b031a169c00b81d1043a09940fc81fd05d23e7c16392dd007e04e468e835085d3169c00b8c8b04f90b1e00b821d12f609940e8803102ae09fc0188557029a025c4aa90cb05f507e64bd8557002e054400d83cb006601140a6818d012e047c05e815d11d600c40fc815684cb169c00b822107b6015c132857b07ca41c483c90be84cb169c00b83db0442015c16b8fa500620d9210ec5a7002e087410186c705ae098601889ee843b412c13e80170b4e0f944a7896303a21b940a889ef02ae025c0fc8b9d25ca0874985827e843b0e4c8f9847e83f3054413f82fb12aa49840fc41d18b4e005c9fa86ef03a2080c04b89632096253c05d83e502ae087413f404d809a110c700425b9b7e37146e184af1b7108761f2895507e643240ba41d18b4e1bbc00b80fd00b2286403d857f03b60b5a0d2c557029a43b491190e1085a432a0c5c87b24c6322209fcd9b1b320ee466741399b522a7406280cf19d903560c58035827e055c03280d5034a04e421a8035134e316201acc5b0db207443a88739006a49520e8d37317b104e60d280d500ca00c41a184fd086607440c682030976087413e81390c021d0c7a08f3b27661c3c08686af008108762198055068613f410e8ca3190e03bc1a08bf0843b041c10e93b724de31443a191fc843b13f4642896b17dd07461a192590ea21d4c3ab87390f1220bc09c81d123fa457c62c41d198b6328c92383070f222fc209cc6d9021600d409c9255039f0c945d941a581aa0d0c09f806508660da44fd89eb09ae06944fa88610ea61d5c3c4882f22be27e408589d90e76277a0d2c9fb006201544f9818f021608344ec89df0b860c9c3a4418f93f2054e90689de824702a40408daa81ab0d0c09f80650866017c00d9155081a) (ReplayFast.packedGroup 6 0x33402c83a9079202640aa82030925026600183c90aea00fc00780cd00b2026429785110bae0a1c04f82cd0569027e1d48e5e81330f2406680878a9206b201fc003019a00fc04385750621021e25b803f00060334110403f85b6003c00183c900b2027c04c8419003a126c68e400f80060164043838121c6028c20c8099001e0076083839f1371003e04390e3014607fca438003017200fc874888507020dfc24280bb003a422c007827105f230c414980be8177026498c83a1125a0d640ab40a3810e000c05c82db090a033400f922327a1021e00180b9019a021c1d090d90441021e00180cd010e02e42978555027a0fac051408780b2021a05cc0cd00b215d41e4854f0a5e021e1f6851124420ae201fc003294e0334110848506fe0e040d590e12342007e8bb82b4803b14bc4288186801f4c640ab400380f2000c09980031f6e502c1d48575020e007c2a7800f000e16c472f80070039007e0b685ac801f000c00792190359003e1d48fb71cbd000e1ee82db1f6e3474001841302f205cc20e82db00b2447429380710201000e0018059001e007c2ad90e122ee025a00fc2db1f6e3472007c2db1f6e488c68e40038006107400f40038006003c00fcfb705b6021a007c00f05b60f447db81ab000e1f7c00f8179007e4404442859903b226a491d838511c1007e00787df0826001c16d8fb7042a007c41d824f020e20246308390803f060c683400f9f6e0b6c2ad8e5e80073edc16d91132476000c29083870ab6341c00780cb0ff9003e2bd8007051e0efc30e8215041e05fa001d0990006003c85881070722007c4044087a5be021c75f40a3a0e20882049c53f0145021e69183c31d7101fe75e807f1d8901f693e828680ef27e47aa8ca280bb09cc21d808f270e2dda02bc86b0661012e1e38044806b27dc1b989ca803704c4185874080332f9c7b78bf0801b045485c4005800e00d400c8007000a010400683710096006c02a829f00ae27f46448ca70cf611c4934401b809600140208019003601744fe8c5d19262ed426c82f1102d017602580568037012c003801b009600341b88005008227f462e8c9300ba05a47fe8b131912024c09d405d800a01046498ca7009600140208c5d13fa47f43a18f41251e2fca025c00d000a0104003801900b20df41019339031a500464482c317e50036003800d006b01ec0aa8203076600d400d800500820064611833505ea538c9d48ca71e8205a43ca9265162500d60aa800500820064a77804a801b0014006800700b205b40af8203098204449c4907123a5003600380050082054400680fd00aa11ec16e823901d613c401a805718ba2ddc3a18f41190100d6002804100321b6400389fd13ea00d408a86b31ca23c6c8548b9d20fd0036002804100321b64006818f13f900360068057800e006e01a8f1c801b00140208019191231740778b770e8e12749fd8a8e800b0064006810702da001c02a835f012e01ec14f89ef00620cec00d8005055a15d47c780bb206e0f7c9bf401b8db2015c85082a4801b0034a05800700f20eda006c007001a0f948588562801b001c00c86d902ae006c7f690b102120e9c1d2915107c60de432a800d0a560b4482694ef028a4aa41cc401b800e158a00cc00700ee009400d813700ba0064a0590b107ca055a00cc077003604dc02e80db004a001c07b85a100f2006498d8fd5032e000c32780b9010d006603b8025003604dc02e80db01ee01e400380fd04ae055c018801900da350406a8389123a034405e811900fa04fa02ec025000e0154071816b06be035402e80bb00f2001205dc0071f1e0ea487c83b480bb0094003833a803701dc00d8007017601ec04b805d00ee00940038487019e01dc06f8487004a03e4a0591510dd611e47f6911d054d03e60128079000e00941db40df890e009406d814501be03de00380250ac5037e0128079090e036c003940b1faa101408a832281b7009400380cf82120cea05dc157000e0544012801b0062055403680cf031a045405d80eb01b627cc07e825724be27f44ec877905de26d206dc0f113b2056442289fd07060cbc65940cf804a001c02a80e302d627cc4fe89eb06be00d40db40bb804a05540368115025e1cf47a08861253e27f411389ca80ef01dc60f80bb02aa27e205dc077183e00c400380bb019e036c06f875101d603b439c8bb1248e3ff462c8ca325124954587808b0302527413882130b5d037e05d80db0ea21ce49238f5518b24ce465140db800e033c02a8c8f10c247d465282270379033e05d8c8522c61d0c7a08bef062a4dcc0698107194a46c40de40bb865a0ca46518169161d01de03b8ca5044e2d8c1178bee80ef0d2c0ab80771946017c19b94ef18b200d405d8077194605a4587873324ee2a2a05dc0071e8249641018c8e80ef0c8442c8bee8097012ca008c2280975004a718ca6807303ac09682c10e7900de2278007806e001a00bc11317cd001e01c8077000e005c0258133002e3edc32982348097005c1fe4039807200f4025403981be005c01c884700ee39c412c404b807201dc1c7403981be005c0258233007242fc025c08502ae01ec00b80df1fbe306c22e80f7098a147c15983bd001a23ba003c01700da10cc01b80070096288c05d84e901b6308c5b38b130e6e0c7406740bb800e012c5118037002e))) (q (q (ReplayFast.packedGroup 6 0x365c18986e50095001e005815500a6009c08f903d000e0ad49d6800b054203f41698201180617fa003c00b00a60a840038027023e113c056831307aa0b4a032c3930395014e029806526f20b4a032c7c900a70844056815500a5009e3e4815527364d0c00582a100f24f9c1ec94ab281d003615a82108017041c013800b0ce204740c6808709e200344fa8be90686053c9068751191e1dfc19c88711755009e00280851e3a019403b806d02aa027c21f808710c21d443a98f490f8a009c03a89f30996277a03ac4c1097e46f412580b724a627ec2e189d90ce2400a013c08710c21d447a48739022a10fc25f80a3004e46f403a80b7039d028e1a69210804f021c43087510e721b640138c8724920ce458385d11751027e36c808713ee045443087510e72028c04f8c828147021c1a184f1097212fc8de8c9f282604ac82c4077810e3c7403b9401193901de0328087020e03a421f80770d660abc79586310d9a41d4791407780da055404389f910c21d4439c8077190a027e213802680ef01b40aa89f9097e027c9bb8bb101d63ff403b409f864a029c03a8c58810f021c0748099800a3282043c0e9010e09cc547408781d2041c64981150132027c051811f010d028e074806d02aa27f431484c1097212fc032843f05ce4ddc1be824b011611ec2e186712792329c9248ffd2039027e074806d020e324c0aa89fd022a32240778e39030a385a04cc0e900da041c649815513fa021431484c10132019421f809f23ea1d4439c80a31626492422d8ca724d23222051c0e900da05544fe80850652062a04fc06d01d2041c649835b02aa27f408a84c1097212fc51180c904ee2c4c194819f19120b9c9bb837d03f64074851847a813303a40368107192605544fe81150132288c13b8a8f162601ac0468329033e19440dc8c8901da329c7fe8bb4813303a40838c9323ea1d5439b836b151d021e0428e3680ff000c52f4075819a21ea039c065085d01c600383cd0b6101be002921e80db041c08f81070091018e0028c5680a74d0c9cd40499bd20eca022c27f1bd90106840802f050900e6036841700ea16c46a5401385ea0d543cd87990f5e1274394806d087e105c09a80130dc100ce0028a88805b047c9fe80e7008900ae2a38410803f001460e401d800a0192005c1890319000e001800b023e01ac0068d028017002c00ac0cd0081002e0388d51000700140168079003a007c001805900160f6c600837d06fe00cc9f390950242119c01c815700920054140802b10a214bc0ad85848093081404b403980b204740aa8285033a23ac03f8205289500ae60083db050a0d7401586f1034a05ba019c02d27ce048400e88e1001601e4001801f211a0f6c1be83710066378c1409249277a0632019c19d04be2dc45b580c302aa04ec4e7401584e601fa005c0792912007c1ab8033003a522401690af056a03a40058cb9050200540aa8143243e0674445400ba912007c050838d02ae01bc0054015a15e0074001804919720a040aa80148067522400f8086805b041c016401d803e0164101801d00f2007c01c94890066014c01582b880a711dc0d64033a912007403c8277005600ca024c079003e047415a8cb90f7100e600e804900f2007c00183db1802425401c827700a500e6001801d00924f9c090801f00f20f6c600909500c60dfc03383b3050e05bc8708157263200e4179821a8073045401c8d79018a3902031c27900a7438c0b74049803e00741ae82d900f2019c0ab804903aa00bc98c80eb05520cbc15a84f100b2080c0068bf4809300741ae803f800a0a1a019c11102aa32e2018c4650611007600e80310066000c00f8079212a01cc3ea837f049e014c30c8041076600fc9a788ea80830164101403f849e0ecc9a7815c803b00c40198003003a0d1401f8079212a01cc3ea837f07f230c41278053030e186438384a51cf206ec6338996807f0d1401880330006007400f805900f2425403987d506fe0fe4618824f00a6061c30c814715c21c1c25288eb0a4e03142128d8c806301e4001801f07b6007600f94890039007e0668078803b007c00e80311096093a018d31105721304016c2b500f1007e03c854918660ad200ec86d0c32012200ac19d11d5003e25283b28007000c016801d006200fc007801505b6033415a8107059a422c0da4015800600b416d801d006200fc00785831a4a0104001802d003a00c401f82db001e160c00a80630be60a1c72f4015800600740668015003d018e93e80a2802b00b416d8003003a00c401f800f0b0634941d083810afe0df402c850d02ae05d400a850903321bac1814015802a075c2d590d703e20aa411f80bc807f15d41e48111027a0fb44d290c08063007400180cd00620f241ab4031803a000c016837f007e160c018403f80b214bc1f686c88063000c0128031005a0b6c00783011a4900b6001801d022200ae26082b4803b12dc001801d013e026401f80cd005609fc110837f084a21b432a402b803a027c04c803f00060334110837f084a19644368f9f0055007600180cd0132003c01f809f005a088420c92dd00b2028c24d80631f3e007480a927f02ad028e14381e71a0d00b606683cb005a040a04fc4b7013d01061ae891e8063033402083e5006215ec1fc82d6813f003c00182b5059a088a04cc03f0006) (ReplayFast.packedGroup 6 0x9d40078ae50022212405a8b2f04ba2b1a007c033087600140038275001e009c01188070e5e3cdc5f74027800a2fbc0198005000e09d44248ca4801f001c0028335006602dc21d82750696058c0178355014e003c3cd83b30e56009c5c28c0f044a2f1a013d273014a46ec44391d50b863e6c07b4023800a001c019827524e61a8420685c30bba18ec3008b950086309a007c00500664e0c5b1400b806610ec0038275063a50cc2e780910f2e1e6c3b587b30e6e1cac0f981f50816037411d81a102c20c3c0e9853d078207042b085950fe600ac3d2875d1286008c03c867706350016019800700820034002800b006a003c1ea87a6801f009c01a8433006e0f4c00782bb05a5009e8df8852801f003c086827505b20d543cc849d00de01ac1cd802706dd00d61a582111caa0f4c1e383d5054e050c01a803d00920bf488383930aa6034403e838a801704740034005800e047400380330082003400293790015009e04580eb02e9002e00782110016072c1d686eb0dde018408f9153207a046c1ce9101215a3474013806f84ea2a3c5468877032a29ea013c07b0156235c07e400f81c6047a002c0410866003400380330422009c1e782a702864e6c72a800b04ea0d2c0378d27000a03fc19c800f002d01be1e78057018e0db405e823f0106001202bcb731c09009e00380330082003472a8433001609d41a58027006b038c0d140278396019c72a834b0092129417e81b30d8e005c7618e5500f60d2c01f8027022a00bc00786f10f920adc0b7811300ad003e1a5803f004e00bc16c83550f2e1e6c7a4873701ba022c0ba82b100fa170c49c811317e1002e108834b0b4a002c08e843307b200d49cd806f16da003a01ac59f04ea0d2c19a811f01ce2694761803f051600d45ec88f117e100d62c3827505c23cdca42879b20e61cac0d080350c79002e108834b079a002a08ec34b0015046603d83ed017d01068418006800b00140204039800a00e2005c00b06c50456005814a8223002c15a410b800a41da084c005053100960028024820f001419e410580161cc2081c00508710406002911081fb002c8ca40f98016249207bc00b07fd03d6002836681e3001447040ed800a51aa074c00b2889039e005946881cb00147d440e1800a4daa06fc00b24dd036e005887481af001490b40d5801616f2068c0051efd033e00285f8819700142fd40bf8016131205dc0050505025e00280be811b002c04b40358c02170c9484033800e00cc01a404f8696087c01f8d8e806700141a580330f2a3d049d483b301c607a2019d2830065001e027808d000e00d2046c157009e055400f404f811a055405d804f019605549c18b48809f023405d800d02aa013c065c0cb1845013e027815501aa03448df9273237619c42e18aeb019e2f2c60b8b93183209b404893b301e20b7c74540d1982e30840688adb159a4dcc3a7943681ab0ce460b8c2115d603463b688191e824dcc5e540a18b9e0a32027c155005e0ce402780a1182e172c61040a1800a170c050899524fa05c40678c23008e22049d98a5f179618ac3aa806b05ca0732027c155009e03440678e5481a342bc52f806b128a08246aa404f805e085c0ba80f502aa032c52f80cf00d603ac0aa80c9090e39549e2890122a634fc68d804f2902308a067c1131795032e07180c9823e012205dc08d02aa307a046c157011a02ec00389f9194a4e0c5b180310462328a046c0bb000e27e45878ca5065209b404680c918b203840358a8a8193002c064810d27661d5439b82b50459032672a80c5813e010a061c0cd042102ee00680050252001c18c40b99e32362a05bc27500f6017c97f88f1140902b699b87390f2e0c7a053d16b27510296005845d00be059c3c6852b0aee338a051d3c503950036005800c81270334049409f802a084203ec00500f9024e0cd811e80eb01d41a7405980b2035a015c547082900a6014802a810f00140be4085800a206a03cc1c1012501de07e8ba480eb017c45a4073823a27d2036c005190501960028b0c80bb00145f64053800a2d82026c00513ed012e0028c9e806b001464e4031a4920942016c0050b61009e0028284804b001c149401b85e21f4c08a830500350026035805c800f001c1088009023e395421e8025035e09cc1ae8ec2801300d40aa800705f2009c08280090062240415340098016001c1ae803500120d1401380e304220ad401282f9009651a402684a5005a40f4072824f20ae3dfc4d28064809b001c1ae803500120d140aa82f9004e04140718211004a1c1c3f282a68097001c1ae803500120d140aa82f9004e04140718211004a0e7c1ce82a70fca3ecc12790570c3900d6004834501c6001c108802506ba4de4654812503660774383824f246a1292004c02701c6001c17c82d902aa0024026848b00d6064a004c00b017a084401280e3017e055415a8009126e380c01a87d7011e359a004c00b000e084401280e3017e055417c8027020a0ad470180350fae023c6b38e6900e6002c0038211056a055417c802501c602fc70180350fae023c6b380a926e2072402584a50942002437286e706ba0d6414e85bb126207fc052404b800e08440aa82f9004e04141e782a6804f002c00382110542009c82282fd0dca0f1c0fb40278016117415080fd000e0be41088155015a)) (q (ReplayFast.packedGroup 6 0x36002800300162bac000832b1832077c52f400b800a055c0018001066a0c8413a92c108a61e5c3cd8f490e56002c583801710cd002e002800f0de6002c2bc85cd00720f82005c00f0de603341be800b20da03fc04d80e50279002e1be80cd26ee12045dc86710b862052001c00302ae00140048003009a002c05e89cb016a098c6f6835d040e26d2005c00300021bcc004800b13fa0034016400b800a00240a9800382aa00140018001003e0cd419082f529c623dc8fb83b300da1e543cb82a30f66026403b83e7001600bc07f928b25520044189801d0116135c204400b800a007c00082f5064247dc3ca8f410055000e0aa800f00060084002800106960cd417a801311fa3dbc47883b30f2a027c62e82a318a1000e007800102aa000c0ea802f0692090c968800b066a004c47883b303620b24008c005066a3dbc6288bd90ede044c33887588017075401792d100fe007460b80050002135c2e58bcb14be011c2c7851910021ffc338867b1e823064947876f0765000e00781550002000c121800b163a2d245e582630226034c3a887550ea63d24395849d0f12004498c80eb02610046002801d182e172c8cf84d70c7e1bd41838cb48017003c12180030002004c47e88f107661e547a0800b05c6034c5ec400b800a003c1218003017a1bcc98c85ab0016100401c845d0fa2024c1cf82ea8017001419086f301a60bb400c80ff1711000e19a833f16910006002800b0096009461082f525421e547a080011476034c5f84001800a002c0088ca7004a3084025800913f60bd4950879b0e561e543c28103066a000458881d5005e07941a48bf125a20a2408982d50d5e2a34a0d858f0006180400e863c8023001401b800b800200240058011043227f402689c1270600c44e5400b80160322009c00505ea09d4053400b800a055c005825d00262c4c9068ade8027003c002825d048a00bc12188d30076009c0098c2317e64a840898799093a23a45474013801e001412184fd241a016c5f38bd904ea4a8400984d11cee1e5408280af1e823cec06f83e7276645f42328089021a1abc9984027800a0264906805c8017001400584fd004e00a400f80f100a60bd441e4029800a13f402f938316920bd413a92a10f2a3d0479d82a3276645f45ad810d0d5e004c252839d0229009e03293831579002e05e8157004e002c57580bb038a2af2013c01f0132014c117805c8017002c6118b671446001417a80bd249246ec0e2801d01da015c407400b80be49240528853237617742f780f901ea2e54080905b001500060128027019200041084015a9ae0012000c00f0002005421981ef0043016c6114015802a0014000801f182e173c048800913c609b4489805f03c200a40868035017e115c22e8c1910a63c14268837706ea252c5a4825d18464ecc44086050c0600843a887550e3e1dac3de81ed0eb603cc484817a806b49cc8dd8551006900a602f8029017e0144175839d08dd00a660b800913c6244c00f845708ba30644298f0509a2252c5a4825d184613f41a187710f1e200c05880b307d2181401085f5021e3952010c005068613f433986b1227a0bdc52f4001801e001419a831d04d2078c3ca879b1e823cec39b803d0082010c01084fd01be4ecc909917d234e0594261846508c6043435785690d6212941ce839f0052214c01f83cf00e200040608d508003043c05980b101ba476403480010e4a3c1479187f50a7a147424b4029819a036c2a2809d00b10086020801503c61e6c39b826903c200a4048802101b2026412e80f08053317412e80bb1d85008600281e30f3607b439587370f2e1ecc3b58269063a173c04880f303ea102c1b0823b0b16068406e802103a6162430687f90f4a1d74014837b04d605ea021c1e1001a02a4040804e808310cc01fc05f011900f601e80cd00a900f622e805f03c202fc3c688f3006b16e4067403386fa4aec9be811920da038409e4027804a3084025827503c200fc7614025800a002400880250432054c4fe402582aa27ea008c155025227ea004c009026e00340914009a10a04dc008820b00220034004809918ba308c20680310b86009a004c005241a002404b8f2700ba1e4c59c4009800a0034008801d0062007c60b808f14be09cc035800901ba03bc60c82a30e650046002800d006600940088035046200de9068bf0806b0264653940d18b9004601a804b0022329a01ac03500c6014c3308098806b50340088c5c804b00340198137005a0092019c01f182e50346104025801e003409b8157068e083c08b80d70216009401a81131caa0214019403597b20174a068bf080670eb424c937903fa025406a402d8212045c1a382770172041a015c0f101a60172013c2cf16cd00469c180108047003c0028111018600b421f81c6802300145b29401276e2d741488b5a801f1b64002400b814601d2003c0cb014236b2002c0070696055c007800b000a001c019827506960044924829704ba48fc0de80448023003c00580052492008c0628010804700146524011800a00cc00384fd01f62c3a007c007000a00cc651800f161e219c0898bee801f001c0198275000a328c19092c10f321274005931901d62fbc089839b1515002e0028c59000e00cc13a8005015a27e40038335006623c40028ca3000e0cd400580050066) (q (ReplayFast.packedGroup 3 0xe43b686f70f9e27aa005c0051e763d04a0093b324d6063408686af0499001e0018001000e019400f92d5002a018c04f83b2800f00140ab80030002002c15e8007066a0c8413a88f11ea64bec17a8c5300222e8a003c1570016007400180010de62bac60b826d0eda02443f580071032208418681431e821cdc3da80dd0b52019c259935b054d002e002800f02ae000c00086f3001a002c22e80330071002e002800d001600043798003010e2bac00480730186005c5c988350cfa006c20b801301d6022ca0a401782ae00043798003010e2bac07f92a90116004c33880e908be01fa009c32b0dee1f8440c830d28f5) (ReplayFast.packedGroup 2 0x12001c00081550099000600280070006000400481550ade002c4f981df1369002e0048003000e05544e0826d000215bc00589fd022e18047a5802313d5002e002800f00020024001800702aa27042e6856f0de65004005818d1032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29253 : (runProg 6 (evenMask 217) (s29253,get4 s29253 0) p29253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h91 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s29253 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z5185,Z1128,Z1128⟩,⟨Z1938,(R Z5697 u91 91),Z1938,Z1938⟩,⟨Z2787,(R (R Z7152 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),(R Z4296 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5389 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2186 u108 108),(R (R Z5817 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2964,Z7570,Z2964,Z2964⟩⟩,⟨⟨(R Z506 u76 76),(R Z4490 u91 91),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u91 91),Z5476,(R (R (R Z1464 u76 76) u84 84) u91 91),(R (R (R Z1464 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2411 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z7749 u44 44) u108 108),(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨Z1751,Z5583,Z1751,Z1751⟩,⟨(R u113 Z2616 113),Z6948,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1155,Z1155⟩,⟨Z1966,(R (R Z5730 u39 39) u103 103),Z1966,Z1966⟩,⟨(R Z2836 u103 103),(R (R Z7275 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z293,Z4358,Z293,Z293⟩,⟨Z1328,(R Z5407 u84 84),Z1328,Z1328⟩,⟨(R Z2237 u108 108),(R (R Z5834 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2990,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4550,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u29 Z1504 29),Z5496,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z6821,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R (R Z7814 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R Z988 u91 91),Z4722,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1801,Z5612,Z1801,Z1801⟩,⟨Z2665,Z7014,Z2665,Z2665⟩,Z3620⟩⟩,⟨⟨⟨Z87,(R Z4143 u91 91),Z87,Z87⟩,⟨Z1183,(R Z5349 u84 84),Z1183,Z1183⟩,⟨(R u8 Z2050 8),(R (R Z5766 u39 39) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2867,Z7345,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z354 8),Z4404,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1359 u94 94),Z5425,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2319 109),Z6715,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,(R (R Z7668 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R Z696 u13 13),Z4604,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1568 29),(R Z5528 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3437⟩,⟨⟨Z1005,(R (R Z5094 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1834,Z5646,Z1834,Z1834⟩,⟨(R Z2731 u125 125),(R (R Z7061 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4256 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1209 8),(R Z5367 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7495,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),(R Z5448 u91 91),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2358 109),Z6737,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7712 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4635 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5562 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6889,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩,⟨⟨Z1095,(R Z5133 u91 91),Z1095,Z1095⟩,⟨(R Z1868 u108 108),(R Z5677 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2771,Z7110,Z2771,Z2771⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R Z5316 u84 84),Z1137,Z1137⟩,⟨Z1946,(R Z5701 u91 91),Z1946,Z1946⟩,⟨Z2802,(R (R Z7169 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z244 u77 77),(R Z4308 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1254,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1254,Z1254⟩,⟨Z2209,(R (R Z5822 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2975,(R (R Z7577 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z510,(R Z4502 u91 91),Z510,Z510⟩,⟨(R u29 Z1470 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6795,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3211,Z7770,Z3211,Z3211⟩⟩,⟨⟨(R Z933 u84 84),Z4682,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R (R Z5590 u39 39) u91 91) u103 103),Z1756,Z1756⟩,⟨Z2633,Z6971,Z2633,Z2633⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1169,(R Z5336 u84 84),Z1169,Z1169⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨Z2840,(R (R Z7313 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u72 72),Z4368,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1336,(R Z5411 u84 84),Z1336,Z1336⟩,⟨Z2241,Z5843,Z2241,Z2241⟩,⟨Z2994,(R (R Z7636 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4560 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1508 29),Z5501,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6829,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z993,Z4732,Z993,Z993⟩,⟨(R Z1814 u103 103),(R (R Z5625 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,(R (R Z7020 u44 44) u108 108),Z2675,Z2675⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4159 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R (R Z5354 u84 84) u91 91),Z1194,Z1194⟩,⟨Z2070,Z5775,Z2070,Z2070⟩,⟨Z2873,(R (R Z7352 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z360 8),Z4414,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1370,Z5429,Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z6720,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,(R (R Z7684 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4616,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u93 Z1594 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3455⟩,⟨⟨Z1009,Z5106,Z1009,Z1009⟩,⟨Z1847,(R Z5654 u91 91),Z1847,Z1847⟩,⟨Z2746,Z7082,Z2746,Z2746⟩,Z3724⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4264 u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1215 8),(R Z5372 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,Z5802,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z7506,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4458,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1423 12),Z5455,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2362 109),Z6744,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3093,Z7719,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4639 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6895,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3527⟩,⟨⟨Z1108,Z5150,Z1108,Z1108⟩,⟨(R u45 Z1879 45),(R (R (R Z5681 u39 39) u91 91) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2775,Z7114,Z2775,Z2775⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u94 94),(R Z5322 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1950,(R Z5707 u91 91),Z1950,Z1950⟩,⟨Z2817,(R (R Z7181 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z263 8),Z4318,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1287 93),(R Z5398 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2214 u44 44),(R (R Z5826 u39 39) u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2982,(R (R Z7590 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4520,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5486 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6806,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3254,(R (R Z7778 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z959,Z4698,Z959,Z959⟩,⟨Z1762,Z5598,Z1762,Z1762⟩,⟨Z2649,Z6984,Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1173,(R (R Z5340 u84 84) u91 91),Z1173,Z1173⟩,⟨Z1976,Z5757,Z1976,Z1976⟩,⟨Z2846,Z7330,Z2846,Z2846⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4378,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1347,(R Z5416 u84 84),Z1347,Z1347⟩,⟨(R u45 Z2302 45),Z5863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3000,(R (R Z7645 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4584,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1554 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3341,(R (R Z7842 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z997,(R Z5077 u84 84),Z997,Z997⟩,⟨Z1819,(R (R Z5629 u39 39) u103 103),Z1819,Z1819⟩,⟨(R Z2679 u84 84),Z7039,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,(R (R Z5358 u84 84) u91 91),Z1198,Z1198⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5789 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2882,(R (R Z7370 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z369 8),(R Z4422 u91 91),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1381,Z5434,Z1381,Z1381⟩,⟨(R u45 Z2334 45),Z6725,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3048 u91 91),Z7691,(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4623 u39 39) u103 103),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5541,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3462⟩,⟨⟨(R u29 Z1044 29),Z5113,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5662 u91 91),Z1854,Z1854⟩,⟨Z2751,Z7095,Z2751,Z2751⟩,Z3738⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4270 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1219,(R Z5376 u84 84),Z1219,Z1219⟩,⟨(R Z2162 u44 44),Z5808,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2946,Z7516,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z475 12),(R Z4478 u91 91),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1429 12),Z5460,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2382,Z6750,Z2382,Z2382⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7729 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z883,(R (R Z4644 u39 39) u103 103),Z883,Z883⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6903,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3533⟩,⟨⟨Z1117,Z5164,Z1117,Z1117⟩,⟨(R u109 Z1917 109),(R (R (R Z5685 u39 39) u91 91) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R (R Z7121 u44 44) u108 108),Z2779,Z2779⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1149,(R Z5327 u84 84),Z1149,Z1149⟩,⟨Z1957,(R (R Z5725 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2828,(R (R Z7237 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z283,(R (R Z4339 u39 39) u103 103),Z283,Z283⟩,⟨Z1315,(R Z5402 u84 84),Z1315,Z1315⟩,⟨Z2231,(R (R Z5830 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2986,Z7606,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4524 u39 39) u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5490,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u49 Z2490 49),Z6812,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7798 u44 44) u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4712,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1789,Z5608,Z1789,Z1789⟩,⟨Z2654,(R (R Z7002 u44 44) u108 108),Z2654,Z2654⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1179,(R Z5345 u84 84),Z1179,Z1179⟩,⟨(R u8 Z2045 8),(R (R Z5762 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2863,(R (R Z7336 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4391 u39 39) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1354 u94 94),Z5420,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2313 109),Z5868,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,(R (R Z7660 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4594,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5524 u39 39) u91 91) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3397⟩,⟨⟨Z1001,Z5088,Z1001,Z1001⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z7055,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,(R (R Z5362 u84 84) u91 91),Z1202,Z1202⟩,⟨(R u45 Z2084 45),(R (R Z5793 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2889,(R (R Z7394 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4437 u39 39) u103 103),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z6732,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3052,Z7707,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4628 u39 39) u103 103),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1638 80),Z5554,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3467⟩,⟨⟨(R u93 Z1077 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R (R (R Z5672 u39 39) u91 91) u103 103),Z1863,Z1863⟩,⟨Z2764,(R (R Z7106 u64 64) u128 128),Z2764,Z2764⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1231,(R Z5381 u84 84),Z1231,Z1231⟩,⟨Z2182,Z5813,Z2182,Z2182⟩,⟨Z2957,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z495,(R (R (R Z4483 u39 39) u91 91) u103 103),Z495,Z495⟩,⟨Z1452,(R (R Z5465 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2394 45),Z6761,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7742,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z906,Z4656,Z906,Z906⟩,⟨Z1735,Z5578,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6921,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3542⟩,⟨⟨Z1122,(R (R Z5169 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1928,(R Z5692 u91 91),Z1928,Z1928⟩,⟨Z2783,Z7141,Z2783,Z2783⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,Z5186,Z1131,Z1131⟩,⟨Z1940,(R Z5698 u91 91),Z1940,Z1940⟩,⟨Z2789,(R (R Z7154 u44 44) u108 108),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z232 65),(R Z4300 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),(R (R (R Z5390 u39 39) u84 84) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2187,(R (R Z5819 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2965,Z7572,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),(R Z4494 u91 91),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5478,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2420 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z7752 u44 44) u108 108),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4670,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,Z5584,Z1752,Z1752⟩,⟨(R u113 Z2617 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R Z5333 u84 84),Z1158,Z1158⟩,⟨Z1967,(R (R Z5731 u39 39) u103 103),Z1967,Z1967⟩,⟨(R Z2837 u103 103),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),Z4362,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,(R Z5408 u84 84),Z1329,Z1329⟩,⟨(R Z2238 u108 108),(R (R Z5835 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2991,(R (R Z7622 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4551,(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨(R u29 Z1505 29),Z5498,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R (R Z6822 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z990,Z4724,Z990,Z990⟩,⟨Z1811,(R (R Z5617 u39 39) u103 103),Z1811,Z1811⟩,⟨Z2666,(R (R Z7015 u64 64) u128 128),Z2666,Z2666⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,⟨Z1186,(R Z5350 u84 84),Z1186,Z1186⟩,⟨(R Z2051 u39 39),(R (R Z5767 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2869,(R (R Z7346 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z356 8),Z4406,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1362,Z5426,Z1362,Z1362⟩,⟨(R u109 Z2322 109),Z6717,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z708 80),Z4610,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5529 u91 91),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3451⟩,⟨⟨Z1006,Z5099,Z1006,Z1006⟩,⟨Z1837,Z5648,Z1837,Z1837⟩,⟨Z2734,Z7062,Z2734,Z2734⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4258 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1211 8),(R Z5368 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2121 109),Z5799,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4452,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R Z5449 u91 91),Z1420,Z1420⟩,⟨(R u109 Z2359 109),Z6740,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3080,(R (R Z7716 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4636 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5563 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6890,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3505⟩,⟨⟨Z1096,(R (R Z5140 u39 39) u103 103),Z1096,Z1096⟩,⟨(R Z1869 u108 108),(R Z5678 u91 91),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2772,(R (R Z7111 u44 44) u108 108),Z2772,Z2772⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z5318 u84 84),Z1140,Z1140⟩,⟨Z1947,(R Z5702 u91 91),Z1947,Z1947⟩,⟨(R Z2810 u39 39),Z7175,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z247,(R Z4310 u84 84),Z247,Z247⟩,⟨(R u29 Z1255 29),(R (R (R Z5394 u39 39) u84 84) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u44 44),(R (R Z5823 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2976,Z7582,Z2976,Z2976⟩⟩,⟨⟨(R Z511 u76 76),(R Z4506 u91 91),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6799 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7771,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z934,Z4686,Z934,Z934⟩,⟨Z1759,(R Z5593 u91 91),Z1759,Z1759⟩,⟨Z2639,Z6974,Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1170,(R Z5337 u84 84),Z1170,Z1170⟩,⟨Z1973,Z5751,Z1973,Z1973⟩,⟨Z2841,Z7318,Z2841,Z2841⟩⟩,⟨⟨Z298,Z4370,Z298,Z298⟩,⟨Z1337,(R Z5413 u84 84),Z1337,Z1337⟩,⟨(R u45 Z2297 45),Z5848,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2996,Z7637,Z2996,Z2996⟩⟩,⟨⟨(R u12 Z579 12),Z4564,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),Z5502,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z6831,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z994,(R Z5073 u84 84),Z994,Z994⟩,⟨Z1815,(R (R Z5626 u39 39) u103 103),Z1815,Z1815⟩,⟨(R Z2676 u84 84),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4160 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1195,(R (R (R (R Z5355 u39 39) u84 84) u91 91) u103 103),Z1195,Z1195⟩,⟨Z2073,Z5777,Z2073,Z2073⟩,⟨Z2876,(R (R Z7355 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z363 8),Z4416,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1374,Z5430,Z1374,Z1374⟩,⟨(R u45 Z2331 45),Z6721,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,(R (R Z7686 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4618,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3456⟩,⟨⟨Z1014,(R (R Z5107 u39 39) u103 103),Z1014,Z1014⟩,⟨Z1848,(R (R (R Z5655 u39 39) u91 91) u103 103),Z1848,Z1848⟩,⟨Z2748,Z7083,Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4265 u84 84) u91 91),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1216,(R Z5373 u84 84),Z1216,Z1216⟩,⟨Z2156,Z5805,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7509,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨(R u12 Z1425 12),(R (R Z5456 u39 39) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2363 109),Z6745,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4640 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5568,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6896,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3528⟩,⟨⟨Z1111,(R (R Z5157 u39 39) u103 103),Z1111,Z1111⟩,⟨(R Z1894 u39 39),(R (R (R Z5682 u39 39) u91 91) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2776,Z7116,Z2776,Z2776⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1146 u94 94),(R Z5323 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1951,(R (R Z5709 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2818,Z7216,Z2818,Z2818⟩⟩,⟨⟨Z267,(R Z4322 u91 91),Z267,Z267⟩,⟨(R Z1304 u91 91),(R Z5399 u84 84),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2215,(R (R Z5827 u39 39) u103 103),Z2215,Z2215⟩,⟨Z2983,Z7597,Z2983,Z2983⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4521 u39 39) u103 103),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1489 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2470 80),Z6807,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3255,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z960,Z4702,Z960,Z960⟩,⟨Z1763,(R (R Z5600 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2651,(R (R Z6985 u44 44) u108 108),Z2651,Z2651⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3927 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1175,(R Z5341 u84 84),Z1175,Z1175⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨Z2847,(R (R Z7331 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4384,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1348,(R Z5417 u84 84),Z1348,Z1348⟩,⟨(R u45 Z2303 45),Z5864,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3005,(R (R Z7651 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4588,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,(R (R Z7845 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z998,(R Z5079 u84 84),Z998,Z998⟩,⟨Z1821,(R (R Z5630 u39 39) u103 103),Z1821,Z1821⟩,⟨(R Z2680 u84 84),Z7041,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,(R (R Z5359 u84 84) u91 91),Z1199,Z1199⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5790 u39 39) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2885,(R (R Z7376 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z372 8),Z4426,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1382,(R (R Z5435 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u45 Z2335 45),Z6726,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3049 u91 91),(R (R Z7698 u44 44) u108 108),(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4624 u39 39) u103 103),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5543 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3463⟩,⟨⟨(R u29 Z1051 29),Z5116,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,(R (R (R Z5664 u39 39) u91 91) u103 103),Z1856,Z1856⟩,⟨Z2754,Z7096,Z2754,Z2754⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4276 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1220 8),(R Z5377 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2171,Z5809,Z2171,Z2171⟩,⟨Z2949,(R (R Z7521 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z478,(R Z4479 u91 91),Z478,Z478⟩,⟨(R u12 Z1430 12),Z5462,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2383 45),Z6751,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,Z7733,Z3158,Z3158⟩⟩,⟨⟨Z894,(R (R Z4646 u39 39) u103 103),Z894,Z894⟩,⟨Z1723,Z5575,Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6905,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3536⟩,⟨⟨Z1118,(R (R Z5165 u39 39) u103 103),Z1118,Z1118⟩,⟨(R Z1920 u103 103),(R (R (R Z5686 u39 39) u91 91) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z7126,Z2780,Z2780⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R (R Z5328 u84 84) u91 91),Z1151,Z1151⟩,⟨Z1960,(R (R Z5726 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2831,(R (R Z7247 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z290,(R (R Z4340 u39 39) u103 103),Z290,Z290⟩,⟨Z1316,(R Z5403 u84 84),Z1316,Z1316⟩,⟨Z2232,(R (R Z5831 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2987,(R (R Z7611 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4527,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u29 Z1501 29),Z5493,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7801 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4714,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1791 u39 39),(R (R Z5609 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2659,(R (R Z7009 u44 44) u108 108),Z2659,Z2659⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,(R Z5346 u84 84),Z1180,Z1180⟩,⟨(R u8 Z2046 8),(R (R Z5763 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2864 u64 64),Z7341,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4392 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1355 u94 94),Z5422,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2314 109),Z5872,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z7661,Z3018,Z3018⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4596,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5525 u91 91),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3399⟩,⟨⟨Z1002,(R Z5090 u91 91),Z1002,Z1002⟩,⟨Z1828,Z5640,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z7056,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4186,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1204 8),(R Z5363 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2107,(R (R Z5794 u39 39) u103 103),Z2107,Z2107⟩,⟨(R Z2890 u128 128),Z7489,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4438 u39 39) u103 103),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1414,(R Z5443 u91 91),Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z6734,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3054,Z7708,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4631 u39 39) u103 103),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5559 u39 39) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2558 113),Z6884,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩,⟨⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),(R Z5673 u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2768,Z7107,Z2768,Z2768⟩,Z3760⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4286 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1236,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1236,Z1236⟩,⟨(R Z2183 u108 108),Z5814,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2958,(R (R Z7556 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z502,(R (R (R Z4484 u39 39) u91 91) u103 103),Z502,Z502⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5466,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6767,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7743,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z907,Z4660,Z907,Z907⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3559⟩,⟨⟨Z1124,(R (R Z5170 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1931,(R Z5693 u91 91),Z1931,Z1931⟩,⟨Z2784,(R (R Z7145 u44 44) u108 108),Z2784,Z2784⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,Z5190,Z1133,Z1133⟩,⟨Z1943,(R Z5699 u91 91),Z1943,Z1943⟩,⟨Z2792,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z233 65),(R Z4302 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5391 u39 39) u84 84) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2188 u108 108),(R (R Z5820 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2968,Z7575,Z2968,Z2968⟩⟩,⟨⟨(R Z508 u76 76),(R Z4496 u91 91),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),Z5480,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6793,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4671,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,Z5585,Z1754,Z1754⟩,⟨Z2626,Z6962,Z2626,Z2626⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,(R Z5334 u84 84),Z1160,Z1160⟩,⟨Z1969,Z5740,Z1969,Z1969⟩,⟨(R Z2838 u103 103),(R (R Z7289 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4364,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,(R Z5409 u84 84),Z1330,Z1330⟩,⟨(R Z2239 u108 108),(R (R Z5836 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2992,(R (R Z7629 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z567 12),Z4556,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6823,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z991,Z4726,Z991,Z991⟩,⟨(R Z1812 u103 103),Z5618,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2668,(R (R Z7016 u44 44) u108 108),Z2668,Z2668⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R Z5351 u84 84),Z1187,Z1187⟩,⟨Z2067,Z5772,Z2067,Z2067⟩,⟨Z2870,Z7349,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z357 8),Z4408,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1368,Z5427,Z1368,Z1368⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6718,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3031,(R (R Z7677 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z710 80),Z4611,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1581 93),(R Z5530 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6858,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩,⟨⟨Z1007,Z5101,Z1007,Z1007⟩,⟨(R Z1844 u44 44),Z5649,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2742,Z7064,Z2742,Z2742⟩,Z3719⟩⟩,⟨⟨⟨Z139,(R Z4260 u84 84),Z139,Z139⟩,⟨(R u8 Z1213 8),(R Z5369 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2122 109),Z5800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z7501,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4454,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1421 12),(R Z5451 u91 91),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2360 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3082,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4637 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5564 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6893,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩,⟨⟨Z1101,Z5148,Z1101,Z1101⟩,⟨(R Z1870 u108 108),(R Z5679 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2773,Z7112,Z2773,Z2773⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u94 94),(R (R (R Z5319 u39 39) u84 84) u103 103),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1948,(R Z5705 u91 91),Z1948,Z1948⟩,⟨(R Z2813 u39 39),Z7176,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4312 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1278,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1278,Z1278⟩,⟨(R Z2211 u44 44),(R (R Z5824 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2978,Z7586,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4510 u91 91),Z512,Z512⟩,⟨(R u29 Z1474 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6800,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨Z1760,(R Z5595 u91 91),Z1760,Z1760⟩,⟨Z2645,(R (R Z6975 u44 44) u108 108),Z2645,Z2645⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1171,(R Z5338 u84 84),Z1171,Z1171⟩,⟨Z1974,(R (R Z5753 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2843,Z7320,Z2843,Z2843⟩⟩,⟨⟨(R Z299 u72 72),(R Z4374 u91 91),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,(R Z5414 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2298 45),Z5850,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,Z7641,Z2997,Z2997⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4576,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1510 29),Z5505,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2513 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,(R (R Z7836 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z995,(R Z5074 u84 84),Z995,Z995⟩,⟨(R Z1817 u103 103),(R (R Z5627 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u84 84),(R (R Z7030 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1196,(R (R Z5356 u84 84) u91 91),Z1196,Z1196⟩,⟨(R (R Z2078 u72 72) u103 103),Z5784,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2878,(R (R Z7363 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z365 8),Z4418,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨(R u45 Z2332 45),Z6723,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,(R (R Z7687 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4620,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1627 u16 16),Z5538,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3458⟩,⟨⟨Z1015,Z5110,Z1015,Z1015⟩,⟨Z1850,(R Z5658 u91 91),Z1850,Z1850⟩,⟨Z2749,Z7084,Z2749,Z2749⟩,Z3735⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4266 u84 84) u91 91),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1217 8),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2158 u44 44),Z5806,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2939 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4466,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1426,Z5458,Z1426,Z1426⟩,⟨(R u109 Z2364 109),Z6746,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7723,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4642 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5570,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3530⟩,⟨⟨Z1114,Z5158,Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R (R Z5683 u39 39) u91 91) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R Z7117 u64 64) u128 128),Z2777,Z2777⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u94 94),(R Z5325 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1953,Z5711,Z1953,Z1953⟩,⟨Z2820,Z7227,Z2820,Z2820⟩⟩,⟨⟨Z281,Z4326,Z281,Z281⟩,⟨Z1307,(R Z5400 u84 84),Z1307,Z1307⟩,⟨Z2229,(R (R Z5828 u39 39) u103 103),Z2229,Z2229⟩,⟨Z2984,(R (R Z7598 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4522 u39 39) u103 103),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1490 93),Z5488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2476 80),Z6810,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7786 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z962,Z4706,Z962,Z962⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨Z2652,(R (R Z6991 u64 64) u128 128),Z2652,Z2652⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4126 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,(R Z5342 u84 84),Z1177,Z1177⟩,⟨(R u8 Z2043 8),Z5760,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,Z7332,Z2852,Z2852⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4386,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1349,Z5418,Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z5866,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3006,(R (R Z7653 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4591 u39 39) u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5519,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2517 113),Z6840,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,(R (R Z7848 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z999,(R (R (R Z5080 u39 39) u84 84) u103 103),Z999,Z999⟩,⟨Z1822,(R (R Z5631 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z7042,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4174,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,(R (R Z5360 u84 84) u91 91),Z1200,Z1200⟩,⟨(R Z2082 u72 72),(R (R Z5791 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2887 u128 128),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4434,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1383,Z5437,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z6728,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3050 u91 91),(R (R Z7705 u44 44) u108 108),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4626 u39 39) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5549,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩,⟨⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R Z5666 u91 91),Z1857,Z1857⟩,⟨Z2762,Z7098,Z2762,Z2762⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4280 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1221 8),(R Z5378 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2172,Z5810,Z2172,Z2172⟩,⟨Z2953,(R (R Z7545 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z491,(R (R (R Z4481 u39 39) u91 91) u103 103),Z491,Z491⟩,⟨(R u12 Z1432 12),Z5463,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2385 45),Z6752,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7734 u44 44) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z897,(R (R Z4647 u39 39) u103 103),Z897,Z897⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z6909,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3538⟩,⟨⟨Z1119,(R (R Z5166 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1924,(R Z5688 u91 91),Z1924,Z1924⟩,⟨Z2781,(R (R Z7127 u64 64) u128 128),Z2781,Z2781⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R Z5329 u84 84),Z1152,Z1152⟩,⟨Z1962,(R (R Z5728 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2834 u103 103),(R (R Z7265 u44 44) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z291,Z4342,Z291,Z291⟩,⟨Z1317,(R Z5404 u84 84),Z1317,Z1317⟩,⟨Z2235,(R (R Z5832 u39 39) u103 103),Z2235,Z2235⟩,⟨Z2988,(R (R Z7612 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4530,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6818,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3263 u125 125),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z985 u84 84),Z4716,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z5610,Z1799,Z1799⟩,⟨Z2660,Z7011,Z2660,Z2660⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R Z5347 u84 84),Z1181,Z1181⟩,⟨(R u8 Z2048 8),(R (R Z5764 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2865 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4394,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1356 u94 94),(R (R Z5423 u39 39) u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3023,(R (R Z7666 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4599,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R Z5526 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3432⟩,⟨⟨Z1003,Z5091,Z1003,Z1003⟩,⟨Z1830,Z5644,Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z7057,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1205,(R Z5364 u84 84),Z1205,Z1205⟩,⟨(R u109 Z2110 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u128 128),Z7490,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4442,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1415,(R Z5445 u91 91),Z1415,Z1415⟩,⟨(R u109 Z2356 109),Z6735,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7710,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4632 u39 39) u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5560 u39 39) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2574,Z6887,Z2574,Z2574⟩,Z3489⟩,⟨⟨(R u93 Z1083 93),(R Z5129 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),(R Z5675 u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,Z7108,Z2769,Z2769⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4287 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R Z5385 u84 84),Z1242,Z1242⟩,⟨(R Z2184 u108 108),Z5815,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2959,Z7564,Z2959,Z2959⟩⟩,⟨⟨Z503,(R Z4486 u91 91),Z503,Z503⟩,⟨(R (R Z1462 u76 76) u91 91),Z5472,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6768,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3183 u61 61),(R (R Z7747 u64 64) u128 128),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z908,Z4662,Z908,Z908⟩,⟨Z1749,Z5580,Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3563⟩,⟨⟨Z1125,(R (R Z5171 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1936,(R Z5694 u91 91),Z1936,Z1936⟩,⟨Z2785,Z7150,Z2785,Z2785⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5313 u84 84),Z1134,Z1134⟩,⟨Z1945,(R Z5700 u91 91),Z1945,Z1945⟩,⟨Z2796,(R (R Z7162 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),(R Z4306 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5392 u39 39) u84 84) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2189,(R (R Z5821 u39 39) u103 103),Z2189,Z2189⟩,⟨Z2973,Z7576,Z2973,Z2973⟩⟩,⟨⟨(R Z509 u76 76),(R Z4500 u91 91),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,Z6794,Z2435,Z2435⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7769 u44 44) u108 108),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R Z932 u84 84),Z4680,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R Z5587 u91 91),Z1755,Z1755⟩,⟨Z2628,(R (R Z6964 u44 44) u108 108),Z2628,Z2628⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R Z5335 u84 84),Z1167,Z1167⟩,⟨Z1971,Z5743,Z1971,Z1971⟩,⟨(R Z2839 u103 103),(R (R Z7291 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),Z4366,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,(R Z5410 u84 84),Z1335,Z1335⟩,⟨(R Z2240 u108 108),(R (R Z5837 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2993,Z7630,Z2993,Z2993⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4559 u39 39) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1507 29),Z5500,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z992,Z4730,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5624,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2671,(R (R Z7017 u44 44) u108 108),Z2671,Z2671⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4158 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,(R (R Z5352 u84 84) u91 91),Z1190,Z1190⟩,⟨Z2068,Z5773,Z2068,Z2068⟩,⟨Z2872,Z7351,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z359 8),Z4410,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1369,Z5428,Z1369,Z1369⟩,⟨Z2329,Z6719,Z2329,Z2329⟩,⟨Z3033,(R (R Z7681 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z712 80),Z4614,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1583 93),Z5533,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),Z6861,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩,⟨⟨Z1008,Z5102,Z1008,Z1008⟩,⟨Z1845,Z5651,Z1845,Z1845⟩,⟨Z2743,(R (R Z7067 u64 64) u128 128),Z2743,Z2743⟩,Z3722⟩⟩,⟨⟨⟨Z141,(R Z4262 u84 84),Z141,Z141⟩,⟨Z1214,(R Z5370 u84 84),Z1214,Z1214⟩,⟨Z2133,Z5801,Z2133,Z2133⟩,⟨(R u113 Z2928 113),(R (R Z7505 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4456,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1422,(R Z5453 u91 91),Z1422,Z1422⟩,⟨(R u109 Z2361 109),Z6742,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3087,Z7718,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4638 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5565 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6894 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3512⟩,⟨⟨Z1105,(R (R Z5149 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1871,(R (R (R Z5680 u39 39) u91 91) u103 103),Z1871,Z1871⟩,⟨Z2774,Z7113,Z2774,Z2774⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),(R Z5321 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1949,(R Z5706 u91 91),Z1949,Z1949⟩,⟨Z2815,Z7180,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z262 8),Z4314,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1286 93),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),(R (R Z5825 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2979,(R (R Z7587 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4519,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1477 29),(R (R Z5485 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6805 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3237 u61 61),(R (R Z7776 u44 44) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z941,Z4691,Z941,Z941⟩,⟨Z1761,(R Z5597 u91 91),Z1761,Z1761⟩,⟨Z2646,(R (R Z6981 u64 64) u128 128),Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1172,(R Z5339 u84 84),Z1172,Z1172⟩,⟨Z1975,Z5754,Z1975,Z1975⟩,⟨Z2844,Z7321,Z2844,Z2844⟩⟩,⟨⟨Z300,(R Z4376 u91 91),Z300,Z300⟩,⟨Z1343,(R Z5415 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2299 45),Z5852,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R (R Z7642 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4580,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6833,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R (R Z7839 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z996,(R Z5075 u84 84),Z996,Z996⟩,⟨Z1818,(R (R Z5628 u39 39) u103 103),Z1818,Z1818⟩,⟨(R Z2678 u84 84),Z7037,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1197,(R (R Z5357 u84 84) u91 91),Z1197,Z1197⟩,⟨(R (R Z2079 u72 72) u103 103),Z5786,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2879,(R (R Z7369 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z366 8),Z4420,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1380,Z5433,Z1380,Z1380⟩,⟨(R u45 Z2333 45),(R (R Z6724 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3047 u91 91),Z7689,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4622 u39 39) u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1628 u64 64),Z5540,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩,⟨⟨Z1042,Z5111,Z1042,Z1042⟩,⟨Z1851,(R Z5660 u91 91),Z1851,Z1851⟩,⟨Z2750,Z7089,Z2750,Z2750⟩,Z3737⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4268 u84 84) u91 91),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1218 8),(R Z5375 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2159 u44 44),Z5807,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2942 u125 125),(R (R Z7515 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4470 u91 91),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1427 12),Z5459,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2365 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7726 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4643 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6901,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3531⟩,⟨⟨Z1116,Z5162,Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R (R (R Z5684 u39 39) u91 91) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z7120,Z2778,Z2778⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R Z5326 u84 84),Z1148,Z1148⟩,⟨Z1954,(R (R Z5717 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2822,(R (R Z7231 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z282,Z4332,Z282,Z282⟩,⟨Z1309,(R Z5401 u84 84),Z1309,Z1309⟩,⟨Z2230,(R (R Z5829 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2985,Z7601,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4523 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5489,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6811 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7797 u44 44) u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z981,Z4710,Z981,Z981⟩,⟨(R Z1788 u39 39),Z5607,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2653,(R (R Z6994 u44 44) u108 108),Z2653,Z2653⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1178,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1178,Z1178⟩,⟨Z2044,(R (R Z5761 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2853,Z7335,Z2853,Z2853⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4389 u39 39) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1353,(R Z5419 u91 91),Z1353,Z1353⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5867,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3009,(R (R Z7659 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z671,(R (R Z4592 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1557 29),(R Z5522 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨Z1000,(R Z5081 u84 84),Z1000,Z1000⟩,⟨Z1824,Z5637,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R Z7046 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4178,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R (R Z5361 u84 84) u91 91),Z1201,Z1201⟩,⟨Z2083,(R (R Z5792 u39 39) u103 103),Z2083,Z2083⟩,⟨(R Z2888 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4435,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1386,Z5438,Z1386,Z1386⟩,⟨(R u45 Z2337 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3051 u91 91),Z7706,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4627 u39 39) u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5551 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩,⟨⟨(R u93 Z1076 93),Z5118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R Z5667 u91 91),Z1860,Z1860⟩,⟨Z2763,Z7101,Z2763,Z2763⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4281 u39 39) u84 84) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1229,(R Z5380 u84 84),Z1229,Z1229⟩,⟨Z2180,Z5812,Z2180,Z2180⟩,⟨Z2956,(R (R Z7546 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨Z492,(R (R (R Z4482 u39 39) u91 91) u103 103),Z492,Z492⟩,⟨(R u12 Z1433 12),Z5464,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6753,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7741 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z898,(R (R Z4648 u39 39) u103 103),Z898,Z898⟩,⟨Z1730,Z5577,Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3540⟩,⟨⟨Z1121,(R (R Z5168 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1925,(R Z5691 u91 91),Z1925,Z1925⟩,⟨Z2782,Z7139,Z2782,Z2782⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z5330 u84 84),Z1154,Z1154⟩,⟨Z1963,(R (R Z5729 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2835,(R (R Z7271 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z292,Z4350,Z292,Z292⟩,⟨Z1327,(R Z5405 u84 84),Z1327,Z1327⟩,⟨(R Z2236 u108 108),(R (R Z5833 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2989,(R (R Z7614 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4546,(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R u29 Z1503 29),Z5495,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z6819,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R (R Z7807 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4720,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1800,Z5611,Z1800,Z1800⟩,⟨Z2662,Z7013,Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5348 u84 84),Z1182,Z1182⟩,⟨(R u8 Z2049 8),(R (R Z5765 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2866 u64 64),Z7344,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4402,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R Z1358 u94 94),Z5424,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2318 109),Z6714,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,(R (R Z7667 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4602,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5527 u91 91),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2526 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩,⟨⟨Z1004,Z5092,Z1004,Z1004⟩,⟨Z1831,Z5645,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z7059,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1207 8),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z2115 109),Z5796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2892 u128 128),(R (R Z7494 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4446,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1416 12),(R (R (R Z5446 u39 39) u91 91) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2357 109),Z6736,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7711 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z830,(R (R Z4634 u39 39) u103 103),Z830,Z830⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5561 u39 39) u103 103),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2575,Z6888,Z2575,Z2575⟩,Z3495⟩,⟨⟨Z1091,(R (R (R Z5130 u39 39) u91 91) u103 103),Z1091,Z1091⟩,⟨Z1867,(R Z5676 u91 91),Z1867,Z1867⟩,⟨Z2770,Z7109,Z2770,Z2770⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4288 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5388 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2185 u108 108),Z5816,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2962,Z7567,Z2962,Z2962⟩⟩,⟨⟨Z504,(R Z4487 u91 91),Z504,Z504⟩,⟨(R (R (R Z1463 u76 76) u84 84) u91 91),(R (R Z5473 u39 39) u103 103),(R (R (R Z1463 u76 76) u84 84) u91 91),(R (R (R Z1463 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2409 109),Z6771,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7748 u44 44) u108 108),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z926,Z4666,Z926,Z926⟩,⟨Z1750,Z5581,Z1750,Z1750⟩,⟨(R u113 Z2615 113),Z6947,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3564⟩,⟨⟨Z1127,Z5184,Z1127,Z1127⟩,⟨Z1937,(R Z5695 u91 91),Z1937,Z1937⟩,⟨Z2786,(R (R Z7151 u64 64) u128 128),Z2786,Z2786⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29253 ok29253)
