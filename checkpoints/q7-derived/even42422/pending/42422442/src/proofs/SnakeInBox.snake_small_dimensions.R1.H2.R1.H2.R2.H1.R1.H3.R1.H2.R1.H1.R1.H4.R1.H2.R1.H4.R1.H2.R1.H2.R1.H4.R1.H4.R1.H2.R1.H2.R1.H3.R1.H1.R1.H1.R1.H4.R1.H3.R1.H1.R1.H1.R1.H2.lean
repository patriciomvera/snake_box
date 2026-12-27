import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s34631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 8560262128882793775160) (lf 57349)) (node (lf 8633859947400709554314) (lf 14362001424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100948774286038799349235726) (lf 954857690277511212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 1130531059751780372) (lf 15906480301) (lf 15906480301))) (node (node (lf 900812293645844612) (lf 10940039198) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973625493) (lf 954875276826345488) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1008900880974069804) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 108856349327387) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 954870333990141982) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 112161863598126) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 9371954895824997842998) (lf 14832803997) (lf 14832803997)) (node (lf 17114603713) (lf 5239505895649074839560) (lf 17114603713) (lf 17114603713))) (node (node (lf 12819095703) (lf 1008905283517022260) (lf 12819095703) (lf 12819095703)) (node (lf 118210990497927) (lf 918826693429919772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 1130534357481406472) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 9002947934765865107470) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1098997064119550020) (lf 1335443)) (node (lf 8707709974640019669132) (lf 918821190502694928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 954862088324022324) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943791) (lf 1130531059885998102) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 12885450816) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 10469621788) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346977364) (lf 7896026214343152943150) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1144050111280365750) (lf 138005084799044) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117110136283269) (lf 11275624526) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 139650057355316) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1135023667752697940) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 6789041407241773760524) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 112163609403468) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 918844285615964188) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 85221546950668) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 9002983966861419020308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 9003074076237361938520) (lf 11074117765)) (node (lf 130854635823246) (lf 783720896249823248) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327403610133) (lf 117661167321174) (lf 64327403610133) (lf 64327403610133)) (node (lf 1908945) (lf 1071946881670430756) (lf 1908945) (lf 1908945))) (node (node (lf 918828892453707914) (lf 14362894422) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 9372080992216517935150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862694456) (lf 1130531063778312272) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118208171532423) (lf 918828892922937388) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 138551351017536) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 1144037459110920270) (lf 1843421) (lf 1843421)) (node (lf 3326229) (lf 8707691942095406694412) (lf 3326229) (lf 3326229))) (node (node (lf 99517413499013) (lf 1144026466477916236) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710789) (lf 1008898686111711262) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 698140415144149006) (lf 15638257865) (lf 15638257865)) (node (lf 3342675) (lf 8707691955289546227748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134610055) (lf 112155286855696) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 954862082686615568) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1144037461929738336) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 130852286480422) (lf 7852433461) (lf 7852433461))) (node (node (lf 95668115988614) (lf 810737553593761820) (lf 95668115988614) (lf 95668115988614)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 7896071254737473241142) (lf 1810525) (lf 1810525)) (node (lf 16980549869) (lf 1071984265065775208) (lf 16980549869) (lf 16980549869))) (node (node (lf 1286173) (lf 918841538044854318) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 14362001486) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130493675550572552) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 7674584203072756809742) (lf 3309861) (lf 3309861))) (node (node (lf 128104447385737) (lf 1135030264486920288) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769868) (lf 7822338308443889827870) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792478797) (lf 1130533258372415502) (lf 68726792478797) (lf 68726792478797)) (node (lf 3318163) (lf 972891874627551270) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 8707908139066776682552) (lf 1106053)) (node (lf 7315365933) (lf 774704900767711248) (lf 7315365933) (lf 7315365933)) (node (lf 1712209) (lf 810743601713020974) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 1130534358286712852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739467) (lf 1597608) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 1135023662652096528) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 9298122878036193493036) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 138002668585028) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 9298167940976408625308) (lf 1144019866924728384) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1843393) (lf 6789041405042750504968) (lf 1843393) (lf 1843393))) (node (node (lf 105014031999119) (lf 100060793167926) (lf 105014031999119) (lf 105014031999119)) (node (lf 963880284776317062) (lf 8264916049926136627228) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 1130538755527983112) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 9076770939857856561166) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 9002983994349209714758) (lf 1409359877)) (node (lf 4228243495) (lf 94569274638352) (lf 4228243495) (lf 4228243495)) (node (lf 102158438002440724053245970) (lf 109963377967158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773485231) (lf 1130538756467507222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 1638467) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 138548935098396) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 9298023799943902789678) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372058511608756486326) (lf 1130517868967493702) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954862087049461892) (lf 138549740724348) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 12214452278) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1135019264605536332) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 6789068428839538032652) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 116561655914580) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747592) (lf 9298077833243826683932) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798663) (lf 936833944040112140) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 7674584207470803320854) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 1597456) (lf 9076897090125446414440) (lf 1543577607)) (node (lf 4362461201) (lf 94563234840592) (lf 4362461201) (lf 4362461201)) (node (lf 102762089264516544363790356) (lf 954875282463555660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 138001057775654) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 106115288703145) (lf 11544100908) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 7896026217641687826484) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 1130534362313244752) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 954857684640227372) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 14228717652) (lf 12819292319) (lf 12819292319)) (node (lf 1843409) (lf 9298167937122211463254) (lf 1843409) (lf 1843409)) (node (lf 3440925) (lf 7969930265536739541004) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113757855906) (lf 117658683621454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928820162629) (lf 6715398556030482104350) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 85221680922638) (lf 15638241449) (lf 15638241449)) (node (lf 3359063) (lf 8707755005684329529380) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 116561319460880) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 100060793061392) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 783720898397323308) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706483601589) (lf 101165472186424) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973577) (lf 954870333855924252) (lf 1140973577) (lf 1140973577)) (node (lf 1548443) (lf 13423181868) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 954873084379824182) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 1071986464089030764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85837127663780156267462668) (lf 1008913530592428078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130504670667014152) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 828740401325604878) (lf 3227943) (lf 3227943))) (node (node (lf 127554691563656) (lf 10469212176) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062970472298815628) (lf 1134993975838097438) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13429720636300764741676) (lf 1130538755930636302) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3473761) (lf 936849882932084792) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 9076861034940148318264) (lf 1597573)) (node (lf 95119232770189) (lf 954848888546885648) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 918829992770109486) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 137998775926806) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 11275567132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 9372080991117006307372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 138003205521476) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10182981046450943836164) (lf 95668787241006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094009373) (lf 105565196386356) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 9372081002112122585152) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 7674584199774221926408) (lf 3195139) (lf 3195139))) (node (node (lf 15101075615) (lf 1008913531129298998) (lf 15101075615) (lf 15101075615)) (node (lf 119311039013063) (lf 8264925057125391384604) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 698140415009931276) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 9076861011850404134926) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 8781623070961850581072) (lf 2483134469)) (node (lf 7449468943) (lf 105564391079952) (lf 7449468943) (lf 7449468943)) (node (lf 16309215443) (lf 1144014372185554998) (lf 16309215443) (lf 16309215443)) (node (lf 1958125) (lf 90170355908644) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835723) (lf 13690830915) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687688) (lf 954873083842953262) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986815065) (lf 1062958374113345606) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832447049751) (lf 139651064332414) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 138550679928886) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 8265105227498765598796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 7674584201973245181964) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 139651400097918) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8265096193911231774748) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1130531059214909452) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 9002839852772854530070) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 94568939094032) (lf 2617368583) (lf 2617368583)) (node (lf 167130062766096) (lf 864786790262095888) (lf 167130062766096) (lf 167130062766096)) (node (lf 1098999269854716114) (lf 117659019165774) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16309182643) (lf 114359611818022) (lf 16309182643) (lf 16309182643))) (node (node (lf 43433863667727) (lf 17046986878) (lf 43433863667727) (lf 43433863667727)) (node (lf 105565532897448) (lf 12886278208) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056415) (lf 9298023803242437673012) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 1062968269717995608) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551422750854) (lf 1135014320024813612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 17047289982) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 138001057775643) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 9003056020057410568204) (lf 3359007) (lf 3359007))) (node (node (lf 30239724199943) (lf 138551552344142) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551661581) (lf 810734799580200990) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 137998239301646) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 8781587017975575740452) (lf 3211609) (lf 3211609)))) (node (node (node (lf 145136138895364) (lf 138549404860432) (lf 145136138895364) (lf 145136138895364)) (node (lf 64324987297813) (lf 918839882200645648) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 8264961094718503436332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 1130522266074546232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5435957261) (lf 774708756708950046) (lf 5435957261) (lf 5435957261)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 8265060179407863906358) (lf 8389369933) (lf 8389369933)) (node (lf 17114718431) (lf 1108015261108060268) (lf 17114718431) (lf 17114718431))) (node (node (lf 14832345229) (lf 1144021519413788718) (lf 14832345229) (lf 14832345229)) (node (lf 11953868503918561476612) (lf 123159664394326) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990851) (lf 936833943771676680) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 8560117990604973473806) (lf 3195179) (lf 3195179))) (node (node (lf 1400875) (lf 11677319184) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 9371909846634584522782) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 137998641709076) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162467) (lf 7969885253729721565240) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 972891874627551300) (lf 1597575)) (node (lf 846771849111306380) (lf 783713199668314128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556937) (lf 1144009974139043886) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584176538450182222) (lf 1130512368188047382) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 7084369475098456277038) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 138004547862596) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283283) (lf 13423370408) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 116560312827956) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 117661166649422) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 9002839845076273135624) (lf 3350935) (lf 3350935))) (node (node (lf 123158188507292) (lf 954868679756505152) (lf 123158188507292) (lf 123158188507292)) (node (lf 119310502125705) (lf 900819991501651996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 85221546704908) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 7969930269934786052116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9076843033735778336848) (lf 9463472261)) (node (lf 104465350082702) (lf 117659019165712) (lf 104465350082702) (lf 104465350082702)) (node (lf 1744981) (lf 1144019869743693888) (lf 1744981) (lf 1744981)) (node (lf 1958097) (lf 1044925283906158628) (lf 1958097) (lf 1958097))) (node (node (lf 112711552966797) (lf 14228414548) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 13423067166) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 8265096203806836424750) (lf 761931) (lf 761931)) (node (lf 7852597305) (lf 1130538759688732742) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985488019) (lf 878300894926897196) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 12885540928) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 1135023662652096590) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457297) (lf 7305739392490930634764) (lf 3457297) (lf 3457297))) (node (node (lf 125905692598437) (lf 954875284275494988) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 9372080982320913285148) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1130534357749841932) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 9002983967960930648086) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 107214463729680) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 819754091852234768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653364884) (lf 1008922876038611028) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 127553751547942) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 783713206178758790) (lf 774708756574732316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1007677) (lf 14228455508) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 8265105214304626065460) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 1130537661385048152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286299) (lf 878300895061114926) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 123158993305676) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1130480481410842632) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 6789068429939049660430) (lf 3522847) (lf 3522847))) (node (node (lf 10847144912192639614982) (lf 1144030866671910996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 9297978755151535980574) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1130522263255973902) (lf 16040943787) (lf 16040943787)) (node (lf 3440987) (lf 9076861023945032040484) (lf 3440987) (lf 3440987)))) (node (node (node (lf 110512261111941) (lf 139651063988240) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517816152213) (lf 1144019866924613648) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 918844286689706028) (lf 119311441748119) (lf 119311441748119)) (node (lf 1103514964915290292) (lf 1071957876786708536) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5570207763) (lf 878301993499017246) (lf 5570207763) (lf 5570207763)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 8265096208204882935862) (lf 15101305037) (lf 15101305037)) (node (lf 17114833121) (lf 1130537662861443182) (lf 17114833121) (lf 17114833121))) (node (node (lf 10551960965571011592206) (lf 918833285130903604) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027664488512300269574) (lf 139653010145376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315726437) (lf 1130531058946473992) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 1071934784022282254) (lf 3244337) (lf 3244337))) (node (node (lf 11611234443) (lf 1638416) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556239) (lf 864785697729937452) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906676941) (lf 1130512368053829652) (lf 15906676941) (lf 15906676941)) (node (lf 3342691) (lf 8560226100085774745656) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 8707836081472738623544) (lf 155653)) (node (lf 1417261) (lf 15033171984) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1008900885806055468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 1062934734143586324) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 109962438189190) (lf 10603749406) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702591025317) (lf 1135019264605519888) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1135001672419491884) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 108862053597252) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1008895937332641822) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 11677581358) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 918839882334961728) (lf 16980353229) (lf 16980353229)) (node (lf 2072801) (lf 6789032397843495747592) (lf 2072801) (lf 2072801))) (node (node (lf 14966579351) (lf 1144013272338382900) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520135) (lf 1008898685977493532) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 1098963530357309448) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 9076734911060837531662) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1108015258624950340) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 954849988058529808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 1008905283852566580) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1130533258909286422) (lf 17114718439) (lf 17114718439))) (node (node (lf 42333143965709) (lf 13087801408) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307581975) (lf 116558702215196) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 8264961095818015064110) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280234678) (lf 135250333057092) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 810733704834072708) (lf 13087604814) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992669) (lf 105565330604086) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1144052857240010876) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 7674485122781442850828) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 13423108174) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 954873082634993692) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 137998105083916) (lf 7986864231) (lf 7986864231)) (node (lf 3211591) (lf 9003056024455457079316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 13087604771) (lf 9076861052532334362712) (lf 11074183301)) (node (lf 1071961176664260750) (lf 819749693805658128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 123158725460064) (lf 64327672045589) (lf 64327672045589)) (node (lf 130857723298000) (lf 1130534359360454692) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 918828892453707908) (lf 15033172003) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 900819993112264756) (lf 1827037) (lf 1827037)) (node (lf 1693418338057388088) (lf 1062963871671484496) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 139650862661696) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 1144052852273938510) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 9002839847275296391180) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 1144026468625399884) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 774706002561171486) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 1130485979371716622) (lf 15638257833) (lf 15638257833)) (node (lf 3391829) (lf 9002839860469435924516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 112163272884240) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 1135006070465789968) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 1144052855092527228) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 138004682096678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206178758790) (lf 109964250284060) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 9371810780636921724982) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 1130534363923857512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478020865789331144716) (lf 95662746656814) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 15033172046) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 85221278269448) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 9076536752677232869390) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160329) (lf 1144037463741677664) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062963875027697804) (lf 9298077834343338311710) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792478765) (lf 1071941932995690510) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375457) (lf 1098992666072973350) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 9003056044246666379320) (lf 1138821)) (node (lf 7315234829) (lf 783712100156669968) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412365) (lf 819750800967778350) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 1130537656821645332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1144030862041055248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 9371909854331165917228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65428660084791) (lf 118753161936923) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46731190509587) (lf 1144021518340046878) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 138550143057966) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 9298113881832055013440) (lf 1826911) (lf 1826911)) (node (lf 139654889996480) (lf 7674485120582419595272) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 8191210140077751713934) (lf 107214598160438) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035937878814244998) (lf 9297933718055750565916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 698136016963354636) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8781695092272004923406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 9076861042636729712710) (lf 2483101701)) (node (lf 3154436111) (lf 95668786282512) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 100066833055798) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 90170355662884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017446539126980612) (lf 1638595) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135801968418967) (lf 139648446742556) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638600) (lf 9371810776238875213870) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986913385) (lf 1130522267014070342) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087519248516) (lf 138551552704636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621446814) (lf 1144026463994495052) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227913) (lf 6789077436038792790028) (lf 3227913) (lf 3227913))) (node (node (lf 1466531) (lf 117661167280214) (lf 1466531) (lf 1466531)) (node (lf 1044953874296258696) (lf 9371864809538799108124) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798631) (lf 1130517865075179532) (lf 7986798631) (lf 7986798631)) (node (lf 3391821) (lf 9076536757075279380502) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 107212987154448) (lf 9076870070726705397868) (lf 2617319431)) (node (lf 4362444817) (lf 1135001672419213328) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632852) (lf 963882481718313036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 10402431014) (lf 16443662515) (lf 16443662515))) (node (node (lf 43432789811215) (lf 16912769148) (lf 43432789811215) (lf 43432789811215)) (node (lf 864792845495992488) (lf 11678318638) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810587) (lf 7527136372163099492404) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 1130537660848177232) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851410) (lf 963864889196724268) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325175) (lf 14362935382) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 9371954913417183887446) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 8707800028486463782924) (lf 3473693) (lf 3473693))) (node (node (lf 8412490009117514285188) (lf 117653516173379) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 900815593589293086) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 137998239055886) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408215) (lf 7969930278730879074340) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 117658683621392) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638464533) (lf 954863182198259728) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907527) (lf 8264925065921484406828) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664461525) (lf 138001057873976) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957263) (lf 1008913529384468508) (lf 5435957263) (lf 5435957263)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1135017069474971702) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 1130534364192292972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10537312397) (lf 1135002774548742190) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 85221278515208) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 7305739393590442262542) (lf 3260711) (lf 3260711))) (node (node (lf 1044936279962452104) (lf 10603446288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523139655) (lf 9298113863140357341214) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 1130485979774369812) (lf 16980484331) (lf 16980484331)) (node (lf 3490145) (lf 1062950674377506872) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 9003083065844430651448) (lf 1138823)) (node (lf 130303739125925) (lf 1134992876326060048) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252525584) (lf 963865989043896366) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 69826438291535) (lf 1130504671606538262) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 6715425586424339398702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 127553751547972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10182981059645083369476) (lf 98967322124340) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 13423247412) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 112163608445004) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 7305739390291907379208) (lf 3219847) (lf 3219847))) (node (node (lf 15101075613) (lf 1144014371850010678) (lf 15101075613) (lf 15101075613)) (node (lf 128107132035271) (lf 9297942725255005323292) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1130485979237498892) (lf 15906676901) (lf 15906676901)) (node (lf 3522881) (lf 7674584206371291693076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 9002983999846767853648) (lf 4630618117)) (node (lf 61026049777679) (lf 13423149072) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 109964049055808) (lf 14430134419) (lf 14430134419)) (node (lf 16040960209) (lf 137999715696676) (lf 16040960209) (lf 16040960209))) (node (node (lf 95118293049477) (lf 13691805772) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107986675685277846) (lf 98966650126366) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123159866671304) (lf 7822338317239982850094) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986815033) (lf 1130533262130511942) (lf 7986815033) (lf 7986815033))) (node (node (lf 10256777031044682629126) (lf 783720904101576748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309039) (lf 139650191573046) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 9298122895628379537484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 8781388846397831544844) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 112155421147203) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 9298113862040845713436) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1062934733606715404) (lf 15638257863) (lf 15638257863)) (node (lf 3408207) (lf 9076626829067826954262) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 107213926793232) (lf 4764852231) (lf 4764852231)) (node (lf 167130062749712) (lf 109962840096784) (lf 167130062749712) (lf 167130062749712)) (node (lf 990910679573217428) (lf 123156577386574) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9224480056519836713138) (lf 138002668584998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81605370723237347941498886) (lf 17046683715) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105565532881064) (lf 1638568) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826971) (lf 954873084245606452) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 1130533263338471512) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 1144008874291871788) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 13690847308) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 129752774959212) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 9076842996352382992396) (lf 3408159) (lf 3408159))) (node (node (lf 10846928735012479320070) (lf 139651063988302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344237589254090412032012) (lf 7822230222052832739358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1130512367651176462) (lf 7449976939) (lf 7449976939)) (node (lf 3277145) (lf 9002947946860493013028) (lf 3277145) (lf 3277145)))) (node (node (node (lf 145136608681990) (lf 138546787147792) (lf 145136608681990) (lf 145136608681990)) (node (lf 93091568025198314593337380) (lf 105558351282192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 9297978762848117375020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 1130531062167699512) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5435957257) (lf 878296495940796446) (lf 5435957257) (lf 5435957257)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1008906378532208694) (lf 6241755165) (lf 6241755165)) (node (lf 17114718399) (lf 1108015258960576620) (lf 17114718399) (lf 17114718399))) (node (node (lf 121506572181645) (lf 878301994975412276) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940561512599404548) (lf 138552827412566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 1130517864806744072) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 9002839848374808018958) (lf 3457325) (lf 3457325))) (node (node (lf 3154485291) (lf 12080021520) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 9371954882630858309662) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104127639725) (lf 1130504671472320532) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195235) (lf 9002902921859335503928) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1044949469739221060) (lf 1204363)) (node (lf 1062952877763674276) (lf 810734797835190288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432137) (lf 109963243749428) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538450182190) (lf 936833944711200790) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 42332338626571) (lf 12214362166) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 900819992709611566) (lf 5973401685) (lf 5973401685)) (node (lf 140204310192311) (lf 130852286480452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626117) (lf 112161461657676) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559197) (lf 117659824472116) (lf 12953559197) (lf 12953559197)) (node (lf 8523604047) (lf 123158724870222) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 9076626821371245559816) (lf 3416479) (lf 3416479))) (node (node (lf 15033958558) (lf 112163608428579) (lf 15033958558) (lf 15033958558)) (node (lf 128106595147913) (lf 8264961085922410414108) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 137998104838156) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 8560226080294565445652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 9076861048134287851600) (lf 10000343173)) (node (lf 130854635823274) (lf 123156577386512) (lf 130854635823274) (lf 130854635823274)) (node (lf 64327135158293) (lf 112163609182284) (lf 64327135158293) (lf 64327135158293)) (node (lf 1941737) (lf 1130531060825522212) (lf 1941737) (lf 1941737))) (node (node (lf 774704907278172292) (lf 14227767363) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 9298113871936450363438) (lf 761883) (lf 761883)) (node (lf 7852466233) (lf 972891879123910736) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532435) (lf 819749701120606252) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 116561118134336) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 1008923970718318670) (lf 15101321433) (lf 15101321433)) (node (lf 3522833) (lf 7674674273965792755724) (lf 3522833) (lf 3522833))) (node (node (lf 99517145063557) (lf 1008918473160097859) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772246155) (lf 774711505488019486) (lf 15772246155) (lf 15772246155)) (node (lf 1108016365787996358) (lf 1098963530625744908) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3211601) (lf 9076861016248450646038) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 100066497314832) (lf 9597689991) (lf 9597689991)) (node (lf 12282405043) (lf 864790088797028368) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854716052) (lf 1135023665605214292) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 64329148440629) (lf 138004279394342) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86871016292486) (lf 878296495806578716) (lf 86871016292486) (lf 86871016292486)) (node (lf 516147) (lf 15033761888) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 9298167918430513791028) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 1130538760896692312) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 109962841055278) (lf 1302683) (lf 1302683)) (node (lf 1581245) (lf 138552156323916) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 1130481580922486792) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 7674512145478718750734) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 1135024764781297750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301325) (lf 9371765731446508404766) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 1044920335231418382) (lf 15772246187) (lf 15772246187)) (node (lf 3473755) (lf 1098979471933243430) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92368171745412) (lf 10940022812) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702322573477) (lf 138551887888400) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 109962706141228) (lf 122610110881991) (lf 122610110881991)) (node (lf 9298262528114529304756) (lf 1130534360702631992) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5570224147) (lf 109962102816798) (lf 5570224147) (lf 5570224147)) (node (lf 2056363) (lf 100067235512366) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 9298113876334496874550) (lf 15101304989) (lf 15101304989)) (node (lf 17114833089) (lf 1108016360619688046) (lf 17114833089) (lf 17114833089))) (node (node (lf 10551960982613777399830) (lf 107214463942708) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736546106338197510) (lf 139654889193596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852597349) (lf 1062934733338279944) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 7969930266636251168782) (lf 3195187) (lf 3195187))) (node (node (lf 15772000427) (lf 13690830864) (lf 15772000427) (lf 15772000427)) (node (lf 61029271330887) (lf 109962706878508) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906676909) (lf 1130517865612050452) (lf 15906676909) (lf 15906676909)) (node (lf 3178857) (lf 8707800052675719594040) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 9002983986652628320312) (lf 90119)) (node (lf 3020201997) (lf 16912449552) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 1135001675372658732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 1130533258775068692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109962438189188) (lf 13087522846) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702591025301) (lf 138546787237904) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 9298113870836938735660) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 138001997414468) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1008913529518686238) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 7822338327135587500096) (lf 14832738461) (lf 14832738461)) (node (lf 2072769) (lf 7674476113383164837896) (lf 2072769) (lf 2072769))) (node (node (lf 12819095695) (lf 918834390481076278) (lf 12819095695) (lf 12819095695)) (node (lf 127008023044231) (lf 6715389547731715719196) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130537656016338952) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 8560262105793049591822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7969930297422576746566) (lf 1089541)) (node (lf 1433647) (lf 1134993975837704208) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1135006073419169844) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1130534358420930582) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217707533) (lf 1638435) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764553) (lf 9297978763947629002798) (lf 119311441764553) (lf 119311441764553)) (node (lf 1112522164304265398) (lf 138005219033156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954848892909928580) (lf 116561320149076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091053) (lf 13423263798) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 954875276826361932) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 7969633027961332547596) (lf 3383707) (lf 3383707))) (node (node (lf 417827) (lf 13422411843) (lf 417827) (lf 417827)) (node (lf 1044953874766045382) (lf 1135017067730141212) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449927751) (lf 891797947766325260) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 9076861015148939018260) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 1335312) (lf 9076897081329353392216) (lf 1105927)) (node (lf 4362461229) (lf 109962705862672) (lf 4362461229) (lf 4362461229)) (node (lf 64327135043605) (lf 138551888248956) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1130537657895387172) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 101717107974313) (lf 138549069316126) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 7527091336166825705524) (lf 1810643) (lf 1810643)) (node (lf 1693417238545760312) (lf 1130533262801600592) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118209782145159) (lf 94568939372588) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 13691846732) (lf 17114341567) (lf 17114341567)) (node (lf 15101272273) (lf 9298167936022699835476) (lf 15101272273) (lf 15101272273)) (node (lf 3375389) (lf 9076626823570268815372) (lf 3375389) (lf 3375389))) (node (node (lf 125906229436549) (lf 116553870327875) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 7895981169550786134046) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 738675560569667598) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424597) (lf 936838887815807012) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 13086867472) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 109963377033232) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 900815594528817196) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 138005084799014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 918841536836894748) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 918844287360794678) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 1130537662458789992) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606868) (lf 107214061289518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 16912449614) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 137997836402696) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 828740400520151054) (lf 3162407) (lf 3162407))) (node (node (lf 101166412497032) (lf 1144052854756982908) (lf 101166412497032) (lf 101166412497032)) (node (lf 8707854109071898132620) (lf 954849988058923038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 1130534357884059662) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408225) (lf 1098997064119549990) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 9076843020541638803512) (lf 1204357)) (node (lf 59926403915789) (lf 819740897712504848) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523155985) (lf 864786797241565230) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1130538756333289492) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 1144052852273938448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 9298167914032467279916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 118757658394692) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 94569275613228) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 139649654702126) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 9371900858127027437632) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 7969633025762309292040) (lf 3162371) (lf 3162371))) (node (node (lf 12953313437) (lf 963870386754863158) (lf 12953313437) (lf 12953313437)) (node (lf 8486466154191170060422) (lf 9371720694350722990108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 698139315498287116) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 9003056021156922195982) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8560262142076933308496) (lf 4630585349)) (node (lf 7449468967) (lf 98967321214992) (lf 7449468967) (lf 7449468967)) (node (lf 16309199059) (lf 963870387090407478) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 137999715450916) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049483) (lf 13690830883) (lf 95118293049483) (lf 95118293049483)) (node (lf 855785096552530070) (lf 11275583518) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123159866687700) (lf 918844286823923758) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986913369) (lf 1044943975603830854) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 139649252048931) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 8265096220299510841420) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6789140486433576091660) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 138551888470140) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 1134992876326469660) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 972862741059141644) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 7305739397988488773654) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 11275624464) (lf 9076897092324469669996) (lf 4764803079)) (node (lf 167130062766124) (lf 810743593928343568) (lf 167130062766124) (lf 167130062766124)) (node (lf 134704470319253) (lf 1135019267558703180) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 16844881958) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863553039) (lf 16912449603) (lf 43433863553039) (lf 43433863553039)) (node (lf 105565532897460) (lf 12080971828) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 864790089736650804) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 1130538760359821392) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 15034024032) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 9372081019704308629600) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 8560262104693537964044) (lf 3490077) (lf 3490077))) (node (node (lf 8412526037914533249156) (lf 117660831105102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162573) (lf 7822203200455068467230) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 1130504671069667342) (lf 15638012073) (lf 15638012073)) (node (lf 3424599) (lf 8560226089090658467876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188959098322862084) (lf 117660831105040) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864357) (lf 1135007169977434128) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 900819992575393836) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664461493) (lf 1130512370469748792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140957193) (lf 1134996726765027356) (lf 1140957193) (lf 1140957193)) (node (lf 1564851) (lf 11543363628) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 918834384776822838) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 1130537662727225452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832345237) (lf 1135014320159031342) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 138552693194836) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 137997836648456) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 7674674275065304383502) (lf 3309863) (lf 3309863))) (node (node (lf 127555698237576) (lf 1376272) (lf 127555698237576) (lf 127555698237576)) (node (lf 52232238784583) (lf 8265105202209998159902) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906726093) (lf 1130493676355878932) (lf 15906726093) (lf 15906726093)) (node (lf 3514795) (lf 1098979471933341752) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 9076897063737167347768) (lf 1204359)) (node (lf 130304812884133) (lf 1144000075715018768) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076880) (lf 1008901985317683246) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 69826438291503) (lf 85222218039318) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 7084360467899201519662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 138004279394372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 100066833752118) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 112162266251316) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 1144026468960944204) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 7674674271766769500168) (lf 3260675) (lf 3260675))) (node (node (lf 12886196380) (lf 918839882200670272) (lf 12886196380) (lf 12886196380)) (node (lf 114912455614601) (lf 9371729701549977747484) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 738675560435449868) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 7674674278363839266836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 9076770976141740277840) (lf 4630683653)) (node (lf 131403384971407) (lf 112161460944912) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 963875884648546368) (lf 16309182611) (lf 16309182611)) (node (lf 1958121) (lf 1130512369127571492) (lf 1958121) (lf 1958121))) (node (node (lf 112710479093893) (lf 639043) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974287310998) (lf 100066161770526) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 778333) (lf 8265060175009817395246) (lf 778333) (lf 778333)) (node (lf 7986683961) (lf 1130534361642156102) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256777044238822162438) (lf 878297596391964716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 13423345728) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 9371909871923351961676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 828739301008523276) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 112163272900684) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302214667) (lf 9298167905236374257692) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 1130533258238197772) (lf 16577847527) (lf 16577847527)) (node (lf 3457359) (lf 7969930271034297679894) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 95668450738192) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 95662746484752) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 139649252048974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 118757658394662) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 17047249022) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 13691584588) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 918833285265195060) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1071975468972752984) (lf 2072701) (lf 2072701))) (node (node (lf 237595) (lf 1144021519279570988) (lf 237595) (lf 237595)) (node (lf 4362575929) (lf 116561923440716) (lf 4362575929) (lf 4362575929)) (node (lf 942147) (lf 138005084799003) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 8781713105571002810380) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912193109418018) (lf 1008922871206674499) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 100344827939109294114947084) (lf 9371756724247253647390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 936833944174329870) (lf 15906726091) (lf 15906726091)) (node (lf 3359067) (lf 9076734923155465437220) (lf 3359067) (lf 3359067)))) (node (node (node (lf 145136608681988) (lf 138551552344080) (lf 145136608681988) (lf 145136608681988)) (node (lf 93091568025198314593337364) (lf 954868679756480528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 9371765739143089799212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 1062950677531951160) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035389073414974177288) (lf 878297595452440606) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466539) (lf 138550008840236) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1135007169977630774) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 1130538762238869612) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 864790088998453300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 139652339056726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 1130522262853320712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 9076626824669780443150) (lf 3178801) (lf 3178801))) (node (node (lf 90068884478223274941366282) (lf 12214255632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 9372080983420424912926) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 85222083821588) (lf 130307900154029) (lf 130307900154029)) (node (lf 3228003) (lf 9076689898154307928120) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1098992666072973380) (lf 1335435)) (node (lf 1062944631225090188) (lf 819741997224149008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 918833291304992820) (lf 15101206733) (lf 15101206733)) (node (lf 13503516619794991923246) (lf 1130517865746268182) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740957888523) (lf 13087719478) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424767508503) (lf 13423050780) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 7527091332868290822190) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 138004682096708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117108525670533) (lf 112163273637964) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 138551887888462) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 7969930263337716285448) (lf 3449251) (lf 3449251))) (node (node (lf 15033958556) (lf 112163609141324) (lf 15033958556) (lf 15033958556)) (node (lf 128107668971721) (lf 9297978754052024352796) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 828747552983023628) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 9002947938064399990804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 9003056061838852423768) (lf 11074084997)) (node (lf 130853629149326) (lf 138549740404752) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327403610181) (lf 13423149134) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906709713) (lf 1062939682415673380) (lf 15906709713) (lf 15906709713))) (node (node (lf 918820095354028164) (lf 14228676692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825655861) (lf 10603839518) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 8265105211006091182126) (lf 778323) (lf 778323)) (node (lf 7047159865) (lf 1130522267685158992) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782145171) (lf 109962706837548) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 117660629778496) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1144031961552699470) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 7969822179145682452492) (lf 3195157) (lf 3195157))) (node (node (lf 125906229469349) (lf 1135019267223158860) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053954476615417994) (lf 864783498035593246) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 1130537656284774412) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 936838887815561252) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 13423370256) (lf 10134560903) (lf 10134560903)) (node (lf 12148170899) (lf 918833285130780688) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1008923975550238806) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 129752774836262) (lf 8389566549) (lf 8389566549))) (node (node (lf 95667109314694) (lf 783715955829489692) (lf 95667109314694) (lf 95667109314694)) (node (lf 516123) (lf 16912810108) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 9372080995515052818484) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 1062977065811017832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 109964250431534) (lf 1269907) (lf 1269907)) (node (lf 1581241) (lf 139651667968076) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 1130484879457419272) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 6789077437138304417806) (lf 3195173) (lf 3195173))) (node (node (lf 101716168319113) (lf 1135024766928781398) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 9371810767442782191646) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 1130531059349127182) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490139) (lf 1107986671322202150) (lf 3490139) (lf 3490139)))) (node (node (node (lf 109960357789828) (lf 10469531676) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 139651399532560) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653084887) (lf 954873083708735532) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041811574325428) (lf 1130537659237564472) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10134659219) (lf 918841536971112478) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 105564793733166) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 8265105215404137693238) (lf 14832804045) (lf 14832804045)) (node (lf 2089185) (lf 1130538762373087342) (lf 2089185) (lf 2089185))) (node (node (lf 10551960982613777399822) (lf 954862087988478004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736550504384708614) (lf 774711505353801756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 1130533257969762312) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 8560226076996030562318) (lf 3391797) (lf 3391797))) (node (node (lf 11745452171) (lf 638992) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 918828893258481708) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484301) (lf 1130522263658627092) (lf 16980484301) (lf 16980484301)) (node (lf 3211625) (lf 9002947957855609290808) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 9076770962947600744504) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 17046683664) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644899552838074382) (lf 1144008874627416108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 1071941933398343700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1138699) (lf 1376419) (lf 1138699) (lf 1138699)) (node (lf 134702859460773) (lf 139646433083408) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 9371900847131911159852) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260759) (lf 114359611818052) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 117659421818926) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 9371864829330008408128) (lf 16980353181) (lf 16980353181)) (node (lf 16980385985) (lf 7969624018563054534664) (lf 16980385985) (lf 16980385985))) (node (node (lf 14966579343) (lf 918834384642531382) (lf 14966579343) (lf 14966579343)) (node (lf 1035945575462789314) (lf 7822194192156302082076) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1107970729612066824) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 9002983963562884136974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3375485) (lf 9002947965552190685254) (lf 872488965)) (node (lf 3154468903) (lf 1144001175226662928) (lf 3154468903) (lf 3154468903)) (node (lf 7718215763) (lf 1144013272673927220) (lf 7718215763) (lf 7718215763)) (node (lf 17114718383) (lf 1130537656955863062) (lf 17114718383) (lf 17114718383))) (node (node (lf 42333143932933) (lf 1638563) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 9371765740242601426990) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 936857584546742342) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 954862087519248530) (lf 123156577386531) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091037) (lf 112162400469046) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 963882476215320652) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 8781289767206029213708) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 13423370318) (lf 1351843) (lf 1351843)) (node (lf 972891882211819656) (lf 7822338307344378200092) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449927719) (lf 1130512367516958732) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 9076897043945958047764) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 548880) (lf 9076861061328427384936) (lf 1006706695)) (node (lf 3154485265) (lf 918828887084204048) (lf 3154485265) (lf 3154485265)) (node (lf 102762974726248130400632900) (lf 139651399876734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1130538757407031332) (lf 16577896691) (lf 16577896691))) (node (node (lf 43431850270727) (lf 15033172035) (lf 43431850270727) (lf 43431850270727)) (node (lf 106115288719529) (lf 139648580960286) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 819754093462863924) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1071971070926241872) (lf 2056315) (lf 2056315))) (node (node (lf 819742003734659206) (lf 107213927071788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 1638478) (lf 12819292335) (lf 12819292335)) (node (lf 1843417) (lf 9372081013107238862932) (lf 1843417) (lf 1843417)) (node (lf 3391773) (lf 8707754992490189996044) (lf 3391773) (lf 3391773))) (node (node (lf 6641602578041397330052) (lf 116561319460942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132727140421) (lf 6641611579735509680158) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241481) (lf 1130493675953225742) (lf 15638241481) (lf 15638241481)) (node (lf 3539285) (lf 7674737337554715590692) (lf 3539285) (lf 3539285)))) (node (node (node (lf 891795199122014343) (lf 116553870237712) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 8929043885775664726162) (lf 918834384642424848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 7527055302971760164908) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 138005219033126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973581) (lf 107212853329948) (lf 1140973581) (lf 1140973581)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 109963377229878) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 1130538761970434152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164998020038606860) (lf 1008901984982138926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 17046683726) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 828747552714588168) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 936826793187655694) (lf 3211559) (lf 3211559))) (node (node (lf 127555698237604) (lf 1144052856904466556) (lf 127555698237604) (lf 127555698237604)) (node (lf 1062970472097464460) (lf 1008893184392675358) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788191944845590572) (lf 1130537656418992142) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440993) (lf 1108015258624950310) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 9003074058645175894072) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 85767141687312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412305) (lf 109962841096238) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 1130493676490096662) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 86871887822876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 9371954890327439704108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113039213249465437307715638) (lf 118755510911044) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10182836931262867980292) (lf 107213927809068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107765) (lf 100067638165556) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 9371909865326282195008) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 6789077433839769534472) (lf 3187075) (lf 3187075))) (node (node (lf 15100797085) (lf 1008906383028650038) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575395639430) (lf 6641611578635998052380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1130484879725854732) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 9076842997451894620174) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 8707836094666878156880) (lf 1409392645)) (node (lf 4228243471) (lf 100066832859152) (lf 4228243471) (lf 4228243471)) (node (lf 14295916691) (lf 1008906383364194358) (lf 14295916691) (lf 14295916691)) (node (lf 16040960233) (lf 1130504672546062372) (lf 16040960233) (lf 16040960233))) (node (node (lf 112710479093899) (lf 13691543628) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974287311026) (lf 94568603549726) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 119311374647496) (lf 109962840358958) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986913337) (lf 1130531063107223622) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832446984211) (lf 139649252352126) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 9298113888429124780108) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217))) (node (node (lf 10773348923200854310916) (lf 139651399835774) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874766045320) (lf 1144000075715428380) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040927463) (lf 1044920335097200652) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 7969822184643240591382) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543626759) (lf 13087604752) (lf 1543626759) (lf 1543626759)) (node (lf 167128854790160) (lf 819750793317302288) (lf 167128854790160) (lf 167128854790160)) (node (lf 134704738771093) (lf 1144026466813460556) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 138001997414438) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789794827) (lf 16913031292) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717040857256) (lf 12215189558) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827019) (lf 7822284277342989189172) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 1130531064315183192) (lf 2089211) (lf 2089211))) (node (node (lf 963870386419851398) (lf 1135001675037114412) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325167) (lf 16913072252) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 16844636187) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 9002983962463372509196) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113556504708) (lf 138546787237955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59929625468997) (lf 9297942726354516951070) (lf 59929625468997) (lf 59929625468997)) (node (lf 1049465172316979368) (lf 85221681168398) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490135) (lf 8707800041680603316260) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188959098322862084) (lf 123156241842192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864341) (lf 1144014369366392848) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 7896026213243641315372) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1130517868027969592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 1135014318951071772) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 7896125297933001785398) (lf 6241820701) (lf 6241820701)) (node (lf 17114783983) (lf 1108015258624950299) (lf 17114783983) (lf 17114783983))) (node (node (lf 12684861581) (lf 1144009973803499566) (lf 12684861581) (lf 12684861581)) (node (lf 11953940565911115702338) (lf 139652204838996) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925283) (lf 1130512367248523272) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7969822180245194080270) (lf 3326247) (lf 3326247))) (node (node (lf 1044936279962452104) (lf 11543085072) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028331806791) (lf 9298122870339612098590) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 85222083575828) (lf 15906726061) (lf 15906726061)) (node (lf 3539297) (lf 1107986671322300472) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 936857579513495620) (lf 1335431)) (node (lf 130303739076749) (lf 92369580179472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060496) (lf 1135002774884286510) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 69826438094895) (lf 137998776172566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 98966515908636) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7896017207143898185774) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 129752774836292) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108525670547) (lf 13423149091) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 12080234548) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 116561655005262) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 7969822176946659196936) (lf 3293443) (lf 3293443))) (node (node (lf 15033680028) (lf 105558351306816) (lf 15033680028) (lf 15033680028)) (node (lf 128107668906183) (lf 9371756723147742019612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1099008067021611172) (lf 1130493675819008012) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178821) (lf 9002839851673342902292) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 9003056057440805912656) (lf 4630814725)) (node (lf 131404458745999) (lf 11274928144) (lf 131404458745999) (lf 131404458745999)) (node (lf 8929188018558074372242) (lf 1008911880922333248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040927441) (lf 1130522264732368932) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552835717) (lf 1597518) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161174) (lf 105563719991326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761939) (lf 9298077843139431333934) (lf 761939) (lf 761939)) (node (lf 7852597337) (lf 1130537660177088582) (lf 7852597337) (lf 7852597337))) (node (node (lf 84023517546408279781031942) (lf 810742501865848876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341879) (lf 112163071557696) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 9372081008709192351820) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 828739301813977100) (lf 3375377) (lf 3375377))) (node (node (lf 95119098552453) (lf 954875276826345539) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 9371954881531346681884) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 1071941932861472780) (lf 16040911047) (lf 16040911047)) (node (lf 3539279) (lf 9002947939163911618582) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 107214061027344) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 1135002771930857488) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109332) (lf 963886879764824148) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566579) (lf 138003205521446) (lf 8389566579) (lf 8389566579))) (node (node (lf 96217938911367) (lf 92369916755996) (lf 96217938911367) (lf 96217938911367)) (node (lf 499739) (lf 1376334) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 8265096207105371308084) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 1130534362850115672) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 253979) (lf 810743601377476654) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 117661435084876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 698134917183275016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9076861010750892507148) (lf 3490079) (lf 3490079))) (node (node (lf 10847144907794593103878) (lf 1135023667417153620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 8264961087021922041886) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 1130517865209397262) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 8781713118765142343716) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110512261111943) (lf 139648916504592) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716973740197) (lf 1135012667535654928) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 864785691690139692) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513849524) (lf 1130533261190987832) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1543675923) (lf 878300893987373086) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1144014369366589494) (lf 15101305045) (lf 15101305045)) (node (lf 2089213) (lf 1099009161364930670) (lf 2089213) (lf 2089213))) (node (node (lf 1302559) (lf 918833290969448500) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044920334828765192) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 936826793187901454) (lf 3211569) (lf 3211569))) (node (node (lf 11745468587) (lf 12885426192) (lf 11745468587) (lf 11745468587)) (node (lf 61028197556295) (lf 783720904437121068) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 137998641954836) (lf 16980484325) (lf 16980484325)) (node (lf 3309923) (lf 7969930289725995352120) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1107999865461932100) (lf 1597579)) (node (lf 1062952877763674252) (lf 864777994168942608) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 98967321428020) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 1130522263792844822) (lf 17114718443) (lf 17114718443))) (node (node (lf 42333143932939) (lf 12886237248) (lf 42333143932939) (lf 42333143932939)) (node (lf 30239992635415) (lf 112160655638556) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288981) (lf 7822239238048180518958) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 134150821412932) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 117110136348821) (lf 11274928163) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 138550545711156) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 139651399532622) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 9076861008551869251592) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 112163608428611) (lf 303139) (lf 303139)) (node (lf 119311039013001) (lf 9371810766343270563868) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 1130504670935449612) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 9076734914359372414996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 9076843038133824847960) (lf 10000375941)) (node (lf 1071961176664260750) (lf 139649252048912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 116561655693396) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941713) (lf 1130533259848810532) (lf 1941713) (lf 1941713))) (node (node (lf 918828891447050372) (lf 14362001475) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543159) (lf 116558836432926) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 9371909855430677545006) (lf 778315) (lf 778315)) (node (lf 1693418338862825560) (lf 1044949473161969744) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 100615985488007) (lf 109964250415148) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 1135030259721961550) (lf 15101305049) (lf 15101305049)) (node (lf 3277077) (lf 8560117989505461846028) (lf 3277077) (lf 3277077))) (node (node (lf 125905424130181) (lf 1135019269370642508) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 109962438361118) (lf 1679437) (lf 1679437)) (node (lf 197919140266084) (lf 1130538755796418572) (lf 197919140266084) (lf 197919140266084)) (node (lf 3293523) (lf 7674674287159932289060) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 112161125400592) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 98961281417232) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 1135030262674980960) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 138004547862566) (lf 8389566517) (lf 8389566517))) (node (node (lf 95668115988618) (lf 878297595318222876) (lf 95668115988618) (lf 95668115988618)) (node (lf 1007679) (lf 17047027838) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 864791189248278582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 1130533264412213352) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 918829992434565166) (lf 1269899) (lf 1269899)) (node (lf 1597507) (lf 14227767374) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1130485978969063432) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 738668406764765198) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160357) (lf 1135030262339436640) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815690) (lf 109961766617118) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 1062934733740933134) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 114354578554918) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900812293645844612) (lf 13087506460) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916265447589) (lf 112155421147152) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 1135017068803883052) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 1130538758749208632) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 107212987547678) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 13423198254) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 9298167919530025418806) (lf 16980353237) (lf 16980353237)) (node (lf 2089153) (lf 1130538762775740532) (lf 2089153) (lf 2089153))) (node (node (lf 10671546511) (lf 963869287243235380) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 109962438344732) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1071941932593037320) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 8781587005880947834894) (lf 3424565) (lf 3424565))) (node (node (lf 15772016811) (lf 14227767312) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465414) (lf 94569274916908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 1044920335634071572) (lf 16980484269) (lf 16980484269)) (node (lf 3228009) (lf 9076734934150581715000) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p34631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75a8d6c3610b0e10f41ba44938d4218a42ba44918922133424951ab8856123a8d4c43f06e9469e01f91a582d6458a8d1c2a50ed146862be8fc4a31700ac0138f3082670d8c1be813323161e928cfc5a908de0df28cec7e10e59466e02e8080856b16e402f838c85670acc17682b4a33300e48b851978b1a173a3b4c1a123211cd63b488170e6946560d081d72327453403851918b4201540ec518f8c8e1a921c3c369070d46360d080f70532076409ac1350ed6462e4088742a313078c8c3c3a301094616031838a852b06ec0908291852a0b94148414f82ae1b2c288833d0dd641640bd414b829e00540a5467d81fa048a33bc67d0aba19da3b9c82f102a1dca8c1c65f0cc2342a8c0c08b017545fe3238674a2f704e40818293059940de0528f4a9f1b0d1c1564f859f0a40da7a8d17b1f1a3d44816517d81fa05227a6cf4d1e7a3cfc35b8f42a06f3dbc7b886b71ee53e368bd8ff89f0b3e1435e86b91f0d3e167c286bb1f193d4635d90369e9f1e2c4024f4d9ea23d3c35c8f4c9ea31af435d8f50835f067c018820d035d45ee8bd90330d723fda8bdc6bd0d6e3ff28bcc64722cd45de07e8128a2eb047c1475173811603628b8c08b017d45be36786cd0e151a9e32386788d471a8c2b286a6a2db0d04860516b81ba07e404582208f13210417087950f1145a634286811665459e2da86ef0d41459610d822303f202f28b1c08b017945860af81590179457e2168652a2bb022c06d515b835207e40115159809a45128abc29b03b1455600b8574a2a716b41bdc36306f5411682286b90d6e401a822d0150d7a41128a8c36300b20df28a7c25b05fd400635786ad20014536070872694c708ac52a4a61a29a298c32e8a60a29b197c3308a888ebb01bc3ae914b904a1ca23bcc8170ef145262df81d7228f03843fd477590461dd28a2c36306f601bc8a1c7a110461c9a882c015220945060fb8238a27f39f41358e0aa27b111c41687c5903e1f1289dc5750da2193426f4829857e2cc238dc8290e361f94299481d905a1b0438ec71d103944e627386d6a26f0d841b9513590461e82899c4cb09ba0f8238cc7190f3d44c614d8c28a25f067c0d746d98d921b62896c05d00f944a63689128a2570d842be8372a253192426f512783ee024406c512581fa0492061c3b309ca0f4a060c0c10016030a891c4fd07c144860ab833901a205f288fc66b0cca15d288ec6cb0d021b9a88dc3130bca1b72220c7eb0fda1e42095c1550a6611040b24127824e00340955119834e00f42ca828303ba0732042c0850012020a389c0070e261c4288bc5d7077944460329110a22b14d43769113906a1f8a888c369091216e41c7510f869e1bd2886c57f035d439e1b490e6a21712041c6510982fe441e0a491058036036a881c26305fd440627e83e4a1ff096c15750fd82fe43f406c5039a0723fdc7fc86b11ffd40e687f902d0d6a40e287fc6bd0d6640d287ec01b029143ee2a3819aa1b7056486d4f8f81fa05327c4d0fb1f1e3e2435e8f74a1f743ec7c286b31edd43ee35a86b11ee11bd636786f4a1d70da487550f98856137a143c27b050e0bfa87bc1f7043143d6412873c901b208c4064de39bca378c26f50f38fc21e72878c17f028e006c06c50ef904a1d72876c17f01bd43ae2418391071143a62d990d6a1cf120c1c8838ca1cb10fc5a450e381fe0bfa870c0fd21bf010c1448128907b05fc41e47638e321d8a3a0c7190e81025e0af80968fa720443e950dd8126036a86dc4df05d605d286cc3690711435e1b4838aa1ab06dc01150c5803605423a8d0c50ea1434e306823ea1a31004867c71f0ea91c9639287508daf1b2436b483d81b6006c0a347b5907a1ed2866c103028d432e07e8146a1932adc0c78a9aa18f05840ce50c5906e1f8a861c11d022e008a860c1f7047d42fe27e8452a17b16e485dc369071d42e60c88193151d42de27c841907c142d60fb85ff043d42ce21584588e671e6c40b87328f6320dc3d8473f90221cfa404c817101142c63238672a15f20943cc47c9906e1f22856c7470fc91c7e38f87b48e4b1c943f18534a15741843f247cf8fda1f3a854c71d0f99429e56390a59686063455550a38f3a1f843b050a18a060f9a84fc31921011f463cc88250fa142763cc88250ff9426e0ad815f01b5426632f830f0db5425e3bf881f105942560fb823aa12707dc30381b9043542462ac86a0a11f1c84418508d8132177c840508b8b6a1a82844c12108b5421e41a8826a0f30c3483c5085856e0bd41215083835206ac17f508183ee087a83fc3b909bd41f636683250c121b8a3c9c6c90f2541ee00580daa0f31b2427a865f0db541de5898356a0eb1e3c3a3c82b0e8d41ce0da831d043131fe184830518fd41c63c7877d90561df2837c36b06da137a1ebc3d709bd41b6084865508a941ae12d906983ee0c7417f506782aa13d40b24b13a0c21e3a3f8c2c116251e4e27a86da81c3208c3b240df81be004c07047238e461e4a387c70f0fe2155a41ec8151079419607e8022a0c710ac22a5061905620a282fc05b01b541763c6905b906e1d4282cc83f0eaf1fb43ab47378e6e20d641b8834a0af026410f5055863a086a829c5570ff6208c3f8474d906a20dc3c647218e421d32828c50f0a69413e0ab8513065e05ea29cc3b707bd14de29c84b50a6d) (ReplayFast.packedGroup 6 0x1c40018029231604cc7c9817702d64864091445b9f523f1c7de804508b648247ea445b808a3f1c7888fbd23ba16b41b1845b238e0df222dc0451f8e0dcc7888fbd1f52116c25751b18c8e1a7a257c45d0b6247741b180710e521cbc3968fc5104a1e2c3f087990f521db48ea91e50c8e0a5c0988fd305a22ab42c3819123c1116e8ee85ad06c648240388fd50e521cbc39685b1104a1e2c3f087990f521db41be91d51f8a11743238fd30b0e0dd42e68439095d0dce7e3845b1f7a16b47df805d1f520d8c02291b11f9611841b951b180b601741d18fbd1f7e3ea414c8f61164a08ac9148afe88b73f1c788804508b601847de8f61220f47742d6822b2329116e8ee8fbf008a3ea422d8fbc80db03a403646a78b4a0ff41bd45c584de1114610445b80e245341c5c29923c9020e7e686a71e220e2c0414111807601f2041c0830d4e3c447e68fc70222078c03d845b0d4e3c447e6808302223f148c485c482233f1c7df81111f52441c03d845b88b63ef2883cfbf02223ea47de845b1f9f173403e445b8b5a01640d0800b001a00e479880e71ec205fc06c8147220e089414b8fcf0f4d044602b83631f7a16b414c91e50ece1dbc412878b0f321cf43d4837d08ba11847e583a3095e01f421c8025007600e47e28f931e620dc407b80a30221020e3538f111f9a020c1c5c3690b660e6c1c5445788ae131422d471180b2484a1b9c299240d020e7e686a71e220dcc0f18fc701060e8c7e58fc50b8a01ec006803b00723e4c798843f13fe1c44500842b08a613f44fd83d123ed1c4622e845f236205322e2cfcb1f9a1a9c78881e31f8e0d8c7d4805708c23ef40d085ad06fa1e8c41287990e221cf403d8025007600e47c98f3101ee10fc0038111013e0dc2041c1e301050dce8fa8fbf1f8e0d8c90e85c515a60e8c7e58fc506e63cc27e7d1b903b50dce44488870d761ad47e98fd50b1a191c2d883730aea1e7431d85d10fc23f3c405820b07a217a22e5c4d5099e122a2e2cf311f7e0d8c7de805913f217141d185cb1f963f1435d86b51fa63f5432383730f3a1e5c3f088230eda1e848ea437380660dcc1ba83d1087245dc7e75207a40e0df2914cf8d068e489e17a8238a44b00ec03d522387a248861058aeaa43b48747e3521f807201ea90ed21d13d909460eb82510eeb1dd43b2521d9f7a16b402c81a100723efc4fc85c50746172c7e58fc50d6a1aec7ea8fd30c8e48748f281d7052e08b48b38fd0a43b191c2d6805906c61d9c3b788250f161e643d4837d06f6117424e849b0d3e280c4ff837506de1bbc37c8035077e3f4433a8f9307fa047c8b18f60a4370b9c11c4719807201f2353cfcd0d4e47d438c50c5a18a036290cc2c90329485e142844f0cf1485615482d0a42747249018075834201d2908c5d30bd1483e1428126a41b05ac05e47198e32012402380ed1f523d849008f30a41705ac0ca4719a3ba1c628fec17f01b51c6603887191f8e1ca48f388250f323f2c8fe8fc4a20f0d8c1be845d220d48261b182a5233e481e8f29203a3721e9a38cc7191faa013407480ed1ec23cc490187a110461c9c8ee9205809a01c2901c363233e3ea4900c17f22b947fe3cc88250e5201c28c9c04900e11c668ee91931f8e442c7e58fbd009601c47e2872f0e3247f28c9d1931f79469604580dca32703b479880e91ec2022c2d6804b034216c48ee8fc5232646940eb91bd844a03728d2c0ed1e620d8c3b3876f104a1e2c3cc87a906e60dd41be83bf08ba46948c791bca327012c14b919323c947f6016836101da3cc41b98375077e10fc8d28f92a2170da42d88397221547ee8ee8070a34b00fc07491a51ec147e60b5803f01791a9e7e691f50d4d47de31d8fcea3eb18ec7e785831f8947ce41287f30aad47c6394806ca2af068402580758b56455a039c073000201d28f7c361005a0dd28f5c45d239b0a5c0a646a79f9a18ec35351778c8e1b8433946a79f9a3f3c8e691e71f963ef402591eb1f7e01cc39488250f3247bc7e28361005a0dd41b991ad087e1a9c21c83d11fa63e4c7ea8f31050a0a9401f91771f511a9e1b086a6a3df012c0d087290e5a20943f087990eda07642a985ab1faa3f14353c02d06ea46b421f86a71fa60a147c951eba3ce3f2c02580730e5220943cc872d0fc21db402586b51faa47bc14b829923d612247d451ef834207648ebc5a723ad47b60ff82fea3d716cc352864723d5452e8a58798a3d73f4c7e291e9805a46b2353c02d06ea46b421c8fd30b1a1a9a8f3c5b323b30da41cb838aa39b3f1c8e68fcd23b201348ee806f0e5e1e2c3d483630e5220943cc837d08ba151c8f0d1e1095947960d085ad03b1478e3778fd0a3c310e41ba8fc4a3bf174c30d51dd805a3f128e8c1a1053207648e88764a3b708ac0eb51d98b4a475e31a8fd0a3ab0d8c0d085ad03b20df414b845d0d49474e11280e2a3a3208c3938072a39f1e9c8dc81d6a39b3f1c7de85ad03423f2c026836300e61cbc396878b0fc21ea43b691c906fa07640eb8fd508ba0a5c112822d1fa21bbc8db51cb82d600fc89251c986c616a422f837ca38f1e8441191c58e4e01c20f5c1eb15a5470e2a384aca383151c25851bfa15e1e8a8decfd3088a3e4a8ddc285025146e63f0876ca36f16d4354856b0c5946d623f847909bd46ce89a87faa3630aa47ea51af845a)) (q (ReplayFast.packedGroup 6 0x1b6e36486da86f30d8c1bc46dd8d921b72376c6cb0dd91d663ca87588e9f1e543a7473b8f2a1cea3c2c7ed0f091ebe3f687ea8f171fb43d7472f8f161cba3b8c7e10ee11c5e3f087168f4f1f843d347ad902a1eb239cc8150e711dfe40f877e8ef720ac3bd471590561c523d5c82b0f551e1e41b87868f0320dc3c047d9902220623dec8170f790966412825883eb20940fa4731904a1cc2386c8230e19155e3fc85568faf1fdc2ab47d58fea155a260c7df09811f063ec84c08f7f1f6c26047878faa13023c2c7dd09811dee3eb84c088531f0421447718f7e10a2170c78705c11c563c282e084b31dec12c41f58ee207d2003c715000d1c3638680068e2f1c5c0034f5f8b5a01641f8837a8d4f014c3534f3180ba487a409c05923c920161b491848f9b1b448af41af8b0a06ba3cec05922a51e661b591168f271474890476f80ca43aa3b5c06521cd041e0ae81068ca71b443294201835208021dec36b077905d60ac8174839f069c0e741cd834e07320e4c1a70391072e0d381ca8bbb1b4c2ee438d86d20e32133c1ab04cd10de1b68436838f069c0e3418b82b6062a371c6cd0dc51d9618a87928a9b16e48dc438f8a0641f21bac05300b23d7a09bc2f505de0aba001c0031f8e473c02c8fbc800704dc1ba80031f96120c8e04375871e0e647e58003826e000c35e86b10d6e3efc7ea8fd3091216e4154918e844703f48dd421d843a0b9c11141379f523ef400185a103423f142be8137228e464209bcfa91f7a1f341ba8f61000601548e781371f9616840d08297054a3f542dc822b03ae1dbc3c58805102615321bac055239e000c1c78fc50afa168402f876b1f2604dc7e581a10b7e1ff43fd882510461e643b281d7044a03741c7803b000615f41b0801b01163cc40198375235a10e48dd8fd28ed73f1409b8fcb000649143ce87e110061d0e2be83898b4216fa1b9c4c105c248e43ee4137871e01548e7805f00060e6415a8fd5054a1da43b588110e860e241b980f7026e05dc1ae90fa87130e3c1cc805f06d211741c447cd9f523ef402a8fd10f99491601a91a8a34305ac091801b01753f461c791cf0006468415a8fd50b3a490c7e891491f79490e1cc924180be48fe2db90d6a47b19bc38542b587320da424082b4a47705dc0cd506b868e41aa91cc7ed0f0d48de2cf85bea46b1e2c3b7523387720f928d0d1a10005473e7de91cf1f8d485e03d91e3801603723d0c5b50f4145260d0822d2291451e8a385bea39f000c2cf83631f8a15f48e791b306f9473e0d080030b3e11748e791e503ae0a5c342822d23c63f528e7cfc50006167c3b7878b100a473a8fdc14d001a01ea3e6c0031f961af47df447389821f34239510980ba442283dd07b00f546ce8d985bea3c7478c35147c390561f0a8d4c3610afa46a28fbc02d00e147d61b19216a3c344a426f8105086d473e00191c38afa16fa8bcc44522ef0d841ba41d983420762788c1a10d4e08cc8e747a18dde1a7a396c0e500dd186e2c89176871f3c4400191c3071e11743d08fc70c363ea424486b11fa9186e7de923323f6000c2d081a10e5a1f843b6876903ae468c14b822d1faa3f4435b91791fa5153600186b71fa6191c8b386a11fa21b942cd861b0a9a16fa3d0c00306c6167c02687a0a3ab05ac091438f9e2247dc9198fbd071e47543b2438f800616841b491e123ea0e3a90cc02900e1485e230837ca3eb16dc7de8fd1235f06848d751e18006018c7de92311ec1470e8fb8fcb1e22470c7c98029246647d42408fd523c201c28facf1123863e4c01491f4a3c3478439751f5a3ee3c44919807123ea1cbc8f08fd4a3eb01c42dc92191f79477623884c10f9b1f3440f87d8a38747dc7e591f523863efc8ee84811faa000c3558fd3050a0d7416951dd9f96470c7df91f71e22000c8ee8fa900ca03f40a6829705523ef47ea81a10b42012c0ec876f23c31e2c40291e0a3bb000c0248fbd23ba15942ac85b9242e3f543558fd2a3bb477490c806f01d248b47b052198006168439687e10eda48b490c523380963ef2918c5a10265470e8fb8fcb0006470c24086b31fa948be04784dea3873f2c00186b91fa6113c8e1522d80c642ea915c57d243b166c2df521982663d82909c0ed00dd481e3818adca3ef000c8fa85bd07522b4a3d0c7a106f947d600185bd03d147860018fc50afa16742df4f4f9e9e1cba8edc07123af1cbc3c588050b7d1e863d091d590461c9c8fd51c78af216fa8dcc36900ca12241c647f38c3a155c40788250fe5463602a918ca31713f422a51158a02137a883c51122293f361a98194900f209440347838416160c1e89210826b013407b81348e7b1dd412744af844a093a09ac2a508de04d48f242518342094222dc17f02910dce0888f92810720dc3c182e080073f34041800300c63d8402f8f111f7a011407480730e5a1f843b691d70265000e0418fcd1f8e0dcc0018fbd00b63d84115804500ba3ea42d681a103c60d8c004801323123f2c230837d0f461e9c41287e10f321cf43b681db052e0b3c1348fc508b63e4c1428fd3235a10f42c3803306de3cc41df920c88b703dc21f80350225000e7e68083000601847b08fbd1e2201148838fc6826706848ed40039f523f1c7de85ad1e220dcc0228009002a116c7e5846100060e9c569400386c60df43d088230e4e) (ReplayFast.packedGroup 6 0x3d5c0428825202207740f18fd9208e49847f350b9a4ba00c2412c22321720e8c934903b104a3d5c078926d03c23f6410e82051489209611190b9074600e48968fbb204642e493681e11fb200dc2c48fe72482496c3b390ef225e49940d882031f4a09a4412527385322b3a938c3e324df0f2c56a526d8446461c85c52698c8242e28d9d1b306f542e685c8fe6a4a346f489b50b9a08e49a481d90b9008a017c02d902b1f22207c92850b9a08e088c934903b073e46440888fa5217240ac02c882324a318e482550b9844649a481d839f24821dbc92890b8a4d3088c811924123863f443fd8f5724d20e648158fe707d23e44935c05b01164932934cfe7204649047e88f5700720fa47c8924380b601f2920c2232482411c2cd859f2096490c815524184460e8c7f385ad0b4e40ac920904a806300c4102912ea4cf46147ec5265806a09ac0d8525b80aa0a640ec52598b2a073292bc55921ad473601e8080a0cb0c748404a358b1e072a3d4c0370b1247ac13587358f3e1d8c0d84223a08641947ec8a3520861cd43d4902b20ca3f6411191858b12408a111c223208e3f6402e9185239a408c07e80371f4a47ac3cf8763036209ac92b807aa30b088c8238fd904d246128fac0590b5a46ba8f5c43f22ed461602e807d07423f9c81d902300b216b478880371f2206c48c2875aa39b01748e687670f463f9c02c85ad102647ac1be51cda15e408c01b9177087210fc0948fa484473f6451a82230d7a404251ac025007600e451a90228447167c35b904d2046473421c843f04463e928e6c0370afe45dc8ded0af24b5419639a9043007a419482386bd202207748dd51918afa408a8c2d135239a11741be5065807a1cd40f091ba8f53410c3d48025007a00ec01c90231fb228d67d28f57087e081451c47a98e6a410c3d48f9106d201747f3912d07360e548119047207615f42d085bf1fa21ff47ab90af0116493c9228fd91f4a069c83247a98e6a0314896839b230a411a39aca351eae00e439a902b00be1ea4823839b00f91ea63d49185a30a3f9a878c40b13f91cd67dd87a91f22410c7f3804f0b5a1cd48fa47a9946a3d5c01c805b00f628d47ab8fbb208646447f390f11fb21ea4815839b2046411c2d0924e8f530154045805b08c216b41be87a9246a46f28c8ca351eae016c38c4a35a08646447c88a3524b1498e01e807ca4b3021402d809924b208147ec90f183ba07848789010a4b301f4574803d043943c635e90469473162489790a322ed28d68c88f9100b602647dd904324b243c451c902b072a408c81d83e3079628d251cd0431f7646447c8805b24b243c41bb8461092228e2878c0f120760e541d092252056408c8238fa500ae1184019859f21e246a292ccfbb20864964078903b072a0e8481590472046015c230859f0afa46cc1be52599f763f9c92c901103ba078c7ec904724c300c4102857f0b42497e3f5925da1de496e3fe85bea4b30ae414c82b313e9464692c80e71f76410c92d902b0922464292dc099072a408c81d83e3079627ea92cc0e713f1495e0f19010a4ab017c8745253807a01ea928c45d231a3eea927c0370afe16fc3fe90af21de44dc89783bf040646628c2d0231f220fa62d0918487c70f8c26383e8a39b038492688130036473239fc5ad00b208b41f7873ea39f00d48e7524d8b5a016407091bda37a075a925c6010c85492621a864f020d491e2cf87fd0ff642bc89a912b081a0dea91cc05723e93f467e88f608f7300cc1e587b89fab14cc3bd87e48f73104c3dd87b9215e44d47ea523184b60a2a904c1ff0ae9480e2ec808d04011cce2c180890066082c0558733226d47962288128a3c30f2489551cf887e0dc28dfc34b05fd46ee02e807aa2fb01748be51b98b6e42ea8d0c7870e89467e27b84529e230144788519589ee137a8c8c4611401463e24e8a00a30b15f48bdc5bf0ff603847df515f82d6049a8a9c29d08c62cb28a4c6470f41448627c83dea23b04640834f6180663d8288dc58722ed445e84e836ea21b0764901837ca1fb097408350fb8b6246c2878d1bf06f943ae27e90e788a613541f050c98f7a1e6a3acc759098142e602f90d8871b017c1c650998a52062a844c3b9012d42161a39084a0fb0bd415b4fab85320a6c7d55001879644da7ead1370a960dea7e9c0e110253f4684e91c29f97470c2be80350ffa3f1e8579176969712745a54fc58b3e0dea7dfc05124613ef62d081d69f531e747c9d2031025034e1f8822b011216b40694f61879644aa39fc73f0f393c467af85ad0e6b08ac39f40d381a61cd40eb473f8f5248d40eb40078e7e001a1c6c5b3071920f607e917a825713a40954837a0de4782249c5b5092520ae0259194904b00fc8d048238b42452240fc5a51e21206603090f0902f018487e481580c220f2408c04724611fe602581328fef016490447f586c6467a1c5c05907151fb635590008fd7067c88647e18d92446a3efc5172239030e20580c28fbb42e486447db89fa42220b2c15502c905f60ab817c8dbf1b2436f41b3833e06ca0d8c19f0361059e0aa816682d305540b4416382aa058a1b7c36106dd0dc61b0837082f7055c0bd417982ae05e20edc1a103b5074e0d081d286fb0d8c1be41d78342075a0eac1a103a91ba636586e88dd71b2c37546e78d961b9a3cac6c92131))) (q (q (ReplayFast.packedGroup 6 0x204c0eb837d0616095c19981f30a2a0b849449047073a40ec81183eb226e45dc1e384250f090a7e821902b04463c7c0148fd900563f9c02591c510223f9c2d682231e3e012c93a42278052499a0b9c3db082a3f9c2d68a33021f00a47ec857f04463c7c0158fe7009616fc3fe87fb21de038489782471f79026e031923e8053026c1118f1f07b63f9c025810f205616dc91f90bb00523e9494d904d044e411c2bd829f07221294811903b005a47fc1118f1f005a120c7dd85a107b620440258ef51de23d8489b8f57077e0f5c3cc91d108f640440b98281024d0a7e0148fa5253641341118f1f07b63f9c025810f2056026c91f8227208e1adc821422784463c7c1cb9023208600b48ff91ac80530f6c811841504463c7c0148fe70096168494a4189805248648a591a8821f3f9c1118f1f03123e940148227021e0a0c826829f04463c7c014804b23fd043e08790470b1e07340208f5720460f6c31b927120750a7e1439022844f088c78f81891f4a00a44088fe70b5a026c113882b044a0dcc00d829e86e720447f385ad04463c7c02581891f4a00a40388727226a0df422e80e110260a5c113809b02a305fc0a84287888a446a0c4c10f208e026c7f380432506089c07e85ad04463c7c025881102fe116c865845d052e4432087c2231e3e3f9c025810f03123e9494d8281209a15ec811802d00e21ca485791770cc22b320c4c10f1fce16b41118f1f009600a403887290e4e4674070880303ae08940c48283209a15ec2df418984463c7c01490af104a026c40891e30399043e4088fe70b5a026c1118f1f00963bd47789011044e043c7d2802900e220ac3948727044a42bc0709135104a204c1be829708ba1ae4826837300360a1c0c4815086e7204414fc17f01c50a1e0058091050e0732087d29b0d72413204dc81100c2018c815810f208e089c7f3829f0136088c78f881100c6043c0048fe7009607342bb859520460ea4826802d183601c439486611f8d0a7e1118f1f0b5a012c14082831f4a4134014857b23b5026e1118f1f1022018c815810f208e0f6c7f385ad06c601847dd804b018a18347778ef308120a7c3b68813013601cc3948727226a1e741be846d08ce04bc81190af00960684016857d0e2645dc89b83b509d6100c151c71f0f7d026e4088fe700c640ac1118f1f009601847dd810f208e0a7c3b6881324fe10241118f1f0b5a0d8c02581a11dde3bcc03887290e4e42bc89a879d06fa11b4097871320460ed42be928f013644da14fc2231e3e467494542279fce3eec80882b324e5043e1ed88111fce018c81585ad00c23eec1118f1f0096043c8088637207603cc8e8410f8012163c0e58203102201847dd81cd04d20f6c7f38063205616b41118f1f00963bbc779928525420a0c7d2904d01ee18dc81d807101e60de439487270e560fb41f590f501c21de4089810f1026075c129844308760c1c14f82a3044e0dca408c2231e3e3e4407492991fce088c78f8f910e4e03849518811208d47ae01491eaa54b01040e552a38c6a0f6a950c04325054a7e17f929d8c96099a412c5770b2a2094811529b8086165414481cca533088c0398f1e8f7b15fc0184799811e1e6220ac635208d0de61118f1f250a01bc8ac87290e4e1cac2a590af226a1ef41bc841508ba11842969043095a10e48bb9022a513167c015857f23ad49f62ec82008203040421b527b8ad6156c33c50b98afe166c85c472d804e011c396504b81fa0a0409443dba0960f6c7ab82231e3e48360768072a3af475c037447b88f611d426f43dba512088c78f83db24f63e42825d04b24fa411c2cd919d10060fee8e1902287b74a241fd902b24fa411c1118f1f01164834038872701c20f6a906c223251a3c7a1edc06301ba089494943d780820da40d380630116008c0808ef51de24a5c81d915d011648340c383db07ad4a5e11180f31e3d4a562be91daa5273ef47f3528b80e24a26111927f1e3d0fee1118f1f24fe0fec81151b38b360fbc8d943fb84463c7c02691ff24fa411c2be82231e3e013404c904b0b363bbc77980710e4e44d41bd837d07ee0fec1f7928ea3fb01848fe527d84463c7c94580f32076408c016927d228a40ac026928900e112ae2a284aaa523162489b912f077e080c8b8528984463c7c94580f3207649f48a2902b009a4a24825528fa2ee44dc275842507aa1eb43df528b84463c7c945928d80963f9a945c2231e3e49fc82582231e3e01bc944c72701c23f9c8d7c5a7235d4a1e0b59180a4fb49f47c8528584463c7c012802b00523f647d2928383be163c940c281039949f61118f1f24fa49fe0169022a4fb088c78f927b81d2011c825806b1fce1c9c2d380e10ff149e603290e8a4ef162489b51458b6645128c4c5a7004e03948c450018b12400293ac0e1226a075c91c822521da3eea936c3b70bb9490612d82b0a3230a646145189846645ee0379179a29a075a8a2c393100920968bc904c81df1694026802707de03bc8a2422384464904412902b00be0e6438c4825904a16b47f3482584462094808917b2312411a8bdd19124da3f9c02d917b1f2149b6920803900fa46449208223073e40ec2df87fb1fce038402c8f1103ae3e4411291a4a4d3478c03e5265873e0212920cf570446408c9208399073e0e8c815903b208e49862cf8fd0a483) (ReplayFast.packedGroup 6 0x8b46d785cd12b93ba626584dd07ce0be40ac82f11b663ba411d8e5d045a258405488dea58b0ba417c821f02a60bc411d92c4a58f054c17482f9043e0bc411d8e61258b4b1c0af815b01c6134a730ce61258a36ca730c205041638f2269c4d3046208ac73044d389ba134c26584d91b9208b46f152bf82be056c07149459c9608ac6e743c382ba057c4a2415382a613740ae84cb02be0f0c103820b1b2a069c01183e706d2369431c88511b5226d41f892be9aa7453403749458396069c2af802287870ba417c821f02a6132c26e83e721360f0a478c32f06ad214642883cd07923682428cda907a23a1a1e1c2f902ba0bc40af815b04724b1c4288023128a23c41e1894090a3056c4a3894311e60f0e0688dcf07a2362a0a9c15d02be054c01182e905f2087c0d38e3d1b6608140ac88d909ba132c1f38941014621420a9c2e905f2087c72e8db30c1a057c0ad83691d2e3ac401985ad00b2054c71e82050b1244bc1e1875a82a739741b48eb100b216b474b80330abe057c0ad81cb02a63b740f08d7b01da01bc39383c381c204cc8e941539cba0da475880590b5a3a5c0198d5305f2054c0ac82f10afa4b4c87987a722ee44dc7b0837b06fa13ac1e184250a2a1dec3d98403018a08ac11c88df015224d2969c0590b5a057c0ad876d1f7e474e0eb91d31bbd4b46026859f23af15f48eb52cfa59e36841e486371b514b3e1e883cd0c723a1a966c6371d254b2e6db8db30af20ba417c821f02ba0bc40af8d99047608b496382071b2a069c01183691b4a4b2602c8822a58f05740af89351266008a962c2071b294b0e8ce92c182be056c03680db1b154afe84d8d8aa57b01dc0f652bb8152059a95cc5ed0bf215d295bc59108a14ad627390770db94ace36985d709bd4ac60d48238a55f106c1d752ad8276050401152ab883617f4281842b094a49fc2288539223d4aa628886cb02aa13a43bd52a78922125421584b2a54710ac2528452a5330a24120529783fa08fa2fbc36b07bd17ae2fb85eb0ae94a56333866d0ae94a4e28883b5222614ca2b2c5650ab219e2948c3af074e16cc85d528f89d2499a1dac33707694a362749267215a14ca945c40f0a1e4a262749267250b42b429a52838196103c0be87510a6d1cee39d87eea4ff17041bf83a4a4fb02d40ba527589aa133c247527382fa49c63a88532a4cf0c4405081668f331e6426f482b80c61252120c595039d08f612082ef04791f86272882b0fc147fe2fe83dea0071ac480151eb826e08ea8edc65f0cc234828e8c4e70f29464e2198106a30b0cf428f86eca28b164c0e54eef82123bba0b4c31102d2198c3a788330dbd450e14286748f131b2c34182570f121baa21bc64d086d446e3278086a1a70314869510d906a0f1a87ac4e3093e14ba862c5950b261b8a1dac51107691b7e2f284f10dbd425e27887e0a09b0ecc1ea47178e2e1f5a823c5fb0bde15d2821c3311eaf145c7ab503b86621baa815c8330829408e18786630db540460da825d05153f9e0da828a9fb3096c1474fc7899e0f927ddc51f078d3e9622a84d507c91cae187872b0db53e4641a86ec8f8f1d3c3e34f578d021baa78fc31509ea177c36e4ef58dc2086a779c1b505193bc6215848c9ddf19541474cd38cba197c669482b90621ebc2974825893a14da408c33d0dd61f3e82c817c8f7f146c1d984668f17177c10f47678c2e1bb2395d09704e91c3641c846da0c21e52233c6ed0f6a100a22dc2f50435110e276865d0db510ee28d83c6882b19743b243fba10e1b6a1f6c6c10e3a20ea1f5c7c5088d0f6e1a0823e87af1a3437543c7866e0ed634186ea82d30c2c27580a9021a05a21c6c7cf107d0de63c5883086e70ef426f429f8086071a13fc12d0cfe0ac20e4c58f039109de39c8754844701c48a1837c80631624018418993fa27c406889ea82e7163c097c03d0395043e1cd838c80db011c0364029a54600a207fc5ad03ad00a61118f1f251a00a481582231e3e03fc401919d24fe088c78f806f031205ca07fd0471fce16841fd408781fe099a014c2231e3e49fc823829f0e4e03849499047053e1c9c89a859f06e603841be8363102208941bc8297025e3f9c0d0838b0e1a404404380df021e3f6401483db1022089477a8ef1030a0ed40da827704fe49f417f43b586ba0b321bcc29f0e4e03844098fe686e7411c2cf829f0e4e44d41be845d01c220447dd8fe710263ef414b822502fe0184862429f844601c478f41f3805603b43ae87bc8313204403181891f76480440841898446464c78f410f844606b40f4802984463c7c7f3804b00523f64015818900de1ca4877810f1eae4614018410f83e6204408780632349089e2bf85be83e7088c78f83db10223f9c02580291fb200ac0c4806f0e4e038439490ef215e043c04d82251f7a075c823854b00620e5c8978f572086408c101808b23d644dc7d283bf007e02fa0c4c3db1022043c04d82231e3e00a47ec802b1fce012c94b903b228a0e448239023208606247d281f3044a3ef43b380ed215e43bc7ab803f252107ce408810f00c6088c78f80dd011605ce0768f56821f07cc14f902b02e63f9c2d6822720760e740879046844f088c78f80f303e70a7c815822702e63f9c2d682231e3e00a47ec802b00963bbc779915900de1ca439390af21de038489a912f0362)) (q (ReplayFast.packedGroup 6 0x2aa023c07300d6011c07184dd02ba0564265815f1b5e35dc75f8ead004e28e41b1804d035e0e4c1028e39034e0f841d48e931742266c4d0809d0046010c6ff91f1215e1c4c0858370872736bc6bb8ebf1d5a28e40d7804d004e01bc394873124ba45320d7c3cb1d25038e31d815280e7038c0a9862f00e6358c02380e305f20bc411d8d7f045a35c46ab84dd09960f846b583cb182217346564073808e28e4071815300e63664025855100de1c9c07091af0c5e36da039c0471472038c0a9862f004e0da40ae815f035e069c011804300e6012c03787290e4e42bc07091af1d8e3a6c70383cb239e479c76a4073835e057c0ae8369034e008c02185b31ca2392c6f783cb00e61ca485791cf23b239520d7c027035e39447258e2b0062428c80041af804e012c03787290e4e43bc07091af1c8200c474d40e3808e01ac6d78d771d7e3964749804b01da009c1e5806f0e521c9c85780e1226e152c3fc81d7035e376a023c06b0b3a35dc1c980e31b5e376c7708e59008e46222cec63d02a51546013802d1b4113660ac815b032d0f0e2d29158872718cc0a941f380864a62071c2f905e2057c0ad823b01c506be11292be80d71dd41e1815310a229140358027147206bc7418e870b3e45641f8909b1b9d06be01381af25a23a9a035c77502a60f0c4288a4500d63aec74681af835e3d82035c15307861dd44288a45147207cc318806b1c82000c2cd8fd11c6101ae42881530eea0f0c522863114720da401384dd02ba0564265815f034e008c1f0804309b23a6c6fa859b0b3a16fc2a785510af63a7c370839318fa3854024806b01ee1ca43af871298fb164c0dd81b70cea15ac305475f95aa027c548459d804e1ff440190af233a01ac1c9875e89b3009c26c87fd100642bc8ce8f6100d60e4c70d44d9a456470c2cc859d09b23bea3afce1b1ec238520f9c2050f7a07cc3af804700921de4127822507264afc6e04a45947236b45228c7d1b2a00ac6b3919d1006368491586311b6d31f6522836902ba057c0d380231b42009463e8d6780d60e4c6c84c7da33a200c8e185a11b3129166d2859f009a368401691d6947303cc0768da890a318fc0a9477582a618fc3ba8d7f0b3635ac6ab8fd11ae11dd6318815289b3120485d43c38786125c0a986bd0d6e1ac426584d91cd23a7c3ba8ea28787125c0a986bd0d6e1ac41e184cb09b2359c6c18d870eeb164430d86470dc2450c22943c382a61af442883c3215e1ff491586b10d6e125c26584d90eea114495b84530c623bec73c86470dc2450a3bac77502a5214601686b10d6e15f4394919d215e200c8bb922b08721dd63188efb0c363bda399c04d06f90f0e016857d248a45dc8d68439078648346ce43c3a41a05646c6920f1b750e4e0ae815b090605220d7c79f0e5e48320a9c153004a0ba417c821f09ba132c0d78db307ce3a5c1c98d7b007a00ec7308e3d1c060f0c3968ec3073e3b4421f8a388e5b03c41e58a4687870f0c0738a448787426c6ef4393a13606bc17482f9043e054c74b80251b661ccc71e804307263b746ef872d0e4e03847df8e5c87273a5c3998e3d241a1ca439390af01c20f0c1c98eb11cba057c0ad85ad0ff2474a1c9c58f0b660e4c1cb910b0b9e00a40ef8e5d00ea39d21c9ce031d2e056426584d91da2114c8e7843f07963b0c1c98c7d01522e8a399c0310ec24674076806f0787012c72e406b809201aa0d7c15305d20be410f84dd09960f0c39991a9041648841f3877524463f340d78e8710a24b0a0d7c3a1072a3a4c0d78e828eeb132c26e83e72352082c3ba820b1f9a4b0491f8e83259a06be2c2859f035d497604480e7015548860a983c30e660ba417c821f235213742658d6b07a20f9c91041afa4ba06ba910c15307861ccc17482f9043e48848d452c381e2291a8d4c02509ba132c6ab803d00760f9c6d08e611b2a36348d492cf1b5d4b064288aeaa353160c3f5876121de43cc3fe91e1235236a46d6839f247e48dc6d247338786054c012873325aa36949638daf0af24b0496992c30ec14b0601280431b4236349608da901e64b5a960c5b721ae0e446d691a90f3e1cbc96052d79b4236a48f0879f0e5e01ca96ac73302a6426c6c5802501d20134037872701c236642d68132a5a739848978d948e670ba417c821f258e1cca8a6d09b1bb53ba61e891368e6703b426e84cb07ce1ccc84d820b1dd2373a399c0ed008e1ccc7498e4b04563ef48a6872ca59f4b3c57552cba29601ba963c63507851cce1e88732a58b43bc3bb4fcd9ad600f47184ee987a2291a1e1c2f905e20f0c84d823e98cf139c3c1c51324e50f0e17482f9043e054c1e18ee91cc21e0c6ca8585004a05640ad912f0ebe1de495f8d8b04623f341264783899613741f382e905f2087c1e18ee91cc2057c0ad8c67035e1d7c40487790f064b1406c8dcea58b08c4073824e98cf057c0ad8e3107a2319c11880d91b893ba67308db709ba132c1f38e9b0eeb0f4457543c385d20be410f84dd09960f9c1e18e9b244636da1e1c153007a00941e1820b1dd235ac0768e4b045a169c025824f0eea075a774c3d10b06202e3c1880b21e644da1e1c03d004a355c6cc815f02b608b42d3804b03ae1db48ce80e300da362a0a9c2e905f2087c0ae82f102be054c96381a70786008c9628ee9041636dc6cc92cb0476) (q (ReplayFast.packedGroup 6 0x35ac579514389fa0f7a899c655222b0c7c8ba4e5d89e2179472e510b888a3f2a883c31d05ea09e410c50f3863a0a3414781c302da42668378574a0bb047c0ce4ed5836a079a17cc2f505ce0be476a504d85ea0b9c146504581aa008a811c4ed16d54006146828f0086072a7e6c25d00453ef613c81749a5b13c42768d2c8123024459f4f8f89fa37d422842e9862613d41748dde9df714140ba4ef78c7a0a4a779c65505253bbe0fe80229dc3035c11e4edd863e056412d8693869e1b3c34c86931dab420c90482fe9da333cc0658bd698d709241258c6a9d8f01048c04105865a0412048cb79163a0244730c24b15e520f61258c028123024459f46f3836a07a2048c0910de504161958ca2812318c40cd80d30c0217bc18e86cf0a520d4437a863f0c76024451c82a9242a44440da819d03d201dc7308697029a006c41e8105077a445430d4e61836a0c741d284851d8e1a92048c63b01a60d4429486f50bf6425473082d1036a0242763c25f0c8e1a44149811f0959398634c8e60812307a403b80dd0122022c8394ec384be0bfa75fc36907493ac6064817c9d5b19c42cb4ea38aba15643524b918a0205d2379cd6b0de62e442e385cd0b823a8a753c2ff210607ec2ba4ea38336056c29483510dea48540c582d11cc30c74367825b0d260bfc0fc81fb0eba03725c8cd6b0572190c20d8e61058a06d410e8099172139866b58c149973022c10f4cb583860872379c6350c721bbc37986f1033635ac31182b9196a0b140da821d013206747308b9184922e4265ac15b063a1b3c168825b05fe067465a8a39027e050c09c90bb197208740b880b320de456a65cc1c100f60ea265ad0ed056d2e461848ca3196a0cac27883570f1e1d1c8308a6317421b6c5c88cb90caa3a7e08f8dfe9d37189c84a4e978036053260ac2491829193632685749d27016c51c4e8d875e0e9402f90ba9d0702e40ce4e79819614740be4e758a520d4437a4e69823e05d2730c31d0a0a02e40ba8281043918ae31585749cbb029472cc40d209939560fd926c9ca305ac1f34e4b865641da720c72306ad38f631385cd0c8538e628c817c9c63416c197817c9c570c8c05c821e9c3718a49364e1586920bfa703c1b518d20a2a701c1310a3205ea6ffc31d036a31a41494df589aa0f7a6f7c31d023e02e40ba4ddf89ea499a6edc1b503ee41526eac2f50441373e0b5828a9b9306d40f74dc5863a070c6e0c1f7043536ee31086250ae936de36591069b6716848e34daf86124ad26d6c50f250536a602580709b4b01341bd48118a3e20426d0c31d1de504ce02881328ee30d9c3b8442986ce10a212cc1a504b107d60d181f49b1b0c446c64d7f8a3e35fa1ebc33707ad298e18a8a62928b017c4a24d9d806e49da07fc05901fd36662769022850f00d414346df86261b7a3fac0570fe9365682286ab0d661ac4802417383c205ca6c8c33d20b620d428f8d7f02f619fc096848e9b1b13cc95d4d8b80b607a26c3c11d02e9360e28f882720b620d40be8231230935fe19e86ea9af70c5427a874720c20594777876487af145c1eb4d7789de499a520c4f3148135c628885329ad707dc6b3c34f1ac7189c11d40898c4a4252017c50d09d214ca003c089005e001a6abc5331aa7444c3754c7d868e08e2634c2f505ca06d410d445b863a116c1464ba18612110a531c4f502cd2916296819a9483028c0b34a3986a2426224dc02d0afa167c03887290e4e42bc89a917709361cca4cdc04b1f7925161ca854a91bb00dc2c4917690a316c42e7481f80ba3e3a3fcc4810d451ef602c91b28f77451c0eb47b98afa208a3bac059103d1d8601b8589225d1d7e30080bc8ebb00648aa43c387de0f0a39ec9f3021a27a2398c04b10451cb61df912a8e2742ac36e463d8082164c10b81ca8b3b00ec09245519aa61fe22a5c03900fd13762c480370eba44ba269c51f02f9132e8649136882713d418a86dc872741741ab437589ea1b72178c15902b60652174c74f10661b720d7c7bd258a093a0a9c22d0e7a46ba085c2a51941001e003811281c716b48c640d382b2056c039c1970e120652023c851008d00c601b858900e600c2055c43f15b102762cf91c280e7428c89b406b8b363f42002c3ef07960012023d09b013a01ac0a980e3008e134c317807301561ef43b090f31ec22512055cddb04563962039ce2b04563712023c0e305e20be411c82e9013a08640ac804712662374054913312bd011e03580e301e20bc417c82390156011c26e815d0996057c1f0807301a6008a071c2f105f208e4055806b008e36946cc8d8b01d608ac1b4815d02be034c42a802281a728ac03c8a52815701ac17c82f1213608e40558d991b1603ac1f88a6281570bc417c909b04721374174809d043201ac26583e10156034c102872c81a703c4715837501a63712055ce311b9e392c10283f1045631a204ec06b008e054c26e82f902ba0bc4265815f034e00f41f0802300e6426c11c809d01e202ac269862f01c6372472583f100a61ee2071c5ad0456373c7e88dda815725844b283cb07e2373a04ecd991b160fc4115896480e70da46d28e8301e20f2c431406b9b5201ac073909b1ba901ae84d8e511b52011c17c815d05d20bc40af82391baa08ac42b8855004600f410c8003040a2902002c03308261ee43dd80050e62) (ReplayFast.packedGroup 6 0x165a756c6d11d852ede01f804105212e6e04c831726260d04048865526764bb45cd9221176e4cb401c918101761364958823f0036007c31c86350c623ab412f91670052081c00180eb1ec53ab61a0831705fe0a2c36881251d5a36ea910c2f503fa02ec01f9220a65b07945dbc341062e069c13d85950376460405d823f003e057c9968dba97372e6c6518cff0d0635325cdcb9b0d062eda976cc8d25da2e2299dc09118064cec62f5343a30202ec9a0c1fd047143e627e90f8a67f487c01c801301754cf6749807c9c73141418f8e38a677328c5c153398c8e42443395337871a11c299ac31f02364882999c66f22294cc699592a5051509fe28f833d04fd4cbe4138442a65b1b4417f427fa0b620d413f532b851616541474d1b881a346a994c349055d34b61a48d2ca64f096c88a4e1584b63852992d2ad03154c8e146859320014c861898442a63f140c2fe86e2a63b050c979531b86a6067298cc05b00f54c5e293818a9aef377c6bb531596261d92989c0911612091c579531181222bca987c5270286062a986c5b90d414c1e390883e9947328c6ef530189ae132422942558676416c7584091863a0244980850704aa17fc371425584aa06d4048831d260e1b846e0530b8a5241ba96fc5af25bd4c1e9609306a6034c040ce5305a0ea0d5a93bc03f22c9095612a930101220674283927726094c0e2e08642a5fb10343df44678a36119a97ac05b0471095698080910d9a4bf426c819d0a0e095497a52fda60a4c0497e42558dc20c74981825526130bd413d821aa6070c7410e828902e94bd628386cd063a1b8c98482f526064bd41485303863a09e49815309863a0bfc109828ca60f4c0459f5305a602305660a8c36a607085c0ba52c7863a070496353018e0a024297fc51f067a096c15792f323cf19fc09691e6a5fb0d340cd52fb862a290297cc60d23094bde3408810a5870c54833409181222cfc1ac92c2a3b30cf428f91d9230933f63408cfca5eb05ac10c4d6b867a35aa979c25b05594b0e04892c3167d4bc621584529d27017474952ef82d637fa95ac31525694b4604c92d0a5870d7496151a9862a13d48d452ed9946298a3afc75f04314b0e04892c3167d4bae0c68aa6a5d319cc14652c395b606d40f392e12586065a970c1b5063a4b84145816b25cf18ec10e52e580ba051a961cadb036a079496181e7063a056c0c692e11b420a2c8c6858d1f9e006400a8017024a19a4971c5c30ae94b8631d8c68a5bf16c437a5173a0c21d92893d12722e6087a96ec68310214b0e0da831d007600e496146e9906a1ba26f7c5011bdd4b6e17f84db012d4b662d886a0a0570c54833874f20554b5e28c833d07ae04c48ec52d586763d5a969c27905fd4b463908a62a59f1bac6bd8838a59b0c740e0811b0515485e02d9216a3f7034c8354d6b83ee08e484a80c50c1a35ac269445b8386116a8a6c05d23f53716006814c9ad741648c24d2d827e0ab2048c35301222dda678c5fb1b89024696081f7063a2b6c0da821b0bbe067483980b925760c248a6809106620d5c3c6878f106a418436e84b509e21bac3418cf081234b0456d92bb229a06740fb81b504d202446b5832b061241dc6964d6b9ad63402696c31d0436177c69686d90a02047c32a845908ae10ac2584d2d8432086c05c85df1a5a1b72963c0b30431358e1a68d62a58741cc17a828aa583092458452bf81724972734c5011cd14af627883cd0db94aee1a381f7063a06d4162821b212a18bc0f352b5a0ce1d94779c1091de53e9627e8fa4a5330c2436d52838d361bd293bc1f7064217fc3718283043509560ac825505fd320628d8c80a4cf146c3754d779aee35126eac31d1baa0a2a92ec1b50439488e300821ca44306ec1455215860e2902907c60d0cfe39d23b3c51b0ecd30be617843b18a548261978e78a3e3390442051e79afe476682c817a84ff35fc13f817aa3af13148e9c4d507cd473e0d58fcca1a7461486984d2a3531b748478a629f8f130c7e3518d8da607ec17f518987ae2fb2758c51f1d6145d602d807e9df702e477d514780b60792879c0992201426619c817ca0d3057412e9068a08b13d418a8ca302c93ef606b904486f3425c1bc8e5c9c73046c93e4dcf81920ce471c4ca3a11e1d92635c65723e525a62638174820b106c925409183362de458e8091228e25a40828c6a8f1711543c0c6550db504160ce835102b61b3c18e90830a52041417f81fb04aa1e2c73a8ca323521e02651c6471b4230523c5c63522e91e063c085fb19691e0687985750ce614048374255863a08446e74105a29a0c74082830905ea0d5c3c7906104aa086413c817509c21e2c36e42a78bba08842638fbc84ab0c24082914d04aa426473a867f06ae1e343c0825d04be0bd418e8171016602b40b58ca3054e04b451c918d0bf64622651c249194546361a8815b0d9e0c74841852920de008c73a881500c646348d4c5c122e9463635290470eba177426a848d094a19cc6ff8c14a133097c17a835102b61b3c18e90830a52187c31186310436087c0e18171213146260e1821a8f3305c405c8798a2eb3b5460a4969833625a473051598ce60a3a4b4c15b0696096c367831d21060bfc0fc819d063a096c1248c1512d217340da92bd0516455608a811b0045451e5bc824b228d453615f8b2ea28f))))) (q (q (q (ReplayFast.packedGroup 6 0x99a9abc51b019a4d5a77dc3231df5361e28083230166361a758c33b1d614da629391aaa28f0d1c8a34cd78cba335a9b3c04304314d960bf8242a6c70c2436e53618862137a9afc433020e0bdc26f513b8b7244ea9aec143056d4d6e33f86c0a6b3180471553578c2e100a13ac10904e942160629084a3cf0d1c19e851f1f1a479c1575355864a0bfa9a9c1b903cd4b8e2e492e281b3007400b80d8a6a3024c1de534f8036005406e534d89fa11626a2c6611a894d2e2ef821ca693192c33a46518ca210cc133534784c60aba9a2c3471ad509ce12b8272a6870d1c84a47cf86621f3a99dc6d104ca0bfa811d05b106a408a997c51b16c54cb618193069e6b42348478d9890830c5441c88411e6a3902992c1a703cd4c4e0fd862c88070ecc2068402a62306dc05b821ca61f0984158530786624bfe1608356a5f31e3441a8f568f131a0c3c4424183ce09040f65085825a19fc30690848f130cdc0ab851f10221e2406281f104714bb632386a0a5070d2c94152cf8b6615d2958c00901b948861a4930e8acb191c2b286a0a3db0d1c16391ed0eae20fc6bf91850cfe18348f551ed858e0cf428f84d302f603140969228a3130bd47c64f35862a3cd2120c03d048104de09b82b302fe31f28bec58f0399459e82d84d2a28f416c41a827f05ea408a886d079210e3d5a869c41b07c532066409078a11b0c34277810d02c9419e19583569ea70c5427a874720c23d4a811c33d21a5380e19a8e029ff3197c6514f63904e1e527a9ca63211a1b7279ac74720c2419c13787649e57163433a4eef801a005403d4dc5843e086c02092589a970db42284d01808200fc1454cfd9a9633f46804d4b8d061a146a5462b9ffa1aac7fc46298c5218aa0f9cd1b1b8a02fa048c1f301213b4641a903a9d874574031805b075135de00481249a9b44943b94d41851e010c1464d3f82d64cc268dc013001202fa67fc01f002202ea67cc51f067a05ea679c3210cde13fc37144d3867a134a0f9c70503e5323e09090be991b13f41f384d508b131c63b9803d0515159e2b385b5252e008a62cc1fd015e42220f9c1f3012130be198851b06ae1d341e341f386ba07ca5f9c60d17af031411e4bc18ad6158c3524bb5894a10ac85f49e3827e3e32475c1c5052107ce0f9809181222bcc1258b3e8f9f47c437641f396ee23ac0f98bd7063e096c14681a7051e44549898341031a1bfc3e7931113c618d45da8f8d037a0abc0f68dbb0d2a45f25dac3131769278e12d89e317812f5e98988eb068207cc5eb8bf304b6063404886ff0c6a1f3c6178dbb0ce6069c0f3820e985f4c442ca867103ce0c4c12d8bb497e7096c32382ae976b31645da932e97cf06a411d4bd791d64c4c0f9825b13c60d040c68bc1847a08ec0fe80da976b318413f8bc093c73e34482c06104791f3e48292ff13c507ce0f98b76841f0c7c734811f266107ce98988eb119207cc10787cf0356097c7618ada8f9f063418f86ff26260d040488af3041e2ed45ac86390c620a3c0b583e2841f4c4c1a0820f0f9d2ed6189909706f2209c6798c2f17cd1f3e18f88c901222bcc9898341051e0a3408d811502d6069c56d823b03fa008c11e805b03da18ec2e6864107c62d6405285e51a363d2a0f9c8eb031a0c7c37f88c901222bcc1899313068219540f9860d0c4a18843e78bb51cd219c43348dbb0eba457495847cf9a022f5c7689185067a147c3e74bb5958630bc63841f3a6260d040f9820f85ea08ea0f9c8eb11920244989834115b64cd4107811f022a07cc5da8bf30ae615843394bf3804607f411d4bb5a28e08f23b9c28b2656072a107c8eb063e02445798bf3051606b498983410caa0c4c11d8bb503e21b643b9820e97e7026405281750a0a2d625dad31311d60d0418f815917624cac14581a7047607f432a8091031a1bfc57983130bca2d642828175176a15d43348bf318e3209c81186da97e7191c5f980db04792fce41a823d102a016c03181ed0b9a12cc2488c7117e646245eb4c71965e30be82d8991054235025dac5c3047a07b402d915c97631b4c8f64b9b885612945c4c4fd08a10a8641a92f90d960cd40ab905b106a134c15080c5010607c411f4b838812190a4f0c13f0272008a475c19d11d60c5c98983410dfe096c26c819717120a3c1468043170618946968f8d055e05fc0a1912518fa1a7c17d857113c12e0e12d8b8297133e345c182af028645225c1cf8d02fe08f24f0c341062e420c14782ff02323bba4c8c3351cf10a8619b851f1afe0a840bd48eb9736034c18b931306821bfc5c49311132223ac31a819718e2278435191670a4e15c412f8ead051e0a340fe80430ae608d499249e193c23d1435c8f5293c31abc3558f3e9323028455348eba6222e2418b93130dfe2e6c0cb8c71047a05fc4758d3f13be278467f8c5f176a353428d8311066e1a0c37588390e8e35dc0b1829502123ef412e828e91d74c4c11e8317170630bc17a81a9209a0a3c0dd865d132223ac64686af1e6a0a9479548eb91d6323c5d84991932233e4647c1191f7932365bc8b63066e146c9674c2fa6260d0411d4b8398c22e0c61793071bbd3206413851b22192e2632a86ff171231c65bb8ca3154d2e260488c8d191e31c45c48765104e20d464083c697371bfc048931306822e6c5db93429d8718d43188dbb037a) (ReplayFast.packedGroup 6 0x3b9ca2981d70eda1e9c8a8845d28b616d4a2c545b9cb616b402c81d70eda1e9c8a88e7305f60bcc17b823b1dc61dd439f8ddd1d82037c0bf82ad1c42118414c8ecf073e326aa2cc6d10d9e1a7aa2bd109047151562ac869ea8a707847738e5b0da61b3c112822d1dc651462da862ca89f160421e83c906dd512e0f08e5b0da60bec26d82fd09a20bcc26484d7034e0da474a944b1dce44ec15a85770b2616540dc8ecf08a23b7c772843d235a0dbc01983bf079236c47609199072a08e46ee822b1961512e0f081dd06d239cc36986d105e60bdc0d3867f055e512c2ba85950d5e3b92a26c2250c59512e72d829b05f60bcc2db823b1dc608b457d543ba8765116a228e490e8639aaa22c3690da6136c36882fd09a213240d39445227615d42db944b0d663a92a25d22b28931acc77e54479dd648ac74c54458b261654a2085a128871ae47325441a38e50f635c8eeca87750eca1e943f8b3e1684727543da38e470c3188e98a87750ec75a922b1d0950eea1d809d1d3950ee2cf922b0b7e15e47268e990e7e18fc74454398d4e374c6e592c91bc91a9e89a80e11f7e398c3538e4ea86f15f42bd8ea089970f242c184cb082d50d602c87baa58b014411587ba84f3081c3b092c504a5021e13c80868f7716843dd54178662139ca0b5433893e138c6b8543186323d4aa17c0cb081e4e42a16c2bf20cd50ae016858322ed152e1cf854aa8530a5c4094fd3852e3f4a909c0272425509e015806ea84b012c03751518b5a4542405c3d10066202a0d9c037036547c68f8903a981b1444606903aa847421c81d542189ee1142a0fc4d5098e1142a0ec5211de14fa628893e89aef00546bb541b89f605d2831c4f70946418aa0cc4f50a5e42ac3b25417861235c46ab87e50fde41843919415a5321abc1ab5413903a4a62a08c49f0cba13c436484250a1a43d43f187e50f86418422386db0dae0b5c1e08786a81f13a44f4540d86a64df2a05c377080149b629b8441260d17c62f8926c8cd7180c33586e2a8130cf47ab52ff86064bfaa03c50d093a14caa02c33b1aad04de16381368937013424d4e1b83fe386a3b3c33b0ecd500e19b8c98a7eb0c1c9fa533b82ba4ceaa00cac725262ad222dc58d08b54ffe19d88f49b070cb46c14f918a223e4429953fd86620cb41958ca6a7f72e749498bb8a7f30c4c36d53f789ce13a447743118622059a9fad30502cd2fc628885130a1a2fc29c5c0c927154fce2888513144d4fc68479096a7df1d1c5318099063a087c17a8d7aa0af35ec53182f520ad42660649098a73f4ec42e74f0581d2039c0758f049e0303cc0788f009e4b004c00480ba9e1b4e7c29a4f079e0e3c340768f24a7db13942718c4897f32fe47bd4f0781ce03a478353eb89aa131c22a4c0d981a20fa9f4cd530a693e467c887e2a7cf144481d53e585da0b8c14653e38036003405f53d5834e4f529f0c5070dc54f7e1988db6a7bb2edc8b14ba589ce13a45d2511d801a097408c87729cd30c7c7344a7d885e44723e6c25f0f99299653e929314c938560ad8e14a7b717fc67953d9a34e0a2a128c22d04a14f5e3508494a7ab06a410d4d0589ca138c6824cb389ca138c6594bbda7022b4250bca1717794dc627384e313ad285e9b88a16a7a7164c30553d1976e45c29c4c31f22aa473c9c453cfa38642748954a8189ca138c5404f4b840e08147a553cd9b2a1fb481e53cb88222d129e4c58d0b1e0a329e3c4e3252509462d38250a78b0b243854d0b89ce138c68553c396da12645b953c1a1561b6a5d3c4e909ca138c5d353bf86760cdc5e45309863a4c229dec4e509c626e29ddc35d0e154ee619092950dc5355e2888d56a76f0c7c8e7828f051a069c8aa53b58a0a0f7a9d9c1590e1645bc28384dea763069c0f253af8a261c940bc53ad84b60d2c156511d84ba44722b7c5610ade182a097c593025d4eae338828c9753139c27484e517511f3633487cc9507139c2728a82a753048403d53a788a60a242284ea7863a3a9a5d9c4e709d2138c5d953a58e8e36329d1c25d05254e8615c835697170c1c18283091715473602f91cca73f1d440bd52718a2649c40bd539d893e2a8a5b4c49d093e2da28dfc6cf04b646fa9cdc50d0a654e6656782bf15a14e5e0bf81069bab0b446ea539585ea0b9c149537d8a5a06729b8c24b17752f8e27384e517c528c69b88a309f9b0c7c0ac90831f9a0bfa606c7af0a692fe607480eb1e3928c66068a3117f14dc69be9370a5d3069c0d592e8a727127c55f538385ea4e0a974c5730ac24ba283bcba1061241da9c8c513065e4e3e29a875102f94e361c9817ca7170ce43c148fd91fa23cc84b8908995b10446564a31848e28c2697c4e709ca138c697538982ea008c2628106a70f127c59d5385893a2bc2939c513065e49ca9c1c28f0c8e45669959158a7030924565537f8f5e14da9b8d37114554df6125824917ed4dee15f89f4a6f309249bbc24b15c14dd62868470a6e73dbc78b80e51e793a5e0098e96a6e309145144d4582b64dc40c54375862a1d1c8308a6306ea02649a542758caa09d266dc5950ce9335e66b8d4519b5335e32f8cd6a6df164c0e74f839f064dbc7b6537182060bfa9b7c29b1ecd0aae280845282070aac081507b80b641ea958c00b25614db6005800901b51936837864d09bd040e081936b8c9e)) (q (ReplayFast.packedGroup 6 0x1db674e86d30d9e51447524389a86e0e22393c6d10d9a074a2a8c06301b9077e2df8f4f2849074e1418cda80e3370c35481df00a235e472d804b0da60bec17986cf1d2a00b403882391bba18b407485990aa101c635481df00a235e46e18e5b009601c40e9876d233a484c6d885ab811647f20e9c04b03a63b9c2d581d9052e20520e9c6d30da21b3c2da908b0c5a0a5c0e940718d52077c7108e951b86396c0288d790da2132436784d706ba01c414182c505023b948458e0108b23b9c22282a5165501c60168e5b00961b4c17986cf05ee0b340388297056e1c9c2da80e10c5a074e11281d29b871aa40ef80511af2328672d804b1dc646bc3b6919d23ee3a5264dc35d22dd207e72d86d305f60bcc36782391bba18b478885b71d5d205e36982fb05e61b3c2db809b047218b23fbce5b00960bec179823b1dc646bc3ba876d1bba46740309213234a36c20a9c0f302a51aa602886a903d9054603080fd02a11ca636886cf0d3e1a8422e82970d4d1aa62e186a88e23152475e46a9834e163c36986d10aea173445546a79f2645421bec4850d3d0dee36986d106d24b3a15ac6d309b60bf426884c91d4a3a141b4913a8537012c10bc803233a47da013c0270af23ba20ebc04b06d21b4c36886cf034e15d42ca81d705361aa4240821685371ae477f42178da2134436784d70d42123a0ebc6d10d9e3b9c74a8ee50d5200b403884810e523b3c85791e883ab120435441d199421a04653414b9c92384c73687f71cfd04ce227867280eb1ac435e8e7e80af1b4c367944a80a3078402b807500a23aba03ac05703c2052c07081dd1ce6396c0e88e21226a1b3c02c85ad01fe204c8a891af0266089414b881708ba46dc771405180ae07840a580e103ba39cc72d81d11c421b4436781d51bba08ac028813303a601d42cc82971bb23b9a0eac1e103ba015c0a580e11ce6396c0e88e2122223ea20e8c6d30d9e015492d8299235e16640e9944d1dc5015e0a5913501c2077436982f30d9e0bdca1d87fd215e074415680570b423efc10b81d70da2134436784d71c26370c70f805b03aa38a414d8e19091a016435491af0b6a389214dc6d309b60bf426884c9034e0da42dc913b0b26165470b8e231c4e513c70e83951009075670f84d109ae19fc14d8711091e075470c822d2372389210bcfbf0b42085c7098dc3056a38a414d881303aa386411683990136389215ac6cf056a386402c80ff22a246bc112845d236e389210bc5a10da61b3c0ebc05524b6468c0eb91af1cf639fc112945080af0bdc17981dd03a20ab40a59135007a1b443678e11042e50fc727923900ae1fd472b837d06f6399c22e86a90b6a1a9c7318dcb07de016c729839f00f9085e0e88e1103ba392417b82f3055a00f426884d7042e16e4733881f1cae123c8a9481f80be0e6403e421786d21b4c36881a70aea1654a2141d183ba50ec3fe90af03a216642d08c9b287d07460a580e10da21b3c0e882171f7e075c0ec8225052e205c40f85b91bb31224354481fa26a03848d781d9052e075c1128fbf09b61b4426884c90d9e135c40f86a90b6a20646f1481f88ba0df440c8dd2902f0a5c0ee88171032373240bc14b01c201d440c8de8842f07440ee814b226a0bcc17b88171c9e0df422e881f1bb20abc10b4dd98da60bec17986cf0b6a515c316481f8d4e44246e54217903e37c472781dd029650ec3fe90af226a00f473391c91cae3a5c6ec839f1c9a394c01a8f6123c244ac6cd8e5f077e085c05f4dd9807a44b240bc1dd1c9250ec3fe90af102e1acc7334c9b85ee0bcc0ee8817055e0da401e86d30da2132426b81a70aea39342ca81bd1cca0a1c6f8881f01fa120c8f2481786d21b4c26d82fd09a213240d382b50a9a44ec72b83950b2616547268e531cbe513c73241d183ba052ca1d87fd215e038436984db0da20bf426884c90d9e069c00081d119360da42dc82b5091244ec3548595052e205c72b8e4d235a399240bcfbf03aa089440b8dd91ba246b46f34c9b83a200040ee814b28761ff485780e10da61b3c64d805928a64384876822d28a23ad2876c1d5052e2062870c2fb0da20bcc3678225047607542da82970d523a14242857d22ee3aac21c9245235a37e48708eb699370774000943b0ffa42bc17d82f3193608ec726912b1c9a393c0298dcb00ba1b440d3817f22ba036c6cd801f1b760f442c98e5e9937393c02990ed1b9507460ee814b01c2074464d94531c9e014c6e554539f7e01646e94c9b85ee0bcc64d41d183a23ea617b82f303ba326e157881483a3326c0ee814b01c200f417d82f3047207447d48fbf1bd20a6c6e64fa99b963ea4729839522593ea607589f083a30744a294c9b85ee0bcc0ee82af0002052c07086d305f61b3c7d482391936514c7df822d28963792a29c6d30d9e372c118944b1cc5326e0ea8c9b1b960e5472980eb149d3ea61b482f705e60774157814b28761ff485780e10da60bec36881a71f52075440c823b0b6e026c2ba83951c9a164c72991e11cbd512e2db862c9f53089417b82f303ba0abc40c47a78d661ac4738414b8ff61e5c0ee81e1007a0bcc17b943b1ce6396ca258eaf00b2514c33f87110fee0a6c03a82af1d9e38847d4876d0f4e454422e814b02fe37741f88ec1073e44b2a29c1e103ba1feca1d8e5b0f2e512c75785ad00b2) (q (ReplayFast.packedGroup 6 0x14426484d708721164980838902a238021fbc05107920f2c702863d1b1d0e263678c3b189e129462590fb0d0238320a8c59f02a23f446c741518afa014431e8e050792445c8e340ef804e357c6fd81510da21b3433980271bf60ddc02886d30da20bac36682f7034e382c147846b039a004401e80410aea35741d48d8f01de16bc704415180a20bac26486cd05ee135c2c985952656381470584590792312462686631839009e01384970f460fdc01384970eda009c24b84d7099211441fb864106ee014424d815108e630fc1d583890d6e167c7e58e0a88e710f421f8d850712382a0a8c3f7004e054421e84658d7a39f20a8c3f7004e125c26b84c908a219041bb8051187e0eac0a8849706ee134426b848d18ae118435e8e1287ef009c24b864106ee014426884c909ae3a541fb84511dca10f461f83ab02a21234710846118ad0fde01384970f450e2602882ce82a300f402891ba804f11941c48151004e1ae4738438b87ee1e1a013c027073e0e240a884650af6167c2df8803233a1ae473585771ad1009e0a8859f0712009c204836300a21b3436785430af6245c6228c471886139c288852f0fc61f9441a90610dd61b9c16a86dd0ba616fc63587fc82a3009c3208ee708ca3b3c74a838908e639cc02882f305ee396c0a88d79073e3efc71082ad2321054602c802d0e5216d477187751bba471407091350716204c8a88e21052e11740a844739ce63a5432a805105d6132417b84d7051e11642e28e0087130e2432084651d9e3b9436685950da219cc31f8edf19b6014494d8e950872380401a858322ee1e6c3bc82eb05ee150c8b7863906a63b8c4058db12662080c126822d1cb50e261c4857d0af2155a1c4c465004e014436392370ffa1fec40190af01c244d48ce87f7071239f46aa8ea108e636147df8e2707163992239c59f005a47bc02487331b4a44dc2128515076613ac2394389804e01440d3859525360e247528df701fe0e7c6b6804d243103fe89a80e10da61b443678919188e15d42da8e4d1d3a1e7430b80fe8713014494d85950da21b34339843922ee0e2401a92651ab91fde76c87a38b2a3e4a2bbc04d23ed119623285431935119632083771d9e167c3938ed91d223b3c232910b1bfa014426486cd09ae4a6c14084511db211ae6228c3f0cc6306a232ce911d9e014426484d7075644642288ed9059e442c6fe42cf807a085e1408eef0251009e320837708ca11ac0138ecf20960eaa013c46b08ca1904393839f004e35e43558d84804f119488485a90c82014410b8fa9050215dc2c982cf0b7e1ff43fd90af226a47bc3fa84391bd2049c711802702d6364a167c0511f52164c2bb8281005a3b7c1678e210fea1e8c85791ef226e10e41e8812702d636c2167c7271dca014414089271cb61e5c7e982ce842f119423591090e4e107c2d486410992135c22c82171dca38041438797226a1ccc22e84ac842f01342d4857d042e16fa255c091184511ae232864108d643b439385a900a21fdc7df8c2d0afa354421c86ab1b0a16fc3fd91350b521ccc22e84aa9aa330b43fb80511f7e1c9c26484d71aa23ea422c8b489aa315f42c986ab1b0a3bb473291ef213a36ca616c6410fee01447df87270b520d8c26484d71dca35e42c38645124e1e5c6168b4908b23ea42c98edf1cb6068438785d30c723b8a616c439088a37a470049278b0e0a1c8f78e01087237a23fbc4d10cfe135c1bb8495238111ae74886411d9e014426883770cfe135c24585a90d9e470c6238c410ff61a3407088131cad119632084650f4e3b3a232c63908ca1904028846b1f7e35e43fb846b9ce619fc1bb84d105e60bdc26b8e21092a0ac4237829d18591196884857d0b5210241b180510d8e1b3c8e187fd0ff642bc89a87f50d6635447098fbf1ad200b43998da5071244ac235846509d60ecc3c387e30a6244c4343863f0c72150c73b8e7b124e174c8f95131988e107c63051098c8243b66ad8e94a1c30abc898504ba2321aac76c4fbf807a0e7c8cd4fa980864a027c9c0510da21b3494d93010ce53d3e77c929b1c113c461168c0e9abf014426d84c907c218f41ef41c780a20bec17581c7039a164c10f4d5b8d661aac73587271d41155e31f8e9883b716542c985590afa0d844029257008a019402f8d5f1aca35d46be8d851ab6168440b8d810ba608cc0ed8dc31b11076e0d08645054a155c91a81da9c2301440404769834e163c1bd41d58da21b3c2dc81d48d53472c6fc4049809247da0e9cdbd2402379a038c02d23c10146354807103a639346ec943f23861ff485781d300e201446b28e4d0d521c9c73283890872200c8ce87689bd3010c8254dd99bb2395c3938e651b861aac7334dc38da21b3c6e14dd986d21b4c26d82fd09a213240d386b11cce44ec2ca86b71cc91da601682871be2010c1408127025203f4708804902d601bc0768d9a8e871b44367930c83a71d0c3fd80e100a21aa40e980710e4e361435586b71b1235d46ec829705521da46af4dd98da21b3c3fc908b1ade47d46c0474380a2074c6b6874300e1370e2dc84810d3d1db675086b71d210e262be91ee83a71aa439381d301c21fec1c4807083a71aa436886cd03a601c41c4829b009601c4401919d24261fec8d78fbf1336089474e8dd11b46022c3b691a31c2e018402b924d1d09) (ReplayFast.packedGroup 6 0x3aa43b48ec106d21b4c26d82fd09a213240d3859522761c9c76686b31cdd054636986cd27a503fe35586b71d9a370c75e40ef80b60144929409d900e4842029c33b09ce355a013c3cb1369001668989b5059d00060138d5f00a20004744809d1bee4a6c0028e950b3e50dc0778da30b7e1fec89a8053234e3742029c05307e23f12077c099000a0144000809d1bee4a6c02181c7050239ac75086b91d29027601380011d12014404e8e990c7a368c07886311d3a0fbc51b409d8212009c0008d5f00a21b3436781a7000a3a542cf85790b7e1fec04e8c45187617945fd80ef01fe0542077c05109921b3426b8595038611642358ea0813b000404e855901de3a943948e4c81df00040028e950af2167c01385bf0ff6357c02886cd0d9e03ba04ec005004e000474a85790b3e16fc3fd8d5f00a21b34367809d02a33a94077ce4d226a03841b181a110264544345868d0e1e318c2f08c4e813b00040028e950af2009c74486d30da2069c04e85750b6a39343de8e9c813b0ddc0138005074a000474a85790b3e16fc3fd85df1abe0d8c02886d10d9a24ac421891d0bc21c3c32187a1094a195c3398ea0800b00040138051034e163c0028e890da61b4448c85750b5e3a741f78c3c800b3a2436986d10b8215d431a8e9d07de248a000c0271abe014436986d1034e001404e858f042e02742c780050b06000401a8109004e01440d380ef02a210e498091770f2e1e7c89a872f240a35cc01e83a32336214470e87f51d99054636886cd0ce503be08486d30da2132426b84591d9617142228925059d02760028001006a04240138d5f00a2132426b80ef0b2a11640a8859f013a442c765409da3c2427404e41519d823b941e48445189103be0028583000200d401386d10d9a05442cf85bf1f961ff421c8445215e47840774151800a160c2ef8001006a009c6af837700a20bec1758ec1079230ec89b83a90f2e1e6c01e88090396080c9088ee3043e207c9358e5a800b000401386d10d9a001476285930c763b042cf8fcb08721114077c6731d95001600287a3000204240029301004e0ddc02880ef0b7a0e9461f843f088a3b62077c0010212001498080271abe0ddc02881510a86111461f8925074e0e9414f8472800b00040138d5f00a2001403780ef02a2150c2c38445187e249414f8edf08e6145214fc0510da61b440d3863d0b260b3c6d8415180a249ba077c59f1fa20004002806f0b3e442c2a1406f8da21b342ca8672800b000408480271abe014426484d708b201bc00284a5094630ec621840b1879001602886cf000a03bc0a88c41095231742058c5082a31b3c3408c47095231842058c5481df313c3408c4a800b165402886d30d9a03bc31e860b040605447738dbf0c5e03c40028efc82a31b4436790fb0d3e396c2da873f1dc503be3678edf21f600a2037c4390b3e3f2a000c0271abe014426486cf09ae03bc94d815108721144037800100660f2c61d891d189e0dc4252879718960384340838924c20a7a1c4c6d30da2069c2c782ce853f1b3c77386a32852396a000c06f00a203bc94d84d7099205442288439004e357c36886cf07ee126c00085df079230ec627836f094a42bc62587fd0d02027477387a10c850006028929b07ee126c21c86d30d9e0e247d482810ab2164c14f8edf040648dc3fe87fb0ffe42bc89a877922ee0dbc00091b31f8a3bac20684af0c590e26028929b0a860fdc2bb863d071115de73b86b91dbd150e0288eed0c7a36f224dc57d0b0e3b921fbc43900a24a6c24d854307ee145431e85871dd9150e02891868a2b01441fb863d1afa013401691ef01e64b2a24dc58f00a21b4c36881a7042f0f2424d406f80a203bc94d84d70992054422884390086009c6af82f7034e3b2c2c382171d82163c950917d0c764454762854307a236ac28a8d73009a00b48f7879f0e5e01bc07493dd1bad150e36986d1093730ec48e82cf8b8215d210bc0ef004e05446af8439059e3b142cf805125363b2c2c380430b7e1ff485791ef0786126c6b9415180a203bc94d80271abe0ddc36681511d96085c2a18dab0cb20ea42bb465980a24a6c76586cd0c763b141e88c4d0cba31222a1c0512536009c76585871abe1b4c17d86d105e61b340d3863d1d8a150c2c785c50cb224ac2ba85af1ca608ec764822d182d196636986d10b8215d432e89248b8b1b342bbcc3f0aaf1974622454386ee0d8c3668ec10752167c61f8917188a30ec2df86590bc2414a10bc15101de010c0288217004e357c028929b1d9639bc28a86bb1d79145616780512536010c28a91871d8114567378ec51d96161c2cf94410ffa42bc1e1849b9b5601ec00991f8878700cc77442cf80a24a6c76585870c763b0416786311d910b3e9648e5282a30144077929b02a20f241e582cf078618ec239c58f00a21b4c36881a71dda11cc2ba85af1cbe1cfc7754473923224941d1843d1da50f0e028858f0da61b440d383f70c7a35f401680f307863bac2d7884f0ae90fde6ac8db5005a18bc07983c31b710b3e1e583c900a24a6c167838900a24a6c31e8e77287a3b7a1c4cd9f1b7a1ae46d842cf80a24a6c01383770d9a3ea414085931dda11ac16783a882a301440138d5f15a903be0138d5f00a237ec1fb815101de312402886cd189a1c9c32e8e0a82a3009c6fd83f71abe)))) (q (q (ReplayFast.packedGroup 6 0x1da4002804901fe15e40388e4d009601b4411822500ae3a72038c04900020014035876901fe01c485787fd1b663764a2240ff9d2a396c0168583079203cc0e59136800301ac3b480050092000474c8edf005a15f472f80518b4203cc0ef400181fe01ac3b48369000a01242048d5f00a21b440d3863d02a2411c2db8001079636c46dc8d9b0afa1cc2000c1a700d6164c3b48001042e3a5207fc06b009210246af805105f60bcc07f81c70c1a08ec726822d182103fe07f806b0ed20da400280490812357c36881a7005a072476f8151208e0a7c2cc85b71cb63b8c11681da83930014016806900d61da4024840901fe0ebc6af80510d9e15f48958797215e03843fe8c4f0392487411941c980d6001472f85a10096076414b868303aa00a207fc0490812357c0288c3a80d7001403480490812357c00080511d0a01ac1d480ff1d6618f46d383cb187503fe0008e8500d60124204800500d20ea46af805101df0f2461d406b800a0004742802d009218ec7598583079244dc3cd880900d6080c90880818c6a3ad2035c0011d0a012431d8eb3079200140168583226e1e5c070858f06c2014436986d1034e072451a80110aea16c40eb8eb91c9e3adc8ab82831cd9001602484091abe000436986d1034e01ac2c787691d0a35bc31d8eb3079218d475a800501de01fa035c00100d635bc0008e851d5e00f40288e4f07d24c646e9407f87ea374a035c04900a201fc07f80811afa35b431e823300d63562119c3690092014436986d1034e18f42c985750b3216dc7e88db8838f0da436986d1034e3a6474e85930b6e15d2040c08106d201242048d5f0da2069c3d181c70d6e1ac47768eff02a216e482341c786d21b4c26d82fd09a213240d38ed31db2164c355913b1db5020602f803d00a2020207fc07f06d201242048d5f00a21b4c17d86d105e6069c76f8e950c7a164c6d885750796396c2db8ee3047608b4580407f80a201fc01e805f00f502061cc808080ff01fc1b486d30da2069c6bc8d810b6e15d42ca8d850d561adc6c48dc31ae901fe2ef860d1706012600080ff0092071c03f8eaf050235e203fc7691ade0e8431b807f1d69071e02480ff0002071c3208eae83af16642d785b11d6a3ae472785d30c8a068438741d39cda0bcc17b85b11d72438472741c78ed20124650863901fd01be40485e6809303fc03780490c723a72024c06f01fe012400081c7050218e46c0404980de03fc0248001038f18e475a404980de03fc0e3857900a2012439381d31df21b347318db30d6e1ff476b90af0722155ca1541d38da61b3c2db862d044a3764036c04b0f75012603780ff00920e4440b83910b7a014417982f71cf601b43b582ad1c4a398c614829d03ad01b62dc944880930da403780ff0da61b440d380490b3215d42ca806d1ce21ae43fb406d8d6e1192024c1c70af246f40e385790b7e200c8ce80490c723b5a024c1c70af20f0c01691e9248a01246d4806d23ee08cc02281d31c4d08ce028929b1be101fe01e860d00a20bec26882f322ea01fc7278dd3048601741198caf14a6062c0658bca80df03fc037824d050300f402f83951c21093607f859b038e15e41268d6d0b7e1fec0708e4d045a266a126c28124561ffc3bc87fb101a1ff485780ff00de166c0e385d30af2014417d82f309921b3436784d706de50ac7e582871aba187494d824d23be0ad41c88450849b316c61f85e5083e09341a9870a850348ac3fd880d0ffa42bc07f806f0b36071c2e9805105f60bcc140828723be187415a83911aea491421e8d5d25363612143c22d1ac90a0691587ff0ef21fec40687fd215e0d8407f859b038e174c2bc800100a21b1c36686cf005a44ac1e083cf050203a4143892d23be18643879131045a143c20084271a9e0a8a143c6cf0d9a014407f81c724561ffc3bc87fd215e00b4895828101d20f3c1e087fb06c2166c2e9857900020a1c17d82f3059f30f415ac60d0c2e08ec60742878d9a107c15a851b08020a1c38f8c5f0fd214d215ac80d0d8e247c30e8c530e1e08b42888535084e1f946a7877a850f146c20087b30e3e41843f48d990a6a12aa140ca3d147e179451b8617049d01be0e3860d0af20004742880b1b4e48ac3fe87fb100642bc8ce82811ade50ac21c80491c3201bc75b82870d510a060008e85038e15e402882810a963aac15a9245253637e215ace851d6e0a1c9128df88503016ca1c41c78002071c31f8eb28397452ca1241c780a21b4c36881a706d21da40e38e951dbe18f42c98db10aea00cc72d85990b6e3b8c11681db039635e20edc0ed009645ea0e3c639038d072e1ca91cc838f0a040e3805103963bac31e812f02a236e46c0841b01da28ca0e5c05124561ff440190af233a0ad40e5802d006635f44a28db483970ad402882cf039615642ca8eed235a3b4c1c8876b03b6012471142cf807a01046be920d1b690ad6028914502a2009439642818002069c74c8593042f356c15a41c786d21b4c26d82fd09a213240d381c7288e48ac2c9913b288a3bf439386ab1df1071e3fd80e10ffa42bc1b480510da6136c17e84d10992069c0e38eeb0c7a164c6dc913b0066398c77e91a31c4a1dbc76b9245235a3d3a0e3c7fb01c2014417d82eb0c7e087c72f8945045a266c6be40ff80023aa43b48ec1038e03fc76541c78002) (ReplayFast.packedGroup 6 0x7c05f80010d9a14ec29f80031d1208346d5453f8816103c431453b93a226d42f2894687ef0bec32c41df83be14fc38381df0a8a155c0c8819303be006400f853b01b60fdc83785f700fe015c76483fd1bad01fe2ab83691d6a01fc75446b98002086231ec91d1256179448745578aae1786464854703bd155e35e852d09b21c9c38885110c721ae4067860d0c6a18c4382835d0b8a36dc29a82d5067a0cec19b87e30fca20d483086e70cfe1cb431e818d0bc2155c48488f90f2a41ac47b463d8b8a004400f80bd213e40e424b863d00b21b7447285e511b51cb6288872d12da063402c88de8aaf17142ab46bd91461c9c38886b90c1a1af4459472da30a4ffc37645578aae14d2395c9a708162682393c6b9042d1c5e0948174826704cc1454715831a036a388c0cf11a91bc628789d28d8f0da41b6889d1182149c0a184948d7b13949ef463d8b8a26fc4f388ef12a2144431e46b986d61ae431c863127691ae61f8863906bd1aa62be803724a118f631e852e8d17243c48e87e112551966000821a8c33127c29b45e18b8a063429885570a6a174e28885131215155e3f187e5106a418447e918505fa279a298c00105f60bac10d45158a02352a12cc0cb13a1034629887ad0fd1033e37b861902b2174c36780cf0a0a161c2ab852501a2139c48489d113ba21d4197849d1b59034630c80cf02b214142ab86cf0b0e14941e082590ba6007c00c80db0a2a50bc436849d24e6034417088568a2b174c479824b10950b86313823c819f033c45942598ba618644e888ff139a0cbc12c9406819f171406788b684b30c243f287ef20c21c8c5d092990f2a50b41ab89c70caa25ec4c582b9264d093e1a78514819f18640ac86cf0cb241bc37881590aae102c28785d30a6a1f8c82d80cf12124e443c980c5047a25b2067c50f081614d43f2906107660db4364830917424a6436e8795212e195432b85e1019e240447b81f5823e1162067c50f0a6a1fbc391942d0fc6416c3d78157065e50bc9c8817b0f261e1c06780fb049e1ddc12c81f505c1196630c85010816143c2e985350fca41844678ba11179110622083568c7b4e943f24637881614d230cc6f707e117de473805913a1179e23687e48ba71bfc45145c589ce13944df45af819a100a2c9c7510a61161e0ac850520dd15de22781748aaf1b3c985435f8a060d7a2a5d08d0f8e112a1e0c36b0c020f022a1c2c10cbe0c243ca872b10660b6c72045158c4e08fa27fc5ff1b8112fe58988f089370cc424d42ab86da0aaa257c32702e9111618b844489570db433784ff08b1126e18192f9260d11ce36681590a0e41ba235cc691b41119683a8164888b096c161828e884f096c161833f0559107e20587e087ef05641f8c87f00b2233a1e8c9d700b223a21e7c3311aad0f16096867f09210f0e42588650f26215a1e0c50501720f9a1d0c7e520c236621c4c4110a690dc6889852e83bf077c455435f86d647fa0f0c1e103990bf64e1909712a90a8e0008e3f1dbe3bac85c8db4853f26b402c88e2852f421c5d042818a421232119c3412281083610683d1128507669bf8830828f06340a341cb8a260cd478641c783b24b0a0d2c25b063a3f9a0d1d3f11b19068600c801100f9027e0d181a50e29016604f88c90a8e072c2a080590e220a041194059834201640e388bc850f032c26942818a923aea119c53d20dd077e1b480190022107c1d383a503ab173403d41a19156068425481d48343232404fc1cb09ea0a1c04f88b311561f943a3906114c6104c04c85df21a5027e02c809f0fca1d1c8308a6307a2104a04fc1cb09ea0a1a02cc1cb04660c5427a836b11920a0402c8a630e961d1c3a787ad0fca20cc29a8413097e143c2ef83d31166450c22189c680b3026414081cb0daa157c1b5857100b2027c4da91230ce6077c4e3409f839608cc46482810132016427a850f0a6a1f948308297082501660e58233119213d414381cb0466232404f80a701460a0427a81550d921f8c3f2874720c24b0c3b284130b02195c1e285e110ca0da480b835f0a1e1e1c07c8fdf034201642d6871685030a040e58233119213d453187470fca0a1e14385348503072c11988c90c7e22ac18a84f501320a0420d886310ca143c29a87e30fca20d43a3906125861d9422181090caa21a422b8497094a21b414f87e110a50a7e83084f50f2a21640b0906510ae4b5443c86ff03390a0605188ab083622ca119c5491d123a1c15141df8cba40720e5c8ab039608cc17e81df053e1f9417e854705010a7e25388c883bf077c0e5c1cb081241842098747053e298a0e5c7e503960bf424b84f511920a1c299428185fa125c27a88c9050214ca0e5c409039622ca17ec40906d20e942e68888856b0cc41ab41cb89f2072a151c53d0a8241ba14fc099052f177c1f188b2850f143c45b42818a1e14344e6424d893a2302121c49f117908ce18a874720c24af453142179166077e20588b683b7103c4d341d9a11e104a0eac36d09ee075422981d78caa042482241d586da50820e5c36b0bee0f842ef81c9813246a20e3c43d087e41120a9c41b1d7d054601c83ae80630f2c01840ff806e45da03ac37f091501c63d380751db501b675a8efd08be3b5a035c5471935015e1f883ef1bc9012668c8d1f19ce4b5c5ef40058096054a000c00100d6)) (q (ReplayFast.packedGroup 6 0x8ec75a821b1d6608b41038bf68103000471a81e31ade00ac025863b1d661614103912f0eb603848d780808553134426b838b078a0aa4035848c878b1b4436785b10d3d0f0e01b90af21de03fc33181b08783017c38c41af81ce06ba1bec6d105e61b3c17b82af055a16c41be413380021b4417586cd05ee16340998f2a87171b4436792d8871300ec896436d85e60bdc33f90e086d7103c82843698022087c10d808b21a90d7e17a82e7051506be10281ae85fb2b44155c2c115990a7e323934684b31d9c82c8792849b0c0c93642438572451a10bc3072859076e340903a819f145c365842509c614bc3f188350f921bac373847105ba0e2a008c5e106d621fc0088497019e145412140cf8022125c0678243023e0aaa067c0110abe15c4126867503b611cc28585270a4a0964008849706d2235444c8885060623c414f878c80230044451836b10fe1c444249417042e033ca198d710a6e275c9de840906bd033e28887e320b620d481d83b5019e221414388b6842f505c467884905fa076c1b685370812103c10b436d8662155c3f187ef106a1c8c1da835704960924181893912b24d0c4b9421792f60c0c936835f042d0dae2968011218d0bf608f84aa853f416c41a904f078a40ea12cc0111145077e18382b483b7004445182c11131016619f805883ab0b0c87f40cf8aae19fc73a88d50d021b1a00fc3412129006624f929280231c141f8870503aa077c46480cf00220f040c685d303b61f8c82d88350022155c00c801f01b645b41e1825913a625c43c9890a84b3096447f8eb112c90966143876711e9076e10b853483ab00440ef88c90b8a0f049fb41a18a220e2205fc371076900460ef88c90022223c43f8849251622da02cc2c32481004638281df1192033c008937100b210240c680bf0fca418414f841b11fa076c9b882430342075417e825910e907560ea885285fb0c4c84b844313710a7e49f89ad264226a205fc5350c32144c48040278cba4fe2008c29f0e0a0564013850120de004400f80bf031a39a40ef88c900b2033c2af857106da108429584a50cea114214fc18d00b210240ef88c9019e1c141b584970a6e1f94830829f10a60bf443a429f853e223a1b5c7050a02157c2b8836d08a2114c08f8674853f14dc3f2906105fa279c484829f13a10bf6280836b06da139c18993f90dba19542ef8e5108b109e627393f8841b0d740f741d58196251a0a9d11321e901fe0648c6680b3223c03f81df11920dac02c83e107c6448c27085050a06177c06781db07a2127c0ea853280b3016413c81df1192033c03f870506d6004400f80bb276a177c0138587041a142c24b81530abe00642b8801f0a4e036c25282fd0ce627644f389d31216197420780cb1f0109e61b4801904f20e9217ec15305fa15144e842fd881e14dc3f187e520b64184143890909ce0c4c36e429f867a36b2106c18d0a5507563f2906103aa233a0edc5110de1075636e84130626236a0a9c8530a8a21d202cc1df1192033c03f870506d624fc4d889ad0a22139c189885d00b2238c9da85df0dba20c43d784e703b614d203fc1df119201fc39581d502a601fc10641538c76054a106c9a1127e004400f80bf206e21720eac07f0e0a169203fc1df1192033c03f83690e0a07541d383a9092e173410641d5802200640ea8152841b1a2c288893083431e0c299833d0fca279c83082fc82a7155c2b6855f0c861c14305407f83be085c464402783be23240d08027042e15b4366855f0c16083476240278aae077c46481a1004e0bcc264836b07be0f840a986cf13621b344d389ad09ce177c49f83130dba209c41a876712ba0bec03f823e82a70da400c815304f30e9c2e6921e8343006400f81a101ba0bec2ab82f30475068617d82f30aae08fc3208409004e1b34367863f0cb21af40d081530a7609e42f2829f048e25b22f2c955128624d41d982a38676185c0668466853f1794123896084f3218c43a85e510a5068649f895d048e217202bc0011c6e38cc21e8e44804f068402b80270d9a006400f841b01b6063414f41a1804e15b4366855f0c1609e4151864106ba17dc1cf81a08bef000436681ef0c7916964d0893f0bca26b2151c6410aae0a8a13cc011003e02fa02bc1df11921b3402b85c50ada157c3058557004e102424b800105f60bcc36783530cb2190411f86bd0a76143c29787e30f621c4c2d283fd1b8e37442fb82070e0e09e2389c0010d9e155c74e8e431dc6167c10382790d521c1e4aa935712691af62ab82fb05e608fc7758de107fa08c44b2465986d21af202bc3690cb2015c6e946bd9d660da40008e351ba6155c75a82fb05e608fc103823112691966013805706da155c1b584d10992378c2d28dd1077e17de0008dc70c821aa46ee40578aae009c17d82f3083608fc4d3885d019a2572013c49709921b3436781df1192155c1b4836b004e0f7c2ef80571d923aa42fb8dd707fa274c4e889470a22139c18987130a5d17de013807f89920dac1f08019003e01fa02bc4c906d6009c1f08019003e17dc02b807f8e2a33fa02bc55700ae01fa2fbc6cd09920dac01383df0bbe125c36781df1192274c4e889470a22151627383130a7f1c6c36e40278aae0da436681df119215b42af8011003e182c05f820d1d663bac74c8ec51b6a0fbc013420d8022) (q (ReplayFast.packedGroup 6 0x4752015c02b009216f400081eb0056000402485bd03ce021202bc2bb20cd012e26486cd09ae114c33b4049809600ac00086d305f6136c36882eb09921b3402480571e56190431d821b00d6306c1ef806d000639bc1368eca80db01b43668c4517f6197c1038eec80db000471980ef1c7d01ae00893b125c5015e00880010da61b4417582f7051a4f24099805706f615d42d885c307a2074a02bc569273d014600080511c5e39141378dec80a344fc13682711be501260258011009200ac028805705ee0bcc15783c5028616c436982fb0da21b3c31a823b114e15d42e4806c80af0e2c02e84d109ae44b4006800f029a122c040808480a3017400082eb09921b3436782f709ae151c099870b09660a3422c803b01fa19f41be8146809300ac26882f305ee135c02491c1055a0e2c92a8494809300ac17982f700920ab41c5404989ae1344247810f05f60bac000802b00a20864024805b00fa00ec32084d70992114c26884db21b6000417b82eb05160bcc15886cd07c201ac0a580571f5638b202bc05705320a74733406b99862e646368ce519d205a467540579c3e37ac3d48e1680930bcc268818b09ae123c17b802b05620bec17982390d9e01b42e4801105f60bcc11c86d30da21b3c02485c30aea26bc4ad825911f5014626882f305ee135c01c807d00be017402d82ad03160144246838b00ae05ac039405785e613440c582f7055a000402b806b1c26383c1358dea80d7000403580e122a637f41358e3681c30004723826b1c1901ae17d82f3047239fc6e68e711c92118c115810a80af000417b82eb05160bcc15680571cfe39c47248e1308c60a94664405780ae2c3c55981311635015e70f86b51c51014626891c10a8e0e2c953404b805600040f38085000207bc739804b1cb601441b68ee6809700040f78eaf1ce60bec1798e5b06da3b9c39485b50095014636882f30d9e0bdc2a685b9055a1a82025c23b1e223b8a015c02b06ba15248b74031800200c40708e3e8063081c1028db48057015c000802b1c763b0474a8031040601446bc80f309ba012c72d405185f60bac0008219040638ec2c480371cb644bc3ad805107823aba028d1351ebe49ac6ee403180ae00ac74a80011c76162401b81e30da61b4426486cd09ae01ac76780310c160efc6ce879f0ec606c413486751dca114421e82690da21b3433d8d210cbe3b92018c0571d9e000471d8589006e132436684d70b224adc77291ad0f3e1d8c8ed81b08057078c00086d30d9a00ac0018e89006e16243188ec90b3600c491586a90ffa0efc85790ef0c1603fc0d885910872476c76540318002000c744803704061fac87787fd245500ae0f1802b00a218c401882a9007201f4731805b07d23792018c0310b3600040cf8e4500d61adc71b419f80021b4436685910ce619d421c82851f9637b2018c59b0afa1b4c17d82f30d9a00c43548227077e1ff43fd90ef0ec2080c3058591059e493c11f819f1bce03ac1188a52833f00dc87781b1215e03fc0cf83610d9a1b3c1e1865b1a463474307870e859f15f401b90ef036242bc07f86611b790aa60008e43006236e2028c05703c600ac00082fb05e61b3c0f48051188e18c41678e6280a315f400082fb05e618c411d8c0f045a390c6c0803700a100ae0008e330afe0aa41028da31c9a0dbc6b6802b00a10dbe72680011c6615fc01c92c524863742154c0011c6615fc1548d6d0056014472642a985f60bac00082a9043238cc2bf80390c623a7472687bd1d0a017c03e42a985f60bcc3188e9d1c9a08ec1168c6483c7015c00082fb09b60bac264821b07be078c7448e331d2a3a642c2820718f22fec1e68da303d2466472692c51ba1078e26484db07be015c00081e306de165c21283f108e60aa4001447380220fc400086d30da20f24154899d0c8639142ba85b50d56391a1f8c00105f60bac10d83f0884b004426484db07be000417d82eb04361b4c36885990aea109471d8ec1040e0f244a044258b42394c1e4899c86df015c0f184c909b60f7c00082fb05d6086c212836f0b42394c1e48c79040e38b2212c00105f60bac10d805707e338ec7608207079231e21b7c58300020aa400183c900021b342df92510ffa00d48578ded06de0a1421c86768553160c01b820724bd078e00086cd1c7e3b7c01b858903c60aa48e187fd215e43bc07f81b1087209a433b41e39dbe3bb40f182a98b42397a0f1c0011c7e162401b91c30ffa42bc87780ff0cc206c2070c20b1b2d01b65df8c47181e096461e405780da18d432085b300d6078c31d919705f60bcc11d800105d6086c0708bfb00ae081c7888e5e80af135c2648451000238b402b822d1961038600082fb05d6086c0708bfa83c7000417d82eb05e6078c31d823b04360aa4070893d01010aa615480010006394c1f88ec4855300041548d651ac235f41f8c22d040e24cc04042a9800203cc1548e5f1c7e08b42d3804b22f2509a154c081000224f44ad8207045a38b2040c5c906f501b60358635055202041e882fb05e608ec00884d709a2122c36986d10d9e170c2e48575135626bc4d1895b0c2e01b21e8c4d709a2122c00082fb05d60bcc31a863b0c8208ec10d83d11ca6395c7338e6307de117c68c43d197f63c44070c0011c86081c775408180020bec17582f31c6a393c04086350c76) (ReplayFast.packedGroup 6 0x4e84992422d849221c4426830909e2173436e932510660ae47204047882236dc11682310c7e3d9a018c88b0352005c0d38031063208cc10c915d031a15b2018c89f111606a40d3839305720d541f8803110f60c8c9ea82190bbe026405c85a71196011c413882f20b620d43d68845115e23442788e590baa152444043f18726003c0d481a7003a05841f8831d0ebe41521c9c1a709fe0e4c0b08353004300840ce4393835221ec19193d5072600c443d832327aa06a40d382190172169c2ef834d110218f418488ca806300c4422463d91e218f43c789c113ca418427893628a930d342a48920808f06ac0d386d926c61954278828d008d18f631e88f08c8f144494245a78352359a27fc32509fd00c601883250bfe4f522d0c30d148112be18184ae8a970cc4196896e87e30b0444a435b8356069c18e828a804300841ad888682930d2498e4021829221ec2b0800f004215cc1f886750246418c2a588ca87e321ec0a482b9060e0fc44658881065e23c483b85e10f1e22e432a85a087e321ec15c83f08aaf050c9b443f191962114125888b063a0fc42ab88d08b4b19542d244ef89de0f122d0c7470b4d052637e81488a9716842a590448ad30a340eb828a87e30cc418381ab034e13d42f08ef30789052643d86470ae615a434f83f10572052415943f191a20cc432c83f113b519664688331060e06ac0d384f50cb217841e286550cbe04244bf8293063a252c125886a8cb30cc41f8464790f60c1c0d581a70cb227944c986470656085c2f0878f0caa197c3a3898325860424149831d12a6377c43b4659866219640ef878d106a3d5c4c6843b1391196615c82bf06b62452323c2bf132518f63c68629a0b620d42ea46198576182e1848e4b0db517de3c7942c897f0c2416084bf0f2917c685594068bd7177c9b145e589ce4a622f0d31506ad155e0ad85568bab134c5f991848ba7127c1b645c589ce14ca2d3d2c30b4b04248314587806221122b8c32b20ed15be18f941a806300c4125888a8aaf1b3c1a89082806300c444f454b8ae222e2257c74d260d0d6e99285cd114d0bae28384ae85d318d411e40719f86081c807403186b200c2023c65f12ed00c61ad804700e20bac2ab85610ae61b3433a800f003a00ac2a580bb0062177c2b782e9083623842c38ecb01e236f22a5c04700e21b342a582eb00e215842b980470d9a19d40d38e45040a081c1ae8dbd1dda05ac31d8051264a244a1adc35b008d155e015835d0aae21321adc6cd11950bae3848071008e1b34486894f0d9e254c0158937129a139c28885cd0f2a4c9441382c7106a0f1c49d407180e2011c17586cd0356069c1ad82c9051a0a2c974863b0caa042408f85a50062253c82288d886b7011c17586cd06ba169a038c04705d61b341ad85a7058601c22d3c9290356069c146828b25d21954084811f208a235a1adc2c9264901c6367892f05d61b342b485730356069c35089150d060d74773828d05164ba42278070808f0d6c0d4801703560bfc0ac80470b4b003c00e80ba8b43197c32e897c8b0f197c47645859f8208147a0457f9f9e4c922bac9810cbe277a2b8c895021a21ea2b6c319001e06a40d3801d0ebe4f520a4c017004206ac0a493290299157e3c781de8aaf1734992454d89ce501a2a5c8950cbe232a18dc159063515260d493250c5e08ea18dc33f0636420a2a2c6270de914fe2d9922c8a773c147808f0b01da3c8a295c6af0d6a41021fbc0d307ee0d040fb831721063ab42649055038606c411d4515a8621f92279ca690816299a264c34103ee0e4a1fbc31706820fdc384831705ee000414582fb06821324035823889930c5c17b80010516042414686d10d9a132408d803b024219cc9e4859103de14aa264c31705ee00041458109051a1b4436684c9022a046433993c90b2200c40f3851489930d0418b82f700020a3417d86d10d9a13243398e69032e14bc318803109e514be11f8be7045513261a0831705ee0004145828d05f6136c26493c90ce21644092803107ce063429792f503ce01ea297c00105f61b3c0f78a29180e2ff46008c031776144420890f520461f8a295c0310a2b3014600902b16f913ce00086d1036218d40f3890c87ef0bec1fb83938c6208ea0bdc39302f5138627b90b70952135422944dd89e6028c9fa44d18c1238aa255c1ff0be1124e2c690b088e70a1c3a8836a88cb14341b6443d886604ec24744258d2e1a4407743f19eae1d340ef43d18a26426208ec3270a0e047493e43cd8a22138c38d8d98878b0c1c23281de87873b443a243c18e8e4184961906d0db50e2e32f82c128250856277810d0a95084e109821505fd0df62d8864f01dd0dee1dc80dc825f04bc1f1436f80c643621b6c4e30a65001e961800714c50be605a83e0811f175404783bc802300449db42f380223a9a167c01127710abe00891ce855300449c4427180223f32137c01122a909b600889e084d70044314422b80223ef2113c01105f1078e008869283c3004476e41d38022411a0d8c0111b75067e00892ac82d300442f5414b80224aaa0a3c011257104ce008929482630044861410f8022124a085c01122b503fe008911e81df00442ba40238022008a070d0d70ac60ef2040c03d03c101ce27385111aae14cc16a93c080db139c288853e80d700fc943404981fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c43ca42df86ce0d9400b82dd05be3f52068c36106ca139420880d107a51c3e271843908e20d841b3836506da12b43f18e8f1d161e1a25bc70f05ba12da387c6cb06ce0d8c1b285170d024772223c36106ce111a386c3f509a51c1e96184f523411c0610b889a8b4b41843a392c30b4a1d92238c471115110f6290843c82fb241c0be89ce8df316e4402417d819605f237ac55b077911c6381847111991af60a1869b26d115d619884b7117d08563308214896f0d9c1b185170d024cdc7ab447188e212da0e4c5750caa3e3ca0f85df0392448a238c4711106063c43e84f50d7a146c45a46f1857e41da35ec6bd02aa0cc418486c906ce0d943c3877b0f1a209c41c83570db61b66357903a8d8f195436e85df1f1d1af6450819108e2220a0bec36306ca1474868817c8a7314e407744718e0611c235bc36306ca103420046ab823e418a28cc30911e111c628c86fd119a11c4355832f0612234c42386b720b61d5c3c6883f11e21ad481d46ab8d56228438088d28d570cf428f88a10d92055c1b38365032621f442388b509ea1d6473c45198a3a22d2238c471117e233438488a109da146445d44ed86c20d9c32e84ed227a2e8228cc5210d5610ac28c84b68d6f39e445a4519919a22841848d910f1a23c4a16932d0572226c44b825b23ce224c124884688e30d8c4668471071a12de37e88d2871b12dc1c6940888e3055c28c86c906ce0d8c1b2877b0f0a1e3c3e5883108e21a04469870111420c2419794148d57055c24b84a7095222fc45d85190d5623341f5c4ed07d51aae28c836706c61aac23890a910761be4a0488d28d571a0435544478cba13b422343eb86c20d9c1b286c90cba0fac3e046ab8df2234a33ac5271de1196e18b914e8ca705ac9b381288c9b06e42e481ee811b0c7c0ac8501023e39a40c7818d0ca619d432d834904b628c48c682b70c9a45bc70a808d0ce219a4077464d84b619643264675831e0634329831f04b6047c73486590a020d240ac8bb122de3854835808d0ce219a4077864d0cea1c2a354c65527f11a66115818a8d2715b457e464d8d321c2a266ce69023e0c7c107821105150236046834904b60a4c020821104da193422c8a7d0ab61334011820101ae062a345c1770cf7058485346759cea09ac901466b881e2d92331c6550d89196e734865b04da02cc329818d1461196e3298e69063e096c08f8659031a063c0ac808d237e1c2a329ce69023e096c18f82c5266a0a2c0008e15011a194c1368a7c8cb333cc3378ef68ca7096c16293351a5a008a326c25b1fb20a4c16292a48c7b3bec1de42e583ee0b94130821b2102010401144b98a0204c422c42a38ada12e415145d5a15a16822d3d2ef24b9163e27881a08b130d941b3877a8b0f0d1c8f544b7896e12d434084708aff4c140b1457589fa41143b2810910624b448734573857e0af4588445b89ce1c341da4037806e116a1fdc3310612505c27383570d6a1aec1fd93e68adb0cec20785678c2e36da2b0c601213d152e27281a088c70d741fb445f88c6117c7d644259f5a3ecc22f8fae801f003c2124369801e0da2167c00f059d0aa600782a88a93003c326426f801e09ba136c00f04d91516007856684d7003c135422b801e08aa0e9c00f03a506c600781b0833f003c0cf4169801e05a20a5c00f0295051e00781468267003c0994131801e04c2087c00f021d03fe00780fe81df003c0774023801e008a22dc8dd0b121cd2007c5870406003a220c4e706d510f621584a3091d0fc60f6803d03cd0e4e130919286fb139c32f881d0f290d6e19393e0868b0a0c92c414d801a00240a6431b8582005a023c609008e0e3a109c00104250be628282f883b714440ed41ab83560df2131c527087907561a7854480930cfc0ea403f807e0122117c5030cd506ce2c481b2834f0bbc0d3408f87b2023a040c58f010108b62fa8e54845305643cc4227863e34fa0f9ce9703e506a62c5845a834f0bec11340d984c6194a023d29b043900c64129113281100862738adc803b07dc9ac4017888214ca007c88b035206ac018800f01a6005c1ac8354802f0c649ea85df01a6005c0d481a70432008405c822d003a25ac4ab896f10aa257c18784f10dba20c43d781930342259a00ec3450636158406980170ae600740c9818d23f2036433a8229008e21bc48185750192379a114c229045e372a023c5610ae619d4422804712360d6c4bb4047808e260c497835b858e01421a2c0d3002e064c0c680d911220d1442d8993130a263c19d8046868b0ccc1a289e510e226f44ef804789ca011a1a2c333108a22bc46288d109e2011a116c0210352069c18c8219017200748fc835d06b5008618c93d50bbe06a40d3821901320e4a00bc1a903561b3c1a282fe801f00c444581a9034e003c9ea821d20aa0c94191889f112a026400b8249065a21ec43884f505824fd200bc87b12d613d4531874f10661e52007c0311116227c0108329034e177c00780170bfe1804116896b12be0c2427886dd106624443918357057215fc0f2422d801e005c0d3824910e2217c426830909e21b7411688330e460d5c15c807d03c90e4e43d91a911950d5636693548043177c2ff86010042257c124885e8043034c0d481ab06aa0bfc191802086ab1b3c015854b045a25ac18484f10dba244441985cd0e46) (ReplayFast.packedGroup 6 0x13ae30b840b0f7d134618e81b504b615a2260c2d30565111e2738446895f110c85585d288f7102c30b93de88e31e343f1882706ae171435d85e4888f425c8558636871b096c16291e686cb0c241e3874d28590d8e0fb84d085bb045c85f41998ea620e46bf8cf90cfe04b402c40d186ca0d8c1b2849709d6066416e86bd0e5a0e3406884e9116a143c22385350fde1c8c38088a0888f1cb445a850f08160b7445888a9029611ec46642dd8e5a0b741b243678b7212ba1b2c4c101a21cb4274815506ce0d9422385531fa9111e260838d01a21cb4274850f08e2273c4cb831509da27142238989285a0afc195878f0f2236bc30593f50e8e41843d785df0caa0264961853702124af464689b28a9f003c22a44c18dee13aa223c4eb03321a6c0a18447138911ee36480d10e5a13a40aa836706ca3f5424b847a88e311c439644b78e8a1f8c4138a63257a14d223dc0d1062a1b2439684e902aa0d9c1b2878708f61d143f188270212298c29a87650dba026420486550bbe3e92238c50d0e5506660cc8882871b0e3446686c901a21cb42748155116a143c2c487e50c6e0e3446680d1062a1cb4274815506ca0d9c36488b50a1e1e1441886dd0bbe12dc23884c10e9e298c04c847b0212125c3b2865527d616243f28535081244042208860896f1cb406884e906ce0d941c688cd0d9205547ea872d0a1e22d21c6c38d096d0666068872d09d206642a785530e51153e2a784708aa71b24466454f8a9e1b242aa454f81a205541b283670e5a13a428987851062154c2a786550eca15560cc88cc8aa71cb42898199021211ec466454f892e115a275c38d11a511c616e872c833305dc1c680d102c211c40cc84b78df6234a1b1c3630e590e36068872d09d20d9c1b286cb02aa14447ea8497096e1d3c95487e505ba501c45f842b071a0b540b28109217e22d431b88b0871b034439684e906ce0d9436581550a223f5495487e5280e22fc16e8535092e1d4c41c86ed071a1c3445a44b781a21cb4274815506ce0d943658511098112be85d911100c628e223dc0d102aa0d9c1b287068893350413644479cea10ac2948a39088e123a20fc69b03a90fae35686da81a303443964391a19e101a0bec527033e062a068c87d01a205f416e40b5815e02d4011438b8b1a162c1ad417d82fa2334068817d06c607d420f8497112e0e2c441818d11420cc4257838d9106144437583b50cfe226c2a99368871722a428886cb06ce0d940ab814b116213943c387e30c6e22d21b1c49d117d0d8609892a285bb127c45d417d81a205f4441818d1142211c45a830909ce1b241b383650a1e0dac3f187e50fde1e1c830872305ba4a6435d835682fb144c36484e702ae0d941b387870fc6211c22088b481a321f4068872d02fa139c1b383650d9614447ea82dd1f22183429987e30f621ca44238883031a2284124824b112622341a6801d218222d445880c50d6d0b7e280842b07d505f61c6817d117d0b66382819a82fb0b64382887d05b20344396818d120e0cf40be42d9919a0344396887d05b2228416f88b5081e211a16fc2df03ea14dc3f78723265a225a16fc53702121f943e188bb06c20d9c271844885b321f4068872d08e2228416f836303ea0b642728979265a1e3441a93e7076a19fc4c3819b0a4e050c8d584a5133d0b66068872d0a220e2c16c436386620bac28386cd0a221b2c0ac847106c20d9c1b183650aea3f547c88e8b1d021834259847b07220e5c047864285bf228417585110d9611c405a80af0336067c27584b725260f3c16c867f05720e2c16f889a896f138c25b44eb914207d442388b5112e103c126417d82fa21ca25bc86709d63bec125894883eb10ac280866f03e91156292842b06a2067c73a818b26d2111e24a84a5013503461c6887d01a2107e38988cc87d7129422a438b8582225a068c0d1117d0d2e287841e81a3234c39684b7108e1cb41a5888309ce03443ca88310f5e0634220899681a30e2c0c686c909ce0d9c1b28975133210ac08f8e69132e0264287836b1faa03443f282d7132a41843c0934c8717111c3e2882d08860b5c1f5850f031a265a1a5c72d0716153c15c82bf11361a6c1a585532482225a2a9c1431105153e27687110a1e153c3c7879120c21ebc2f285370caa10444d989c5173626922a7c3090a4a50b4124854f0d3626222a7c1d512c50e2e27385550aa6153c32f838b05821e54305868f105a1f6438e88010b7e1b12396c471118d1cae28789ca8e530d9c1b281570a263f52393c4330276045487e471b8f6a101a25bc513096d1c3e184942c89d711c42ba89d509d626ea2bac4e309ca26da0bec9cf081e05f225bc15706ca0d9c36484e70ef61f942e2438d90fa11c446384b709ce23341c6845d0e1e15d4389438d910611c446384b709ce23341b1838d0e271bdc469470f831a228225bc471118e0d8c1b384b726ea42a43f3939a896f11c4463850d08ba1c4c46684b711a61a1444d86fb114211c446382d90e1e0ae416088bb112e096c99947138d9211c4463850d06ce0d9438986c908e2231c1b38365031a14cc7ea88a10fca0b5c38890610d5e1b6a16fc25b08e2231c158834905be220a38ac2b905650b7e1b3836505bd1c4e44182df82ae3f5216cc36706ca14cc16f87e305b20b5c3c3471189ce0c2416f45f189ce)) (q (ReplayFast.packedGroup 6 0x1f942368ca88f6b1404215832302b2018c06e809309be1b44000802b22d60dfc0e943739b0e14042158527064605640fb80d701aa08ac098933b020e0bdc13083730ab6158c0ac850108560bdc26f81310d424d2424a82df01c11ea6296819b030a14bc280842b0a4e056436684df01260ef40fd92b30476037403186790d1d14be29787a789c613945aa479f828204ec085879e8f4702cc0cf47a1902a08e23cfc13b0646067c09480ad02ea131c04b479d8a960dac5a94679892a19e424643738a4e03541b9822a8f0b02cc3bcc03b05d51d460948023015a0baa349d1e3025114be296870b0a5e14b40cd86f50d1d14be296819b0f0a14bc34987508a5f14b40cd87850f3a0bf4288877906620d5c181852e8f3b14b41c5819a8cf3125c33f83ce87171db493d85070d9a149c0ac838b0b2b006c1b9c43306e50e2e3b685070a4e05642ff879d05de07ec0fc83bd225219e43cf8023071616546c5817c8f3f02cc0db821c8f3b0c8c0ac821b043e06e405686790ad60ef489447858a5a1bd438547798f221ebc1b587788eeb103c3ba46f583ee0d3429381590d9a141c3b6878506aa4a74132801b086619e437a84de8f370ed466f4799876a33d23cbc33125fe0ed466340578606015a302c0ad0c091e16191815903ee0d1c39685ff09fe0d6c2ca86788f03127c5b7477b893e2d7a3bcc54b0a66127c69243a19a5e2dec5ae8b2116de10441d0477588222d4a3b7cd2f16da006459841a189ce144436381a10fc6092441a83c715f51db62ff835a8ed70924586475184922be2349cd2f0d261c961248b048d271a4c363cb530ada2c02349c1a10fca09248308d9916151a3e3498b388c97103c2088d028ba3138c2728be087430e8429a452f984e30242c58c1e87db286c22d8a1c857b0ed434182bd07d9054e20581530ecd0f566658c950b1a3332148c35f1dea0a421e9c6d90e0a01ba00ac015001204a2192c3b5165907467a480e71ef501be36c870316e2280459e86c714021b6403781d1033902261c784ff0b2a07dc0ad834d06aa022432581b1045a03ba0e8c6f7003a2dd45b0858b160d01be0378b3d0d8e2802037c19d03362cf43b583310a22280436c868f0ede1f8c41a86ed0c1a4f9c3f487390fca1eac2ff835b02b20c9410186e50d9a1b540e884ff03ee42041a6825d008216542978099047e022417f934304ca0314392867901de03d427284390ba217741d883d507a650ac2c1806f0f3507463b787e3106a4f9c3f787230dca4cb412487510eda07423b7c54b16ad1db63b08c968ed71b6437b8b748ed30d3432a83270d9a38e412d8e1503fa09b497982b705724d6a302c0b300450b7621782dc8be718142f980ee8ec30b140da825b0ec238523b1c15b058a06d412d91bf0ec30d7c69692cd03f20454011475f9a1e1a0c670475b8212150a3acc4f5242a13743a786af10664a623a8cc350492304a397c72f191503462c080d08b1f4bec856858e8e970c340b3473f8bbe475a068c0d124211cd62f3836a8e67139c29a90ab212d1cc63a390568e5f1a0c63741d1997e1a0c0e847259a6a1a0c67747118a261c941e846d996e6280403f87110db22d5c18486fd16ea0cc41248b070e5e2b0439887450f1a0d5c3638601003a4d145528b2d14c60aec04c906516351cc682d828716c11cbe36383310db22d5c0c78aa50e1a2d8458d851b10821bb4306934308762cb236cc6d91582092c5788249160e1bf45ba851f268a0d9459646d98dfa2dd4198818f154a485426e87450e9e20d4419876516c2146c36c472d8da2440a043c159064602e477d82ff010e0882395c1b520a917a62f480d190121caa003c0d1000d1cae06887d48e5303443eb471381a247ca388cb3d0e1201fa386c34d02b6180418e81f719e241947568531016e06c4834852e8e0f0c746ff81b50242459213bc4d304ee03d2380c5c10b751bee1d285b91d1901fe03f8b708d7b1804356c0b921a513b630090d280ff13b403f8a010d5a2dcc2738b3d061209245838b610a1e103c22087e30fde20d439186bd0d8f092c57846bd869a09742d48b1b16ea0cc46db83570dd6183415c82bb0cfe47ac596461384c208aa2d4c34d1d350ffe30986e70b520ffa12ec1f706460d340ad8cf11d5a4b1c0d8823f0a5e0454834825d09ae4e5a35bc0b924451ab60ce84ed89da2dc22c6d3570f6a1d9a28ac50f16c113b62768b7300fe28042c68b612516110428a8af08d1f103c2088d2689db1bfc5b98a01160e13b45ba458d831a2a92276c4e709d9162e20782a28b1308c407a407f80fe066a2bac6c70db515a60688313067a139c29a8db70fc61f9482d883520c20a1c6bf93f90dba19142d185810bc61fca2aacf530fc909e6306801e84ab41341af865502d64d2c36b407f80fe1bfc5ba407f832e280403f82551a92024466c8bed04f232f40fb8341003a34c42788553a0463d8a13cc27917d9095603f8197140209540fb8341003a154c56090230fc6163c2208d268aa700741a081f717de34cc81187e30a9513b62b68b6080ff01fc5b8427984b234ea12aca0116e62b04583825504f101fe500807f06822dcc5608af1062609e481182a105ea2cb41ae827e84f31f8c2208b6080ff2c1c500833b00fe2dcc56084e71d6203243c1875310221ab4830827880ff32249c2807f1789) (q (ReplayFast.packedGroup 6 0x1dec2f941818a5a066c38b81eb0a4e06040708727034202cc1d0844b0f521db4336866703160ca491080ad00460a4413d81b5068a08c41c083850842173c35090388463124433f82310ef61e042c58cb30f3908c629b87e305f608c4374427b8eda199c0cd852703160bbc1aa838504f50d560cd852703160bbc248861b20a90a46296819b0e2e07ac293818101c21c9c0d080b30742112c3d4876d0cce062c1769221015a008c0b5809902ee0c8c0b0868f09220a4433f81b500ce0d5403493870f0203d439b93e68d1f0e042108f771eb643947bd4291808a14b424882910d42422c21085b11eee3df47b387b91efd112e0f5852d0336038439381a1015a02cc0118527030205640c2806300b6124424684d708621ea43b6866d0d1e1a842d883ab089606d4569444b8d4216c40f4844a8d1f096c34e82f288971a842d883ab15a507ae296819b01c21c9c0d080ad0166008c2938181074205ac38b817706460584259838103d648840c582ed052206d422545f399da4f1c692444b892e0d521ced293185508c6118844a86ab0d541ce824908974fb49498c0a873b3414347435586aa429a17dc2fb06ab092460c42fb9a120334655429185160b4403b806684f717cc82a41eb83420384296819b02b206143d4876d03d6084413d835483d71ea4070852d0eda19b433387170d9a066c39381a1015a02cc011805b030a12cc1c0816b064605640f5839d0bfe4c2414886390de60bcc16882858d3a16ea0f5c3a90cda199c36686e10b824c2417941a183420bac3d441a18e2e14b40f5819b0a4e0604070872702360e840b68109064605643e281850f2e1efc24b82850a6e1f943e18d2f05ea0bec0fd81f9077a137c2118477056e06843b58d0d1a22197422547978eda437c2ff821c83d714b40cd818101c21c9c38b87c5030a07ac3d44285881e1044325844f0ef6505c69441eb82b21b343b6879704fa437c333866d050a018c02d82f3092216c41d581ea8f8b1ea4296819b0a4e06040c582ef01c21c9c38b83230eda437c10c47c18ed62d0a3cec7a30f391efe10c87bd80024b4a3cec5111aa61e720c0c52d03360384393814103021d443cb87a98a5a1c2a0d0cd2f0d1e06843b747a386620ceca01479b8282067c08580968f2f0564175811b0eda042c13e83548ea302b43d147178a5a03840fa870a8aef139c2728b5a81c315dc0704699881e347a349c4111a2911b626284330e2d113e20784111a55038629680e10e150e861a6869887170e842878b6682530c8c0ba8129008600ec87b86790a75040e1918159027605040c0817f033e040c08580ad25b50dce6c38323027605040cf810b015a087a070c693092e0dcc070852d03360e2c22785370fde1c8c0ac85270d9a141c3b6927b0b2a0b4c37a846d06461b843a88175015a0ef426f84771b8a0bd417782b11872309c9fe92fe8ea30c8c0b58129008619e411082ef0315113e2078c5481c314b40cd869308da125c28386cd0a4e0c8c0ac842b1b0e129426f876d0842113c3328175015a023c11483bd0ac64f2c3a8802301c2041c13093d68ea314dc3f3871d0caa0dcc296819b0a4e1d4424a867f0c8616f435f475180c648843a885bd0c851d4629b87e716862ccc590871d05761b12236c5070d9a0c8c0ac8143027605040c091b508da1d4400583bd0ad6099c8c646938a0e0dcc296819b06461a4c0ba876d0f0a0e2c56f4785815a02cc0cf85070d9a149c0ac842b0aa208a41a690948d27141c1b9852d03360c8c0ac816b0d261db485a8551002a0e2c3c0867905a648943cb45518d9a149c21593690cea199426f85b90d4203fc91083bb0aa11a4e0b583730a5a066c0a1813b028205fc34987510f0a0e2c16687810f2f0bf49b946938a5a066c0c081410276050c236c1591b0e042c23683548cf300549a786928c13010c35b437386e615de29680890e151596959822c8a5f05040bf819f06f7042c84440899df602e40cd8609071e14bc00a857701120dec33c90d309650dee2b2922106f6428233cc52723ae123a2bbcefb033614bc1c78609017204ec86f821c8a5f0e3c3668efb0a0a149c0ac842b1b0e113c26f83b9076e067c09880ff070a19d21b9c37309ca139c5ad852d033619e41b984e509ce2d6c296819b0a4e1e6c91081590a5e140421586cd09be0dcc27283230eda1e5c97685630b720ef433a80ad0aed1e5e3cb93688f37056429785010a5a066c293842b0d9a137c1b984e5030a024c1de81fb256608ec06e80630cea1e5e2528b4486e714bc6c385010a5a066c191815906e6050c09d8141030205fc0cf810b015a025c26d82ff253a14b42158451094a44b4363c4210a7519e609d814302b214bc6c3814102160604191817f033e02b404b84db05fe11b694e876c87ab10ac2938675092a125c33f8d5686e719e4297852d0336149c1b9818b069a0ca4910851108da192c1ea85350fc61f9441a90610f3615b43ca8ca888db10ac236848f0cfe4f9c41f87af0a961b1a33cc52f0a5a066c293837303160d3419492210a221db433286790c9614d43f188350dd61e6c33f856d26d2326424b92928cf310ac33c846d261a123a236c511092e14cc3f187ef106a1c8c3cb856d25fe2be21b9c52d03360614297842b0a22149c3d483730f6a19d424a8679092e19fc1ea8533280a) (ReplayFast.packedGroup 6 0x1a9a0fac727054e09ec1a885250d9e0c8c73a86230c3e18d40fa816b045218142188e9301de1bcc0e182d106be41520d0c08706aa022437b803d0cee29840d082a50cfe1a6c2408135059a3fcc36086ef1036208480990610f5e112c2f2853707de2a12152c6f70cee09ec51c83510a4a1b3c0ea8e75269e19e4311861f0c7218d477d8345026a0b347fe8fdb1f62405415284f283431bdc33b84030d360f3c0d04403826a0b3480243cf9472149419181d50922123c13192b107021814236437da6f627da1bdc37d147900f604380890a5a0d540cd832302761d440a0827b007a070610f821d0086042a01ec27b02861d4409d86f706f6131c40a879b03820f3c2598485090639d431c8635043a00f41d443cf8cee050c09a82cd14c240120e0c1c124ba37521bdc32306f605d21b0c513271d06862488e75013628e2043c0890dee021a0c0c5d726a1021e2968087033504d609a8180825314940ac86cf0856140426f8d8705e6024c0bf84550cea1a5c031836121ad021e19180890a4a021c1a8812902b21b3c215850109be361c0d082f3012611541de869b0ab646348bf911b08b10bce13d8351064628e40be875103f2087a0dcc323085605643da934f012605fc24a936b231a0ef20d0c08904f6021c09481590d9e1494215850109be361c05c801d0aca0ee48698455267a1a6c00782cd0c9a2ef20c0c573164504a60ac80890d9e1494215850109be0c8c296905d1cd2066c05683510c7a023c081d18d26121162059c513093e2f92043c52d033604a404393870806022413d83510252021c9c381031a5e125c29286cf064605643bd850f081e0dac3f187b1030206840fb90810c4e075412782ff01661d4494180c50456446c0b8843326be12341d8940a83431dec124840f0cee06847fe849f079e32ea0d0c6410c720bcc73a418184f60d4429286cf059a4a0c34d92210286187c311863504c606e2094c087270e14b40cd825d093e1c92081c01d1df6021c24b80890a5a066c08a8679025228e43048102822b066c1a886011df602e43678e39022a14bc51c818109221a4434b81a0826b15cc23a40e5828a04f401140878a5a066c07281350806021a23ac2c1161d100e1608b1716320bbc58f43cf8cbe197458c4087826a02241a885250d9e09ec04392830d3648840a1861f0c4618d4313934f068b0acc0dcc32305a60d1430282291b1610c40dc80ee868b41f410f408781ca04d433b8089059a021c73a86390c6a04a43ba862b1ffd04a673a86390a4a075428280b91df604a433c813b1471021e1a883230cfe021c3ba85370fce1c7436185bd0dde4254179c27b06a21494367938126a607b40078e9303f617741dd80dd1a89021e34b869106a21b3c05c8efb003a021c33c81f9147205f4242803b26e506860ac81a1196a0bca177c3090a1e12ba153c3510d3619b209ac0e5011209ec12e872706a2149419181351cea187c311863503ea181474986f3270107d610f821d03f2070c0e080ef033e042c0be8431105504d604480e504ba09ec39383510a5a1bbc09a80ad01661d44302817d02d63a4c0318345270104d634b86910d9e0c8c0ac8cb5001e0bcc0fd82a6810f0bbc04340e5811207d407282b90ae62c8c34d8143056503960fa83730cee02241a885250d9e039404c80ad017202cc3a8864b02fa14dc062816b0fd21f9c39c871d01ea1b0433f8e750c7208a48198f9d1f6e3f8c23a8135204d0396044827b06a20c8c84080e51df6192c29b87e70e3a1b0433f8e750c723ff410f82cd05ea4d72072c679147248843cf82cd00763d0c7b980e51e310dce8c18cd10cba333a12ac65d167507d60fa8d2f0112192c29b87e520c20dcc15c827b16822b440da825520a90dce0fa864b0a6e1f9c38e87e30f62022412e8b4116722cdc59d8afd0a1e033432e8403241e1b021a2c27b0a4a0ca46ff86f309264a9a13dc5ef0bf6003c3188e7483eb02e4300925d15a103868e984948113038450387a9068a14b43b680890336125c191850702b217fc3c2837321021542044c7a9068a07d4303808901c20f3c288827b09ca297453f8a21265a0c0c12682c10f1a1f3c1fa916684f70cc46b88f910c361fbc30687230dea1ba430b934304f50f3e04480e1079e13944fd43cf868a1ea40fa8d870856181c04480e11ae20f3c3f785ff0e4627ec34186f50dd211ec910814304f6035406b822b02620b94083434581c20d541a246f5a65a297a30dc683079d0d16296819b01c202245408d710fde1c8c3f188350f52186c37a83448dd34cb452c461b8c0e03840448a81079e19fc949861b069219b60a182fa8c3714445338a6b14d2054c12e8a4e8c0f03844fb45f5944a295c12c8a848be743c44fd444b94ea29dc6cc8a5a86c3149c03185010f6a03541b04345868a09ec3b389fc870b288c50f8ba114490dee3a8819a86ab127c4ff43458a2229d45388a7302a62942194c5cd0de50bee12d82b685df181c2fa80ee85230dec011427ba65a29320f5c4e709c62a22044c52d03d602243d44231803a037a110c69d0d2a1d720f5cefb1bde045411041819df604540f540e18a5a066c0708727030237bc77d82218f520e3c86f86b683d738e477d80b906460564031810b0f7a180411041a19df602e488341818e2e14b40cd844b244206042078411089e)))) (q (q (ReplayFast.packedGroup 6 0x19cc20141718c8207b2071c2f503f60ac434a80ee81b310c406c40b380a214b40e580b3073e12ca059c03d0c0e014432081cb053218fc29887051a5e1bfc29684d908120d6418c842100ee01e405985d3092206340b8877b0f0211cc9c940b3816649748e58344816734bc33b80e301661f8c82d865102e24f3432540e38a4e038a14cc39500be140a0e5c0510c82181c0f640e38276042c2454051807a14b407180508343103c34c929319cd038e34d80e281030e5c0e54051810200f430383190a5a12cc37f85cd00a2068414c83a900ee19cc15986950d3a074c10f93130c850a661c083990ce614ea0d0d221032e0c642418145027a0ea43398079021641cc329896908ed0146040852d0966173401e87050dfe125c303831900a2174c0c68171034202640b581cb075201dc302901100d234bc3ba84bd09ae187a0e5c39903d9068629684b3092e14ec1cc807700f2068415481f920e50686697846d092a142c29987750fca12f43259061098a2b1c0dc868323a22f620b8cd2f0cfe3b54325841116ba4a4ca028c9c80a3020429684b30b9a00f438286ff09b2125c1ac8607063211fc23c8483090a0ea403b80790342472c0b8850905ee0004145867701620144207841119a905c68e58319031a05c430290cd2022463433b87750b2a39bc76686af1d950686040852d096600f42e68483075201e43828d2f0dfe125c30381cb0b2607e4839844f016334bc29b87e30fca20d43a390610162474415181a1211a0a620e5c077025a34bc18c818d21964b948088775097a072c2628ac703724a4c1e68bd884f72ac413bc0cb160502c65d38b2125263314663858d1925020601e852d0102180498880b101c718041f140818ada00f438283590c0e0c6429680e3244219cc0cb814502d6112c15692f30566088417a93490bde086c13b807701024f2c7a842778a5a019c1c093cb0d1e135c57f40e38ada026401e87050dfe181c296827b0072121c2e9818d02d6038c2e680770d4d038e034845d279601f402f827701c5121e01e827b007214b48e5805d00fa173435381970a4e0e9424381e700021422353c3190c0a404433b87751ea109ee04c827b0cf317340f6427b9a5e4f2c5fc878115fe14443b787110a6a4e4c3f2818d0e8e298c13d456d807a034c29d83590c0e0c642b6807700f219e4201c40305ea042c09e82ac8807087c39684028cf300f43828d2f0dfe14b433c85d3031a1dd405981d10fc6416c3284679807a14ec2b6807900ee173406987051a5e1bfc1ac8607063214b433c81970b2604ec0fc81e7043e41cc109929d0d4e0744227c40f0822113c9498cec8d4f1dec2078f508cf31dd40e886790ef515b601e87051a5e1bfc9e581d10f022bfc2b6877a8d3702dc058448b9a8a124c24545cb86b20c642c9819703f2025c293907309b635142e54679825a06349c990cb01960bac69793ae8ce748840cb860502d60e4e09e8392816302c405c85928b4f14ec05c85a681c73fdc8128fe11f6a038c7cc40d98d2a0362336c63503d90da60858368839714dc3f29061039613145e9879517d509de9c9877b0f02032c13b45098a1202f48b0922e8ca31e049c982870ef5192e25e8711280a2b1a0b6d09f02da086a31ec01b001a4d3c0be462b80b607b2311c1b703cd187e07a87390fd214d41b5851116cd186e5658adf0ada2b5a304c17f032d181e1ae803c83972f340e58c9e8ba7065c1ac931682bb057487145a78a7602dc0588593832e0d640be4573836a41348394551832e05fc9b4452f8a4e062c0a081ed0a07079c0db807c89e7016c93444d78192033455e44c58a26164c1e844bd960a2be458683cd16150eee0fd8023077611da249c4d70ca20bfa23bc0230c0a025a22ac4e709ca32da225c5c926a508a61bb8228883f42b497d44038c7e49fc0e943cf898a37d21d5c145027a040a1bdc31d036a0b1492e927706890d464f8825913d50d1618e8e0685e7046485f42a78ce22e22152c4bd0ba502ce05985368547351c1da8cfa85334a4c5ce42918a060b3a13dc49f174508a628783b3081610020ecc415093e07620facb9b03ae2ed20e1c525083d06e65e88bd505462f1a059c36b016614d20d0ccdd1a8e42345dc416d8082458a09ac309060e2ee2094cb5d164216845554115816e0f8a01ec03d26f9040e14880b10045022639e89fe810f3f8414c8ff6807b14b40cd852d011200f40ac86cf0a4a10ac28084df06460d4413d80871bde417473480ad02060ef2043c089007a045434d867f0a4a0d4437b81590d9e10ac28084df1b0e021c1798129026a0b3424b84a5267a05b42b2800f0c9a0dec516416d8372060484a41158a4a0564367842b0a02137c6c3845501260bca01ec52d03360224296827b022a12cc3568089007a06840fa811508ee14b42598691054e097413d8a390dee1494367832302b208a4339855b038645ac0098e93077a0ca426f82d102da4c2499542298112068413d80870b4e27b208ac089007a06840fa869104ba09ec51c80870dee0c8c29686ef022a08a43398493038645ac749806307561084321422983ea1bbc34b825d0e4e0a9c13d8a390dee11742d382d104520a947498063074e19041d542a5a5620c8c008916b0216024c0e185dd001d08a651c835514f620144ff865d1f723f9480290290532) (ReplayFast.packedGroup 6 0x180484f85311c56007c0d0c0b7068207dc18c84d90d36065c30982fe803f04a401e801303ee14b407186011c560d0418c821b213e02dc1ae84d90d360fdc0cb84930a6208ac0ae933b0e0a336c9a68bb3003e422c0d882632126125c098840f028b0e7462a41318a6e1f948308116825300f4009812901a607dc18c83410e5a08cc028835d003e18c431c86350362427c2258ec315a501461ae818d2442050c028816c825300f4009801f028a004c01e835d07ee034c0fb8319025204c49b6910504ce15743188635213e086c8ae862b0399051601e8013028a007a0b6c1f7063205b20a2c03d031a0c6400981f7026218c40b64131807a08cc0094129868207dc18c82ff0c6214c208bca9115ba105456c410386fe16c424840e99eda039c79d40e38dfe00f2070c55d212103262078c3c802700f438286ff0026008430d403f95ba2b7c548858f15a900567b680e91e29004e00980df0a5a1364009801500b600f41ac8607063205fc01f84f300f24d3c08583690e5a014602881d2810314dc39d80f480a31a74159403f802605fc293852d09b2005402d803d06b2181c18c84f300f24d3c06e810b06d2022c10c90730926084c9b5848f0102125200ac01301be181c33c801302fe00f40c685270c0e14b400a864d0e0a1bfc26c842b063200fc27e86010aca4c449a7836900c6079477892a7036a125c33f822100a22e940d040518a6e1f8c3f2883520c2014428886e7076a2bec30b8b2880a32aac5bd9079164100fe009817f007a0634303864d06b20c6401f92b100a100fe01e818d0a5a181c00980150e0a2ea40bf85270c9a1bfc15193cb22c600fc77892a7092e19fc0fd85370ae61f8c3f288350e8e04a4a0283b515f500fe03190e903d90056009803d0c0e14b400a803f0462065a01fc3190c02032401f93110c9a4d3c1b4862b1a5a19b4159822d0355032606486790965032640c860126221bfc18c80df0a4e4d3c1b480630c5602ce248848d0b8602c621886a080cf049c9244015802a181c33c40158026181c01e801501be193418c803f25620d640c68051a2c607b431d85c301c6087a01fc06102fe449c31d81ec802b00f438286ff0026181c15180df031a458c9a78125002a06d41af9072802b4f2c058838b15fe162c3bd4013807a14b400a803f00a2004c252807700f2040c00d82dd0b25004e01e80510c024c4438286ff002a13f401f83590a5a1a6c03e925d0026017402f817d00ce125c1f183e70812133c29b80e10fc61f9433f905b20c20322033c05f00ba05c4248850b1f8e19fc204806680a300fc00a803d06b2181c18c852d00a24884059807700f2173426c81970ce614040ba8131022e07040fc83bb0c6217ec39680ef017b0dfc14240b38e0a48842158359063202cc0cb85011b0e01f497982ad08960acc17a8221269217bc22c816b043d02ce910814507122e440cb4051807e01a400a803d06b2181c18c852d0dfe1c140258497094a02cc2e985011b0e01f402f844b00a2063423e93cb084214dc3f187e50fd2416c830873904ee047c0dc80bd03963e0c2698ca684ef05d404c80f5017a06d41a2863b03cd02f60dc827703950146280842b0316125433f81fb08b2047c05e851100a235fc9df86ea80a320e441f90610eae1ebc0288cad0a6d02f634985370fc61f9482d883520c2014405e41fba5da45fc2e18ed481670054296803d0c0e00fc02584a5092e1c1437f831900ba0e2489687191b0e06dc10c93cb06be14dc3f187e5106a1ec43a3906101660dd40fd8799076a162c65241fb9a6e168466e40b3975202cc0fd42118b724bb2025c70506320f3403b85cd0096130c2678527032e084422581e7036a0b7c0b582f685bf05d416f86052692464a108c0770805012e37f842b0096174c2478ef10a020842025c3cd0b9a3b5403c84d906b20c6422781970b2604ec0fc867d08ae012c94f444f80ee14040c68403a1964a8a1e6c70508560d641e6807d0026017402f81710b26112c24884c308a6114408f917e879b361c0db8039032e087431d852e85ef04c40fc8096842316e49768450807700ec229417180ba017c778403f8c0e05c401f40c98372032428981ca83730f440dc91d117d2162c5fa406780ce032617b84e71615019e15887110192139c4088d22807f00f429685a7002a00f41ac86070a5a00fc38286790d8e051410886730566120403342118c9a4bcc15981ed03ca19b4156917f0c7608440d5941f0bb905160a28672807f181c33c803e85ef14d43f1883501790ac656382998b162af201fc52d084200fa0e5cbcf23a22f1a05ecab11afe2c32028c3d117c650145fa91d117a900fe01e853b0e0a1bfc00a842b0a5a00fc2e98501031a05ac2298497279614dc2bb87e320b650043888b0313222bea01fc03d0a76181c15191610c9a1c1437f802b002a0d6418c8051017a07e417f803f1b9218ec395403f97524f2c04c803f2692115c24b85370fc61f943d8874703962a545318b0a839702cc531874b163d02ce5508a9f26ae2aaa028c42b0a0205ac056845308b246d404783bd068a4d248c640158166014420d81cb0166014401e86070a5a1a6c25986010c824c4492e829900fa172c00a8efa854706dc0f241fb97261e545c740b380a200f4303852d01660d6418c84d902e210841cf807700f2)) (q (ReplayFast.packedGroup 6 0x27ac55784150e0a2b12201c03d0806144c37f81c30dee004c0d080f989ca14d407c87ef0e4610a43998305285a2cc2214caf50e1e2b92201ca450e0a004c2898403140e2dec57b841588221cca201c013007a144c272840303421ccc502847316c9100e19e84e513de2bd4208854b27d21f8c3f2868320c22b943ca8403228d102e27285350e661f949d28aa888070b0c57143ed8c4a08f21eac347229d0f369128c70877707fc11d43698cc60d6a19cc16906b50bde00781d483970c5427284b682db14441b886e6807b00f45808013007a27ec1238aea819b0c4c257403d834200f2053c49f15dd00f61b4803d002605b201ec03d014e063400980cd0a1e0a8c3f1905b106a1e4c3b386ff0562289a066c4e5157a033419c818906c103362728711048e2f0a053c01306d200f422e81cb05ee033450280a713d10bde5768aa103462d920e5c6ff076a0bdc0e543b595da091c4fe43aba12e2bb21cfcac5212e2aba1cec835003d0e0e1c183bc871719c409088ea87132a846c68aec8707176c17f43698e0a00f21acc49f16910d16191876086870c743b142f7867613aa175c3830e010b7e272847a855b0c8432c42a389ca18da10dc4d504350a1624c846484ef0bd42664267867e196a132c01307a5094e02d921e845b07dc63e4221859219da10fc3070bc105ee197817a819f1264067421b898e114a10cc74d0769084e2738309002d068620885f2807b068401e81fb96a6103c4fd41a1807a102c20881fb00260682101d09715cd07ee01e81f9966e102c59c41eb9556363457b41e581fe18c41ad4113a0c217aa07ccb3716821ccc573403d807a03e4580403d807a044c07c816d95c22c0c0b68b0a81f300f407c81d9848a09244f741138dee03e401e811316022d745a982450b16291a089c113007a03e40e9d37913e1044e01e86f7022603e20e5ca07048e2bda089c11309ca11ec1228af68227091457640f9966e072c5a08b390a1e1ccc01e8ae6814f1b240aa83b30a1e13940ec86370fc61f943c3874720c2298c96187950eca029c07c81130cae1d0421441cb966e139459c8afd0dee2d0c19d8566837f06fc4fb40bf8a2202fa0e0c683164506fe1238ae683730afc57d41b784962bb20d0ca55048a29220b6c50f0e6504a613782ea82174de4573824715f9010e0e7804300820baa04ec0390ef101460df85968097079c93181ec802700f4025852d00a200742b086010a62068401e804b08c614b401e80130096014404e831903ee180410d85310ac202dc00e87050dfe0d04503810b025228146b583ec825310ac0ad822b05fe09940ae8cdb2699042ea07835501124a4c5308a6d208a283204ec69b0ac1014601e86ff0096004c04e810b01a60d0418c81f70e5a0142085c341140e35ac4f5409d807a012c231803d0026012c11980c50e0a1bfc04e818d099205b204eca83140a281c1f6833d0be60d8203ec4a5235501ce5058259141d012e01e80130dfe012c4f881b9140d012e025803d06ba0524039803d0632004c38286ff009606340e9835d0396503c08581c1013a3e42039c03d00960d740a4803d0632004c03987050dfe012c0c681d306ba072ca0781c11f2206dc0bf92b107aa018c874807d025202720dbc013007a149c0c6940f03a60c6438286ff00960d740e581c11f220d0c0c5809d028206d40db81e48397503c5468a15150e143c29987e520c2072a0e9c03d00960d740a48013007a1bfc50381c100e6012c24b89f9031a503c296835d021607ac0bf855107aa19fc1bf93e925da2e6c2f9410b8b9a3b52025c04b01be01cc009803d0e0a1bfc50381d303f2129408589eb067a062440883610cfe10242f98601228604541d5927483a7139c2fa410b809600f437f8705002627c45028a07024a0fb2025c073007a0c641a1804b028648840fc84a50cea4da431e92b106fe0e0434a80dd0216074c65c41f9802627e20f5c03d002614b40f585f30c021a6c86941eb807a004c0c6940f1b6e02765158617146d012e04e8013007a01cc37f818d140e0704a07852d0c0e07ac6ab867f03f212942e6804a83f300f40c6801303d6503c37f8a64836f1c6403e81b725ce188a0f5c03d0686181c00980730dfe063450381c1281e14b424b89f90b9a07ac31e8123176a17cc9f4867f0097154402581ec83d701e415141c1866e07020dcc9eb024b09644fe40e3862a12ba04ec01313d901ce00989ed024a00f4296835d032e01cc9708ed480e714b40928013007a0d5438281eb01c64fcc29987e70e3a1f8c41a83530406281c33b8a6100e607e40dc85bd0c8218ec2e686c5096614ac819902104a6160c1e4809d0eed06e6009803d0e0a07ac1aa812501c64fcc29987e3106a281c0fc860d14c201cc33f83b50cee14b41ae87e520c20734259803d06b20d74382801303da0e641cf85bb0c86074c2ef81b9227229b20fccf91230a0cec50c41cd9b2a40f2092c03d01c6004c1a1863d0e0a0c64296835d031a07e431d85cd0966073492e834518d2340409241f9831a0d743828ed506aa07ac50386770112049c5308f971f461acc039d40500e6295a0e6c3550cee02240938a611f4100ee0b8803b00f5072e78f873083830cec52741b98d2a4d1a058c0b1092106ae2e480ee82530b246e4401f96520ed45b34013807a004c0fb852d0252) (q (ReplayFast.packedGroup 6 0x2a9207bc68116e5013621d804d01ee044c59b80d313ee1bf45a187031682052455b818f15362ce405192fb0a3646a43a2874f0bbe20d44198531078e41e4591906b1621052637e8b4313ee4d140e0881101962ce2089c1130dfa2d74198870316b6052455d818f153e2d4c205851b162a0d9459392bb15a9052628f8365268a2c9a089c28d0766044c0a489ed0342052414683b302260cc44f682a31522028c26e91a90556177c29891fa854702b45564149851a0ecc08981490546068619881a1031e0e1c1b282bf0a361374550438786622ca454c851b242a1d641e141a183422ad2151c33103ee4aec9a18c7d0c1a031497e8abd162e063c2058aa08227147c08993450545044e27893450a3e0c240fb84bf06ca0e1c5878b2924121cac089875287670a3427886fd140e2d9c1d98ac7031e2aac90a87470e9e1e3c419821720f22ccc56f92bb16410ece90484bf0ea6416c59090610f1a4a649b185190caa177c15c846b15bd0a3637e8703140a2dec5b2840d06620ecc1468ac5031e2aa426e82bf05822cc456e92bb163d0a365bd8331140a0a34065860d08cd0a8e1b28ace834313c419889eb06ca0afc305851720ee137432a865f00de0684547428d96f60a349a28b30851b1a0c5eb881081ef03dc58089fb04922cda07bc43b01ee27dc57e8b390dfa16345a141d7889e2d0a0d1c315078103de21d804d01ee100456541a195661aac55f40f783460cc438181a103ae2c2c55889f1031e2a54051840b09ba46a457c82a301ed075e0eb824902930c2419889eb031e27a420589f3063a06d41ba88390f1e3d5ca1681df00de27d415c922104b64f640a441a18662147c0d08b0b13e213c425f836515f22bec18e81b504b60b1414686552532209c82d8e79160506860d084f1061209246c1879517421b7436d89f313fe177c32a8e9f0e0d100612489ec83af1c0c0d041a383461bf458641a38dfa10520d0c249140905260da90730ae6075c1af404d8876115c02681a1166d01360a48ae70e0601320a4c6fd0e06068c57b89ef15ea0cc427884011526485423284dd08161d1455782b9057e2b8c41a8ae51eae0524037440189e22b24201851f097e0d942288ae283471c0c37e82290802092c4f481a314091006182824b13da10041c3c6290f1a4cb4a1689f3071a27d2121c243104d0dbe1b7838688cb147c25f836515c62b941c68ac888b3126c58f445788ae074c57e445783b206fa229c24713d110ee5ac845308ae11643828b771406119437f8b7916c6024458e84f10f2a209c41888350e4210ec97d8b2f015a2a9a232c45308ae11643828b7716b213c45018091163a07dc1a08ac30dfe154c5bc445988a62d6422c8b7708ca280c0488b1d09e21e54418872125f64baa232cb591612114c5618a030dfe2de475887550e3e4d5c5b1445788ae2d6422c8af316ee280c32f86df105e1eb472e8b6288b31c142294457963a02445014453967e2d645018091163a114c22b8b7709e212fc32f879504962b0c30c883115e62cbc39080ad0b422a9a22bc453167e2d645018091163a0b040cd86f716f20cc499684dd0f1a2a9c41a8457165e1a0c997903a88af02b47304453967e4b045014451871a2b92227cafd04b22ce2225cb43082b0924503436f86de1052211cb3b021a2c4220ac5b7047906e659482bf167103de0dc8afc815302a405280a3152502a64f480a913dd001e07b80068817197c160821e8807063c5574401831e27aa1ffcb7b25ae2cc21b4c5bd0c760da21fdc26f02e902b61a4832302b607dc05643eb84da0e821c4c2c525e50dee12d82d686f300b41e942ad84b6047c7349333058a0ab216bd0610e8e4ad215ac1fd07a9079663e823d07da07fc0f242a38bbe0dea111c25b058a4cd41368f8c815b02b439685fb043306c411d40ad83ee0d241918159210214c405682ff0472035c17241fb8fc61f9441a906107ae290c84b8a6c836f0f5c96a8bc8807b14342878d3c805b00b401e8b37002606864fd824b15d503e618483310a22505c1fd84710f1e20d483083eb27cd03d610c942c807b00b40fd86ff005a2d7401e818d0a22004c0168aeb13f64a2454f403d8dfe00b45ae802d00261c1401e82250a2222b455d8b5b15d615a44fd402d834200b2026cb3913ee0de45a0402d802600b402686f70dfe03e428789fd036e2ce2026c02d009a088c07a850f05461fbc3918229060a092c9bd82b484470134016801309ca2b9457b86831819013601684e5009a2c8c5a1833703824fa2026c403002601340c683890a1e102a026cae715da0634225402d8806139401e81c3028600b402680f50a1e0a8c3f78723044608a61258a0684470c1460682b50cfe1c5207ac24b13f901360a18013069a13944f78af715da152c3658511181a0ecc3f187ef0cfe1ec4391822908461e1c16b8715056900b62019221018a00f40e1801308ba113c4fb8b4316721054573854b014a0ecc3f187e50fd220d43d887ab0e7210041ff80c301ea00b40268222889f100c01e81c3002606341c4850f0896102e382840a8897143c15187e50e8e27bc54992fb0e0a2bd21c4c4e516ce191c1c442298a4e062c24a80c5045110a60a18426877718c4167418183020eec1de44158a1e144468444038806105455b801313d6092c55744158dfe100c56385110026) (ReplayFast.packedGroup 6 0x373c503418984f60622100cac51af62a3a0dbc047006201cc1098479036e1f8c38282010a9a0ffa100c54d158906de82d8835040206dc56344798dfe084a238c66b14090a16142850d08ba2da429984e716d9080670183d113e901266f786ff0586096c18b81591cd2047c88a80af2462000413382010ac646c40244445888a2cec37b821716862cdc233c4e50755111627183ab0dee2d0a1b5cb2725ae2d72039c07307a50ca6222929318e500665c28019170d038e64880e317190ac6544801914d9038e0718c868463284c50880cd141101ce1588213008e00c437f802d0e0a08c4194846713f22ed40fa811f00e62852194c7050652139c22a43298a26426482d87e30ea641840168705002614b49c5836b092e11c42158bb5231634743548c7a846300c437f8231024a281a118c7050dfe08c4289909920b61f8c194938a88ef2ed413e8b9a85630ac410940d1805a125c9c980d115710ac601880470561044e5578ac5157e044c56342b18dfe0ac44f54471823e065a233ca8504b22a3222acb6504b22dea118c4e709c608c412c8d46888b127c642437189ce13a4554436d89ce138c5b6428988362e6c334927f00fd08c627384e31a71013e1b68b5e800f013c003816480632be40238031042506861b8940880632ac40d0837913e22c0420880310dfe2c320d0c52d032e1c1458589f1156214b40d08ae1002637bc1188efb08ce1adc2568b0504f60a2432e8f8683431c145858513062612bc582811f08aa139c28985330fc61f9482d906127f2195422281a088ab11542334213808e2912068c4fd08562e6c93f82a70cd201fe0a38538808f01fc37f804680ff03440238af900fe2c044f88b0d031a2a542c78705161501fe3828b0b0a5a1c14109807f0a1a139c5868467031a2a542388601005e4a4c3f28afb05864fba109c18d0026084a089c313022511c64f88a95251a2b82109c9f1152a2b849458b02808f03440238afc81a3034402382130dfe2c42232d28b162d014e24e868100a5084e068821313e5114e1b391b91ce911462e38e8c8877143427385350fca41843a3843b25f61d9432e8b5488772a7ca088aa2837b06f49d541f994c6104c04c873e81a3034437f81f886530dac3bd421b8ce22edc05d41f981a2011c37b852d033a086c59c850d15a206fc200857703f227dc5a08b37280e50443f187e916761ec439c8e690b5e02642c48b3500d20ca210dc15b0d9e14a4296819d0dee01fc10d802d04ca10ec59c86f71a16143c228443b9c7214a4367815b1cd210ec87c80af0ce20edc2a744518a661f94830802796822cec0138ae6843700b424b9387023e086c87c441f8d021d7a1e1c68514dd0eae24e846483970eac5a941138a2212ba068c0d1008e072c3828112876b138c05f41cb822627dc5a181cb0a2227dc0168b3700de1394208849d06e24b520e5cb430a22085c9c38b3b1672138c3b3840f06e1044e0898b4313ee162c59c4113a14a044c009818d02ab114c5494113831a2aa408983c300a504ae1eb8b2281a3011c0aa80d102561c144fb412b81a2162c3828b4281a304ac0e580d1140d072e274858b06d62d7420f8b7a825713a40e58a070676185c3b38839107e1d1c83087af140a0c5436d83150a1e13a40958f911b6e27fc24b84090391072e27482470b160dac3f28af716862dec30093ef05922b7a0aac155005a13a45a989fd16ce2d84208833b0d024fa2068c511005a1b6406889fb140a072c41a92d481a3127419d802d09d23e44a0286110c2a1a1c07b851109d214cc3f28747251a4bec068415589d2011c5b3851102aa17f43828cf314e64e1c946940518ee1a04132415596ce0efc0aa845104ca0ed2228c497093227f45b28451168e113e20d81c882ab0cec2748f91280a184430a815504ca27f428884e90a661f94830874702c24a3422783150db61914068415589d21a04a0240d18a2213a429987e520c23e443658155062a01b436d809f01a111b636c850d27864a34502446b8b0217a20b6c49d0d0205b210bc321042d119e24e8b0688ab2ed457f43c3893a2a921bdcd8d15e106e61a981b8868b1cbc3428c74863b143428a4153827229f2023c153008e2be210bc66f263d011e023815313e1011e0a982170dee4ddc132940d0eda19bc0238b0119662c3420886811819085e0a9937704ca143424e82170d9e503458583090b8a1fbc391942d15960d1457d4217842e0f0c586849d06621a04a0b8d5708aa138c6f78cba842f127418e802f0fc61f943f788350e46076c10b8cc11832329c0da837a87872e4c0ec8b9484272c5c2c58b2082a7054c1e141d989ce03e20a9c24904260d4c0ec801300de1434a0686f727b6011c4fd89fd140e054c4ff44658d02355a023c5ff01723bec92e804688af00e48c0445196be162c5b743439ae22d9a109c249281a076400986d90a1a0cb450284e70026463c07c8213140e27b415f834313e9113e641928f175910ee215905d269910365dc8c91251e2a32201c30515e9100630092be878f09949bc43c3849227ca1e0c5df21e50ece301829080870c9c28390c500850e1e3709322855716c40f44273857609ca151c2c1271909ee26b827a852f0c541898a92851b0cc414b8f5683830a5c7dd404d809a1c2421d41a196062bec4c889f082931a0457841138d02))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfa019c6a30f9a0d7413480310a5a00cc02584b105d20156059903880a7170429c404b847a08e431881b103fa086c86940338e0a0c5c13480310812106c31c8b4b07b614dc17a80330fc90046134803100a6035c06a801308ba2da4296834d02b605fc02a831f1c7209bc0c6822b055e041c5d884d50262004411182fb0096021c38581e30bf24ed2043c6f70bfa4c7c87d86428097102420d85370fca1f9c830871d009630cc6228ba1187d012e18f8769263d0046134803100a60d3406b80d500aa38e4296818d02b60c7c1578bb1026208ac0bf826f020e10d42828187002611745b484ad0e1a09ec00882b900961c2c0ea84531d461a94858859925be0a4c0ee8087075a045c5a3840f13f1045e7f0902d1e3a406414d91c2810f11745b48409083614dc3f287ef20c21c8c59a8c7f20ce33ac5d08ce880971bdc2fe931f059e1a8c14185c30b76190c0f4839506dd004671c82af04de0c7c00891590dc204cc2e186430836012a02ac05302fe14b40ce842704d200c4029852d033a0d7438286ff062e0d4c0bf801308ba12b4386834d022e07440f7850d08ba2da45d9853304fe1f94134803104760bd402a840f046235ec138405588ba14345b48bb30a661f9429684ad1f6a40c40438fe100aa09440d78a9883df035c1a6815b0c4a18d411a8ead009611440d841d184d200c4009870d00a6035c296819d0dfe1c141ae811708361904025405380a609a4018852d028b063418f834d02b6489c5d8823d0263189c312863105221c2a088c6390479014e13480310e1a004c1a6852d033a1bfc1ae80530316130c26781110262096c7c6413188ba1434296819d0e0a07445b48bb30a660d7425686a304fe04c4207814483a32da45d985330fca41843a38231062202641f285df082609c20a2c45d1fee3ed481a846f204a0dbc2e686b3205904c6296819d0e0a045e0a2845d16d204c2088c26900620d34029818b099e130c296819d06ba1c1418b801308ba2da43868409083618fc3208639252e0f6c17a81311dc204440dd80bb07cd04460f781110515014e009850d08ba2da4296819d0e0a2ecc29987e520c20d7413480310dfe0c5c256870d069a045c0298075244e053474b827f224a02ec1478655053a103c0e8429d84621d9450240538026143422e8b69176614cc3f290610a5a067418b84ad04d200c41a6805304b604fc6a683cd1a023504783865504621d94138c46d1495045e009850d08ba2da4296819d0e0a2ecc29987e520c20d7418b84ad04d200c4386834d0812106c31c929707b60bd408b8075029a449405d912d051e3c1c32a8231283229ea10cce3904e107b65488ad51b1a2b2201fc03f13d906de162922882cb1a041a240c1818214b42568b691fee3d2481a8fb501520a745934119818214b42568b69023104de283883706b504660e88f49015227ea071c2f504be09ac11d40c9945e0f5c51f407585920c5c12d813718fa08f40fe9149089100663a3801880a705349138d4c80270f4c00981b704d200c41a6807500a60b240bf8a7d045604840dd829506be19c4334821880a700b40098269006201d406a80d700a62b4a059c0c9146500ce01980b280eb00b400984fd036e09a401883170a4e0d340ad8075005643e41dc817d024242cc3388669036208f2059ca911af628f2019c747152200669478d7b1809004e1348031036e149c37f852d02320b2400c80d702fe10a400984b3006643a4059403381ae012a009c269006206dc009818d005a0e743828bb30dfe04641ff801908520d0c28785330fca41843f187b1106a05fc06b80d5018a0b241df85270b9a031c03c82af0456460421991930212059419f826306ee19fc1f180330bbe103c07182b1151900ce8168f49080a40642cd8033279d05965d985330fca41843a387e3106a004c1cc83e3092a177c33f80e3081a355c16a833702ca2e72071cbb30dba0b5418986eb01c506be3a38bb3251e35ec19440c7859207b200cc269006206dc016811907fe004c0c6839d0e0a2ecc37f834d24420d0c28785330fca1d1c00c840f04620c4404c821302fa29942e6847700f24aba00cc1b704d200c437f802d031a004c9108343069a4c5c0a0811907da14b41ff82c9073a006425990d71ef640941fe90310c6a012a00cc7051766143c29987e50e8e48841a680130dfe08942e684771ef640b400c8231062202640d78213000606ec0be40199ef6143c07380c7003215ec3dd8fe088ef0d3498b84830b9a0d341d48079268205f200ccbb30a661f94830874708ee4fec9fc801901c511de5d9928f14c60ca619480e287ff0b2420d86410c723b840254119836e004c382818d02321bfc21481448623298c1888a4a86870e743828bb304fe0d0a0a2c39d1766051420789ec823306dc009818d073a1c140984053894a2ed4029811880eb10ac1a6931702760504293815b094a11dc5cd8053054e2ec433480ef0a8a01d208cc11900450e761aa80a70ef64a2c9ce433f8a4e123421983f1045502c6058848c84ff0e743f1427b85a21dca109c1fd211106de13480310a5a01bc01680490339014e2158c8e80930d343938e39045631640be4031842601cc0188047036e11e4161825b067e1174382805304f61f8c142827f00920dc4a03427f8aee501a029cac500a62b1a13dd05b04fe) (ReplayFast.packedGroup 6 0x13f4144404b81822b02007c05904d200c45b483590836012c3138525221e1a4434b81471c36190c2e3800e80970164025836d00164e4c0618780800f0c5434182a1029e20443a2800680970d6420d826900620c8498f85fd0096199c0d884ab260604ca02cc52d0016066c37f852d0016066c06380bf042e0164066c2690062096c16180cd09ce0dc45bd91ed041d0336161825b04d200c418b85130a661f8c3f2914720c22dec57b93f91af6195488a8aaa80b3085c029805909ce28146d68b6480b3014c02c8a071b5a2d9a063c52d017e085c00580c7158e1bfc0cd40c780162abc562831309ce144494980c70a662ad418b87e504b60b0c830820122661b6a05fc0d1019a002c522809f801609a401882250dfe01b61b6811317e2055c29980bf0fca1b2c19e90611f22355c93887830b4603dc0a4831300da1b6c04f85e30b0219143948713101e18741fc8fd501f611a42218770819b03441b6800b04d200c406686ff0386045c28985330fca1fbc8308723004e144c08882bf285a14642014117956e2b1455f82ef15790336005852d0336034400581130a2602fc1b68058817f2dec57b80cd16dd016628985330fc620d482d833d19f2134c6bf9185025a19fc02c801f1b5a0fd405f89f482232cc459580cd15c9038e0058ab7167a111419e8b4281a3002c064c52d05b1031e0058a4481870d54239877a81832ae420d80d080a70cf402940b3805a0dac5ab40a9964e2b9484b8b30811b0e7c55d4087805a2d5c1bd8aa480eb2aec5478d8d155d015621782f280330d3c37786910031014e19a8b32809715642ad83b280831a04618403f89d2139454f403d8a2200f201bc24b13e900ce4f6802b9592092c568402184a60f8a00cc1a70475004e0958b428023072c5b2400b8016096c008801308ba09a4018834d02b614b400c825d063e02340c68bb116d245bc1ea81fd0446008406b818702fe09bc05783bd05f614dc3f29061005615dc385802703c200cc0e2808680670a4c32a85e515b900ae37b812927664f8c21b4021863e056c1a6825b17620084170870a8043141c11e862507750066005852d033a00cc296819d06ba002c12d801308ba09a4018801900ea3e32005c011002611741348031069a056c296800b0056008412e818d0a0239a48b781f3006e03540c39171233206ec01f81d517823a8c1de854925be07a201fc70b19e618ec0f4403787da28e401b40218a5a00840ce40378e161a8c67987cd02d10086015800b08720044009845d04d200c41a6852d0dfe1c141ae86a307ee1f34010817f015e29f4412822b0fc61f940dd8295106a1eac83080530006195400f8037153e1d945ad4037815200dc061402b801600441348031069a14b400c825d031a39a416882770472358c91e93d0803314b40ce80110dfe1c1401f400b8022004c22e8269006214b42568b690032002c015825d063e015406a80d7030e05fc13780af00821bdc0ea8ea32162012c14981bb010f45c4154404b869a038a020c0d701aa097422e870b0d4604a48b88039008207a422e86410a7e012a02ac2e107da11745b4852d095a0d3438586a30a0e015404380af206a3ed4237902506de173474640af8eea17ca043c63f0c720b3c0ff823e80ab141c1f6831f04ba0d340ad92271d2e07cc5d88129059e18c4770404ba06a3ed4237902480170064009845d16d20044134803105a200ac18f800b01aa035c0c3826f00961bdc0ea93831ac5002e134803105c20c7c134803104ba0b44296916f002611741a6870b0a0e002c02a80871a3605d41f680af04be09f419c40af869a056c5d88387059d021e11c82f503fa089c1544055863e0d340ad8183244e3a5c5d88387077a04da025d3ed159e4a4c56f400b863e002c004811b047204a417a933080574df400cc0110026117413480310a5a0c5c0c686ff0e0a0d74351828507ee1f8c41a804b0056035406b817f003e006406086410842031c03c82af00aa27ec0fd8a0680ab0a143f28ba708ba2da428681af08764fea015c01300221c1414287e3106a09a4018835d07ee063437f845d003e00ac13481110061014e320842100f20832025c01300221c1414287e50e8e09a4018835d07ee06340f6402b8232006620785f28023004400c808d04b6004c22e8269006214b40ce835d00563e340bf80748057004400c8153011a096c13480310e1a004c22e834d02b614b418b835d13c600ac025803382fe109a015c705062e096c1348031006600ac13381fd004604840438d0121d5012e258841b0096008c1dc92970c62450a025c25b1a8219a4025403388364a4499f93a921d5006600882690062004c22e852d003200cc0ce8e391cd2051411585ab14f900ce1a686ff06ba1a8c3e6802102fe29f41158121071606ec0d8835f0475008618b83ed04720bd40de81a6803300441348031069a14b400c818d1cd205148b782d1015e035c13b8218803314b40ce801109fa09a4018870d002611741a683170dfe1c141ae86a3223a1f3401980d7045604841c58087003243ac85f803909aa4a441ef863b00a9006622e852d0962006431d8052803309a401881b10e0a190c2ef849706ba0c5c286823b05ea400401086550a661f8c3f2883520c2032436b801927f5021e296840908362d2c25885370fb61f9432a8c4522e6)) (q (ReplayFast.packedGroup 6 0xae42de824080db0d1c15b82b302520ae404e836903d101a632a8007093a1a0441287e70e3a1b0435f82b90b7a090456840538e0a005c01e8b370822139401683d300e6001c5888047093a05b4036860d156e4d0c0218ae7014a03340298ad1008e0d1c01685070d9a056401b81e50476031406a817f030e0bd40ff8081077a137c15b8069085a0aac34f40cd8d02033c59c40c795ca029c1da8aee80e700dc0098073166d00f600b8047006e00f4066801d01c500f601b80c7158e1a2c01b8b5d09ca005c016803d082214d43f78723018e2b1c0038b21008e015c59980ad01c7092c57b40cd806e19ec063c017018e00dc0038b7b023220c43d7844116cd031e0bb80c881870b1c9144073a226152a00bc017006e281c0888a050a22474427380f9104e20c44fb818d20b620d43d789eb09a6461429a83f513f9005e00b811080a7126c59d40178e0a005c0298a01005a052c4fc4017825627dc4ff835506060b04271801680a7046c095404780a601cc02380c3160e00b4063818d152a1c145858f35160a07d457f40c780a6030c57e83c70199030e0298073008e11740618705018d030e039804700a600dc06140cd80a627c202cd0e90c85014e0298073008e016406681250b162a843828b6501c6099432f8ca315d90496066805900a601cc02381490676503c4fe89e90c2e1d9c18681331b6e3e4441c8409092e41842ba81248293033402c80730292011a099c33b005a04cc500414993d227fc79a81258e0a2812066c053019a04920a2cb610263052c5a3405980e606340298059019b162c1248b3880b3016406681310172180486989f88263014c4fb89fd05be27ea092c12504ca0332092c05300e6011c08dc49b13ed03364f7824513ed01660c6807280a700dc02c805302362aac01b8073008e3cd45b786d5019a2dd40fa8b5080b3046c01b805316f604940988b43065a00dc5a18073008e01645ba814b16a104c601b870516f5049601b811b155601cc023804b16dd014e08d8073008e049401b802d15562d74503803d00a5049601b84e909ca2eaa08dc073006e10540b08177006e429a068c037155501ce0398ab100e6034414c8073026103464f58073819201cc4f880d1067a2c2c273800f1605034608d807381a201cc09283d10ea64184064811904b200dc58b91d108a9046601b8b7b23a22c82068c007019204641e88757107e5024003803701a104de01b80cc8233032408c413388ce27ea098c037158d0496092812b806e281a08dcb0d006f001c01b40b384962b8a01bc0b3006e04ac02389f3049616a457140bf8646181484040b38dfe00dc588403f89ca2c5201bc6f7006e00fc2f88264807f00dc01f8b0b03ee1bfc5a08303049e031405f85a9158900fe01b86ff16820cb497f87910f5e099408d8824806f00fc27385f10cbe0f4c09880b30c320cb40e981c3006e2b92098c03f23a220c43d786ff13ee110459c412b8dfe291201fc6ff007d04a613083ea82432bd49458b64823304644f9411f9552012c5b6411b8be211c208cc5f11409045e1b889e915521cd45504113828e106c1f24111800e27ca07dc6810d0a338a07bc1d7156d016602c8aaa81c717c45b240d1964203362f88b7a818f2c1c2f88b0a81872bf424d8b0c81831e8c655833319c5016618684e900b102fe289832f054502ce97f8b1323a102be372841e81530c0c139409f815e0132046c577009901ce1348072810f102429a87e50e8e41840fc81a280eb3d2c001406d8a2612740d040178a22005a02cc50d093a0c6a00bc331002d014e20885d50a69012e84687470fca127c152821480630f5c3a68056804f069c2ee40198a4a075431386430b8e0062008c24b17fd003e20780cb06c1002e0af82b4800f002c296819b000e09a42318030800f001c00786f7004e001c00786f70aee00b418e800b0a6600443f187e50fde1bfc82d90610e46023402580530a32413c15c812d2759014e1018b3680971bdc01fcb4115ea092c5024027893a00b401f8b72801f003c24e800706f1003e003802d00162fc4013852d0096003c2bb85330fca418404680cd0335003e0258027055a003a025c007005a002c5f8852d05b215dc29987e30fca416c830808d0152014c701805916e900fe016831d16ae2bc42238b60802300b418e85330fc61f9482d9061011a00440548e0300e9009e003802d04d200c401f831d0c4e1e9c0058b690a661f94830804b00da1bdc0138bd724e501d60168b5716e60d2c578406d800e00b45b48705013d012e016831d0f4e2da429987e520c21bdc046403f800e00b40058bf10f4e09a4018822516d201b401f80e30a661f8c82d804b158e2dd4197927324e2380c062812d166606dc56f404b800e09a40188225001600b45b4806d007e038c5f887a70662012c02c8f911aae1e0c842927080b300b405984e50a66355c3f19169106a0c92025c02d158217441d5403f800e00b45b4826900620894005870500d9003e003802d00162fc401f85330fca1d1c04380750e0a038c19783ab03d62d72003c52d0016066c37f8059093a0f4c0058059093a012c134803106820c5c007821709fa125c21580bf16a22d3c5748313000e2c9412d838d058606649d3820f05ae2a72003c4e7114a10e41348031000e0a8454e8827023e1e2a05fc42b054e) (q (ReplayFast.packedGroup 6 0x272099c1331e6e0f2479d41ab82b6137c049818a834b0ea404e4199810e012c064819901ea0d8c0d0c24b01f106660648249010d061e18f83fa82cf13f427a83150e8e41840d18167082613541e041838286488433a86f926d102760c18b350e1202720c1c09d0dfa2d444fc818304962ba20c1c18703062d3a0c3c18703322c9427a8309066202741a982bf06ca087c1e29077185e145c32a810900de418c68b419995a6065c0cc87f103bd0666198809d06a61e343c7883520c23d5c3b2806f0b4a334a0cbc2c509a1061e54e89f9009600741248afe83071c0c04e41798a3e0cf482d883519f21baca04812d0cfe10f4037410d8146031c08680cc82db01ec042805f074904760538087023a05b405241778a4e129403e8b9b042219d20b6c0a30d060cdc041851b0dd620e48309079015105a603191b88153021c04f802f00961c1406480a7018e092c12480f901ea0e3c27f8655035a02a48388056812b146c095403d812a0bfa01bc03d006d055e1a382c702ae0bd4130823b032e08ac0b2c63507e1055e30482c71f19054e0b2872e829f1574a2a40ad815a0672067c3cb1ec2432406741198b8606aa044c677024e02245308f96822310fc08c408d822202320a5c2cd03cd052616281a4828b0bec260413788be3fd2020c685008104ce7f58ffb07963d02098c68102570cc48f840fb84da4c3c01140af815e03ec6874129805e021a092c4190095048607a824701f1047e06480870582047601780c6823718ec1f1804a823349143e880d0800f001c66b4117800e132a088c007182903fe0038ac281f3001c57940f5800e2c22068c0070941033e0038416819b001c5b540c9800e2cfa063c007163902de00388c28167001c5b840a7800e2cba052c00716f1028e0038aa6813f001c5bb409d800e2d32048c00715b502360038a3a810f001c5014083800e2d8a040ce8d07020e92039c187232a0672036c5b524920e4c135869e80d313dc9784053872205e2027c6d10da603ba026c04d16fa02945c0404d8142028c5fe404b800e0132023c585040e082c796403f807e07346ca900b0d6a412201fc6550fda365481f86bb201900f6003883c806f001c61b4015802a03ac0798f08806300c462d865f184100c632e8661184900be0038090805b1a041e1400f99fa001e003800f007e00bc016846515c500be01e802d04ca14340078037008e00bc24b849902222c642c780311629011e016803d0e0a2c7a021c531008500fe0168110801f00b40078a96806f00dc0168b20806313f42748087039100b601f8031008e00b4025849d04ca1b64027805303ea197c4fc8ca315d1014e0908a04809f003c08f89ff1ff22bba016c02d093a1b62023c00f022d00c601f803d009e00c2017c04704ca0c642aa802e809f13a40278053026e099401b8a071ff22bda027c4e9008e013c28885330fc61f9441a87470e9628140508af504ca09e43ef404f806e2dea018c04f09ce00c4029c5110bce14ca027c03f001e2aa2021c15b068e07dc18c909f05fe02dc130822b046500fe382803d801e4df2018c00f01a1007e06a8c58802f2ed413a8b9a801f011c00b80070062003c588801f003a02ca00fc03d003e001c0188b1f09ce003c5888017008e00b458a83d30822092c9ef8c0d15c618343469343161d003e00f800700622c7c273803d002e0634559833d001e2c5a018c03d0086076400f8471008600f4288803f003e2cc402b878d106a40ec33f801700620c0c15d87cf0c1a1e443d7905b0db2095c19886cb008e14d429b84bb06da125c04181f116ca0a1c562834d26ca4da2021c017007e013c2078043007a116c594404f80a6010e00f8b4108e2007c01f818d158a011c1a08b31007a010c57a830b0f11010e01e8337003e011c132801d0d1a02349f4403f807a00fc02181d9003e005c1258af4808700f400b804300d20634027840f157a00f4021804f002e00f48e8882720b603ac269404f89ce013a034c01700d2103c59c40698086014e273803d009f144429a87e520c24742021c01f007a011c5a0818d158a47b456e403f808e0d1c00f803d0a2207dc00e80ad011a027c29a87e30fca408c83091d11589007e01e8511000e005c0238037008600fc1b1805300d21e343c8905b106a1ebc81d867f22d20f4c027811d0296007c143840f0a6e125c55c936904c608ac62c819e809f001c03487910f5e01b4207804e80db144429a80c709c60c1407a8b2a80a7011c00b803f06c6010c01e800700d21e340298835081e01b409881db07a501b600b8007007a010c023803f06c601a4029840f0f221ebc027c5110ef6013a034c24b265a2b8a029c327007e4c7c0298047045e19940d884ab01fe17f4021803d0a22005c3c6879120b620d43d7903b0a6e19fc24b8069169611740a282870aae2ae2034d0d305d60b7405a4053808e005c01f83630086001c059803f008e005c1b18043007a092c053824c807f010c01e802d07a60cc4003849b007e0eaa021c327007a001c0298705263e2c4432a804316460af424e938700da0f4a021c01700a61c1459c840f064e4c7c0238363007a01a41e98043270e01b60a58b348087011c0648017007a014c1b18705064e4c7c59c840f00d20f4c91080d50286149c00385370fce1c745688655008601b433f86c10d7e) (ReplayFast.packedGroup 6 0xdc0fb802b0335004604886fd00220054012921f00510096168801500b6004403786fd27320112008c0150dfa0024253852105a21c0c0089217273203a490f805d02e2017c248802501624ce40818f5080230b442908009094e005437e9399006a487c929922500220b9c0fb941b008e01a401240479fd2000c7fb8f951e7610fc026820509c2300201ac05b00ba0fb402f80b08023005403d8011047a08ec1a6936c8023005490f82d1273200d41a68237037a004201ac01505a2494c90f9399047203040c786310042011c10e804d02662ff200ac009002a012c38182d1273203b401a8ad1159e2b742b88ad8808b1a8c0208f7501d63ffa014d39905a201bc3518041039900969cc82d1004a00a201ac4a9074e018c007c08b001e0372014c02908124e640764029809600a401a9399009610245de8045002a022c007404581e63c5c2048015001201840318f0f035a3c4c230806f0dfa148408180b0806b012c2a380299d0600da012c04b077e03c4004803507460e640148f3f1e6e3ce40de859f263200949e7403581d600d4129921f1ede017c02e81171eca3dac7ae8f590b5a118491c87a50fa603447b4403581e206f479e805b244a3ca40558f3680530e641d180eb04a6487c7b48f6b1ee2011408b859f0afa3d6401a92470b7d00260258009011a066c014819c80570d3411c400f800a036a004c02b2732021420e809b059603b405c8601002a003c03180088137021420e801501ce492c04d85470359039e9cc8085083a0b4407680b90c0206a42e785b3001f06540078bbc80233db40738f3b032a04ec50b80cb00222ce209dc0b9009500561689399002904de7c493391f0904c619d910c81a310fc068411d8836012a08bc16b1aed043e0bc878c81fb109407e8ff108de401a07ec461026d03ee183857e818341ec11c40bb82da010a057c705013d022628b813080e30afc617406d869203ea035d3fd0181019e27a81a280cb024c0c040598706137a024c0d90d2a44a493a83b901c9010e1d7809c80731804021402d82ae31f2014c087031a007401b401f869a4d0c116804b01ae03540bf860126220b9415b83a12326053c0364009a47e0162003c1b7033a027420d81b7021e14a40ea8ea301521b54094917f059a00a408f86d9003e00b400482f9029a135425c8006805b06dc087852903aa3a8c05486d5025245fc16680290c4e047c0168a39120a06dc08780a90daa047c014852902520b340ea8ea322fe001400f802d1472141401180fd02ea0b9c127402d803e1b6406b817f0456001c21784b8800f12b40038ff3200a11847d84005837600142918529021d001601680050c02027420d834d007201240c78f2503be4a4422b818a8093027420d8005005a00e408b81d50c761bea01cc02d037600141ec83dd0c0217e42fe85ed013a106c0ad8039028e013c2a484df085a12b40ea834d031e3c940ef90bb031601ac22b8ec7034a173431782d1273208ec1af80af011100e62a385c10c4a056c385916f0052137c0d2823d007208ac21784ac805b06ec00283d907ba17e42fe85ed013a106c0ad852705ee006493f84a70e1500662fc81d1028d001604e841b001e001400c818d005a018c1198f248033003c002809d08360d3400c8523009201940c580d702d242542a38457252101961a681df00ca20548dc90c08093063c00cc00f000a00a40874005801e027400c80050b9a01c4033801d0a0a0124166816f031e0904371870a80cf003c04e8019000a106c2e6807106fe0e040ce84f9094e05441ef83b9004602ec0cf82630e1a05dc03386a080e306440e24005813a003c00c83810836487c0028071022f07140874071894e0eba002c005013a003c293841b072e0f3c247881505d1001604e800f0702487c00c837f08360d343fc848925da4c5c0bb83af012206440c7870305a24e6431a9095047601ac763939500623ff40388fdb1e320014809401986fe106c00c410f83861c2a016d1b9260642ea014c52906ce0752007c00f021e047404e841b069a04ec37e85230322063c351806f05a24e6499f81df0316460401280af005a00a47ff81171fdd02be35181cb015e092c0a9413b801e024208ec01d03ee358c08e81f70276027420d834d0a46062c1298547035a18d484a413b869a1e82087c00f013a043c20d83a7094e0242087c527069a00e48dd82530315003e04e841b0b9a38f43218625001e04ec087814106ba074a0a0c527094e05fc058413b8a4e02742e6841b069a062c0a0813b016a047425383a483a3013c9b0410f8a4e03541f8819f045605dc0588433094e1254043802f01c2043c8af9248801f027420d85cd0c86076400786250b9a106c2a38e8c801f02742e68e3d0d4608940e8800f1fea40340148579286a3f720ecc1d9013a106c2e686430c4a188471e81db059a1c3414893c50a46063c1a681df0316115c76381e883bf3a5c0a680ba83b71a8c0c8818d0e0a0b24110800f024e001c0868fa683b3027420d85cd1c7a0e9425480a90daa4eea0ebc1d71e5e081c7a341d7840a082c7e441d382520b320e8c1b7023d07367a280f11ffd03b60768f1501e23c0a076c0f301da3cea0e5cfff01e63c6a0e2c18d0239070e36a80a881d303a40dec0eb01e23c820ddc191036f063437f811c835f18ec1f141ad875a)))) (q (q (ReplayFast.packedGroup 6 0x1a5403f804a802b0ba40484011806606540228007010a18d431d80b105a602440ad85c70b82013c168906b005e034c08d8011002a27bc073807507de043c7aa82071e65043e10582051fad00460228253002102c60178635023602441a680a3010a171c2e080a5008a425411d80d3034e043c0bf918901621a8c07e806e821f024417e9399053e043a08dc02f023a0114048834d01da3cc408d411d808a0042042c03301220114042802f032a0d3408e801124f243a403180ec823b01140428066823300cc0ca40a9a17a46e42c340338066012a02fc08500be0dfc90f814721a5009e26a80268067024400e80328107020c0c34091823202445de89ec809b34440268d0c807702a4215803a8233001c052811906a228fa08cc09b014a4e0407b411780f201dc011410fa7ca413411d410d9eea3fbc80683e91fb9034e0b980108033034c00c40cf81e2033a081c0a5003d01fe2e0807e82030a5c5c58b4081ff000482f407f80c2171c03f4067805e010a016c0450c8500461d3809c800f026c59c8067008a00bc04d80a7014a001c1e9809f00962d945b3802d15420044821400780de001c59c8b5f16ca0a345b3400787a627f459c8abd16ce4b5c003824916522c5c581838d15ad019e052809b01fe0404033819513fa012c55e8b67000e2c5c1258def15d9019e08080a7013e019c0258aa103ea2d92033c045005e027c0438101085603fc05280a7030606e4033804b15422d940b3855e80cf350c09a8baf19ee019c2fb410181fe029c04d8101013e00b65af89fd15422d94016865d1e6a2ca46518b17002a065c576410193fa029c5b280ff014a2af45af8b67065e07041248ba120ee2ca41218b0281ff026c59c40278862009a07cc077035903d65fa851d1a8503ce83b8a8a81932afc51280c9143d03be50f9423070903b6051818a81d3367485181b281cf08740eb89ee81c748a4a2882b281b70c1c3e740d18572079c9cc402781de06c401340cd80c2057c83f40c9805a2872061c5912161023621580c280030234000407b80f60002003c007000101a60348000818f50740004035806a0002061d19f000103068908000817f15bc00040b9a16e000205bc7dd000102ce2908000815f128c00040ad89520002055c4a7000102a627b8000814f1c0c00040a58dfa0002051c5230001027e0c7800081371c24000409183220002043c5410001020e27d800080c313e400040578002039403d40478a7a000201bc0010a4213ec0ac82810122137a017c547000100ae11d8169047100260c98001810e00bc063803701fe00ac0c680a30106000400480a501523204053402b8192068401b80ff000202a400480a50192029c02583bf016e011c01780a3018e020c0158056806f00dc37b809f005e031c18780830196026c03080c881371bfc01bd23b014a026c053808304b200dc07a409ba5ba032c041409180c64372046c093011642da03dc433050100e67f6900b200a04447cb402d86561bc2003c10f26590006004807b031a0244163800102ae00b411e80c303fa04fc09c816500450006025807b01220b1c094818d0072001c27e83490856488431e92b102462ed4279808d0da21b4c000811903d1023691081430a4e0d240ad84df03560edc15980230d2a0464315407b81921c2c0cc931a807304a403d80a3011a00e4066407b831a01ea046c0af00f704a406380c9025201ec04680cd013e02940cc811f01460434277408d819a066c0438f350096028c125804701f101ee37f8009033501662268100807b00f402c4047810e0634064801d008d01a627c923280c30b0447884bf0f1a12d4718405da006402202dc1af008501360e48d06807b00f426f4037806e47b4048402980522b9a01ccf35018d002602280870dfe032401c80090139011e12480f4808b047404e40098012092471e80f4807303240258601034100d620c84a905ba0e94021805f00f202d401191230126084a003c709008a00e437f80a5000e04840434007814e02cc02580070069011609480450dfe007a022c0b30e0a027c0638083008a1d9ca0487df01ea03fc306818d0122055c11e40458cbe020c41c883f20c21d5c3b280a3031a03fc1438086807302bc043802f01661bfc05280c7010601140c680a30072029c19b910c80730634051804b007204c407a4045810e03fc06592f6806b4b5c07f402b8a360cc43c6878f106a1d1c830903b0dda1a242d1860f0eca104c6ef846a803f00d45bd8045140e029401b8ac70a4600ac5a1804b049600541248af7161a063c3868aab164213d43ad801e808b0294022870316f5011601b8ac7008e00ac5a18a0700960114590870d01c501160228aab00562d0c599832b0815011e503802b0f81011601b8ac7031e029201bc02b006e2bdc5a1832f014a012c300870316f6011458681f7003a2aac2058b2120aa06d456f40458056112a01bc02b04522d0a01ac703014900ae38480a480532a6c05089f6804b0b8c90d4015802a002601b8bbd015a002200ad207177a012c0488ad10dfa092c56f8ac90662063c3868a9108162b32008c167107100260088009024a005404680370022066c0ce818501ae009400680bf0c664252012c037033a0c8c00a808d0336035406b818503ee008c012816b0d720572012c037033a3bec0254015811a) (ReplayFast.packedGroup 6 0x1ec24880230cfe00340048102802f03c41be4009800e029c04d8008801b029c04d80a5013e0354035810324ce003441c803b06f9003605180a5013601ac28d926702560102004c51b102203bc04d8195014e029400f80330011002e0258003004e001400784ed01390016001800501be000c002800d0116002c00b84310096027400a804500d2015c31880bc802f011c0018005001a05fc045800b01360bc40178087013a137c24686d106fe015c025400d804e0372005c02701260372002c003004e002c049800d000a008a006c0470016136c26a83b100220d1c00180c5004e00bc053809b013a00540528045001a006c1c9813d04c20ddc1bf8109091e0e247c6800721ba019433f86950572027c1df8147024e00b486984390c1a08d404c815d060200940188407096a00d42278163009a33743a480fb0efe005a01ac0a7013602945cf8bb90a862e5a018c09b013a02943d987b70e8e1df43918163173e2e5c1ab801785b6005a012c51b0e361b9a005c02f010e0274005800d00360dfc024400b868e009c002802303fa08ec318800301160114034804a800b00bc04e80150022011403c8042800700c41f68003010e0122001c005004e000c0254005808e136c26a803100c21884318800501360bc40178087014e027400a80a500220114005834718fa009417a81fd007a00d433b80d90362165c028804303ba03940714027805e027400a8011008a0e0407c4003813a00540188005002200d462c801d077e13541d880610c621834003809f08ba00bc053809b014a01140128043074a434c03c811706ee482c01f8269055e041c096848900ba03449d18655004e000c0278039096a146c07a8bdb0c162f7201cc04f014e026c20387b320c200e2027c51d00a5009e053809b014a013c06491d9004e29e2001c00701962afc017804501d6000c031806f203240bc10380e880df1ac480f81111f3d018e04e8015008a01bc03f843f20350176002809f0062007404e8015002200d404d80610c62011401780430c1a077402e837d00c603ac81c407f805e027400a804501d640b2037c09d002a01140758f9a80c700bc053809d002a029409b405d805e027400a805d1ede3dc43588f7480bb00bc04e8015008a40e4003802f014e026c04e8015014a0fcc08680eb00ba27bc064820923b205ec53c403f813a00440228015005e010c03c80a701360294166867703ce073c070803e80c308f4018c045013a01fc04380310093006402540318092018404e8011008a0054017804300f201fc018860d005a001404780bf26de0232024c061013a00440228015005e010c03c807f010200c4306802d000a027c043809b2416012c00c80490772020c9b7403180e2004401881dd00c2027403b8079000a027c0c48045013a01fc002809f005e029c04d8015014a01bc9058063009602d41c9813680df0294037862d0ab6175c2ec81cf012e020a018c09d00e20014018837f011b0124025406f813a00540228f7f1ef23e2c0678f268093011c04e801100ee01e404d82f1005e021c00a80a500320ee41db862d005a051c04780490106052a018c09d005e00540184061800a01bc025404190724184053809b0081001604e809b032a011400a80612442021c052807f0096001400c83d9076e18b40164061813a01c403084ed009501c6017809d002a0232030c04700960274052809b032a4884048806b002201e40038077014600bc05390d30172177c26a83b902fa067c01182ed091e041c33f810900e205540e3806110520282030c1c700c20286053809b1681018605180a7014a0d5c07d806101422bd2038c0a70136029454a81c7194a32a40388cc08147029c04d8100812302740088079013606541a6817d0426012a046c045008501863c6878f106a1d1c9338a8d2586285200cc047008a0064060400b868e002a02bc061022501462e480508037006c02b4085802a041203fc0ab24fd0156056805480eb1004008406f8d7a0272033c72b00210166324805880c702bc046405f815e031a02dc60126220042005c31f07120b1412d800b266a0392027c04f067a0cbc53c404f943e0cc4513403ba0c200ec020cb4115ce4c8459d403b84962bd45d08aee80732adc55f8ba1158900ce12580330a3e2aba004c00902c202dc96e8b228067092c572836515e9009e0798a8c804302d473440158b9a004604d8033032a0044022802f002a012c3008115017500560258015005e02441a68021004e03b406b8039217a0512013c02f012205fc013803980220214018c0450749009e09f91b90479008600880450042453402140218122001405286a327320b44037834d0022011407680fd245a1664020900d1e8a3ffc7e88fee802b021c0178091069a028c0538011010a00cc052804508ba0054777933f0076167401382d12732012c097804f01da0e94010837f07c218c493a823b25da0d7c0188038809f0214048817f21a618c411e4027802a00cc051802f00764cfc04380a700220214022922102860e94025804507c2008402f92750186036200ac011008a019a008c085012201142e085c7009e00441cb839b002a018c29f909b016618d431d802702320d3403a823b05ea0b9c043803d000a016a03ac0910022005429f80850b8e170431d802701660e5c0228143091e)) (q (ReplayFast.packedGroup 4 0x41e980a701360274052804b003e281428b824b15ea021403a860d032a2aa406d8829000b011c008825b058a34b4000809d1b420524042860100b601648a48531019a01b2001c0a701362d04001822501360294002809f01ed0016002800107a6026c0528011000e06d4004819706ea20e4009400981362a6a003c09b1536012c01780a701360274227837308464112002c003013606fa001c09b13ee026c57e8003014e026c052804b003e2b9c5a0801d0c0207dc00280071536019c5918c81162100160fb8001005e027400a8045068e00ac1d24003800e000c04f80a701362d04025802f0136027454d8ca3089e0952001c09b032a058405b80cb00020f4c05292f7003d00060018005102a011c004809f000210ac0028003005e027402f807d0e8600da004c047000210ac002800301360bc404e80a5032a05fc02f807d06fe1d0c97686a100e62e6c2b59350800300140018027005e021c053809b013a02940088007102a012c007800b00e200241bf80190002434c07f9275022e177c0a3809f0cfe4ce432791930212003415c80170142071c54d40178146029404a801e801b028c017809b013a00547a6800d0206146c0958028801b011404e8015005e3d4404d801680130274008807100f2002c0018027000a205400380c5005e) (q (ReplayFast.packedGroup 2 0x12c04d801104920024005810b15f218040a480052416434a005c009013a0044052801f0006001c184800107a6022415c807100ee00bc00a804501520e92004c00300020f4c0038309014a007c124824b0112145c1b2804b00222b9457d84750c02376a003c007000600041e980a7014a116400f40078006) (ReplayFast.packedGroup 1 0x220274052802f00020f4c00180070096007c24d828d00e201dc00289ff13e6113c02a802113d10016001809d014a007c00083d30936)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34631 : (runProg 6 (evenMask 217) (s34631,get4 s34631 0) p34631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h60 h64 h72 h76 h80 h83 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s34631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,Z7712,(R u1 Z3 1)⟩,⟨Z1091,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1091,Z1091⟩,⟨Z1999,(R Z5320 u20 20),Z1999,Z1999⟩,⟨(R u120 Z2776 120),Z6212,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4054 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1347,(R Z4869 u72 72),Z1347,Z1347⟩,⟨Z2223,(R Z5483 u103 103),Z2223,Z2223⟩,⟨(R u60 Z3005 60),(R Z6533 u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4228,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R (R Z4970 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z5701,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3300 128),Z6713,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4450,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1800,(R Z5079 u20 20),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6016,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,Z7149,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7751 u98 98),(R u65 Z31 65)⟩,⟨Z1146,(R Z4775 u72 72),Z1146,Z1146⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5345 u20 20),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2817 120),Z6272,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z261,(R (R Z4079 u12 12) u76 76),Z261,Z261⟩,⟨Z1376,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨(R (R Z2264 u12 12) u36 36),Z5526,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3047 u124 124),(R Z6560 u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4282 u20 20) u103 103),Z505,Z505⟩,⟨(R u93 Z1533 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z5772 u36 36),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,Z6890,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4556 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R Z5148 u36 36),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6062 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7824,(R u65 Z67 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4799 u72 72),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2152,(R (R Z5376 u20 20) u36 36),Z2152,Z2152⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6386,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4100 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u60 Z1426 60),(R (R Z4931 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),Z5586,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6608,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z556,Z4334,Z556,Z556⟩,⟨(R u93 Z1581 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5831 u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3420,Z6987,Z3420,Z3420⟩⟩,⟨⟨Z926,Z4618,Z926,Z926⟩,⟨Z1930,(R Z5203 u20 20),Z1930,Z1930⟩,⟨(R u120 Z2660 120),Z6106,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3706,Z7517,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4015 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R Z4831 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z5411 u20 20),Z2198,Z2198⟩,⟨(R u60 Z2962 60),(R Z6434 u83 83),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4138,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z5657,Z2329,Z2329⟩,⟨(R u128 Z3195 128),Z6658,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5976,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7087,Z3495,Z3495⟩⟩,⟨⟨Z1031,Z4704,Z1031,Z1031⟩,⟨(R Z1972 u98 98),Z5278,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2742,Z6152,Z2742,Z2742⟩,⟨Z3756,(R Z7605 u83 83),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,Z7718,(R u65 Z19 65)⟩,⟨(R u24 Z1110 24),(R Z4753 u72 72),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2030,(R Z5327 u20 20),Z2030,Z2030⟩,⟨Z2780,Z6220,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R Z4887 u72 72),Z1353,Z1353⟩,⟨Z2235,Z5497,Z2235,Z2235⟩,⟨Z3012,(R Z6540 u98 98),Z3012,Z3012⟩⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨(R u29 Z1504 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2381,(R Z5731 u103 103),Z2381,Z2381⟩,⟨(R u128 (R u120 Z3310 120) 128),Z6737,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨Z767,(R Z4483 u103 103),Z767,Z767⟩,⟨(R Z1813 u103 103),Z5097,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6024,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3596,Z7156,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,Z7779,(R u1 Z37 1)⟩,⟨(R u24 Z1153 24),(R (R Z4784 u20 20) u72 72),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2107,(R (R Z5353 u20 20) u36 36),Z2107,Z2107⟩,⟨Z2828,Z6288,Z2828,Z2828⟩⟩,⟨⟨Z267,(R (R (R Z4083 u12 12) u36 36) u76 76),Z267,Z267⟩,⟨Z1396,(R (R Z4919 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2279,Z5540,Z2279,Z2279⟩,⟨Z3051,Z6572,Z3051,Z3051⟩⟩,⟨⟨(R Z509 u76 76),(R Z4306 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z5794 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4564 u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1867 u98 98),Z5163,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2589 49),Z6070,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,Z7312,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7840,(R u1 Z90 1)⟩,⟨(R u24 Z1209 24),(R (R Z4805 u72 72) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2158,(R Z5383 u20 20),Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R Z6408 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,(R (R Z4104 u12 12) u76 76),Z308,Z308⟩,⟨Z1450,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1450,Z1450⟩,⟨(R u109 Z2316 109),Z5592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6616,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),Z4343,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1591 93),(R (R (R Z5014 u12 12) u36 36) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5855,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3454,Z7009,Z3454,Z3454⟩⟩,⟨⟨Z931,(R Z4626 u103 103),Z931,Z931⟩,⟨Z1936,Z5223,Z1936,Z1936⟩,⟨(R u120 Z2667 120),(R Z6118 u83 83),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3716,Z7534,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u72 72),Z141,Z141⟩,⟨Z1307,(R (R Z4841 u72 72) u103 103),Z1307,Z1307⟩,⟨Z2205,(R Z5423 u103 103),Z2205,Z2205⟩,⟨Z2982,(R Z6494 u98 98),Z2982,Z2982⟩⟩,⟨⟨(R u24 Z359 24),Z4164,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1487 93),(R (R (R Z4956 u12 12) u36 36) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R Z5665 u36 36),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3233 u64 64),Z6674,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z696,Z4404,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5036 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z5988,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R Z7118 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R (R Z4733 u12 12) u72 72) u76 76),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R Z1976 u98 98),(R Z5290 u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2757 u56 56),Z6164,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3761,(R Z7689 u98 98),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7725,(R u65 Z23 65)⟩,⟨Z1127,(R Z4761 u72 72),Z1127,Z1127⟩,⟨Z2045,(R Z5331 u20 20),Z2045,Z2045⟩,⟨Z2802,(R Z6244 u83 83),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4066 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R (R Z4905 u12 12) u20 20) u76 76),Z1357,Z1357⟩,⟨Z2239,Z5508,Z2239,Z2239⟩,⟨Z3037,(R Z6544 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z481 u12 12),(R Z4258 u20 20),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1508 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z5752,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z6798,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z813 80),Z4496,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1849,Z5110,Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6038,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,Z7165,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7799,(R u1 Z41 1)⟩,⟨(R u24 Z1158 24),(R (R Z4788 u20 20) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2121 109),(R Z5362 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z6362 u98 98),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z283,(R (R Z4087 u12 12) u76 76),Z283,Z283⟩,⟨Z1409,(R (R Z4923 u12 12) u76 76),Z1409,Z1409⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5544 u36 36),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3060 60),Z6582,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z531,(R Z4312 u20 20),Z531,Z531⟩,⟨(R u29 Z1557 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u16 16),Z5802,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩,⟨⟨(R Z907 u20 20),(R Z4588 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1871,Z5173,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6080,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3680,Z7350,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3990 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R Z4815 u72 72),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R Z2183 u98 98),(R (R Z5391 u20 20) u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2939 113),(R Z6418 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z320,(R (R Z4118 u12 12) u76 76),Z320,Z320⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z4941 u12 12) u20 20) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z5606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6634,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z564,Z4364,Z564,Z564⟩,⟨(R u93 Z1595 93),(R (R (R Z5020 u12 12) u36 36) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),Z5910,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3460,Z7024,Z3460,Z3460⟩⟩,⟨⟨Z953,(R Z4644 u103 103),Z953,Z953⟩,⟨Z1943,(R Z5239 u103 103),Z1943,Z1943⟩,⟨Z2681,(R Z6132 u98 98),Z2681,Z2681⟩,⟨Z3726,Z7542,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4042 u72 72),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1327,(R Z4850 u72 72),Z1327,Z1327⟩,⟨Z2210,Z5449,Z2210,Z2210⟩,⟨Z2992,Z6508,Z2992,Z2992⟩⟩,⟨⟨(R u24 Z369 24),Z4194,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1491 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z5675,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3245 128),Z6682,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4420,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1734 u36 36),(R (R Z5042 u12 12) u76 76),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2518 113),Z5998,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3519,Z7122,Z3519,Z3519⟩⟩,⟨⟨Z1042,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1042,Z1042⟩,⟨Z1984,Z5302,Z1984,Z1984⟩,⟨Z2768,(R Z6184 u83 83),Z2768,Z2768⟩,⟨Z3765,Z7698,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,(R Z7741 u98 98),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R Z4770 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2067,(R Z5339 u20 20),Z2067,Z2067⟩,⟨(R Z2808 u56 56),Z6260,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4072 u12 12) u76 76),Z247,Z247⟩,⟨Z1368,(R (R Z4909 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2243,Z5521,Z2243,Z2243⟩,⟨Z3043,(R Z6552 u98 98),Z3043,Z3043⟩⟩,⟨⟨Z495,(R (R Z4276 u20 20) u36 36),Z495,Z495⟩,⟨(R u93 Z1528 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z5762 u36 36) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,Z6836,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4527,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1853,(R Z5128 u36 36),Z1853,Z1853⟩,⟨Z2575,(R Z6050 u83 83),Z2575,Z2575⟩,⟨Z3633,Z7265,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7806,(R u65 Z62 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z4793 u20 20) u72 72),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2136,(R Z5372 u20 20),Z2136,Z2136⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6378,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z293,(R (R Z4094 u12 12) u76 76),Z293,Z293⟩,⟨Z1413,(R (R (R Z4927 u12 12) u36 36) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z5567,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3067 60),Z6596,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z550,Z4320,Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5821 u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3395,Z6983,Z3395,Z3395⟩⟩,⟨⟨Z922,Z4596,Z922,Z922⟩,⟨(R u109 Z1906 109),Z5192,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6088,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3689,Z7380,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4000 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1278,(R Z4826 u72 72),Z1278,Z1278⟩,⟨(R Z2187 u98 98),(R Z5398 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2952,(R Z6426 u83 83),Z2952,Z2952⟩⟩,⟨⟨(R Z347 u72 72),Z4130,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1472 29),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z5638,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),Z6644,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4372,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5024 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2506 113),Z5956,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7042,Z3467,Z3467⟩⟩,⟨⟨(R Z960 u20 20),Z4672,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1960,Z5256,Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z6144,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3737,Z7559,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z183,(R Z4048 u72 72),Z183,Z183⟩,⟨Z1341,(R Z4858 u72 72),Z1341,Z1341⟩,⟨Z2219,(R Z5464 u36 36),Z2219,Z2219⟩,⟨(R Z2996 u124 124),Z6518,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4208,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1496 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z5688,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3293 128),Z6692,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4435,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1787 u36 36),(R (R Z5050 u12 12) u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2523 49),Z6008,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R Z7133 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z4741 u12 12) u36 36) u72 72) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1993,(R Z5316 u20 20),Z1993,Z1993⟩,⟨(R u120 Z2772 120),Z6200,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3774,Z7706,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,Z7713,(R u1 Z5 1)⟩,⟨Z1095,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1095,Z1095⟩,⟨Z2001,(R Z5322 u20 20),Z2001,Z2001⟩,⟨Z2777,Z6214,Z2777,Z2777⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4055 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1348,(R Z4874 u72 72),Z1348,Z1348⟩,⟨Z2224,(R Z5486 u103 103),Z2224,Z2224⟩,⟨(R u60 Z3006 60),(R Z6534 u98 98),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4234,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z5717 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z6720,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4466,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1801,(R Z5083 u20 20),Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z6018,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,Z7150,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7761 u98 98),(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),(R Z4777 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z5347 u20 20),Z2083,Z2083⟩,⟨(R u120 Z2818 120),Z6276,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z262,(R (R Z4080 u12 12) u76 76),Z262,Z262⟩,⟨Z1377,(R (R Z4914 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2269,Z5527,Z2269,Z2269⟩,⟨(R Z3048 u124 124),(R Z6562 u98 98),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4284 u20 20) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z5788 u36 36),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4558 u36 36) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1864,(R Z5150 u36 36),Z1864,Z1864⟩,⟨(R u49 Z2586 49),(R Z6064 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3644,Z7280,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3910 u20 20),Z7825,(R u65 Z69 65)⟩,⟨(R Z1200 u83 83),(R Z4801 u72 72),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2155,(R (R Z5377 u20 20) u36 36),Z2155,Z2155⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6388,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4101 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1440,(R (R Z4932 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z5588 u36 36),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6610,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z557,Z4336,Z557,Z557⟩,⟨(R u93 Z1582 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 Z2478 128),(R Z5837 u103 103),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3427,Z6989,Z3427,Z3427⟩⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨Z1931,(R Z5214 u103 103),Z1931,Z1931⟩,⟨(R u120 Z2661 120),Z6108,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3708,Z7519,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R Z4836 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R Z5417 u20 20),Z2199,Z2199⟩,⟨Z2965,(R Z6436 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u103 103),(R Z4152 u36 36),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z5662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z6660,Z3209,Z3209⟩⟩,⟨⟨(R Z692 u16 16),(R Z4391 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5978 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7093,Z3496,Z3496⟩⟩,⟨⟨Z1035,Z4708,Z1035,Z1035⟩,⟨(R Z1973 u98 98),Z5283,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2743,Z6154,Z2743,Z2743⟩,⟨Z3758,(R Z7609 u83 83),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,Z7720,(R u65 Z20 65)⟩,⟨(R u24 Z1111 24),(R Z4754 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2032,(R Z5328 u20 20),Z2032,Z2032⟩,⟨Z2785,Z6224,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4062 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R Z4888 u72 72),Z1354,Z1354⟩,⟨Z2236,Z5498,Z2236,Z2236⟩,⟨Z3015,(R Z6541 u98 98),Z3015,Z3015⟩⟩,⟨⟨Z466,Z4252,Z466,Z466⟩,⟨(R u29 Z1505 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5736,Z2382,Z2382⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6740,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨Z776,(R Z4484 u103 103),Z776,Z776⟩,⟨(R Z1814 u103 103),Z5100,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6030,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7789,(R u1 Z38 1)⟩,⟨(R u24 Z1154 24),(R (R Z4785 u20 20) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2110 109),(R (R Z5355 u20 20) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R Z6350 u83 83),Z2831,Z2831⟩⟩,⟨⟨Z270,(R (R (R Z4084 u12 12) u36 36) u76 76),Z270,Z270⟩,⟨Z1402,(R (R Z4920 u12 12) u76 76),Z1402,Z1402⟩,⟨(R Z2290 u76 76),Z5541,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3054 60),Z6576,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4308 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2433 u103 103),(R Z5795 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4566 u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1868 u98 98),Z5164,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2590 49),Z6072,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3672,Z7318,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3984 u72 72),Z7844,(R u1 Z91 1)⟩,⟨(R u24 Z1215 24),(R Z4811 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2159,(R Z5384 u20 20),Z2159,Z2159⟩,⟨(R u113 Z2928 113),(R (R Z6410 u83 83) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z309,(R (R Z4114 u12 12) u76 76),Z309,Z309⟩,⟨(R Z1460 u76 76),(R (R (R Z4938 u12 12) u20 20) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2317 109),Z5599,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6620,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),Z4346,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1592 93),(R (R (R Z5015 u12 12) u36 36) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z5856,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,Z7011,Z3455,Z3455⟩⟩,⟨⟨Z932,(R Z4627 u103 103),Z932,Z932⟩,⟨Z1937,(R Z5225 u36 36),Z1937,Z1937⟩,⟨Z2670,(R Z6120 u83 83),Z2670,Z2670⟩,⟨Z3718,Z7539,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4026 u72 72),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1321,(R Z4842 u72 72),Z1321,Z1321⟩,⟨Z2206,Z5426,Z2206,Z2206⟩,⟨Z2989,(R Z6496 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z363 24),Z4172,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1488 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R Z5670 u36 36),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),Z6676,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4414,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5037 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5990 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7119,Z3503,Z3503⟩⟩,⟨⟨(R Z1039 u83 83),(R (R (R Z4734 u12 12) u72 72) u76 76),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1978,Z5296,Z1978,Z1978⟩,⟨(R u120 Z2762 120),Z6172,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3762,(R Z7692 u98 98),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,Z7727,(R u65 Z24 65)⟩,⟨Z1128,(R Z4766 u72 72),Z1128,Z1128⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5334 u20 20),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z2804,Z6252,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4067 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,(R (R Z4906 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2240,Z5509,Z2240,Z2240⟩,⟨Z3038,(R Z6546 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z483 u12 12),(R Z4262 u20 20),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),(R (R (R Z4981 u12 12) u36 36) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R (R Z5753 u36 36) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z6830,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z819 80),Z4510,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1850,Z5113,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6040,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3619,Z7207,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7800,(R u1 Z42 1)⟩,⟨Z1167,(R (R (R Z4789 u20 20) u36 36) u72 72),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R (R Z5363 u20 20) u36 36),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2869 120),(R Z6364 u98 98),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z290,(R (R Z4088 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1410 u83 83),(R (R Z4924 u12 12) u76 76),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5552,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3061 60),Z6584,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4314,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1564 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5805,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩,⟨⟨Z908,(R Z4591 u103 103),Z908,Z908⟩,⟨(R u45 Z1873 45),Z5176,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),Z6082,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3682,Z7351,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3992 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R Z4816 u36 36) u72 72),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R Z2184 u98 98),(R (R Z5392 u20 20) u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2942,(R Z6420 u83 83),Z2942,Z2942⟩⟩,⟨⟨Z323,(R (R Z4119 u12 12) u76 76),Z323,Z323⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),(R Z5610 u36 36),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6636,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨Z1606,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z5935,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,Z7025,Z3462,Z3462⟩⟩,⟨⟨(R Z957 u20 20),(R Z4648 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1946,Z5240,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6136,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3729,Z7543,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4043 u72 72),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1329,(R (R Z4851 u72 72) u103 103),Z1329,Z1329⟩,⟨Z2212,Z5452,Z2212,Z2212⟩,⟨(R Z2993 u124 124),Z6512,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u24 Z372 24),Z4196,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1492 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R Z5682 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3246 128),Z6683,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z715,Z4424,Z715,Z715⟩,⟨(R Z1735 u36 36),(R (R Z5045 u12 12) u76 76),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2519 113),Z6000,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z7125,Z3531,Z3531⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1986,Z5306,Z1986,Z1986⟩,⟨Z2769,Z6192,Z2769,Z2769⟩,⟨Z3767,Z7702,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7742 u98 98),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R Z4771 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2068 120),(R (R Z5342 u20 20) u36 36),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2809 u56 56),Z6262,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z251,(R (R Z4075 u12 12) u76 76),Z251,Z251⟩,⟨Z1369,(R (R Z4910 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u60 Z2245 60),(R Z5522 u36 36),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3044,(R Z6554 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z502,(R Z4278 u20 20),Z502,Z502⟩,⟨(R u93 Z1529 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2396 45),(R (R Z5763 u36 36) u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3331,Z6837,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4553 u36 36),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1854,Z5133,Z1854,Z1854⟩,⟨(R u49 Z2576 49),(R Z6052 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,Z7810,(R u65 Z63 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z4794 u20 20) u72 72),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2146,(R (R Z5373 u20 20) u36 36),Z2146,Z2146⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6380,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4095 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1414,(R (R Z4928 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z5570,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3068 60),Z6602,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z551,Z4322,Z551,Z551⟩,⟨(R u29 Z1568 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),(R Z5823 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3399,Z6984,Z3399,Z3399⟩⟩,⟨⟨Z923,Z4603,Z923,Z923⟩,⟨(R u109 Z1917 109),(R Z5193 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2626 u83 83),Z6090,(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3690,Z7390,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4002 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),(R Z4827 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2188 u98 98),(R Z5401 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2956,(R Z6428 u83 83),Z2956,Z2956⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4132,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1473 29),(R (R (R Z4947 u12 12) u20 20) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z5645,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),Z6648,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4382 u36 36),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5027 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2507 113),Z5960,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7045,Z3488,Z3488⟩⟩,⟨⟨Z962,Z4686,Z962,Z962⟩,⟨Z1965,Z5257,Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z6146,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3738,(R Z7585 u83 83),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4050 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1342,(R (R Z4866 u36 36) u72 72),Z1342,Z1342⟩,⟨Z2220,(R (R Z5465 u36 36) u103 103),Z2220,Z2220⟩,⟨Z2997,Z6520,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z421 1),(R Z4214 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1497 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z5691,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3294 128),Z6694,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4440 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1788 u36 36),(R (R Z5056 u12 12) u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2524 49),Z6010,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,Z7145,Z3555,Z3555⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1994,(R (R Z5317 u20 20) u36 36),Z1994,Z1994⟩,⟨(R u120 Z2773 120),Z6204,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3793,Z7707,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,Z7715,(R u1 Z8 1)⟩,⟨(R u24 Z1107 24),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2002,(R Z5325 u20 20),Z2002,Z2002⟩,⟨Z2778,Z6216,Z2778,Z2778⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4056 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1349,(R (R Z4881 u72 72) u103 103),Z1349,Z1349⟩,⟨Z2225,Z5492,Z2225,Z2225⟩,⟨(R u60 Z3009 60),(R Z6536 u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4236,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z5718,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z6723,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4478,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1811,Z5090,Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,Z7152,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7769,Z35⟩,⟨Z1148,(R Z4782 u72 72),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5350 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),Z6280,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z263,(R (R (R Z4081 u12 12) u36 36) u76 76),Z263,Z263⟩,⟨Z1380,(R (R Z4915 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2270,Z5530,Z2270,Z2270⟩,⟨(R Z3049 u124 124),(R Z6564 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4288 u20 20),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1535 93),(R (R (R Z4992 u12 12) u36 36) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R Z5789 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4559 u36 36) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1865 u98 98),(R Z5155 u36 36),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2587 49),Z6066,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3647,Z7285,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3974 u12 12) u72 72) u76 76),Z7830,Z88⟩,⟨(R u24 Z1203 24),(R (R Z4803 u36 36) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,(R (R Z5380 u20 20) u36 36),Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6392,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R (R Z4102 u12 12) u76 76),Z300,Z300⟩,⟨Z1441,(R (R Z4935 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z5589,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6612,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z558,(R Z4338 u103 103),Z558,Z558⟩,⟨(R u93 Z1583 93),(R (R (R Z5012 u12 12) u36 36) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2479 80),Z5845,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3451,Z6990,Z3451,Z3451⟩⟩,⟨⟨Z929,(R Z4623 u103 103),Z929,Z929⟩,⟨Z1934,Z5216,Z1934,Z1934⟩,⟨Z2664,Z6114,Z2664,Z2664⟩,⟨Z3710,(R Z7523 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4020 u72 72) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z4839 u36 36) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,(R Z5421 u36 36),Z2203,Z2203⟩,⟨Z2978,(R Z6440 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z354,Z4156,Z354,Z354⟩,⟨(R u93 Z1485 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z5663 u36 36),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z6664,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u16 16),(R Z4392 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5980 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z7096 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4730,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1974,(R Z5285 u103 103),Z1974,Z1974⟩,⟨Z2754,Z6156,Z2754,Z2754⟩,⟨Z3759,(R Z7615 u83 83),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,Z7721,(R u65 Z21 65)⟩,⟨Z1114,(R Z4756 u72 72),Z1114,Z1114⟩,⟨Z2034,(R Z5329 u20 20),Z2034,Z2034⟩,⟨Z2787,Z6228,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4063 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R Z4903 u72 72),Z1355,Z1355⟩,⟨Z2237,Z5501,Z2237,Z2237⟩,⟨Z3018,(R Z6542 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z4254 u20 20),Z478,Z478⟩,⟨(R u29 Z1506 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5737,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,Z6741,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z806 80),Z4490,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1815,Z5101,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6034,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,Z7160,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7797,(R u1 Z39 1)⟩,⟨(R u24 Z1155 24),(R (R Z4786 u20 20) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2115 109),(R Z5357 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2839 u103 103),(R Z6352 u83 83),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z281,(R (R Z4085 u12 12) u76 76),Z281,Z281⟩,⟨(R Z1407 u83 83),(R (R (R Z4921 u12 12) u20 20) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5542 u36 36),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3055 60),Z6578,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,(R Z4309 u20 20),Z512,Z512⟩,⟨(R u29 Z1555 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5797,Z2435,Z2435⟩,⟨Z3357,Z6948,Z3357,Z3357⟩⟩,⟨⟨Z883,(R Z4584 u36 36),Z883,Z883⟩,⟨Z1869,(R Z5170 u103 103),Z1869,Z1869⟩,⟨(R u49 Z2591 49),Z6074,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7344,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3986 u20 20) u72 72),Z7846,(R u1 Z92 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z4813 u72 72),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2172,(R Z5388 u20 20),Z2172,Z2172⟩,⟨(R u113 Z2933 113),(R (R Z6412 u83 83) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z310,(R (R Z4115 u12 12) u76 76),Z310,Z310⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z4939 u12 12) u20 20) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),(R Z5600 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6624,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),(R (R (R Z5016 u12 12) u36 36) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z5868,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,Z7016,Z3456,Z3456⟩⟩,⟨⟨Z933,(R Z4628 u103 103),Z933,Z933⟩,⟨Z1940,Z5228,Z1940,Z1940⟩,⟨(R u120 Z2673 120),Z6128,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3719,Z7540,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4028 u72 72),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1322,(R Z4847 u72 72),Z1322,Z1322⟩,⟨Z2207,(R Z5444 u36 36),Z2207,Z2207⟩,⟨Z2990,Z6500,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z365 24),Z4182,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1489 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z5672 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),Z6680,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4416,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5040 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5992 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1982,Z5298,Z1982,Z1982⟩,⟨(R u120 Z2763 120),Z6180,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3763,(R Z7694 u98 98),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7730,(R u65 Z25 65)⟩,⟨Z1139,(R Z4767 u72 72),Z1139,Z1139⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5335 u20 20),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z2805,(R Z6254 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4070 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1359,(R (R Z4907 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2241,Z5510,Z2241,Z2241⟩,⟨Z3041,(R Z6548 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z491,(R Z4266 u20 20),Z491,Z491⟩,⟨(R u29 Z1510 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),(R Z5760 u36 36),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3323,Z6831,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4519,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1851,Z5114,Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z6046,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7801,(R u1 Z44 1)⟩,⟨Z1190,(R (R Z4790 u20 20) u72 72),Z1190,Z1190⟩,⟨(R u109 Z2128 109),(R Z5367 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6368,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z291,(R (R (R Z4091 u12 12) u76 76) u103 103),Z291,Z291⟩,⟨(R Z1411 u83 83),(R (R Z4925 u12 12) u76 76),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2297 45),Z5554,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3062 60),Z6588,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4316,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),(R (R (R Z5002 u12 12) u36 36) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5806,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,(R Z6960 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z920,(R Z4592 u103 103),Z920,Z920⟩,⟨(R u45 Z1886 45),Z5185,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2612 113),Z6084,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3684,Z7370,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3994 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R (R Z4818 u72 72) u103 103),Z1254,Z1254⟩,⟨Z2185,(R (R Z5396 u20 20) u103 103),Z2185,Z2185⟩,⟨Z2946,(R Z6422 u83 83),Z2946,Z2946⟩⟩,⟨⟨Z340,(R (R Z4120 u12 12) u76 76),Z340,Z340⟩,⟨(R u29 Z1468 29),(R (R (R Z4943 u12 12) u20 20) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R Z5617 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6638,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4368,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u24 Z1617 24),(R (R Z5022 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2502 49),Z5942,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,Z7027,Z3464,Z3464⟩⟩,⟨⟨(R Z958 u20 20),Z4655,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1948,Z5246,Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6138,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3733,Z7544,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z4044 u72 72),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1330,(R Z4852 u72 72),Z1330,Z1330⟩,⟨Z2217,Z5453,Z2217,Z2217⟩,⟨(R Z2994 u124 124),Z6514,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4200,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z5685 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,Z6684,Z3263,Z3263⟩⟩,⟨⟨Z722,Z4427,Z722,Z722⟩,⟨(R Z1736 u36 36),(R (R Z5046 u12 12) u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2521 113),Z6004,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z7126,Z3545,Z3545⟩⟩,⟨⟨Z1065,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1065,Z1065⟩,⟨Z1987,Z5312,Z1987,Z1987⟩,⟨Z2770,(R Z6194 u98 98),Z2770,Z2770⟩,⟨Z3769,Z7703,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7745 u98 98),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),(R Z4772 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2070 120),(R Z5343 u20 20),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2810 u56 56),Z6264,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z255,(R (R Z4076 u12 12) u76 76),Z255,Z255⟩,⟨Z1370,(R (R (R Z4911 u12 12) u36 36) u76 76),Z1370,Z1370⟩,⟨(R u60 Z2248 60),Z5523,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,(R Z6556 u98 98),Z3045,Z3045⟩⟩,⟨⟨Z503,(R Z4280 u20 20),Z503,Z503⟩,⟨(R u93 Z1531 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R (R Z5766 u36 36) u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,Z6856,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4554 u36 36),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1861,Z5136,Z1861,Z1861⟩,⟨(R u49 Z2577 49),Z6058,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3639,Z7269,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7820,(R u65 Z64 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z4797 u20 20) u72 72),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2150,(R (R (R Z5374 u20 20) u36 36) u103 103),Z2150,Z2150⟩,⟨(R u120 Z2878 120),Z6382,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4096 u12 12) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u60 Z1417 60),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2302 45),Z5572,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3072 60),Z6604,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z554,(R Z4330 u36 36),Z554,Z554⟩,⟨(R u29 Z1569 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5827 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3413,Z6985,Z3413,Z3413⟩⟩,⟨⟨Z924,Z4614,Z924,Z924⟩,⟨(R Z1920 u103 103),(R Z5197 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,Z6092,Z2628,Z2628⟩,⟨Z3691,(R Z7493 u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4012 u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),(R Z4829 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R Z5403 u20 20),Z2189,Z2189⟩,⟨(R u60 Z2958 60),(R Z6430 u83 83),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4134,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R (R (R Z4950 u12 12) u20 20) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z5652,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),Z6654,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4384 u36 36),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5028 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2508 113),Z5964,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩,⟨⟨Z1029,Z4688,Z1029,Z1029⟩,⟨Z1970,Z5267,Z1970,Z1970⟩,⟨Z2731,Z6148,Z2731,Z2731⟩,⟨Z3739,(R Z7586 u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4051 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1343,(R (R Z4867 u36 36) u72 72),Z1343,Z1343⟩,⟨Z2221,(R Z5466 u36 36),Z2221,Z2221⟩,⟨(R Z2998 u124 124),Z6524,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z5693,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z6696,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4442,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1789 u36 36),(R Z5073 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R Z5318 u20 20),Z1996,Z1996⟩,⟨(R u120 Z2774 120),Z6208,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3794,Z7709,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3811,Z7716,(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2003,(R Z5326 u20 20),Z2003,Z2003⟩,⟨Z2779,Z6218,Z2779,Z2779⟩⟩,⟨⟨Z194,(R (R (R Z4058 u12 12) u20 20) u76 76),Z194,Z194⟩,⟨Z1351,(R (R Z4882 u72 72) u103 103),Z1351,Z1351⟩,⟨Z2230,Z5493,Z2230,Z2230⟩,⟨Z3011,(R Z6538 u98 98),Z3011,Z3011⟩⟩,⟨⟨Z455,Z4247,Z455,Z455⟩,⟨(R u29 Z1503 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z5724,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3306 128),Z6724,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4479,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1812 u103 103),Z5095,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6022,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3595,Z7155,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7773,(R u1 Z36 1)⟩,⟨(R u24 Z1149 24),(R Z4783 u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2089 45),(R Z5351 u20 20),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2822 120),Z6284,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z265,(R (R (R Z4082 u12 12) u36 36) u76 76),Z265,Z265⟩,⟨Z1383,(R (R Z4916 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2273,Z5531,Z2273,Z2273⟩,⟨(R Z3050 u124 124),Z6570,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4293 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),(R Z5790 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4560 u36 36) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1866 u98 98),Z5158,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2588 49),Z6068,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,Z7290,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7835,(R u1 Z89 1)⟩,⟨(R u24 Z1204 24),(R Z4804 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2157,(R (R Z5381 u20 20) u36 36),Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z6396,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z307,(R (R Z4103 u12 12) u76 76),Z307,Z307⟩,⟨Z1444,(R (R Z4936 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u109 Z2315 109),(R Z5590 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z6614,Z3105,Z3105⟩⟩,⟨⟨(R Z559 u76 76),(R Z4340 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5013 u12 12) u36 36) u76 76) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5852,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3452,Z7004,Z3452,Z3452⟩⟩,⟨⟨Z930,(R Z4624 u103 103),Z930,Z930⟩,⟨Z1935,Z5222,Z1935,Z1935⟩,⟨(R u120 Z2666 120),Z6116,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3715,Z7531,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4023 u72 72),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1304,(R Z4840 u72 72),Z1304,Z1304⟩,⟨Z2204,Z5422,Z2204,Z2204⟩,⟨Z2979,(R Z6444 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R u24 Z356 24),(R Z4160 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1486 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R Z5664 u36 36) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z6668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4402,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z7099 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z4732,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R Z1975 u98 98),(R Z5287 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2756 u56 56),Z6160,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3760,(R Z7625 u83 83),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,Z7724,(R u65 Z22 65)⟩,⟨Z1120,(R (R Z4760 u72 72) u103 103),Z1120,Z1120⟩,⟨Z2039,(R (R Z5330 u20 20) u36 36),Z2039,Z2039⟩,⟨Z2801,Z6240,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4064 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R Z4904 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2238,Z5502,Z2238,Z2238⟩,⟨Z3025,(R Z6543 u98 98),Z3025,Z3025⟩⟩,⟨⟨(R Z480 u12 12),(R Z4256 u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),Z5742,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3318,Z6768,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z807 80),Z4494,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1817 u103 103),Z5102,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z6036,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,Z7161,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z7798,(R u1 Z40 1)⟩,⟨(R u24 Z1156 24),(R (R Z4787 u20 20) u72 72),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z2116 109),(R Z5358 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2867 120),Z6360,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z282,(R (R Z4086 u12 12) u76 76),Z282,Z282⟩,⟨(R Z1408 u83 83),(R (R Z4922 u12 12) u76 76),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5543 u36 36) u103 103),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3056 60),Z6580,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z528,(R Z4310 u20 20),Z528,Z528⟩,⟨(R u29 Z1556 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),Z5800,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩,⟨⟨(R Z906 u20 20),(R Z4586 u36 36),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1870 u98 98),(R Z5171 u103 103),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2602 113),Z6078,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,Z7346,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3988 u20 20) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z4814 u72 72),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2178,(R Z5389 u20 20),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z6416 u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z315,(R (R Z4116 u12 12) u76 76),Z315,Z315⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z4940 u12 12) u20 20) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z5601,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6632,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z4362,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1594 93),(R (R (R Z5019 u12 12) u36 36) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R Z5902 u83 83),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,Z7019,Z3458,Z3458⟩⟩,⟨⟨Z934,(R Z4643 u103 103),Z934,Z934⟩,⟨Z1941,Z5233,Z1941,Z1941⟩,⟨(R Z2678 u124 124),(R Z6130 u98 98),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3722,Z7541,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4030 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1323,(R Z4848 u72 72),Z1323,Z1323⟩,⟨Z2209,Z5448,Z2209,Z2209⟩,⟨Z2991,Z6504,Z2991,Z2991⟩⟩,⟨⟨Z366,Z4184,Z366,Z366⟩,⟨(R u93 Z1490 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3242 128),Z6681,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4418,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1733 u36 36),(R (R Z5041 u12 12) u76 76),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2517 113),Z5996,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7121,Z3506,Z3506⟩⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z4736 u12 12) u72 72) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1983,Z5301,Z1983,Z1983⟩,⟨(R u120 Z2764 120),(R Z6182 u83 83),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3764,(R Z7695 u98 98),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R Z7733 u98 98),(R u65 Z26 65)⟩,⟨Z1140,(R (R Z4768 u20 20) u72 72),Z1140,Z1140⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5338 u20 20),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z2807,(R Z6256 u98 98),Z2807,Z2807⟩⟩,⟨⟨Z244,(R (R Z4071 u12 12) u76 76),Z244,Z244⟩,⟨Z1360,(R (R Z4908 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2242,Z5515,Z2242,Z2242⟩,⟨Z3042,(R Z6550 u98 98),Z3042,Z3042⟩⟩,⟨⟨Z492,(R (R Z4273 u20 20) u36 36),Z492,Z492⟩,⟨(R u93 Z1527 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R (R Z5761 u36 36) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z6832,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4523 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1852,Z5126,Z1852,Z1852⟩,⟨(R Z2574 u98 98),Z6048,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3632,Z7245,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7805,(R u1 Z45 1)⟩,⟨Z1194,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1194,Z1194⟩,⟨Z2133,(R Z5368 u20 20),Z2133,Z2133⟩,⟨(R u120 Z2872 120),Z6376,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z292,(R (R (R Z4092 u12 12) u76 76) u103 103),Z292,Z292⟩,⟨(R Z1412 u83 83),(R (R Z4926 u12 12) u76 76),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2298 45),Z5557,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3066 60),Z6592,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z538,Z4318,Z538,Z538⟩,⟨(R u29 Z1566 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5816,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,(R Z6982 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z921,Z4595,Z921,Z921⟩,⟨(R u109 Z1905 109),Z5186,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z6086,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3688,Z7374,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3996 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R Z4824 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u98 98),(R Z5397 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u60 Z2947 60),(R Z6424 u83 83),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z343,(R Z4126 u20 20),Z343,Z343⟩,⟨(R u29 Z1471 29),(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z5633,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),Z6640,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4370,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5023 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z5954,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7029,Z3465,Z3465⟩⟩,⟨⟨(R Z959 u20 20),Z4668,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1954,Z5253,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6140,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3735,Z7557,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z177,(R Z4046 u72 72),Z177,Z177⟩,⟨Z1335,(R Z4857 u72 72),Z1335,Z1335⟩,⟨Z2218,(R Z5456 u103 103),Z2218,Z2218⟩,⟨(R Z2995 u124 124),Z6516,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4204,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z5686 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z6690,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨Z724,Z4434,Z724,Z724⟩,⟨Z1765,(R (R Z5049 u12 12) u76 76),Z1765,Z1765⟩,⟨Z2522,Z6006,Z2522,Z2522⟩,⟨Z3546,(R Z7129 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1989,(R Z5313 u20 20),Z1989,Z1989⟩,⟨(R u120 Z2771 120),(R Z6196 u98 98),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3773,Z7705,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7746 u98 98),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),(R Z4773 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2073 120),(R (R Z5344 u20 20) u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2815 120),Z6268,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z256,(R (R Z4078 u12 12) u76 76),Z256,Z256⟩,⟨Z1374,(R (R Z4912 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u60 Z2254 60),Z5525,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3046 u124 124),(R Z6558 u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z504,(R (R Z4281 u20 20) u103 103),Z504,Z504⟩,⟨(R u93 Z1532 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R (R Z5767 u36 36) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,Z6876,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4555 u36 36),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,Z5147,Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z6060,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3641,Z7270,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7821,(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R (R Z4798 u20 20) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R (R Z5375 u20 20) u36 36),Z2151,Z2151⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6384,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4099 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u60 Z1420 60),(R (R Z4930 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2303 45),Z5576,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6606,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z555,(R Z4332 u36 36),Z555,Z555⟩,⟨(R u93 Z1580 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),(R Z5830 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3417,Z6986,Z3417,Z3417⟩⟩,⟨⟨Z925,Z4616,Z925,Z925⟩,⟨Z1924,(R (R Z5198 u20 20) u36 36),Z1924,Z1924⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6096,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,⟨Z3704,Z7514,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4014 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R Z4830 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R Z5410 u20 20),Z2197,Z2197⟩,⟨(R u60 Z2959 60),(R Z6432 u83 83),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4136,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R Z5655 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1659,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z5968,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z7082 u83 83),Z3491,Z3491⟩⟩,⟨⟨Z1030,Z4702,Z1030,Z1030⟩,⟨(R Z1971 u98 98),(R (R Z5269 u36 36) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2734,Z6150,Z2734,Z2734⟩,⟨Z3741,(R (R Z7589 u83 83) u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4052 u12 12) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1344,(R (R Z4868 u72 72) u103 103),Z1344,Z1344⟩,⟨Z2222,(R Z5471 u36 36),Z2222,Z2222⟩,⟨Z2999,Z6528,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R Z4224 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),(R (R (R Z4969 u12 12) u36 36) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z5700,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z6704,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4446,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,(R (R Z5078 u20 20) u36 36),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6014,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,Z7148,Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1998,(R (R Z5319 u20 20) u103 103),Z1998,Z1998⟩,⟨(R u120 Z2775 120),Z6210,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3795,Z7710,Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34631 ok34631)
