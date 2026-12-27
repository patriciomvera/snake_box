import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s30917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 9372062967922403770396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 936857584546742342) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 140753326932036) (lf 7315693645) (lf 7315693645))) (node (node (lf 13490004103) (lf 3473789) (lf 13490004103) (lf 13490004103)) (node (lf 9002857884217955877012) (lf 123158993305676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 81373255860236) (lf 135804250415315) (lf 135804250415315)) (lf 16980549875)) (node (node (lf 1946329107) (lf 16913031292) (lf 1946329107) (lf 1946329107)) (node (lf 1466523) (lf 7896071253637961613364) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 129752439291926) (lf 6241755165) (lf 6241755165)) (lf 141303956283577)) (node (node (lf 88255274414891845003001860) (lf 1008918479804039244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 101165472841748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 13288128580) (lf 7047258149) (lf 7047258149)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 1071975468972752984) (lf 7449665551) (lf 7449665551)) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 878296495806578716) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 8264916056523206393896) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 17181032462) (lf 1777753) (lf 1777753)) (lf 69827109511223)) (node (node (lf 5838659591) (lf 900827139401121836) (lf 5838659591) (lf 5838659591)) (node (lf 12953559221) (lf 9298167919530025418806) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 7674737329858134196246) (lf 778327) (lf 778327)) (lf 2072827)) (node (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 11140382747) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 129756868477016) (lf 7047274535) (lf 7047274535)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 12349145096) (lf 6510223433) (lf 6510223433)) (lf 139654017663150)) (node (node (lf 13758472325) (lf 13087637548) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297269) (lf 7379508371979579588652) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272265) (lf 828753600833699860) (lf 15101272265) (lf 15101272265)) (lf 140204310421687)) (node (node (lf 153937533648904) (lf 918841538447507508) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 118758262374436) (lf 15101321425) (lf 15101321425)) (lf 9445872513899808129212)) (node (node (lf 8486322021408760414342) (lf 123155772080156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 14496784472) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032805) (lf 129754720993348) (lf 8121032805) (lf 8121032805)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764670996) (lf 136351656640566) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449493) (lf 972852292208853000) (lf 16443449493) (lf 16443449493)) (lf 16577880275)) (node (node (lf 9597722761) (lf 13690830883) (lf 9597722761) (lf 9597722761)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 7674737328758622568468) (lf 2056413) (lf 2056413)) (lf 1693419988264583272)) (node (node (lf 1581213) (lf 1116998271643877440) (lf 1581213) (lf 1581213)) (node (lf 141300197744825) (lf 140747891343368) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 135251071254566) (lf 1925349) (lf 1925349)) (lf 141304359002361)) (node (node (lf 128105521160357) (lf 7084369465202851627036) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882211819656) (lf 134152767889524) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117020816129196200) (lf 1108016362565845102) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059428) (lf 100066832859176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 1044943975603830854) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 8560262136579375169606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424633159703) (lf 123159664394326) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 17181016076) (lf 135804250415303) (lf 135804250415303)) (lf 16980582645)) (node (node (lf 99516339626131) (lf 774711505823563816) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 7896125296833490157620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 17181098006) (lf 16980386013) (lf 16980386013)) (lf 141303956185305)) (node (node (lf 125905692598437) (lf 1144026466477916236) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912925767) (lf 10403102742) (lf 6912925767) (lf 6912925767)) (node (lf 7852564549) (lf 2097220) (lf 7852564549) (lf 7852564549)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054862) (lf 1108013062084804712) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7449960495)) (node (node (lf 42334217674757) (lf 900827138327379996) (lf 42334217674757) (lf 42334217674757)) (node (lf 135801968418967) (lf 8264952085320225423400) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882121) (lf 140747018371086) (lf 66526426882121) (lf 66526426882121)) (lf 69826975260727)) (node (node (lf 100065692762246) (lf 1008913530458210348) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685058221) (lf 8265060184905422045248) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1153035863883120662) (lf 17114603743) (lf 17114603743)) (lf 2072701)) (node (node (lf 88859811120685952352403462) (lf 1144050653250650179) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 891803996086911014) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463)) (lf 3391763))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 109963242962996) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 118756383326216) (lf 15101206729) (lf 15101206729)) (lf 7449976913)) (node (node (lf 95118293049477) (lf 12080930868) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288703145) (lf 7084369473998944649260) (lf 106115288703145) (lf 106115288703145)) (node (lf 1117015867454570696) (lf 114359142055956) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 135805189939383)) (node (node (lf 1286299) (lf 1144021519816441908) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 9298276029010826690656) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 134151425392676) (lf 15101305049) (lf 15101305049)) (lf 14093884496544902529086)) (node (node (lf 57727112241189) (lf 6346436651858344083484) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 15838961772) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 1107994372333289542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 112163071557696) (lf 103916265447589) (lf 103916265447589)) (node (lf 134154915823764) (lf 7969885227341442498568) (lf 134154915823764) (lf 134154915823764)) (lf 68727597867123)) (node (node (lf 1712271) (lf 14362632278) (lf 1712271) (lf 1712271)) (node (lf 417835) (lf 7379508373079091216430) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1153035863748902932) (lf 1826971) (lf 1826971)) (lf 1693419988130267224)) (node (node (lf 1335331) (lf 918844280247222307) (lf 1335331) (lf 1335331)) (node (lf 17248559289) (lf 738675560435449868) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 9002983976757023670310) (lf 1925351) (lf 1925351)) (lf 141304358969537)) (node (node (lf 1044936279962468516) (lf 7896071240443822080028) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766045320) (lf 108862053597252) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 109412288176133265261412394) (lf 972886377069330500) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 117659019165736) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 140754334302278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104127590605) (lf 1153040265822011472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 11437512780695877238806) (lf 136354475212896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 1153035863212032012) (lf 135804653068487) (lf 135804653068487)) (lf 16712114357)) (node (node (lf 10537312389) (lf 918826693899681832) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 8265105214304626065460) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 1044936278686892054) (lf 1810589) (lf 1810589)) (lf 9445854497302812360920)) (node (node (lf 125906229502117) (lf 1117010366271782998) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 891797948437413910) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 135253218738246) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 81372987424776) (lf 5436448841) (lf 5436448841)) (lf 909359)) (node (node (lf 9887797121270128132100) (lf 1116982328255512604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 9150485872852442087464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 8560226076996030562318) (lf 8120967257) (lf 8120967257)) (lf 140204444672243)) (node (node (lf 117659959222406) (lf 1144008874291871788) (lf 117659959222406) (lf 117659959222406)) (node (lf 16980091053) (lf 8265105225299742343240) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1153051257046138902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050138345532)) (node (node (lf 127005875314855) (lf 94568469331996) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 1507483) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 17181802604) (lf 16577847527) (lf 16577847527)) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 136351522422836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 936849886690279432) (lf 1990867) (lf 1990867)) (lf 202317522370664)) (node (node (lf 7527046286980775231620) (lf 13087719478) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864792845495992488) (lf 8265006130714777223212) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007709) (lf 936849887495585812) (lf 1007709) (lf 1007709)) (lf 9150697582724241866934)) (node (node (lf 10478020865789331144716) (lf 1008906383028650038) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 16845438984) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 140749837729828) (lf 15101272273) (lf 15101272273)) (lf 141304358953199)) (node (node (lf 1333122667058069512) (lf 9297915703657241051164) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 128107668906183) (lf 16375832692) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 1071971072872398928) (lf 136904835899593) (lf 136904835899593)) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 138551351017536) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 7969930263337716285448) (lf 65426915254343) (lf 65426915254343)) (lf 68727597867061)) (node (node (lf 114358739894408) (lf 15033720928) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548459) (lf 9150548926545760272430) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 91269531746326) (lf 2056395) (lf 2056395)) (lf 141303956300009)) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 101165472776204) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 13960151120) (lf 1990891) (lf 1990891)) (lf 1157564759124410560)) (node (node (lf 3154485291) (lf 9371846795140289593372) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 118757658394692) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1044949469739221060) (lf 16040943819) (lf 16040943819)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 139649252048936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472298815628) (lf 1071971070926241872) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930598604) (lf 8781695132953935151192) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091751) (lf 139654620758136) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 90169483231246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443547829)) (node (node (lf 1237015) (lf 878300894926897196) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 140749837615126) (lf 1826911) (lf 1826911)) (lf 2056315)) (node (node (lf 8412526040113757855906) (lf 1144031961552699459) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 11007123492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 129756331606096) (lf 16443547813) (lf 16443547813)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 112161863598126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 663625) (lf 828744803935240200) (lf 663625) (lf 663625)) (lf 140203773452463)) (node (node (lf 13758472331) (lf 1144021518205829148) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 8265105207707556298792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 828744804740546580) (lf 14564384969) (lf 14564384969)) (lf 140204444672183)) (node (node (lf 5972877321) (lf 1144009973803499566) (lf 5972877321) (lf 5972877321)) (node (lf 4362592303) (lf 9150548943038434689100) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 12349374500) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304224653501)) (node (node (lf 127005875298439) (lf 105563585773596) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 13288824902) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 108863999754308) (lf 16577781927) (lf 16577781927)) (lf 3473693))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 109963377180726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14564352149) (lf 1071957875511640072) (lf 14564352149) (lf 14564352149)) (lf 1990771)) (node (node (lf 1215997189164187654) (lf 13087801408) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1116998273120764072) (lf 8265105209906579554348) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 104576584825608356753915930) (lf 140749837598740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440393833)) (node (node (lf 10537312397) (lf 900827140743299136) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028284) (lf 1130512367248523272) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 118758396592166) (lf 843877) (lf 843877)) (lf 9445881521099734106302)) (node (node (lf 101716168335497) (lf 9297933718055750565916) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013001) (lf 2097179) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 140751985377368) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359023))) (node (node (node (lf 4899020805) (lf 3375485) (lf 4899020805) (lf 4899020805)) (node (lf 6936804533563976614036) (lf 136352864600136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 8707836055084459556872) (lf 65426780905495) (lf 65426780905495)) (lf 112434676557187077582389300)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 9372062977818008420398) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 108861718052886) (lf 6510321741) (lf 6510321741)) (lf 136905775456441)) (node (node (lf 1351717) (lf 1144024269602144328) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 10403037198) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 15973417070) (lf 1990819) (lf 1990819)) (lf 1157563659344150720)) (node (node (lf 11611234443) (lf 9298077833243826683932) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 135250333057092) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1044953867785797700) (lf 1941613) (lf 1941613)) (lf 3473729))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 94569274638376) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1130517868967493702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 7969930297422576746566) (lf 8389501005) (lf 8389501005))) (node (node (lf 110512261111943) (lf 3506557) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857885867424645268) (lf 136353133035596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 82472767504396) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576181)) (node (node (lf 3556941843) (lf 17046986878) (lf 3556941843) (lf 3556941843)) (node (lf 2056371) (lf 8265006135112823734324) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 130851950936086) (lf 8389369885) (lf 8389369885)) (lf 136905641238745)) (node (node (lf 88255274414894044026257412) (lf 1117004868713644108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 101165002874900) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 13959299140) (lf 7852630117) (lf 7852630117)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 109962706092076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879407054918) (lf 140751985139800) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1135037413527748780)) (node (node (lf 24740957888523) (lf 878300893853155356) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669463) (lf 9297933724652820332584) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 936826793187901454) (lf 53332287348809) (lf 53332287348809)) (lf 66528440279127)) (node (node (lf 5838921751) (lf 918828892922937388) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 9371954895824997842998) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 8560181045397803286550) (lf 8523604055) (lf 8523604055)) (lf 2089211)) (node (node (lf 30239724216359) (lf 1144037463741677664) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 11141341222) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 130856380121176) (lf 7449927719) (lf 7449927719)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 139649654702126) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 9127362568) (lf 123709085556937) (lf 123709085556937)) (lf 139654017630382)) (node (node (lf 11611119757) (lf 11678277678) (lf 11611119757) (lf 11611119757)) (node (lf 106115288719529) (lf 7896017206044386557996) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711950553) (lf 12349243412) (lf 16711950553) (lf 16711950553)) (lf 140204310323415)) (node (node (lf 153937533632520) (lf 963869287243235380) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953575607) (lf 9150593984532266614870) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 127554355527716) (lf 17248821471) (lf 17248821471)) (lf 9335178535360133824700)) (node (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 16846094424) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032777) (lf 936857586492899398) (lf 8121032777) (lf 8121032777)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 138550679928886) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184308434) (lf 1044909887320522760) (lf 134155184308434) (lf 134155184308434)) (lf 16309182643)) (node (node (lf 1171597) (lf 13691543628) (lf 1171597) (lf 1171597)) (node (lf 516147) (lf 9371954890327439704108) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 8560181044298291658772) (lf 1810587) (lf 1810587)) (lf 1693419988264583256)) (node (node (lf 1843357) (lf 1135012670153392192) (lf 1843357) (lf 1843357)) (node (lf 17248559295) (lf 698136016963354636) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 17181229094) (lf 1990885) (lf 1990885)) (lf 141304359002337)) (node (node (lf 128104447385737) (lf 9297978754052024352796) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 138005085356148) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020815994978472) (lf 140753461772398) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 105564391079976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 1071965573368102982) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1153040265150922822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490266249) (lf 3408255) (lf 13490266249) (lf 13490266249)) (node (lf 11437260579116744491030) (lf 136353804124246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 140746884153356) (lf 119311441649815) (lf 119311441649815)) (lf 139104933028021)) (node (node (lf 10537312403) (lf 819747502097350696) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 891813891356016662) (lf 15101304989) (lf 15101304989)) (lf 141303956185273)) (node (node (lf 99517145063557) (lf 1144026463994478659) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839052807) (lf 10067337238) (lf 5839052807) (lf 5839052807)) (node (lf 7852564517) (lf 114362497499206) (lf 7852564517) (lf 7852564517)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 136350985551916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879407022094) (lf 1108016360619688046) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 909415)) (node (node (lf 42334217805837) (lf 918841536836894748) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 8264961092519480180776) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 7674737325460087685134) (lf 5973401673) (lf 5973401673)) (lf 69826975162455)) (node (node (lf 117657878806662) (lf 1116987276527599660) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685058205) (lf 9298077853035035983936) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 8707836062781040951318) (lf 17114587351) (lf 17114587351)) (lf 14020088513050675347548)) (node (node (lf 100617059377319) (lf 1144052854756982908) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 1044926383417786406) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 127552476479496) (lf 123159329734856) (lf 123159329734856)) (lf 7449944145)) (node (node (lf 112710479093893) (lf 12080144436) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184565) (lf 8264961094718503436332) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 118757188632596) (lf 778333) (lf 778333)) (lf 9372063017957968363734)) (node (node (lf 1269907) (lf 864791194952532022) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 9372063005305799114848) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 135250937036836) (lf 15101305041) (lf 15101305041)) (lf 14093884496544902398014)) (node (node (lf 57727112241161) (lf 7379454319987958022172) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 16846258284) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 972891881070067792) (lf 136904835915977) (lf 136904835915977)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 117660629778496) (lf 103916265447573) (lf 103916265447573)) (node (lf 134155184259220) (lf 8560181037701221892104) (lf 134155184259220) (lf 134155184259220)) (lf 66528306159669)) (node (node (lf 1155209) (lf 14362001475) (lf 1155209) (lf 1155209)) (node (lf 94905178124558540946620442) (lf 8265006131814288850990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1153040261795479572) (lf 1728715) (lf 1728715)) (lf 141303956300021)) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 747682759690207244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1153040263003439142) (lf 1990887) (lf 1990887)) (lf 141304224751841)) (node (node (lf 1044928033423917192) (lf 8265006121918684200988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 138001997414468) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1044943972181000260) (lf 16040960235) (lf 16040960235)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 123156577386536) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697804) (lf 972891879123910736) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127590573) (lf 1153049061915164752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033271307) (lf 112163272884259) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544503480342) (lf 138553498501216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116066455) (lf 1153040261258608652) (lf 135804116066455) (lf 135804116066455)) (lf 16980549861)) (node (node (lf 12147990677) (lf 918841537642201128) (lf 12147990677) (lf 12147990677)) (node (lf 8389140541) (lf 9298122882434240004148) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1062950677196406806) (lf 16980353229) (lf 16980353229)) (lf 9445854497302812229816)) (node (node (lf 125905692565637) (lf 1117010368419266646) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520135) (lf 1044920335768289302) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 17181491270) (lf 15638241445) (lf 15638241445)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 100067235512366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 828743704423596040) (lf 6510223437) (lf 6510223437)) (lf 8523735143)) (node (node (lf 9887797121271134789642) (lf 1116999920441557020) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 9076653869361651925158) (lf 9298059825442386935848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 8560262105793049591822) (lf 8120901705) (lf 8120901705)) (lf 136905775538359)) (node (node (lf 963870385950048390) (lf 1144021519279570988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091037) (lf 9150548940839411433544) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600517712) (lf 1153052356557783062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 114852565098911132447113276)) (node (node (lf 127004935774343) (lf 95667980976156) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964745) (lf 2056376) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 17181818990) (lf 16040911047) (lf 16040911047)) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 972878683709308936) (lf 1728659) (lf 1728659)) (lf 202317522370640)) (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780468) (lf 9150449846254446313516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761883) (lf 972878684514615316) (lf 761883) (lf 761883)) (lf 9372063017957162926262)) (node (node (lf 10478164980977407000588) (lf 1116992774085738550) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028284) (lf 85221278515208) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821465) (lf 1153040262869221412) (lf 17248821465) (lf 17248821465)) (lf 141304358953183)) (node (node (lf 101716168335525) (lf 6641602571436743295004) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 16846323828) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899561) (lf 1044953873154637912) (lf 136904835899561) (lf 136904835899561)) (lf 3260715))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 139650862661696) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 8560226073697495678984) (lf 48934106488855) (lf 48934106488855)) (lf 66528306044981)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548443) (lf 9371909855430677545006) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 7674593214670058078230) (lf 1663131) (lf 1663131)) (lf 141303956299993)) (node (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 85221546950668) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 14497022040) (lf 1925315) (lf 1925315)) (lf 9482770506747171569856)) (node (node (lf 7181033515) (lf 7896125283639350624284) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 138003205521476) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1071971067906097220) (lf 16040943787) (lf 16040943787)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 95669054717996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747527) (lf 1130534362313244752) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598572) (lf 1153049062452035672) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 139654889193596) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 828752500919402510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9298276040563618513076)) (node (node (lf 3691175955) (lf 819749701120606252) (lf 3691175955) (lf 3691175955)) (node (lf 4094009373) (lf 9371954894725486215220) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 891795194289618966) (lf 6510338135) (lf 6510338135)) (lf 1024123)) (node (node (lf 8412490009117514285188) (lf 1117015865977405536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 16845668388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 130855843250256) (lf 1892455) (lf 1892455)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 117659421818926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794705) (lf 7674521149379438624776) (lf 794705) (lf 794705)) (lf 139654017663206)) (node (node (lf 112710479093899) (lf 11275624488) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 9150593959243499175976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 7674521155976508391444) (lf 16711885015) (lf 16711885015)) (lf 136905775440055)) (node (node (lf 5972860937) (lf 819754099167117364) (lf 5972860937) (lf 5972860937)) (node (lf 8523358271) (lf 9298167931624653324364) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 11006410788) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9445872513900345131228)) (node (node (lf 6715398561535624495238) (lf 109961632350236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 16845946950) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 114361557975108) (lf 15503777959) (lf 15503777959)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785700) (lf 112162400469046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16443400341) (lf 140749837500424) (lf 16443400341) (lf 16443400341)) (lf 7986913395)) (node (node (lf 11745222795) (lf 13423108168) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 9150548925446248644652) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 891794094777991188) (lf 1827037) (lf 1827037)) (lf 66528440393817)) (node (node (lf 12684861589) (lf 918839888039215168) (lf 12684861589) (lf 12684861589)) (node (lf 21475369022) (lf 972862740790706184) (lf 21475369022) (lf 21475369022)) (node (lf 843811) (lf 127554489745446) (lf 843811) (lf 843811)) (lf 9445881521099733975230)) (node (node (lf 128105521160359) (lf 7527082315773431414812) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 2097307) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425576) (lf 1062977067757174888) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457327))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424759972) (lf 138551887888456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1153040260990173192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13724918087124272316468)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 9372080992216517935150) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 114359276273686) (lf 8389402717) (lf 8389402717)) (lf 136905775325369)) (node (node (lf 29140078370853) (lf 963882481382768716) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1044920335231418382) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 16376070260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371)) (node (node (lf 15772000427) (lf 9371864809538799108124) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 17181139012) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501035) (lf 1071975465952673860) (lf 8389501035) (lf 8389501035)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 95668786282536) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 972886381565771846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389500973) (lf 8560226107782356140102) (lf 8389500973) (lf 8389500973))) (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 90169349013516) (lf 122610110881991) (lf 122610110881991)) (lf 16443662517)) (node (node (lf 1946329093) (lf 17046683715) (lf 1946329093) (lf 1946329093)) (node (lf 1400987) (lf 9298059832039456702516) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 134150485868566) (lf 1843421) (lf 1843421)) (lf 136905641238713)) (node (node (lf 99517413531813) (lf 1117004870861127756) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 138001058529300) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 14496235588) (lf 7315693637) (lf 7315693637)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 12322848423588385046542) (lf 140754334449752) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1957999)) (node (node (lf 42333143932939) (lf 819744752848519196) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617327796375) (lf 7379481348182792060968) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 972855590743736334) (lf 66526963769431) (lf 66526963769431)) (lf 66528440148023)) (node (node (lf 118209782145171) (lf 918841537910636588) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 9150485886046581620800) (lf 12953559197) (lf 12953559197)) (node (lf 1040479) (lf 7969930271034297679894) (lf 1040479) (lf 1040479)) (lf 2056435)) (node (node (lf 88859811084653856798556166) (lf 1135043456478969976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 16845684774) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 135254426697816) (lf 7986798663) (lf 7986798663)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 108860778528776) (lf 14027432137) (lf 14027432137)) (lf 1144045712696983726)) (node (node (lf 13758603405) (lf 11677491246) (lf 13758603405) (lf 13758603405)) (node (lf 136902151184567) (lf 8264952087519248678956) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 9932668948) (lf 16711885001) (lf 16711885001)) (lf 140204310323383)) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 9371954913417183887446) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 129753378816036) (lf 123709890961617) (lf 123709890961617)) (lf 2089087)) (node (node (lf 1384489) (lf 138548935098396) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 15570526312) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032745) (lf 972886383511928902) (lf 8121032745) (lf 8121032745)) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 139650191573046) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776290452) (lf 140746615717896) (lf 120960776290452) (lf 120960776290452)) (lf 9224480056519836713138)) (node (node (lf 14026924173) (lf 13690830915) (lf 14026924173) (lf 14026924173)) (node (lf 516123) (lf 9372062976718496792620) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 7969930269934786052116) (lf 1827027) (lf 1827027)) (lf 13872496543863466164312)) (node (node (lf 1843393) (lf 1135012667535679552) (lf 1843393) (lf 1843393)) (node (lf 12953559225) (lf 698139315498287116) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 140749837746214) (lf 1876163) (lf 1876163)) (lf 141304359002305)) (node (node (lf 128105521160329) (lf 7379562406379015110684) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296258696) (lf 135252279517302) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 140753864425588) (lf 7449976939) (lf 7449976939)) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 109962437656616) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323533) (lf 1107994370387132486) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1153049061244076102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11437512784544503578662) (lf 138552827412566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415255) (lf 7674737324360576057356) (lf 135804250415255) (lf 135804250415255)) (lf 16712114405)) (node (node (lf 12147925139) (lf 900812295390167080) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 9150503893848021368884) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 936849887629803542) (lf 1810637) (lf 1810637)) (lf 141303956054201)) (node (node (lf 125906229469349) (lf 1144026468625399884) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 16845553686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 118760544075846) (lf 6778560549) (lf 6778560549)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 138550008840236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879004368910) (lf 7674476113383164837896) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1040495)) (node (node (lf 9887652997285959254020) (lf 963859940924637212) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135802505322663) (lf 7527172394363048755240) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 7969885230639977381902) (lf 8120901719) (lf 8120901719)) (lf 69826975031351)) (node (node (lf 117659959222418) (lf 1135001675037114412) (lf 117659959222418) (lf 117659959222418)) (node (lf 16980091061) (lf 9150548936441364922432) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940118) (lf 1153040261929697302) (lf 139653010940118) (lf 139653010940118)) (lf 14020088513050675347516)) (node (node (lf 96218610196615) (lf 1144052856904466556) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 1071947981182058534) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 17181769832) (lf 15638257863) (lf 15638257863)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 117659824472116) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 17180983304) (lf 5839151123) (lf 5839151123)) (lf 7315726417)) (node (node (lf 112711552835717) (lf 13087703092) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614280873) (lf 7379562415175108132908) (lf 136901614280873) (lf 136901614280873)) (node (lf 761939) (lf 129752305074196) (lf 761939) (lf 761939)) (lf 9372063017957968363702)) (node (node (lf 1269899) (lf 900819991971561526) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 2056219) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 17181212708) (lf 17248821469) (lf 17248821469)) (lf 14093884496544365527102)) (node (node (lf 57727112224777) (lf 7527028272577902870556) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 15973179502) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 1044949475108126800) (lf 136904835915945) (lf 136904835915945)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 134702859493557) (lf 123158187999296) (lf 134702859493557) (lf 134702859493557)) (node (lf 134155184308372) (lf 8707754990291166740488) (lf 134155184308372) (lf 134155184308372)) (lf 68727329415221)) (node (node (lf 1712269) (lf 14362894422) (lf 1712269) (lf 1712269)) (node (lf 1564861) (lf 9298077843139431333934) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1153049057888632852) (lf 2056403) (lf 2056403)) (lf 136905775554793)) (node (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 10403020812) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1507396) (lf 1892547) (lf 1892547)) (lf 141304224751809)) (node (node (lf 1044936279962468488) (lf 7527172387765978988572) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 630859) (lf 114359611818052) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 140750776483908) (lf 15906726091) (lf 15906726091)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 136350717116456) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1130522267685158992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1153051260938453072) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 136350381572163) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 139653010145376) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1153051256375050252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664461493)) (node (node (lf 12147925125) (lf 1008913530189774888) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 9371909858729212428340) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1071957876451164182) (lf 14832738461) (lf 14832738461)) (lf 9187586568371679461560)) (node (node (lf 125906229436549) (lf 1135024764781297750) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 1071941933532561430) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 118761215164496) (lf 16443613413) (lf 16443613413)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 663629) (lf 7674512142180183867400) (lf 663629) (lf 663629)) (lf 8523735087)) (node (node (lf 9887797121271134789636) (lf 1135014318951071772) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076653869361651925142) (lf 8265060171711282511912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 1153040261392826382) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140204444672231)) (node (node (lf 1543675913) (lf 819750800632234030) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1153056754604359702) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224719085)) (node (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1269828) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 17181868148) (lf 16040911015) (lf 16040911015)) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 139650057355316) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 1044936277747367944) (lf 16309215443) (lf 16309215443)) (lf 202317522337872)) (node (node (lf 3154239499) (lf 12886237248) (lf 3154239499) (lf 3154239499)) (node (lf 1116994424628740264) (lf 9371810775139363586092) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778315) (lf 1062950677062189076) (lf 778315) (lf 778315)) (lf 9372058511608756486326)) (node (node (lf 10478164998020038606868) (lf 1135007172595253302) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028284) (lf 137997836648456) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821457) (lf 12349390886) (lf 17248821457) (lf 17248821457)) (lf 141304358887647)) (node (node (lf 92919941079177) (lf 7379472334386467536924) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 16510050422) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 1071975470918910040) (lf 128108474212521) (lf 128108474212521)) (lf 3391789))) (node (node (node (lf 2751537159) (lf 3187075) (lf 2751537159) (lf 2751537159)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 1153035862943596552) (lf 65426915254295) (lf 65426915254295)) (lf 68727329300533)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 9150593962542034059310) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 12349259798) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956299961)) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 1044920335097200652) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 15570763880) (lf 1925283) (lf 1925283)) (lf 1157564759124213952)) (node (node (lf 90068884478223274941366282) (lf 8265060165114212745244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 130852286480452) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1107999865461932100) (lf 15772246187) (lf 15772246187)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436399631) (lf 140751448268880) (lf 5436399631) (lf 5436399631)) (lf 1067481769849749676)) (node (node (lf 13624500363) (lf 756694358065217564) (lf 13624500363) (lf 13624500363)) (node (lf 135802505339063) (lf 7379472340983537303592) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 7674593210272011567118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023543)) (node (node (lf 5838659603) (lf 819749694678155308) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 9372080995515052818484) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 936831191234412566) (lf 794719) (lf 794719)) (lf 1040507)) (node (node (lf 8412526037914533249156) (lf 1135030262339436640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 101166076878884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 17181573200) (lf 7986815079) (lf 7986815079)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 90169080578056) (lf 5436448841) (lf 5436448841)) (lf 1144045712696983726)) (node (node (lf 112711552835723) (lf 11544059948) (lf 112711552835723) (lf 112711552835723)) (node (lf 106115288719541) (lf 9298167911833444024360) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 90169885884436) (lf 123709622509769) (lf 123709622509769)) (lf 136905775308983)) (node (node (lf 153933104447496) (lf 864790095440904244) (lf 153933104447496) (lf 153933104447496)) (node (lf 4228309039) (lf 9371954907919625748556) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 108862657576996) (lf 15101321433) (lf 15101321433)) (lf 9445872513900345131196)) (node (node (lf 8486322024707362447522) (lf 112160655638556) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 13959913552) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 118759604551748) (lf 1908841) (lf 1908841)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764785684) (lf 117659958689846) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443482329) (lf 891787497708224520) (lf 16443482329) (lf 16443482329)) (lf 16577896691)) (node (node (lf 11745222791) (lf 13422362691) (lf 11745222791) (lf 11745222791)) (node (lf 499755) (lf 9371909854331165917228) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 936830091722784788) (lf 1810643) (lf 1810643)) (lf 66528440295513)) (node (node (lf 14832345229) (lf 918841539252813888) (lf 14832345229) (lf 14832345229)) (node (lf 21475369020) (lf 1130522262853320712) (lf 21475369020) (lf 21475369020)) (node (lf 106994141370981130044981282) (lf 129753513033766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881521099197104318)) (node (node (lf 128104447402121) (lf 8264952078723155656732) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 2097403) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 140753059119208) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375413))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424759956) (lf 139651399532616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 1153049057083326472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104933028083)) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 8264961099116549947444) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 118757322850326) (lf 6510321693) (lf 6510321693)) (lf 141303956283625)) (node (node (lf 29140078338053) (lf 963882483530252364) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953832472922519257092) (lf 10403086356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852597349) (lf 16510287990) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 11745452171) (lf 9150593952646429409308) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 17180876868) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 140751984590916) (lf 7315742797) (lf 7315742797)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 98967321215016) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 1130522267014070342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1153035867104346182) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258023) (lf 139651667968076) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 12349177868) (lf 122610110881943) (lf 122610110881943)) (lf 139104933028069)) (node (node (lf 3557007381) (lf 17047249022) (lf 3557007381) (lf 3557007381)) (node (lf 2056363) (lf 9371846808334429126708) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 135249997512726) (lf 15101305037) (lf 15101305037)) (lf 136905641107641)) (node (node (lf 95119098552453) (lf 1135019269370642508) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839069255) (lf 10066550806) (lf 5839069255) (lf 5839069255)) (node (lf 7315693605) (lf 15570108484) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 117659287601196) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182422974478) (lf 1130533264412213352) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 909419)) (node (node (lf 42334217674763) (lf 864780749122306076) (lf 42334217674763) (lf 42334217674763)) (node (lf 135801968418983) (lf 8264925063722461151272) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 1044913185855406094) (lf 6510288983) (lf 6510288983)) (lf 69826975260759)) (node (node (lf 118209782145159) (lf 1008900885470511148) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 8560226081394077073430) (lf 15101321431) (lf 15101321431)) (lf 2056427)) (node (node (lf 88859811120682653817520134) (lf 1135043458626453624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 101166211096614) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 17181638744) (lf 6912794663) (lf 6912794663)) (lf 3244303))) (node (node (node (lf 738671712145571973) (lf 3162467) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 114358336749576) (lf 15101206733) (lf 15101206733)) (lf 7449976937)) (node (node (lf 13758734477) (lf 13087653934) (lf 13758734477) (lf 13758734477)) (node (lf 136901614297257) (lf 9150395803058917769260) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930377) (lf 108861583835156) (lf 136904298930377) (lf 136904298930377)) (lf 140204310192311)) (node (node (lf 221203) (lf 1135014320561684532) (lf 221203) (lf 221203)) (node (lf 17114341567) (lf 9372062999808240975958) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474265) (lf 130852890460196) (lf 141302345474265) (lf 141302345474265)) (lf 14093884496544902529118)) (node (node (lf 22542605918217) (lf 139648446742556) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 16846225512) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1044943977549987910) (lf 7047028777) (lf 7047028777)) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854691476) (lf 7674737322161552801800) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2007157)) (node (node (lf 1171593) (lf 13691805772) (lf 1171593) (lf 1171593)) (node (lf 1007679) (lf 9372080991117006307372) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 8560226080294565445652) (lf 1827019) (lf 1827019)) (lf 1693419988264484952)) (node (node (lf 15033958556) (lf 1144019869408149568) (lf 15033958556) (lf 15033958556)) (node (lf 17248559293) (lf 698140415009931276) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 8781587019075087368230) (lf 1876131) (lf 1876131)) (lf 141304358969569)) (node (node (lf 828755251310133384) (lf 7527136358968959959068) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443769480) (lf 17181376667) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 936857579513495620) (lf 7449960491) (lf 7449960491)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856010252) (lf 112161460944936) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472298815690) (lf 140750777180230) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307900154029) (lf 8560262142076933308496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544503578646) (lf 139652339056726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 8560226075896518934540) (lf 135804116164807) (lf 135804116164807)) (lf 136905641205941)) (node (node (lf 99516339626117) (lf 900827139132686376) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 9371864822732938641460) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 972878684648833046) (lf 2072797) (lf 2072797)) (lf 136904835801273)) (node (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 101165472858134) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 127556637229126) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 139649520484396) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 7674485120582419595272) (lf 1712209) (lf 1712209)) (lf 8523735087)) (node (node (lf 9887797112474035109892) (lf 963877533110681628) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968320663) (lf 8265042157312772997160) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 7969930266636251168782) (lf 6510288969) (lf 6510288969)) (lf 113038991888536552793096246)) (node (node (lf 963870385950048390) (lf 1135014320024813612) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 9298122889031309770816) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1153049058022850582) (lf 1843297) (lf 1843297)) (lf 14020088513050675216444)) (node (node (lf 100616656707719) (lf 92369446043676) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 1107976778201088038) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 130857722298476) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 123157382692916) (lf 16308920467) (lf 16308920467)) (node (lf 1761491) (lf 891813890416492552) (lf 1761491) (lf 1761491)) (lf 1657385143260479568)) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184553) (lf 7896071249239915102252) (lf 136902151184553) (lf 136902151184553)) (node (lf 761931) (lf 17181081620) (lf 761931) (lf 761931)) (lf 9372063017957968232630)) (node (node (lf 1286173) (lf 963870386754863158) (lf 1286173) (lf 1286173)) (node (lf 1144019871287656622) (lf 10402988040) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 141302345441489) (lf 891813892295540772) (lf 141302345441489) (lf 141302345441489)) (lf 115457101795695841518534718)) (node (node (lf 1333122667058085924) (lf 8264898035527627112476) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912455614601) (lf 16846274670) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 1062963873617641552) (lf 128108608430249) (lf 128108608430249)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 136352327729216) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1153030365385375752) (lf 1761367) (lf 1761367)) (lf 68727597867109)) (node (node (lf 1712265) (lf 15033172003) (lf 1712265) (lf 1712265)) (node (lf 1548467) (lf 8265105211006091182126) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 90170020102166) (lf 1728667) (lf 1728667)) (lf 136905775554745)) (node (node (lf 352291) (lf 1008916278633300040) (lf 352291) (lf 352291)) (node (lf 565315) (lf 16845471756) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 13289062470) (lf 1892515) (lf 1892515)) (lf 1157564759124410592)) (node (node (lf 1044936279962452104) (lf 9298059818845317169180) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181279307) (lf 138002668585028) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 972891874627551300) (lf 15906726059) (lf 15906726059)) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 138549740404776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1044949473161969744) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 1153052360450097232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 10940022812) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 138555109113976) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 82472901722126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980549813)) (node (node (lf 810733704834072708) (lf 810742501865848876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074909) (lf 9150593965840568942644) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1107986673470193686) (lf 16980353181) (lf 16980353181)) (lf 9445854497302006923448)) (node (node (lf 6641602578041397330052) (lf 1135024766928781398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 140747891458070) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 127557308317776) (lf 15906676901) (lf 15906676901)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 109962840309806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 82472499068936) (lf 6510223433) (lf 6510223433)) (lf 140203773485231)) (node (node (lf 11610988683) (lf 1144003926019784732) (lf 11610988683) (lf 11610988683)) (node (lf 9076626847213796245654) (lf 9298077839840896450600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 82473304375316) (lf 15101272279) (lf 15101272279)) (lf 140204444672215)) (node (node (lf 5972877333) (lf 918841538044854318) (lf 5972877333) (lf 5972877333)) (node (lf 4362592311) (lf 9372062992111659581512) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 91270471270436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224653533)) (node (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 2056260) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 17181884534) (lf 16577781959) (lf 16577781959)) (lf 3440925))) (node (node (node (lf 2617434119) (lf 3359083) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 105565330604086) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449555) (lf 1062950676256882696) (lf 16443449555) (lf 16443449555)) (lf 202317388120144)) (node (node (lf 3154239495) (lf 12885450816) (lf 3154239495) (lf 3154239495)) (node (lf 1116998273120780456) (lf 8265060173910305767468) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778267) (lf 1071957876316946452) (lf 778267) (lf 778267)) (lf 2039929)) (node (node (lf 10478164998020038606860) (lf 1144014371850010678) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 891797947497889800) (lf 175926223028284) (lf 175926223028284)) (node (lf 9445746397716005191888) (lf 114360350015526) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9445881521099734106334)) (node (node (lf 128104447402149) (lf 9150359765465805717532) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 16846340214) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 1108004267937939544) (lf 136904835670185) (lf 136904835670185)) (lf 3457325))) (node (node (node (lf 2751537157) (lf 3219847) (lf 2751537157) (lf 2751537157)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 8560262102494514708488) (lf 65426781003847) (lf 65426781003847)) (lf 13724936103172250681444)) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 9371954891426951331886) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 10066886678) (lf 1810525) (lf 1810525)) (lf 136905775456473)) (node (node (lf 1466531) (lf 1144024264971190339) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1107970729880502284) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 15839199340) (lf 1990851) (lf 1990851)) (lf 1157564758855778496)) (node (node (lf 11745468587) (lf 9150503880653881835548) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 138005084799044) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 140751447654468) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 100067101294636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747471) (lf 140754334384208) (lf 7449747471) (lf 7449747471)) (lf 1135037413930401964)) (node (node (lf 7453250302387237781643) (lf 774708756574732316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 7527046293573482151976) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8781397854696597929998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69827109511255)) (node (node (lf 3691175943) (lf 864785697394393132) (lf 3691175943) (lf 3691175943)) (node (lf 8389107741) (lf 8265105215404137693238) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 1044917583901917206) (lf 8523620447) (lf 8523620447)) (lf 1007723)) (node (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 138001058660388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 127557845188696) (lf 7047274567) (lf 7047274567)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 136351119769646) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 91268592222216) (lf 6510223437) (lf 6510223437)) (lf 131407344877742)) (node (node (lf 11610988677) (lf 11543273516) (lf 11610988677) (lf 11610988677)) (node (lf 101717107974313) (lf 9371954888128416448552) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930391) (lf 828752501322055700) (lf 136904298930391) (lf 136904298930391)) (lf 140204310421719)) (node (node (lf 153937533648916) (lf 900827139937992756) (lf 153937533648916) (lf 153937533648916)) (node (lf 8523341879) (lf 9372062994310682837068) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490641) (lf 114360215797796) (lf 141302345490641) (lf 141302345490641)) (lf 9445872513900345000124)) (node (node (lf 8486285992611741450374) (lf 117658213859356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 16846028880) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274569) (lf 127555697705028) (lf 7047274569) (lf 7047274569)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 11363716796102272647188) (lf 123157516910646) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832836757) (lf 936823494653018120) (lf 14832836757) (lf 14832836757)) (lf 16443662547)) (node (node (lf 95667109314694) (lf 13423370312) (lf 95667109314694) (lf 95667109314694)) (node (lf 499739) (lf 9150593961442522431532) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1044916484390289428) (lf 1810635) (lf 1810635)) (lf 66528306077785)) (node (node (lf 8117414155484147122316) (lf 963875884313002048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 1044920334828765192) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 130853024677926) (lf 1892581) (lf 1892581)) (lf 9408965512754617893054)) (node (node (lf 101716168319113) (lf 9297969746852769595420) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045382) (lf 130854233006190) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9150634525732254580904) (lf 1099009163311087726) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391797))) (node (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1153052355618258952) (lf 119311441748167) (lf 119311441748167)) (lf 16712114419)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 7527136372163099492404) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 127553416003606) (lf 8389369933) (lf 8389369933)) (lf 141303956283609)) (node (node (lf 88255274378863047984037892) (lf 1008918477656555596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 16845537300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 2097336) (lf 7047258181) (lf 7047258181)) (lf 3227907)) (node (node (lf 15772016811) (lf 9371954881531346681884) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 17181925444) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 140753058463812) (lf 68726792478765) (lf 68726792478765)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p30917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf404647eb91121fac1754f7f8b1e3d9a7bec5710c7d0e6e1bb85ad07aa0e6a236c1731d0911a623484dd08d93dee19182189ef31af424d48118f4e20427bbc5610c7d3dd627584e709293dce17882329ee30a8c097426584d609941844f478b5a0ddc1e88f469edf114c27a4f6d8ada15bc0114f5386e20a247a68f5d102b3d4c40a448f891e13d2766c3770b560f447664f6b8b5e176a7b4c6b10af521260288f56855b1cd43b842a7854e0ab4184480990ee21242ae41c182e607023c1c02d0e7219dc3c188089ecf17ac30e4f65854207027b1c5eb0c7d3d861b7802d07013c5e0ff830890073c5c4014f5f805a1ce27aec16d0b4e069a769c5af1da53d6e2d4863e9eb30dc40b685a7034e0e34142846f0da13d5e1b885a508e20e327aace87101d3d4e41b87ca890f139c2074483890e120c27a473986de16241c0449d8e720c2224dc49b09ca12727a8c06f1d4d3d3e227849880af0a2402b4f4d8b4a11e41c64f4b906e1e6215cc05f01190ade15b82f705713d262c887030bbd21a62c887050bbd015e0b680568f4f21a43d34f4789160e727a2c00b000e04a27a1c0070255015e2d08057034d3d0632e86ef0da10e5e1bb8396850701a41cd427f85060bbc13f4e8580de3a12098c489072d04b6098801302593cfe35c8ece9e7b05c402181968c4703d408b461f8c46158430f4f3b8886141c20c4f3991021f5e43087d69e6f167c2e44f3583e208b214ec65d0d350a5e14e829706113cce1a482b09e6303d4095417f82d600c4103817e8ee7044c13e46d38e461c843b946cf8d9e15ac3694f2f9b32366c3238d96838716e40e14f2d868a3a72795c28f111a1fa643887e89e5311443324f27822e119a431c80f10ee218a76bced71ae93c960ba81f90045156e112863e8ab315642ad817e9e470dc402d838c90cb21644324f21848a0c2278fc2f3060a086278ec1730b6a15ea78dc7fd0f293c6603e87bf8f7e3c5e43b87969e2b1ff4428480d80fa203443a87949e2707dc1194e358e3638d243dc5a90bb51e2643d87891e2320ec29a4f0f86720d5a437c87f0dc61e2e3c5886e9e1b0c4c396437f86de0dfa785c87510193c2627184f308213c1e0b5817e8e5b1c6c3964f058b521762781c36f0afe0ee41bf4f018c7e07dc1844eff8afe0ef42e44efd8d2e1cfa77dc50d08213be6391852b0d8e1d6a761c3391d853bde34986810af53bd638e869f0e8d3bce18e86090e613bc629b8eef86b23bb642088430ff53bae390850f0d121d0a774c3470eb91d0628987409dcf10ec3168e169dcb1c8439f87410cba16542bd4ee382e200fc2cc827103be0672770c5f107ed0e7e036839e9dbf1c8c358875b09ca199276ec5370e9a3b6e71888389db3050c41e87af90e21eba1cfc377092616dc1cf4ed79ae61b746be4ed5869a1d7a769c173053e076c0e04ed18b0205fa767c34b0eb13b36244839c9d9716442ed4ec9849a0c22763c6910e293b1612282b29d870c4c1ac4ec1803204aa3afc7230ebd3afe22784f48f071e0c4334ebd906e202275dc8770f7d3ae61e68eb78b5a3ad23e1c0f706111e1e3c387c2813f053404f482f90b220ba1ccc37707313ad61bb839a9d671cd43bc4eb182e63ac2753c3771d4d3ac60e085af0b760f92395c71b0e5538e600c8128904b38e44124eaf8bd618ea756cd091d570da467a4ea98e46070c2da85b90ebd3a9e2dd839a9d4b05cc0e14ea381ea04a2411c823111220e2750c1110216008a74fc5710d353a760fb82389d3714342324e9986ee0e7a74bce810a6d3a561bb85bb073d3a4e0b985bb03853a46283844308213a3e227846a8f4321a43d04e8d9112208a745c50708213a2639087409d0f21dc4014e858b760702413c889104d3a0e3da883a8fab21f43ea4e819c6620ea414c843105139fe28984169cfb0c8c731482d900621dc4164e7b8fc221c43db47598e461d6273cc80310ee214a73bc67106321cba73ac5eb0c35216e42d86529ce707dc11a4e718b5617622f1c1f70c2a062410d45e18bc2157c2f14e6f8ad615c431d4e6d8abe158431d4e6b8f1e220a443c0a10bf2398a42fc5b10d99216e443888910b51e363c6885e9c8f0c6c7234e699c6221e2733c71d0a4a18b43a34e5b862e396a11ec2bb05fe08f2732c17502ee0c22731c1f7043d389e38e862d1c4d1f163e28875100139861f984f49cbf1c8419886170e8539762e28654908f1c6c4234e5b8e36140c338872e9cb31fd43dac87d0f69395e71d83549cab0ca40fb81851ca6103410d4e53830a394619482189c9f09743fa87df90fa1f7a726c37906f613d2725c2631c85217642e86569c9303fc33384669c8f140c30287309c8b091472149ef86260c444f74e4383ee0ca41844e41828a140c0aa4e3f81fe04fa71ec71b0ce20d543968e3b9c661fd23c9c793104e11ea423c5030e5d1ff643a87c48c871eec1ad46418c8215a432147918f221ff23bec77d108e157271cc861111d1f6e43087da8fb322243ec4e37889e119a71ac6530e62217642e8e3390fa21ea718c889110d38be050821e9c5b0bbc1594e2b865609ea714c3290435389e19d85250e9a38961ac87bb910e22243f9478f8f1e1eea711c43b06bb147429b435b86ba0b6c1ad4e21828a13f418881549c3f18c432a453b87e2103a29cc53b099614e270ec33706b5) (ReplayFast.packedGroup 6 0x97e120825ea0cf18d43a65065820e05522fac74d104a10a204ec21f013a17d41fb506385fe086a830c44f08c5417e2929056a0bb1e2c446505b868a08e222bc45709e94166356874a851f048c1475057867e4156350874aa0a739b47f550518b5e06f2827d0430279413640e87b8905320a444847f18fe2220a825c5990331412643f878b0dd1411e1fb84f4a08b220440e8406a0871ed43d65041843240fe0fd861881f3011407c503d808a065a81dc1ab046540e616182c50bc140de2c98198a06b01b41cc50338b2640c601f819a90b30f5442c502b8b2240aa817c5a7034903de07b8250a05b0194095486b90d63ca207cc0f9022d0bae026807c845b16840278fdd1f32090419e822d0fb60baa815c5a90dfa176a814c5290eb5409e0348fa68ab7156c0d2487180ce21c2812c08f01b13df62b58f7ca047010c0cd47bf8f7e0602807c045201d40862c68fdea03f01ac14f81c0a03b01142cc827703393aa67548796a03702647705019804e012c03e501783a63a1280ac2710339404e242847f09e9404613781169fcf075c7f3500f83c2164c806c26f0339402e2c886fd0bb140260368eb6a00f16341bf4ffb8b5a3fea78dc5a3004e3c6a779c58d1de517de1f885f6a00b091415a50039f364006405879b00f93ffe2d1804f1e3708a403e8f1b03493ff638783d70bc13fee1e682829ff316b438783d10bbd3fde38785da9feb16ec0df4ff38b3206727f8c3291cc53fbe06384129fdb01840464feb8b5217727f4c59303353f9e2d785931fcb07040df819d1c8a066a7f1c2f9043d0e6e031839a9fc300fc0cb4fdf80723e6a7eec5a10396069220cc7790ede0d843af44138826137c20c48778ea221da438c23110e1116622f84589f1f01647c748318cfa15ea357c65b0e721abc41888069fb70d0c1b54fd98a6a1ea441d4fd78c96351a7eac24504f13f4e2dc81be9fa309342c34fcf83fe15ea7e6c5690c313eae64c8d3f083a3eaa7e5c69108c53eae69f8fab1a7a0f540318d430c963ee46a34fc98a5e059a7e3ce6d10f53f162d48fc38b1e176a7e0c5910b561bb42ed4fbf86960c227dec7b51c413eee02f8f309f7316cc74c4fb784e6118a7dac50508c93ece283840e9f63043407e4889806622227d5cc991e0634fc20e8d3c9f27092c07e4f598066167c4448f5507193d4e2328f4d89d61042781c0630731216603188589dfb0fcc04f423d869208f277ace8706f93bce1fe837e9da3017c0954d4f8b1e177264dcc9b083a353a754ce871f35205640a8f289c5b38b41b54e778e121322723c5531a9922261fe8f028def174c37b87030cca15ea43ece6d1e0921de7378f9690eb16a475748718b6a06fa435c285025921862dd839c90b316b41ce485780b63d623c1c3bf0f05213e0b98ea8909b0ec47c9484b80b63d4a421c3711e9905ae0b58ed090831c6c77948378e423bf2399c5231de905560a2815487071c6c399418382d6060a0c0c16b0301055e0a2815682a305140a84153828a054a1bec36f06f906a61b7838282db05b40d4438d86e20e320d2c16d03491d2638e87488e9f1c743a7474b8e3a1d2a3a3c71d0e8d20d638d8e4690671c6c73b472f8e361cba398c71b0e611d3638e874c8fff0ef47d547bd8ffe1ef240fc84310811fc6421881e8f63210c3d847858fe21e123cdc7f10f351e0641b87808f4720dc3d1481d90c2207240cc86110311f4643087d08fc321c43f047cf90e21f3a3d4c87d0f511dfe43e877e81e721f4079481b90fa206a2f4c8890bd11f4e44487d28fcf22243f3483190b221aa3cfc8770f3d1dee43a877a8bd3215c2f4455d909e15723f7c84d0ab91fb6425855c89b320d426c47d3906213623d4c83309b10bae3f782ea8eff1fb417541f58fa607d2079c7a901e500163bf80048ef71dec00247818f0200123c2c78500093e162b8861a9ebb16cc1cb4f2980b63d72424c3b310910a0e1bb82828b0f1c94794417f8b0e05fa770c3791dc11d0639087409dd31c8c77440fd829603f2332c7250cc908060ba82008eaf1c8c3ab475b8e461d6a3aec7230eb906fe0b981be837b05cc0de43f786f20fda0afc14902bd067e0b8819e833b05c40ce419982e206620cdc171033506ee0b981ba8bef1c9c2fb473f8e421cfa39ec7210e791cee390873a873b0ddc1ce425182ee09420cbc171032d1d0e3908742908f0c7c42345b78b6e3e12769c06b1da53be61a58ef89d2701bc7494e5f8a26397a7d7c2ff05f20aca7d6c44f09293d063bb86890ee93c5624985b704470a8c7a041a78b4205b478a81a6843b087417882229f5700dc1c04fa980c63e9e2d98eb49f4b17ac30c4e45869239120ecc06103b23d923e6c7f10f993e8e14a83089f2f16c47cb4fa18a563b5278acf150b913e7e0b982a10b7206f27b2c1731ec904c62db813087030dbc2bf83809f1f0dc47c74f9d8b720a847a04f9b86de0e027ccc16d034d3e5e3a886ca838701ac0b982af03853e560ac81169f2715f436f8f369d0b05cc7424f918a0a155a7c7c47307193e36139836905b13a1614f8e849f1701a474c4f658b723d927c4c5eb0ea218ea7c3c5ed09e93ace1b48eb29d2b21543ccc8370f3201f2248c06f1d29123e248848e9e8f01b47a3445988b213d27c2c37700da124c1ce4edd8a3e3b727c1cf770bb91e9643a87a49f03)) (q (ReplayFast.packedGroup 6 0x176c1e68659177217ac89dc0e9227544fe1df87970f2a3a1c7858f5f10922f443768bd49e93163c7a484450bb944ee5bc84211799448e2108b788f073adc17581c500ea448c89d46598af6186436b86590e5219f45e885890f0544ee2c784e309de176c5ed86fd08c5448e86b913b01e13ade17581c500ea448c5de913f07a22ee475b85a908362f3275bc58f1d6e176a89fd0d700ea0bac89181c50b1e03c42ee913b860a0bec0a685a90b5e08d406f5123838a3ff45d850d785d6071486b8bc107ba3adc2f050d7807a138c2778ef3894211924b4c051077e1e5c3ca8e871e163d7c7ab8bd10cba2f52175c2eb17822ed45b68969169e448c5de8ef5077e00940228b991de6202c3cd807d0272013c5d88b8921ae2e8a891cbb505d62f044b48b4f077e009403a8b6d060a0bcc891804504322e642c6913b0f2e3a1c7af837f17a20fe430f873517b544ee5e0814b09d213bc80c8b7902723fec5d88b8902563a8c1518494a2470bac5e08969169e3bd609d8b7c92d344ec175cbb516da0c1417d82eb0b5216bc2d68bcd174608d45dc8969169e03bc1ee8bbd1e120ff41d18085155925a602d814d07523c6c89142eb976a009403a8b6d060a0bcc4b4803d008a2d3c10c8b991dea2f341758bbd226f3adc89e42eb8776106c7798bb910163d1c3cd82eb171144ae5dc841b17793bd62c784f309c617ac895861d07ae10424b4cbb5004a01d45b6896922560e841e883d707ba2ee45de8b4f00a20ff403e8ef50f2d25a65be8075179a44dc01f8b4f1d6e44f45de841b12d22ee289ec58f07ae176289bc0750b1e011c1ee8eb70bb144ae006800f0b1e0c0427786f78bd6176437b85dc9ff31c2439f4f49860a0bec0a685a90b5e16b45e6823517721084891407580ea2ed275bc70917b525a67a38923826a2e2203acb6d1792248c1798305043e13cc27185850802105c8958207173200fc0228b4f16fa01d409d8bc080eb011401f8b4f004a138c277807512d20dfc40087fd1d6e06642cc846a9d6f01145be803f169e052c0e2813517122ec47a2812b03a60a142458ba31e522ee24b4c3a107820ea475b8bc480eb00fc5a7804505e60c040c5819500ea0f041d48bc5177216b47fc8f4904f901d60c5804516fa00fc5a7836f004a05241bf8801227a25a455689ed00ea028c89b513d808a2df401f8b4f0296052409a8b8917623d1409582bd097a059a7a4c3a1077e3d245e0512b89c613cc20b8b6d17920bcc182821f22553ade75b8bb8a25710045124183830644ac3e0513b89de138c01e84648e07164438185d8a2730e841e39027181144de080877aa26b30141df8be8a267041c5c0513189c613bc235512f853e3d12896c5af037d44ae75e81a8a253053406f512381be2de2491c2f3060a087c27984e317922db489184171732081c49184011769448e5b68bc905e60c1410f84f30296138c0a68171224e008c20b8bb5038a0ddc200858500662ee4894896b06fe022c4058b4f0f36448a894c3a707522f140f18b4ea24f052c0a6819b02e2159401149238296053449189250045449631f80e90465448e028807c906f143c1968836a24309c40cc511f8156055a88ec37b06ee125a88dc43309f202ac0ab904d220944662ca8462a22f13ec85245f18e4e17c427a511582ea05cc119511389fa4192888c69108d1443e28f871d028a13f43d4510d889e127a885c44f09721192884c1fd0471441e1bc840ea20b13e420351038d061a542bd51018a3e415476d8534a1ff0fa41f085ad1d31415619f9054a1fb3a0c29a42dd9d0614da107c0cb02bd082e10782dd041543ee28f8a72a1f337c463983a91c0943de288876b0d1243c287ac5ed07ed43ce15d82b503560b62878c3330e7d406e80d84f4a187145c861420d861e0832835c34d04771adc295875a846f08ec17c8236908313e48358840841b07c410650ef83560ada876c34921d706ac874cfaf046942e630290b8a1cf164c0cf50e5869a1d7212dc671063a1814396887f11021f843eb825aa1c71eec3a541bd8b7206f2870c4fb1065437e1938e88a1bb17146d650db8b8a1ba283ac0ff20e9436627f8730a1af0a7c0358ea2a1ab01ac0dd50d38b2e0662868c6b90eb5096e0bd820905d2096a867c62f0e9143360d58234a197090412d50c98332431e2cc85970e85415628f9054a18b17146cf50c386663a22860ce31210d42fe27f8840880f0fb420350bd8ed642ee345873ea1730cec316852510b542de0da8f32a10b148c84250b586761d2a843c525210d20a6414847aa11f142419885290ec60d2c744875b0eba183484750af817e42ba859c1f7069a08e2858c5af0bb142be05b8022a15b06140f350ab8d12427a854c4e70829429e72b872ea14b0d54851ce3b0e61428623384eb0829427e198876b213b142439f509b8c060fb439890998fe2100a84bc3ed080542562e286e6a12716d40de509180ce08e2847c5b11dc94236718874ca117071c6ad5089836a037411948738f2221ca843c62d0e99421634f874aa1070864840c597033941fe18f85030bf21cc283ec18520f61cd410d507b830a09ea83cc78d0ca941de2278496a0eb199c13e507383460a32838c3ed085141be07f827ea0db019c011506b9106207c2985069818e087a42dc85b0e993ce630288351e720822412c8250845) (ReplayFast.packedGroup 6 0x21ac5d1479b96fa44d43cd8225122200c4024867900fa1e543d28b79204a2db23cdcb7d21222df44888f1f0062012433c8bc90bd644d45e28bb500fa15fc3cb8e8706fe18fc1fc855f1ecd168e3cd8bc4834b168c0d2822916f100a603e901900512df65e28b6d006201a45bc806f1746012433c879b1e362df45e64e979d2e1cc27fcce231d021cc25bec2fb006201a4182806f04663fe45e44679979201668078059202e07145be9131006201ac33c4b7d978a07345cc405980b22d3a33cd00f038a2e245e281cd1732165c8988031000e19e409a8b7ca1232f345bc84211771403e5d8900f0cb22f6a807d091038a163c8988031000e06745d88271201e13bc2718466a2a745445ed5131808644c2848c0592122453a8a8c58f1f3d42462d7858f038a2ec45ed8f9f8e16176a7b2c30505f63e7c8488f64a29f2e8c5cc81c7169d44c62cb8217033544be040914c80b32ec402c8007007600c25e8c14b029a15cc2ba802280b344c407781c5229a018402c8bd100c60174897514d81d600c2897cbbd225e2de202ccbc500b22e8a898c1c50b2e44c40ce514b8b6218fa898c26f1dc644c2754c3a11d5145260768416a28f03b40185145829605340b9806f004519660a486589e33163401c8f079e323c1a14fc06b053e06ea8a1c0dd006144e61d79138a24f01148934c21972a04e461051418a060c7c3985135978a0ed45dc512f883e10746054ff580de3fd2894c7f506a5435e2818730a02f2e8c0e58bc4a02b3e2477250118b561be42ed4bd1802a005c2d48bd08def163c00a8017060213bc2d486f69ff316cc7b14b658d6e1252014c14b029200a4488901116c93ede2aa873e9edb15cc2b284450c393d6e2f58f5a975b0c1417d8bac9d6f039c1194ea78b1e17ac2d4861b1247248c2ec4e9f83ae176a5e8c58f060213bc2f58fc50af61c1437c8664975f3bb47114bad846a44a25b4c027005a2dca5b0ce9f0c3527b6160827c939b44d41d983a917e1248e17984e31e912446015802716d12036028880d109122762d4863a8fff1c245b041d98b623e220d3c1a70b6a16c45d741a7985616e45d6413397be2f947c48be6811317ac78e403180622ec203ac0ef07bd01660e48b9880a70ddc1f2403180b200c45e2814b011204ac0948285053e0a8c5d18bd500a622743ff87830dba069c099804f10a62d3c743807480a713bc25084e9092a0ddc5ea86dd0296053444e802302e22e642c081c9034e013c0298b4f01ce2de2044c0591712022425081d91213052c0a484e309de3edc08b40898112016244ec3bd17691ffe0e481cb173200fc5a740899712022401e81d9826e2df2044c089171104ce2ce86dd0b91022609c8b4e80eb00f45da87ff16f901660188bc516da01d404481331772167c44e8b4f007e2ed45cc83a7039203bc5d88ba3177a0764444912f17aa20045c48f0b00b211e41c6489d839a072c5cc8bb1174601145be912f124504ce044807500622f1444e8b4f039a04cc5cc804516f922760448075178200c45e2803f07a62e640e48ea7174504ce0e681cb17322ec45d19017124502260188bc5011204cc5a7879b87822ed2245c5690c3904ce5da83b901de2ef2044c031178a01d43c1802516da13cc0a484e3026600fc01e80ef176a2e645be8bbd082222241fe880b0f0e060408389cd011227b2099c031178a01d43c1802517822d3c099848b00f91e0e2bf8bb489171e5c74380251f362ed2175c18f043104ce0a58051009e01345dc8ba31712122c099829f176101d65e0814b029a0bac0118565029a052c5e082eb00460ddc5dc807500622f145da83a701de2d3c028857f16da00cc27184ef1f36202c3cd807d038a073433c8bb1173240542354679838a07345d8900d17310bae03a8bb500622f145b6830505e605c410c82eb078203bc5a742eb978a05c45cc8173174607240a480ef03d62434484889d01561114488407580ea05340a582eb0046159c2ba82f3060a05c410c87828cb3154c1b4816685d72ef40188bc516da01d4279830505e6138c1bb85650ae62ed4208888907720ff4403896b10ca0f8c30e861917b60864394873517a20bac0ef8bb085d72ed42bf8565122606742e28253130a19e4379865b17a900c603a84f30296138c0a682eb0062008c32c8bbd08223adc5b68bb507fa2f6c5e085530876260275bc5730b1e138c27784a117b6186439a84628cb32db40a6814b05d600c40118bb500660ddc5dc85730aee196403a858f060a0bcc89b8bc1074a3adc10c8b990c3a16341fc837f10021ff478580ef169e21245ea8bb10df2176c0e281db10ae2e8a75bcf6d1d6e176a7b6cbb109c613bc38284629d6f07845d8403185d6196403a858f060a0bcc27181710aea08640188bc11d6e0f5c89e861b1e931c0c7fc4eb785e60c140b882190aea01d42c7878389e6138c208861c80632db40b88b9900620bcc18282190aea0bac32c80750b1e3adc30e83f91e120e840b88b99079a2ed45dc858d0f0620041bf4eb782e20bcc18282190aea163c271861b0bb21a2439f870b17611e0e0b98ba300b6169c0a58f0b1f1e3d5c1c68b8917aa11bc09982a3176119660a5814d1ed90bae03a858f060a0bcc007800d05d6071486b8b4f1d6e2f043c18f490cb215a430e8219008a3bd232ccb4f176a2f047a4858f0bba))) (q (q (ReplayFast.packedGroup 6 0x18dc2fb4c21865e033c7314c1789d6103a606c3290226033c0af4c0b8c064362604c18d03dd30162bd8bf5036e0aca600c18d0af52fe617f822097eb1acc35d857a97e31f643f94be9830a07ba5efc1f704352f5618f8f3897a31c7476e4b778a222dda5e6c313222d2f1618d911a97830eb47ac49ed8d2227b25dcc34120cd19662be86588b3f162c2cf471f886644122f4c31720c907d6194907a828f1c7c2f440f3828e03ca0b7c16f03e92df618d8b7c96db0cfc5b6484b863e212a5dac039200d2eb602d902e975716648904ba9877e3d7a098c37702612e8e1898e3c972b145c8784b9383c640ca430c06f10c12e4627c8b89887e14da5bec501223d2dee28083571cb2447a5bcc4fd062e12c429a8e8322252dde8988597033a2dd6088815e93db091408989ec96e70c7c28187b51c66055483a884696e306ac7994b6d8a4641625b5c52306761a7c871835a96d314a41a5875a96cf365409c8cfa96c7147c29a4b5f8a3613f429a4b3188762cc2143ce310e9a1d2426b82870fd52cc6253853892d314d476d874a92470d2481d485b867618bc42d49119dda14da484c2ff05de061410d4095846a08e404a906c90d70ca4831827a90af0ca4166818520c641ea425c50302ad203630b87408fff1ad47b442938b2a0222148c29305c60a423e5c04f1fb91e6e25984b1095a2cc23c1c14b029a1e0a3ccc4890d9d1bde2f586b18b6618ea32cc59d0db217222cfc25703010176344873e8053019406f4025804a2d3c014805d229a018c07783818702301460083b717d10e061c08bf107562fb21c0c3a50746304a02ec679229a020402e4029870200a4031914c8ab7031c30c40298702453407780290ab619e45dc8bbd075a017603f8a0c805300a40128b5f01de00a4604802516be305c02e914c8ab744bc1c0405d80ba19621c0c025169d00a61c0802889d3169c02d87fd0ab50e0601283dd169d06962d781db1fed00a65e4858f004a00a42d785dd0bb207743ff40299792163c0d285a900523a9c2ee85d90062085c38781a781d6079a0d2c025169e2ee45e6886b17722f3402e91228267075c8984029802a005c2c785eb0b5215ec2ec863b09d20bec18084ef0d621d6c8058664804b00a433c8bc902662ee40d28025177a069c3cc8bcd0dee00c41c0859e8f330094099912a8def00945de81331772038c20e8b788b3f014403e8795083a3c2c5bc80650b3d0e062d48f8917b500965e4802502662ee40d280510052163c33c8149029a2ed437b83d707022f040168bb900a213a4277803100fa20343ca913f12d22f543fe8f0b0b56215c2ed8ba3035e01ac24b86d08def2f240148bb502662ee40d2858f0cf21e6420680310f362f0437b913a8f332f240998bb9034a00a45da858f0cf21e645e0879b805a014403e880d227e39c45ea47998aa2112a0d2c3a9176904ce0d2813317820efc5da4133834a0e84099806916f200a42d68bc90dee2f3420f8bbd227a12ec1cb41a5826601a41bb8025228a2e8c02780290cf22f243cd8bc107a21bdc5e681a50f96069c3cc479b826601b4484413386ee00948a280290b5a2f240a5814d0062008c5e88bb502661e6c425490982722e22425cbb11782242477a479b97460bec1808ecd1e8e0f445ea82bb17120a244a641338b1e0e841dd83bf177a2f0420689230c3100960148bc9176a00941d483bb077e2ee45de8bc10b5a44da012c029179200944258bb0804b1e6c5dc800700620094014867917922e8c0998bcd1ffe038c5bc41338b5a001c018800d001e163c2f581328f37001c018800d001e2f24014858f1762212c3cd8bcd10d72eb4891484b8b5e076c8a9484381c600c23d2c4e905f61d8c3ae479b8bd616a4099c57b0f3617ac006800f05e6138c31d901502651e6e30c80cd0c35168e09484988053168c0148bc48f0705c402180228cb310745bd4381881a034410182171e322e62014c029034e19e45da878301c62de40259002834f00b45da4029806200a40338ba30052069c5be9135178a2da401880490cf201f43ca87fd1fba18c401880490cf2168403e87950ffa3e641428f0b05f601942748c0b172a3084425838d185611bc5ef86fb0d9e19643ae41a7805203a45e485eb006200a4032806716fa19e41c09143034e30245d58b931096452c61441a796fa00a41c08031009219e40d387cb1e962da403e41a78cf22df4014838122862f242f5803100ca019c8a581a717522e4402b8c0c834f00c4014806500ce012433c81a7004e01f43ca8f0b0b3f2e244218bd4870344e460b83b51801069e5ba8b6716d62ddc1da884a80532df40148bb8826713a417d830109de199439a875a80531e6c5be80310092001c33c8bc5076a1e94014802700fa1e5c3ca8f4b1d0e1e7c785885516f200c40358bc90b2e00540038017060213bc047842102662e542f585b51e3a18fc31d81ad033a066c10180b107f218645cb91030ea21992099c59f00920e342378843026606840d38bc917ea2fe47c48bfa826706840d38bc90b2e001c00b8679060213bc2bf837f1e6e0fe436b813303a6067413883810cca02246154381802a005c17984e31eca21dc2f58ee50c3100a61da867916c600a43cb8e8716d20e045b9402980522dc23d2cb69076a167c01880490cf201f43ca8f0b071a11bc3fe807300e2) (ReplayFast.packedGroup 6 0x211c07f9236a4ab0c646055253a11617a2928c17102e607a2927c76d249b0b141b5405d8a1e0172925c62d0c622bda924c3691af1491e0c380cd043918f62af863c9e57048c795524589763d3a146c71d0d420a325d6c7fd175946562509194a4871fcc71890848d0f144c343524183da227411b523f8cba1b3291ec50f0e7d48ee167836a8d0f1844343873aa19f0d2c86748318a261d0439f860b0c2220c2339c34305860daa335c66b0ce615728e1c1ab124608dc17f91c2a46b48d449152398ed21d6a91bc667234138b61a187690d7238b291ac2ff16e146be8d787b6a433486490a4f2b867e1ab47958b6c8f631ec43f24b618b2a2d82919c219244b165c9125231836a08ca917c2a5046548b61258308a45707dc73192298436010c913c5930339489601f819ca447041c82752218c82378a90fc59108d148762c885db0ad61a6a90dc593043948663de88851cb51a36346867f1db9485e0bc821ca42b140c2f452138b5e3e226a8ce411aa2095c42352118fea4562443c31f0a061ed47198886a41f00f408b520d8bf2086a443c84b110e1cc2905c33f210d48263db87e104b1481e0098116a40b05ec6a852038b221a6a900c0a1082547fe1a2836a9cf739ec12e51fd908e47ee28191f991061e3c2f451f78d1a15ea1c1c503063e0e0c42551f5843e086c0218ff2a3e70dec23151f18086010413c51efa3de2d2c3528b44a3df1a843568b42a3db18b4292869f1c621d1a8f5c33b210d47a618782089dbb18dc76e51a9865a46a43a151e784fa011413d51e5827235ca8f1c32d0d2e143c3a151e1822a3a6a8efc50d23bb105c275846aa3b715ac2ed506f8cce41ba8ecc5930b2209fa8ebc41d1b2547560918a88a3a703fc0af51d18972113c74d51cf8b2a186a0cac19504fd3896712874ca3871d448e151cd82ea05cc11a50b7836a42dc0328236a39714ac3af4c879aee34e41038c86a393073462051c784f246b40cd51c58b2e186a3a7c6ad0e9d3c5e3938f16a38708bc15951c1889e12e48dfc50d08c546f62c785db237715a430d51b9a36a01ac11951b78a1a46827b2c7251ec946d611c82330b6a070275fc50d1d7d46ce34587611729043e28a832b021d0a3e352828ea25f01cc89751b1861e0d623b9c6970ee546be3d7813e92ff25fc4c08022a3571a4428891aaa04746b48118278a1a30d2c86851ad84f2166413e412f80da04ba600c1130ee609fc1248c00a357044c8d051a984f6165c82c51a78a2a105a143c3410fb20a1a8d2c33b06b10a3619e8e310fce0a343f551a3821a09f28d0c4bb1c6d430686087b2a27b03fc89e519f8d720ad28cece3b108d466e2e18656a3331e3c44843838f7a0e0a8cbc341152913b627684e108c9465608c813ea2f316a48bc508b9cb20d5a821d043028530fe61f8d432116312a61fcc3f0396073469b45f58a4a17d28c9c72106523c6c10d84e304e21d0a3a4c33d0e9146466268d63038e35328c0c32904c6460261fcc3d039230fa8c7c56d0ae618ea8b5c329031e45aa8c6c31f1c81462e2d781eea3130cfc8605187874e319a8c2c245056145be050916ea307313466781351a1144e618f85032271446e88d884a870722141c1518184260c228bfce3116d945f602f8128a2f721ec2ed91798b561d7a8bbc2ff043130362888c0ca2eb176c43d85ab0eb1450e3129142a2e7170c32a504f863e413c720517184ce0c228b7c78f109545b612286b9056545ae01d821890d706444355169a12606f43ac516780c23f4a8b2c239046616d48b1c061038145862d4863ca2bf17146ee515d8742172280bc34d202d3bd62888ef4a2b713fc1ff8730980b09143478e450e4a30128acc33706ad401e07f9006a2af07ec10d5155848e03d413c515385fe0a028a2c3130e5d433e363875e8e931a84867428d851a1d22602c2451c8a0d243938c04a253061410e50178c7218dc80b420d841a0c3c3ea9128a2871a743af42218142088289fc73504fd419e2929066a27b05e413f513b82ee40ba89cc7311cd6212a854c4db215144de17b8278a26b1c9c0fd83088d1f0ca40c8868f04f50a1e143822aa25f16f40f6512b8c0a07c41045015819e4052891c66703e90a361748227051944860a582471c85447e281831f22360552087c10f041d446e7358846a0370574067901aa22f01ac0df41098212043c01151058cce1b8a878c50d081d1dce1958772a1c70ce451e50d98bd6086a848c32905fe099c10c4f778abe3dda83dc123027d41d60d18d54a0db0bfc17883051f9d419617f82f104f5418e1248664a0b309ec13e903b808a066a494c927125215ea56bc60515ad40ce27f850313e93e8635b8fa0a05f091c0115025a0f21fe280bc3291c863994124857a982f143460b8462a02b14540af500fa2620a02803c66705013b363628ecca00708d47c482389fff0fc41f982009fef0d3439186c50d823f3e7328fcf06113f7619b8a5e9f13019c0e04f699cb20d6a7b3c18503d53d9612483089ebf158c2af86d097f32fe41404f59861239940fd857a9e370ca478d4f3983220872330c6610af53cce1f483df00c63a62725c1f70652009472582189e3f0ba41154f1b84363c6613183088fdb19ec43287ec9deb044c0af4edd8c7215ea766c6c10af53a9e22884629c7b07ec2fb4c2b908e03fc33384689853)) (q (ReplayFast.packedGroup 6 0x3cdc5eb8bc30dae16c45ee8bcf0ede192c2a78bbe8da70da43694f23976607845e342fd8e4e0c1c17e87230b66409c119864496bb155460a4815902a3c8a5acc5ad03d90dfe200837e96ab2d545ae8c0707522fca5aacb5916aa0ecc5f54b59874a0efc5ac53778cce17e4395537583be2eca9b9cbcf0c962efa9b8c57f0afa2fda9b7c01107ed4db621f86031d2d03de13380f6a6d716842e453698dda0a729b3c50d1e9b3d34235522f85fe48ba999c33b09f64cca9b2c62f17a14d8e18e86051d2d405e3919016a6c30c8c44350bd865a142485e5239868e48e20c1c58d03054d7e02f8f80a6bb4d749af8c6e8f931e843e45357a6ae381c6f683b71c154d7e6f683bf1c154d769ae8c7b075237f29aec3a5076631929abd3571bfa0e8c7085357870a0eac9ab535b818a104a791c5a71e454d666e183a51b754d5e6fb83a51c0d1f160d487c502d94d566e28db9077e313a9a9c6f10df235fa9a8c7b523194d3e2868416a69b1414231534b98860e94622534982f634e28a4d14921e1137e27584df08c54d1e2828463268b13942ab534381d6104a9a0c061037d4cfe063821c9547181c551533d86424c0c1b5533b82aa0c6c5515339888e141c2438556a66f0c9c39e4e378a0a12dc71b4bf9865206145fc51198a0614c474088469f0f446430c87271f0d3cae1208f2aa66b147c189833b1de14cce1898eef16c521be4379144a1470c4c30290a323614cc63b690dea65f194c996c78d107d4cae2588538a55b0d5c95687faa4fb1db493e5329869a1d62993c5ad072d4c9629c8eed234917de30585f6a64718443498742a6430c341ab531f8eca3be298ec51b094a14d298dc34112d1371e6e383c1076a36020ccc1970332001c2af81c0a2db0b048b64c2983fe30a2819c4fb2065419e1a0906693db0cac4f6459f806a167a889c31722254c6618280250bf20bcc10f51cd805634fa116c1cb045902568e68094a0fb0ca483e46af8db61aba74bc4fb1d2d422e188908a849f052c127486b8b2221aa846c51f211a14d2962d2e9258a4ad663083b918ed356695a8d58a62f0c6c0ab531594ae2db4539508ba116055a6abcc47038e355a989c51f0a362a3a988cd83188e0ea46c5530f9cd642fa986c06b1e6138be5b9884b05fe38ba332c2490d0a19926dfcdbf078235b26e3cd870752363a6dfcdbf0752371a975d2e918c24bac63b4c4b9896310c1d38c44a61713ac26f8466a6130c6c0aa5307865a1d0a846d08d10714c1628f90b4a6070bdc176827aa60314e497fceed06b54bbe0b892eea5fb145c3a152fb898a0f9a97cc33b17a14bde74981eca5eb002c123810d238d3bd61958ef49f63114c7d852d184924b42979c3c11bdd2dee18d8b7aa5e30c440ab52e9a5d237e41d48e08a5df05d410d52eda5d23184975c3a718d14ba61da83c11bd14b9e18991a4a5630cac084913b25614b962fc8024a5c716442c9827aa5c30c3c51652df865a440c3a149698a3e25a296ec513081d4b6e195913b04fa09ec0b88108a59305c496452d98316011a8f8d1f101a1030606080229f63091c7d852d78b2e40c296ac27108d54b4e34c827a93f313ec27e84f913f14b463428586966712c425384af16654b3e232827708c54b36342827c88af117422b51a38d0a468a7acc3291eb14b2e176875ea59305cc0f352c78f6a2df2962ce031c1e0ed463852c386961d7a78cc34b0d82496a4ecc311061e0c4c4ec426984d23c627dfc723048a3efa960c4b1095e2ac295fcd551882072c6ba52bd89f613e454252bb861e0c4c4964b2b89f613e459552b986560524817ce65205e0c2295bce3b06b54ad61148da2a14f0c4c85352b391ce230485f8900a563057c01184dd01f94abe67e8c49026a332a956c81f0a712d9e5b38c46a55712c437352a99ae6310409d8cc2a54f129c2588b2ca54b15dc2b686d0a3ef19fc8fb519b887a466a951c06b092d3cf68698f3d08254a860bd8d4ca53f40f466152678a1e3bdc39f50d7863e1ed4719884b21ae0284933529d8a0217a294dc50323f220d293ac66724e90a561848295046547568ea8a5ea533163c73a52978b321a6a94ac2c305920942949c2c703563ebc49152918b2e067a947c51108c94a363268d9ca51714ac3ae46619c9a198427a528982ee007c00a812b057541ce29590e490b717e442d4f1f83463c7c83952878a1e118a82ed05d0dcd40561979014a50b072c6b14b7585b235fa064c511065e03245ba474f867e1d3a941d04b2503434c79e903d23bd49fe35e812aa49b0d0c926524f864e0d0c927527d864e017293bc60524ed49ee1148d62a4f30c3412e505782f2096226bc3130e610a36718828d09ae415a3bfc1f1062a1dfa93bc6710e5949d607f825ca4e738cc60542558faa1dfc12a820895af2b5c59d860715c12b5e3018ad6901b0cc440652719ed217a2066c187019949be1988308a4db0b1c159526b843217ac934c5970c31491635b9244a4cf17e410e52658b7a01cc0f5507b895a41ea931c317020e482690485e8a4c3062430a821c819b033410c523b868e1da491d51f5a3ea1cf292fc33b24a5497607f8258a4b7093415943d987b207b292cc1ab069239ca712c33b1c4933a663a8ce9026a34a2127c725049e0c2292bc56f0aea18ea91bc30d23491d3e291874e851b09041464e419c82) (ReplayFast.packedGroup 6 0x15942bb83f916fa24a430c9128931f0afc752498d8ae615b42b28021002e003c2bb801d131a25fc4c788830f1e46345be80ff12520ca40c291531ca5263e2b9856d0aca15dc8a090bf0bf244a4494498d86f20dec286846b082e03fc2fc88579cd646321bfc8930ae615b42b28577131a46343de8885108e450433385f906fe251442b883512510dfe8c687bd110a211c333831f029e008400b800f06f60074129811708d614341bf498d9126263434881071289263607f85730ada15940108017001e15dc1bd801d08d614344bf8107128a0b3413f8185125226169878b7c92bb0c8c91d489386da0e842258893107638cc8a085f901da24de1bc934e912710bc1b684af0a7121b641d8538900b140c84c91408f5b1e3432747a18aa2154c29e8549183a307c726477d98261554611445d96ba30921b6c8df06da13047cd438b8c5a193a1c1c50d088a10421bfcc0b12fd0db601b88f4827b0dec74d8fa30f71024e1bb837b16c900de1c1850306ba024c01b88df10761ed4719884b228202842fc8101888a104a049c13d012620ec058c7b51c66212c200914081270e0c281835c806f0e0c28180371d6214dc28c877c806f224c09e838311be140c0a2871b06da20e441d883d1d1a209c3da8e330f1646344258847228200dc1bf858908ba30ac4008805130a128425c87a10cd225f4080851b071602c40478093084a10a43e9864708ee1b9a3bec37706f614e429b84a10a36147c4be8b65131904f63d6813d0706151446f850308ba20ec1ae877c8f7314348f947ad827a0e0c2a288df06ee0dec6fb8de70f5a13146f783df0de237d4238898f092a14ac4d1918f0c5a37ca3d6c13d0706237c28187ad08bb1314615413d870615142818379027a1174436884b0f721ed43de881d1076221429b914109aa17e420290f11d6121b61c18545027a1174050886d0a06147429b883b108a38cc3c891410bf2104c6fb8dbb06d20d6c4ae486d870615145f7813c88bb0e0c2a2813d11be1ca46c48bed1de60284222877917de0e0c758886d130a20ec41f851d1c661e3461593631cb6117422f892512824d845fc8937122618c472e4ef38706151409e850310961ed43d64eb1a65626125f7c31f0a064db4605860309aa42625f6c3830a0617e48a08883103e0d72436c86d01fe46343da87bd1076221429c88470942199c8f9486d86f621b4441881f1de614e2436c37b1e6e211a3d6c83b06b915162a285550a963ac22a2cdf717de2fb4896413d8a8a0e0c46f837713361df41f083df185601cc2de87ad10da04f2351c0ff231915161c188df0a8a1a8c3bec31f0a06008400b800f003a111484d897e8d47237c25c83830a8a0ddc2bb8df71bce1a8c8068ca3084237cc7cb877d1be940365f68bef00420de481684591a3a337409a80e718bd1df61bb8de7131e008400b877c8d470ddc6f3898f0042005c3518df50efb11e40958d1c8d4715b42bb87530d9515162a285531bed0e0e46f83830876130447a45ff863e302a1c5c0a30bfe1dec3be812107161a8c23e4f239302143479146e18a3a14d209ec6e101fe463409e81430f7a04642568885131e211c88e866709b647ca370c37706f611a4232866709b61b84374869d095a12544c74383885e0ddc1ef83e10ada15941c18dc18116176a1c1c43b085e0ddc1ef8f9b085e1ca42b985650042005c007801d070618644bf900d0c0638043858dc0a25b150c2a68e4c932712c42538992a04f0c7c3da8e3322b6212a615c7b51c6630ac8c6500d87fa0fec89c4e6b9cd645027cdc37b0a0a3e6c2328fa38cce03fc88f4f9b86f64d327b0c7230a52393279bc66708d515162a785451d613c8e1bc9107082217e4783c0a122713ac65fd8bff0a8239321c1c37906f6143423190f10822199c2fc80a107053a561bb83c50766379a73cc4eb21e136966d2847919f90a6614c8fa29caf17ac2f782388917157c2454dc780960f1c03e4c4b80a200ac7834c279d620d248964c159b8e312a2c2c31d0c0a13ec398429d8dd6165439a829c86ff16141bf463d8bd618f430c4abb982a2aec2e38b34982b17142e18aae980f20ec7114c03863e395c8a04bf797762f5c2388bc290c7016c32d8f5710c619ea5f9c14f02cd1b4e2a986d2979f46648334bb79ea20bf2270c4e117ed2276391863a89c31c9c3918bcf113a2f1c5db84e117e619345e54bcf979e2edc2708c030c922fcc3258c269807164c39387210c3219245e54bf7976e2efa1bfc03306fd2fce393872124d12fae39087230edd1b4e38686d2976f2f745d9884d8e421c8c1b485550ee91966022900c89c3196427884e1082244c420747c78f8e213460383a3182921361db83a518051f1e5f58bef07562fca32cc65903a62eca32cc65917491e664298e87176d196632c937516a1196632c87fd10a21f1c7438f23176607143cc8e7926e23a544268bf70dbe2fca74ad36b07920f045f94e798e4a1c8413892970e022ffc5dbc57f10991e665d987990cb21f1c7438f2326e22edc426c3c11ec11966791865907822eda3ccc7250e4209c438392968cb307145d98f230b42013c7cc82850e4a1c8c5db802d0afe39e45e98e950b92196436b86df17ae2f0c3668799109a2eea74ac02d1d2939e62bf87250e4209c494b86d71f3639e49b5484d8e421c8c2be8659109a)))) (q (q (q (ReplayFast.packedGroup 6 0x143c2324b578e42052428b8e4c96ab24240fa4b539cb20552200cdf708023242310c245057a09f2304c8ab116a15cc2b2800f003a034431088a1217e18244418e01192a207c1fe8538939b0c4c8ac486d848a0af41a182b087f700bc4c385730aca003c00e80d10c4224bc0558b7d191632543da83fb10d9268e2198840933f3a0c29c499b9cc618fa4cbc83b0dc1244e09e84c11225263e19d8968931b0c8c1908919128218245e24981869645b24bccedb0a6110c62948f9086db078c0ce407586da10c403a4915862e497a03ac0750ada15941bb85d90bb6112448a49219242108420d8c9c9243359c20e8c9e86ff142429487630aad0db61b68723002e0dfc1b685291f2201d42b6856506ee1d9c2ec85db122b022c1f0450b8292142c7b0436d92f202c448a85730ada18ec1b68987135a10d43168c1b183224821b6c36d0ae6159430c856d0c76058c45c88ab0c5a180c6d7497f8aca15b46e04979816224541c085650ae6186c2838379018e1042490d12d1c2d24562b98565122a111c30c4915802e24541bfd14706fd2456270830705ea10bc0b28449043625644ba89792172248203ac377122a01d41f2497d802e451a4a2c5270929245605888de922725d401788a8901710d44b547878c061814492477d9b4a36320d4c3451e2502c605881a907420ddc4058787128a0eac489877d122a4d624a2c9130f0e202c05881a907420ddc3be8db9122b15b42b289148f0f02c40d483a1002e003c1d283b712261e1c046491583ca1c2c2ef480b92260ddc9ab477d86ee1df46f583c31bcd1df61d883ab1be102c60588913101606a43be81e5122924a60738cae922b36f41d18dca81630ddc6f4880b0352244c70183b90161244e07781a891270d2c8e1480b83520e8400b800f01191df63be8def074e383a3bec3ad074637e20d4c77d03511f1e6c283a91b191ee609188ec83531ee40d483771b8a0ea46de47b986ee06a41d993550efb0ddc0d48545074215942b685d90e164d722a2d2e907660f241df8dea894714ac27a445d874a0ec463144318d121df20c1c039030506a61d0856d06ee06a421892ed0a8a31da218c1a918860ddc1d0856d074a0ef42a28c6a8353310c0d485730aca0ddc218845d074a128c3dc877d130218644cf860318d911763dc83a108ba06a4225477d86f64a1a218c5650ada0e843e3837725da31dc2ec857306f61ee423184db0a1e186463c877d08611f1e62185730aca0ddc1bd83a50f8e1ee4231850f0c3210c463647c78aca15b41d0837718860e941de8c6b0bb20dec23184db0efb4d4c24a4545a0164d72218c97d0c06265a049c52b012506a61bb8b55086206a42a283a507662d4c1bf454b877a31aa2a2c43103520ddc5aa854516ae0dfa2a2c43103520ddc5aa89cd06fd10c61bb8b55086211741bfc37906f60dfa22ec37708ba318463483a318e111761bb845d075e0eec6f4445d86ee37bc1d48e0288630ddc4e68b5a8703141c883402f86da00bc09ec13d06ee0de41bd83810f42154c29e85490746303c60884f4870304f41bb845d08620e0421785550efa0e94607445d827a0ddc3e3842f0aaa11741d28c1088630ddc1bc837b225a4d5c1bfc54b0a8213d209ec37706f20dec2a2842f027a4d5c2a685430f8e0e0427a413d8aa614f42a48bff17f63932017c36d06ee04f41bf802f035210c43c383b7078637ac0f28db88f0f06a41bb8de7077a38140f28dc288630db40d483ab074a0ec46f881e51b7506a64898377122900be1b68431005e06a41dc83a306ee364c4bf8d8e835310c41b6802f07720e8c1dd837f06ee31a4058ce0903ca3712017c43106fe04f401781a9016116262108c2e83530db4075813d06ee4c420bfc3c1230d02c609e837f06da15cc2b6856506ee15dc79180b10f7a22148a090bf0bf210044948c8d07520e9c10e8c2d03c6323a058c13d1e460dfc281814f0ae615b42b28577231a2df407f89290bd225140c283291ca60bfc13c82c902cd00be0e2836d06ee14e441d87b51c6602c48c6884b108e450401785890352202c3c3817f1a7e362c98883a703c6365a218c431027a360a218c13d06da1ca42b9856506ee0de4449898d1bd60f1c62e80eb08623bec30c4431827a0db42098430931b224c1bb836d1bd225fc6f6489386da0ebc4498c6501ce1074654489386da0eb41d7889318c6039c20e8ca691270db41bf889312ff15941d0856d0e121762218c021002e003c00e8431086e25fa449c3ad075e31846fc81e51b790dfe1b683a1002e003c046813d06da0ddc449837f122b1c0c62e83ab18bd1c0e1db83a518cd0dfe1d0856d0aca0ddc1bf8c7118be31d463383a70e050dfe1d0856d0aca0ddc48a83a3077231a4637837f18d524561d0856d0aca0ddc6328c6118ba0eb41bf8c62912704f41b683a10ada15941bb8915112620ec489853907760ebc1e38ded1bd20dfc6f54913877e3a52449c36d0f6a38cc449884b228202842fc841300f6244a48ac36d00f62452449c36d074215b42b28377204e02c474a8df71bce0ed46f78703a1f20dfe38485de827b04f4077836d074215b42b283770bba305209ec0ef11260db41d087290ae615b42b2801706f20dfc4cd9219128a03b44c68667108e220c3c789a31302143409e84170e06186c7b38be91caa263a4d1c5730ada) (ReplayFast.packedGroup 6 0x1c8c7268bc903aa239c30388c083ab005c1bc81d48aef00dc8c787230bf215243d087550aed1e8601b85730aca186c30e80530f420ccc5ca8461183d1e8601b85730aca186c2fc918f0f4223d40128dc08f4303dc7e44787874e31f22bbc0251c9915262b98565128e1872274c60711550fee39185290a9215cc2b2861b06f2393420b815d179103de0b0918f01ee1d9464f41d5a28e103a0aec787125e181c4c340f781ee463c391805303aa057428792e521bd075601b85730aca186c0b0805309420754282850d07f623d20eac1d502ca23d20eac03701ee463c3918e4d02c2014c250801706f2451c87881d481ef463c29488f50eaa136c0b0803700a6128407b81d58ae6159430e90df07f503de2b9856d231e14a447a809300a614ac26483a10042005c0958755068e00dc2b28377001e0de42228efb21e203ac30d83e3064e20dc25285db0ce6067c0d281c51a7e03dc68e8d210b1a3f7c40084e919e503de29587b881cb14ac2644037806e058401b81d5231e0cbc0a487230ae615b42bb863f069a07dc18480e50186057c77a821901d208cc73180f703562dda072c32f029215cc2b285150a2e186407241d5a31e00dc2858959065e014c2b9856d0c7e075426d8c2d065e30942b985650c322e54230837b8186057a0eac5730ada463c01b863f184a0cbc0a487230aca0dec5ab86192036398a01bc7a102ce384419181f7231e0d344be87a111ea024c3918053094218942b9856d0aca0ddc01b81d507c6176c48780c701c608cc0d281d7094a18645ef490f8b7a0c8c10f85f90a724cb432741d581ce0c8c0fb81d4806f0c8c0fb834d11ea024c391856d0aca176401b8e0101ce075607581d5046500de0498723004215dc4b880370eca129460e8e130612171494a890e9c2315cc2b6863e92fb463c39187a112fa15cc2b6863f069a23d402984a1193e0cc407285f90c4a31a24bac0ed043103960fb83090ada15940108017001e15dc10f821b01ca08cc7f281ab030a094201bc8a9006e25d26e0c5091ec132363b2880c83ab15b42b28017001e00c4078821903aa3f923d0c7a100a531a699785388c13138410d43fb87f618225f6c0ff133702840a948a38ae6159430e91e311450c2e19690ba82bb0de41bd845908ae2fb2029c30b193e05740588c8d02ba01d4225899b02ba03bc02985bd00ea23d427e842f0c4a388c83c883e93370574077830b085e01d447a80b10c4a22a4222805318d222ac2de8e23107e1e3432785f90c0e2284198899a991b111446f499b82ba15cc2b680ed133526364d6802f11710c2e2b9856d061618ea4b6c51f120d0c2e0b080750616256647a80930eaa2d5c3bc430b80ea23d4049837706f6369c4c9852b061612520aec07511ea15b42b28377231e024c4c6815c894b0c9c3b2836a82bb01d447a918f0e4602c421d84a502ba25640b088a9005e25d43b28c1d0a1e39320aed18f016201d447a843b094a024c4b88dc110761ed42b287230ae60d4472c88a9029239346468b5702ba25ac30c877908023852252c07511ea024c05889710a561d544b684a51c21396603a88f5016200bc710897501fe2d726e0c43b265530961bc8515019e10424c6c3e11b820f7a4a3c5130c3523b628a8c24861701d447a809306ee008400b837b1326125c363812885bb0c4c605409381260b741858761061614bc4a0816681270b741a58093047623b24a0c33300b923b646c88ed11a34bfc598453392022334017831911364db44738379018a145420b84110bf210bc74b40938a3a1d8404983791202233472c843b26c60c6474b889b11824db42fc80c3234e239a049c2dd0a661d841858021002e0b045fc812b0976024a299c8d1058214ca468c2dd12820d2c41b830a8f731ee446849418042005c11d812b17f214ce16e852f061646cc0b3430b8876147448084fb0a6e21143c888d1139a236216ec3470ed231e41a3876902c214744a0836b06460c9c16e843b11424d8c45a42dd8ed20d1c4a0836b064e15cc2b283230c36003c185802102c2045c28e837906f613f416e843b08ca1284299883b0f6a055c05084170bd2251a16ec4fd0ed20d1c4a0836b0a3a143421d894705ba17a24a3c327131a251a4a0c02102c2003c08b8eb12472136c1bd894108c93ac60078021022e1bec37784689d4b1da41a38c79864231e274ac3470d720b1415a82ef1cd71da49264e5b865e30b272cc76118ed38061bb8e0121f20e9c72ac3b518bd38061bb8de702fe38126fac35102cd37ce40e883e9b4b0e1c2114d67896214d2654d2c71075269e459802f134d24fe4b888a9195224fa47dc51d113623ec4668ca9896232524a0c021001e0dec16587070df6045c23584db2471228e4a0891916fa228a64fcc771135327629592a4992b14cc647ce83222532360a485151c99322e286846a98f30b2c1b54c77805e2402636c24124c531a627e84f91155318689b836a985f10d41f69044985b030c7314c2b82861ebc3fb8356984b03142084407886a101a611c0c51de92f560f88bd4983f1454062815e978b0cec5e24c1b86f64a3a60cc51701da304e199815e98230d347394c0f857a3f6a5ffc0c31de91886190862097f70cb413e4bf9848a0d2c8cf4bef86f61a5c5f6c50f08d52f16186924323492d961bc8617018e39fa5aec37b16b7)) (q (ReplayFast.packedGroup 6 0x2fda02bcbc7177e00ac02b87250e460a1442f8bd70dba05ae3698bc280af00ac5e384e1173616045d281c90b421c8c5588b370b9207ac42887fd1e16015c7d48bba80af1c9402d838d1e5211bc3568f9717ad00ae5e384e1173616045d281c90b42189436b87010dea17245e98bd710a6214475d87fd0b3e015c5bf8b8d01ea00ac9af805f058e04a2015c8551e9621443fe88531d762f1c2708b9b0b022e940e48b4d0e321c845a881eb00561f2c5598dc702d606040f8831d0459227645585b50e4e2272455c8a326e62f1a357c0eb043100e601c86ae9147228c5ee48a98c6218b457948a38e421c8c38583690ee122860f285e09137113c25b84628f730d1c8e547a585fe0bc413c420b82f6082a060c00f017203022bbcc4f18aa0eb46284573801e165c044456d801e1e0c018454780163d0a285c30d264904f6188915881ef13f45b18eed026502c67de883a812710ec29c4037867610ec3168bd0801f003c46c80b1006e142c47a80930a221c8c0a48e4d0a56264c03ac43b260100de058800f02ce01d401b89128163003c46c813d016212dc47a800f094212e40b380f70a7221143c8890706764ccc1ab830d061e151c46640f7885e03dc2bb45479dea044c0618bef125d14ce77685728163003c03a81671836044c47a851d0162236448388df119a0cec2b6830d0a8e239c1ab84f9122104f648385250a661e9447a84c1027a237a3d2c00f11b2241c250833b0a4a14bc0b3852d16ae24043c3c4fb06261d6677785348a67003c03a88f502ce14b460d8b57022614ca3aac3410c6a423201bc0370f4a37022c4c5290ead15ce21d85368adb111407b413386224692007c161113631dc487857302ca23d4099896d0a6e20e47468e31001e00dc5b2890711ce2ee44638f2d01a615b2099c1330ae7003c0b288f509f613f427c816111562d9445a413382661d940b08c9e8267243c0b288f5012604cc0b084e911f515b6316907088030d0c2004565857a3b122a4c51f1771129625882f2881f0d049b2438b868e12921bbcca124f636ca0eac3451ce503960618218805f25e482a402181fe055200bc7651dd1003e0b288f5002e10bc0b0800f004213f40178839107638c43da80e52226246441b8bef0eca03fc499815505b6421a072c16511ea003c27e8017085e0584010927d005e20ec3da850f0ada15941bb831b02aa03fc5ae8bef094203940ea851f071611142ec893f01de30521c5c02109fa0c6c0aa80ff16ba128417988a283ab10bc0ea40e5864e005c0b280370eca3a247748f6d01c900be00b842f02ca0d7447a402189fa15cc2b2861b005e24bc01087b510764cac29b89a70a3e024c4d6402196fa4c5c4c380a1126d003e0b08017085e059447a80371142003c45480b1004222e404988b309924cac295883b1dd238cc3b28585116900860b288f502c2003c45484af1142005c217851f26c614e445a883f107a0c9c93e878d0f1622cc2e180210bf20e2a010c50f0e86199c374400f82c2228400b842f02ca23d4010800f1eda14749b188b524fa143c8f188b321be045c9958765221620e445c91ed115d100615e900486f30da46ba415d8eaa34e2099c037068e1d7464e801d868e1d6200bc90f003a14342b98565003a0de4207861b080205741d083f9006e0ddc07580e307c6005c0998d9a802f0ddc0ae83e30ada159400b800f038a066c2ed8787249e0702099c549026634fc3dc85891a7e01448e6807d08421e5c6518e8717691ee61bb8de718ce32ac5da8039009640022a4c3771b1600dc3dc8589005a15223dcc42119451526028807d0c6224845d6879482bb237c00e816511ea00dc2b68565016215240b0815d0bb2024c38487b90a263b9c4c647b9803a15240ae80b10ae615941bc840f0c360c9c3dc415d82ba38023dcc56d0aca3d242ec4549803a03ac200c37908221524209415d82ca110447a401d82ca23d400e85770ae6159430e8d9902ba17e401b8f2e82bb00742b6856502ba49f42ec401d8aca0ddc007890f08020f8c00e8d3f0116066a00ec5730aca187448787b9003a10044878d97121e00dc6cd86470ae6159430e890f06d2373a3dcc5730aca1874487815d1b3110062b985650c3a243c46084010f720574492870b1b9d1ee648788c108020ddc1f08b931a7e15cc2b2861d0eda0072200c37712fe0f8200ec00f003a430c70a80d108021ee464849258ae6159430e892491830584460492582ba3852460c4a1121e059447a853910761ed4473889b16fa2302487c165087623d2476c0e30471202e3c487308f73081c4924609860e18223d0c3ad078e31723c3cd571a7d1d566aa81c91ae915de219843712d5151e21988e689d30c8460743fb8a3e1d1a1c0c33f17a10bce4cf911283ab22e44a4851d1929014e632878718dd00de02988f5087600da07bc37911d9014e01b842f231e014c283838125ca3d82029c053098200dc21c880b006f03dc2bb8037231e014c0078379003a075428582f307f603442238fb285e714246e082f31d1107562bb803700a6128431288f503aa230464f837909d2144c8a441d580a603dc2bb803706f2075428a80c5082d075686188f5094214e441d8e33256503de2bb80f7006e463c029875503aa151c47a80930a1e1de2274c53910761ed42748b7d11cd13a62748c6883ab) (ReplayFast.packedGroup 6 0x5d40bb8bdb06112e760ba817706ce0c241b4817102e6453c96488ba9277009449d8e64930705c46a6493b864a0c840b9800d002a05c449d81c506ca05744648b9d01de039c04683d5003e003408b8ba702f6260c6614ba782e2326c69f4b9d927626761b2897382e605c40e3cd391882071c6aa493b927622ec192832100e6225c4648165173a267404584fd12e6041c2f484af20852e764648b838a0626868fc9140927705cc0b888bb06ca079a486c17302e207ac61f8c15121924ce0ba817706464bbc972830890cb185c19892ee8e97005400f812a8b4715d42b7875b0b461d5a37fc61925dd1aa671987b50632354233bc33b1205179e88f88a48b470d3431f416f82de058c44b84ed820e23220b7c163112e05940b788c911aa0c5c47e897f231a240c3da876712661fd48ac88ce89cb1414227846482df130c0b742278886155a0b7c76b0a12003400f816f0aae139434490f71e4d05be344876b0a1215d42b3873b213e111c30e4091975a232444b8107003e00345d6811719b2090400f800d175a045c49d86d702e605d40bb817109da0c2419a86ff0b4605140838317170632fc66089a1173a2e3c4bf813309961fcc3fa8e310fd61ed43ef874b0e9a054493c86a9044e179c10280910b1619dc432816e973b0d8c46a49a1866a26845c7836312cd2e3e18b9252934313f428189a10ed626aa2d1c6ff0b4622da37fc3471701168e79588ad097611a425d844f002a007c375846509b6168a276c2fd0dfe13b25c0c76702cd2dde29592449277003400f8149175a045c49d88c9003e00545bb812902e605c45d38b9d171e2e04144825717ca2f843758be69277007c5bb800d02922eb408b88a5226624ea5bbc2fb02e6005400f817716ed2eb60bb81710d2209ea5cfc1490e420ccc7324b85922e19c44964983922e041c44f497b8de2176a4adc97b1306256c5b5898896ef0ac493f82b296d322d47674aad886a41c2484c5ad1f1515ce0d58ec484cf052c0a6802310864452030cbb100c1019e10b8067086a2ad2033c433141d0186030843b03ee2da4033834506423994890826701d6038c076889d046601ac10bcd0d19a204d4628408984720224119406180ce099c1a2832106d601842b98217227d15ce8f1806180ce0d145b48e430642399489081f706d615cc71489090322010c04a806116ee3fac38480eb01da227455683e08aef10d4402406183ee15cc714819100ce2da41a291210086025446683211cca0dac03081650ede03ac076889d155a4bea030c06701c60d140fb8b691c8a390c03385731212059411991b500c201bc0768a771b7e15da2b9c067018e099c033821704fe16541a2861901c6395a033cb691c8a0d1472181f70642394c10c818f00ce243c06d91b480cf0c840fb83451eca019c06e857280cf3cb403381d496ef3dac43d81d484cf07dc5b48321068a099c848931906112ab6034806f0465099e1a281f7155a38a41908b6904ce2ec41844aad81da2da42fc80251c8a085c1a2832103ee0dac5bb855f0b1e038c1198aad170a458c23683e516fe2834381c545258a1c0c5c6c45d18b92e165bb858f17092ab60fb834506422ddc30a80e30466163c2af8b690bf200947228041224202541b582170c4a2ab45c2c0eb17d12ab62a984a122c611b41f18b7f182a2ab4557843f18d12dfe1bc91c91a712dde1a28b690bf200940fb83211eca010489080950bd6213407181a896df15ec49285a907bd2da6190830309c209ec1a2836b0e421c8c0b286910edd2d962828e91098213ac2324b5f8b66112475a45f783fe17da35ac6b50c724ca25aec4a70a692d5e405875a96a71b0c35f857a969b129c5af4b3786761eee84287bb02652bce18990a4841f0ccc28b8111041d15ce0fb8572956307dc74e85738466398c2b98218935b17e477549a786222d4c099499f8f6a38cc720499381fe4d424c6cdf30805261e295875692ff0cec4bec30d0a06494a4b8c7b51c664634724872e92db1d8c4b5c32d0e7d256629485090eb6202c3ae486f8ce221ba10ac213042a0c224a4d0110df23d7a4a3c6971d1d24fe96b8412926f181441a888111061f5c3c791e9227a4632405c5b11d1217ac40549338d722da2497c069073124962f585b30af524862938fac92331b447df86ca813317b404c83f6801f003c96d4913801e3d62488c00f25bd243e007913a920f003c9584901801e40ba47dc00f257123d600792668213003c08448e7801e47da418c00f1061237e0078edc8d1b003c34648d9801e3002466c00f202d231e0078fce9183003c83648b9801e301245ac00f1d9922ce0078ff6812b003c04a47ff801e1ffa3c1c00f0f05022600780888527003c14948af801e2fd2455c00f2205228e0078ea0913b003c857485f801e423a428c00f1e4921360078f1c902b003c77b480b801e3b922bdc00f0af5008e00780228f970c84630471985823b121b6c03f06d91b4e27d851f101506ee7e982b50375172607a8f948b43220c3c791128b3f1e448ac45818dfa480a17ec4e1173e2f8c12b8b84845b13845cd8b6f040e2f2a0c0c01f025105ae2d781dd22c500ae5d9802b109a2f7202bc4e1173500ae4518bc7113a228c5ee9373178e2efc01583c302d500ae5e384e117362e940e48bbf0e4a00ac17e8bbb00ae20542378f970da6))) (q (q (ReplayFast.packedGroup 6 0x1d9c26185a30eba15d42b7817302ea141489285568b470bb40b784c30ece14a42b78015175a3e442d186f901de112474c890c8b471d9c29485a288631d9c2184573857e15ca353c6670fea264c13f42b18a06428c158852382ee05c413d8fa304f10ac6194893082d305a40b7856f02e6005400f857902ee148c36a82c1175a0bb409582b08b070cec18885030b05179619d85e48a4705a40b78523112e0c44474867712060d5c3f98e3116da233a2f2c31102ee05c4281894b200e269a2c1c94b20de269a291c17305821d2a0b4c897062205a43bf890306761b2c44a89a51322148c4bf81331806252c3f985831c621d3485a85e50d561a9c3f6474b8e960ada365c90306761b2c3dd89948d97240c19d85790ade1b2c188817302ee05c42818b371296269c333867101fe250c14082ed25111dfe44b8903067604cc3f98e310efe421482f894e8eff26445b689528a9b2ebc1ad439d9d024c72144cd09051236da0c0c7b52225003e007854d0cce06040b1839d059a0b1c34488f1126a1fac48b83570fea38cc437877f12a90e760c0816311e20e7404881810a9a159c2bc869b001e0ccc1698b9f066a0d2c46a89170cce0d5c3fd881f11ee240c4a8851f01fe236c60f88e292a30d5c3fb878b02e605c42588c2b24ca1ba246dc4f91acd0e7604888d5001e15340c082bf02c6199c1ce92bb11e21fac1ab87f51c6623f4437c4fb22890e7634b854c83030e7447b81810d1215320c0c54d001e06042b38579057e0b1c34d41818122003c2a68667073a21bc4ec8181059a22c44d288db12a5252e8ce8356830302442a685670af2060434d486f92c2247c4538963059a0b1c18d8503127a252c2f48107048239ea1cec54d0cce003c04885670af21b5c1ce869b057e21ba46dd19d22b121be43788d4919312c4880486f91fa225c467919d139903de25880f689cb12b435286e2873b003c048856f001a005400f84e510de0afc0b38117112e23244748107095a332c2a884c1199233141ce88db0746331a437c54d001e1b5c048886e89cb153404881670d2e003400f811709c924b663d8d2d026a33aa437c69705a51fae19b88ce8a9b24d445e87eb11ee003c048854d02c623c44378779173e0ccc496895105a521be47b84b1172a23f427d93331206253447b817305a623241a58ef910de1a74944454d82ce225c2a6835b0fea1fdc3da878b16fa238c22385050ade005400f896f025623a42568b37120614a42ab84c111b60e746ce8d091b260eb423c86e692df149c25b85568a9b15342aa855312de26763fa835a92df1ed47198b7d11c625bc47e9141231a212c2fc80ff014242824b7c30f0ec6389c48144e5896e13924a8c34b0eed2536195892c9277463449bc0ff1c6d24d604888d4925b05dc0b881130501249e40f86e08fd7024446a800f058e233c3bfc00f059a245c163816f11e202440b3801f002a04a40b9833722b21fcc3fa8e311c66232445e8241124e230c3f5812311d21dfc5bb89028eff090419b871d260a1dfc1448ba0924f249c84389028fd707c45c58b870fd5249e1a68b9f0b0a23f248bc30d061e245a485c51f0e99229626f8efa90e71b8c439835a913f32f464082071999003e00786cda59249442b78567124d179e28b8c12801f49442eb8d7f0dfa1bc49648015003e03bc073800f025249446bf86f10bae1bf496480ef02e605dc0b882b3260605bc6b88439087625ba007c09102e600340ba801502ee05c400d82b710d2252c48d894d0bce003c13d9303114a0cb41198955126a07c449b45e782de25442208d70830305bc0b340d1863a4db2048c0d10686227c0c082ed0596179c0b08090830303441a389030af203441a383430ade1b342f3889f068a060416488bb12161a8447b490b82e635840d188c2830315e40688347068615bc36685e702e60604434cd7d19ea0a246aa4181802a06022f3c89f01a20d0c176817702e221a448582c904f609e434b80ff0cce255408985e690d30bb40b9817702e221a4165827b02ba1bf46bf486985da05dc0b8892d10d20d7c13d492d82e235341b08d3890d30d0c4a98579068e15bc36681c512ae05cc00a801f02e224b40e48363232235fc6db8dad0d3e21a4094894f07aa0f7424d492d82e6358c1b08d54924f022c2ec489f81a20d1446188bd113e23241a188cf124e22ec00f801502520d0c467834702e60d7c6aa856f24a233d46bd82891afa1bb491f492782e605c40d1817b1a6d227e493889f11f924ae3128376913f24ac44f871b01a20d141a18347066a22f44648903119e230c28f82410c6a1d344458bd90efd24ae1b180d0913f227c0b788f0924f49f444fc89f0af203441a383430ade1b3447b866705da48f41a3834306c2240c46786a11af9227e47e84f391ee19c446440d181a22f741b48bb301a10d962b785670bb50c960b98171178e2e6c0e48ba481a305d40bb8325064e0c2401285f9173e003400d801500620344279914725b90c96192899d02ea00540bb836517390c964ce8ba712760c92354c74d0c9214da192c92d064a227c2818321122e05c41b38b85125605bc49386a9180d2e1619085670af21b5c5c2869b06ce379249dc99d12762e9e0ba801502ee2e768a6830892770d9c4ce893b01d632240b882071a9926765ce83652592267445d4b9d973a) (ReplayFast.packedGroup 6 0x25ea01cc01f001e07142b78091064600e49779151064900e600f83610bc9007e00f8b870aba003a01ac00d02ea005400d8723069a23ea00fc00f038a15bc2b3817302ea05c401a80391afe007c16c82d704d62f6c5ee867523220a5c13285df07ba0f5414d849a803f35fc01c8035001e003400f867504ae1c1438781170a22418201cc035001e07142b7856702e605d400a801f0af205c474c8d7f05620b6416b812b04e609ac1428bdb1a9a358c33a91911b2636d468489190b4e177c6db83a107ba362423c80391b4d0ac66bf856f002a3a640078675006a003c0e2856f0ace05cc0b887050df21c3c2ee8d4d1ac60ac46c98db51b6e369c1d085a7050a11c401c8d888563003c0e282d104af09cc12986d7001e07140b9801502e235346b1867523224d4c6da858b0e1e3e041ea8db71b4e0e844318d92834f04dc67a4177826e04ec61b4035801e07140b9800d002a05c46678d4d0cea35fc8c8803502ee1b5c38286f91b6a36dc12b858b0cb619ec4338ebd011a0e8439c8d8882ef003c0b98171232235fc33a8d631a9a07142b78567002a007c2ef83a107ba0f546c48da71b26408402d85a710023c2c7c7838d1eae34242378f711b6d003e15888bb001e05d40bb855b09da0c8c97785f9004a1bbc0d383630daa1dba0d3c4ed11762e1c0b9817117ba17941af81a689db13b415881668ab713b41588167117605cc0b88b87059e069a276c8bb001e05d40b880e48563058c45d800f0ab60cc497786450e6a226c2ad86450ec605c445d817302ea003c198821910ca03ac0f585bd056205940bb92ef0bf2009436a83350142257c27686a712b519162ad82b11176003c0b881750662086407186cd02ca05dc97785f9004a1b5441b85750ade0b4c5ab83490c8a19dc6d9455b9176003c49e86ff0ab6059444b455b9176003c194855a8dff15d42b3832f019e1bfa49ec8bb001e05d40b88b871ca60864197889782d224f444b495f92ce25844c8895e927b258c0b78ab112792e2e77c82d6970f05d40b88f7b01212e16302843b09f638d25bbc2b102d12bce27f8af296d715d42b7863e96af1c8c1a58e64956348644b049d986523efa4d5c44f096e12624d3c18917bd26564738994934b011423449958a22228c8d049938a261d0a4c8c69f210a12b482e4989831e243a4c1c1ed007e07a2155cd690e6a35aa152c2ab054a0c22389c6910e2525fe333911a92df0ccc97e49598a9e0f5c73b4957863a4adc39849558296227498c4953894e254621d82f2929f140c4a5cc8f1c45251e301913892870d2439287231d3a1c9c0fb82331cda213249dc34903ee08cc0da8721066224ec44e814b245924ee1988721069207dc98c8ec9156124e629586b70ec20d343ad493799a604d46294935819e405430b8e5f203a087210ac4e1042924ce287894688bb0ecc22e417f877205fa498c2f7245d24ae2708fe6924314144b7491b896e248248bc32323fd15961a185649137141444d45c980821722486c2c117f1240e28993228c1316449b4430785f20c1a04cc40b01310db62c9836c85eb0bd430448fd8c1e38f212ac31504a90a561a4829491ef0cf478f42878e3a0a1a106c339041923c618a927691d313848c048e3863a44aa45cc2c11171236e12491a290d7163c435426989c209a2460c2c51c590c1e18388c0919f14ac76a85f716a5230e2958b530eb522f629588b7864e0d1c458c76516ae005a456c76100b9229e1a387690475225627d8a168fdb1de477c47eb88a611923ddc17325111dfe3b189588e970cc430b90688ddf05d40bb8723068e0c2236ac72124dd1b2e1a683088d57038c10c40e5865e03922adc5750ace05d40b882190ab64bba353c50121151a6e3188db28cef05cc495862d127119d60b989831ac607246d6466d8ade159c7cf45e5926602422c1c24124f115760b9817101d64642291c27305a513ce77d800d003e2d9408b869709bd13b645388b1116e2dac45642b1a17a05ba136c3110a020552110c6750cda15720b4c169096e05a444b822111fa0ac4136817302ee05c42c1852309da0bb415986c7120513b60b884ed0b46246a276c311066e4564353894a84db09b434d42b184da05a42b3800d003e15e427988fd044213b444b426d844205a444b816f175a0bb4136831105621d9c35542b184761aaa136c89702d208840b78bad05da0ca4136816f0ece19dc158426d82de149c0b8823b0b06179428384470aad0886110816904da05bc160816f0a4e0054282844f0d224684751849884db05a42b3800d003e15e4279889702d223f43658339066a003400a86770e4609b4732826711851b2e188835712961fd433387b512751a8e3338936844305a444b83110d4605bc16086b70dde0884355ce27135517964c4898512610886281817502e217944ab85a3066e24c4579908b065217e411045e58bca09ac71b46a391fa05a444b8567001a007c2bc84f3062205dc0b886ab0d8e09b43f5835712961fd433387b50d460a02355c9030bca09b6135826d1c6d1a6e0b48567001a007c2bc84f38d36045c71b42b182e2160c15844ed8652148a0b4c89711fa05a43558503062213b444284f30e5d13b63de84ed23191aae0ba81710d96212c0508e510d551b2e3de8885228217e40ba81711c521aae45e85a3a56e20d20b4c1690a52)) (q (ReplayFast.packedGroup 6 0x1cfa19ac45520c50b7e19a82df11e50dee197837a86e307ec0fc904685cf0b9c3f942df85be2262065c43b06e102ee05d80cb001d13ce3a884f28aef16442c7896e85bf22ec16f88a50aee23fc19988ad0d123bac2fc84af094e25dc4cc91c11316147446c4577914a22ec45c857691b30dbc1b984f9087e26345c848b9a4fa22e246ac445119f137c208457782c215dc4b248cb896223e2461c60512ad22fe25388ea917722ec27d871b05be0dd41b9843b0962129c48288f911d646ac45388cb11ae147429b8839108a1f4c3c882e526410dc6711882306e122f645388f89177058445cc57711ad0b9e71891ea85bf0b7c410851f0c5a10ec17348b5861a22d216fc33505be23ca458c11312650b7e16f88a5916223e2173c2e7114922c644c8161116122de4b7840901e122c644b88d685c314744d142df91320b84458890505be23ac45388d685bf23fc41084fb0a3a0b7a1b8c37106e6147421148b192821d8448248a586e20dcc21d842285cf208c29c42e1914a226216fc37506e614d4173883905c20b7c3e94577887615da1cec4fb073a20ca452c82102c2146c46b88a5018a030c47288bf09f20c3c17348a58a363bd4465830d05ce13ec47f8333114a4c843fd881f166122be30b8fee914b0cec48288ad11f2225e21d881485cf0dd41b9875905ca0b9c7ec45df8a1e177a410c33511e51c1e383870d0e7d1ffe16087fe866b0cd445746a3a2f2176226cce330f6a46343518846866b0cd426c88dc866b0dbc21c8821112e15546f784b30669225e19a8439104212cc1b78dfc904315442a98820904b149c4d5482186de37da19ac33511f1201634b8e5e866b130c19a850510ce201219ac4470669201648284d911ba10e42bbc52506e20dcc4124335866a2392202c501171d0f2e333896e866b0cd40b18898866b136420283350a0213641b78371100a23fc48288dd06762e3c46590bd11f2170c25983cb02650cd619a84d9080b10f446e4335862214041b78373100a1014176833511fe14243b18e890aee0d62202c8050a020dbc1b988ff09da225c19888a51042101405588be914b0c443c887bd16fa456448e480586de0dcc4024897803e22fc40ccf6916f90f2e3fc8819079515de3fa85f9112d13662bb8449115e0d440b18899120a0c4419d84d911f22cdc09988eb0fea1ed428289210ee222c4472850104da2e3c07f88a5119513664578577120a058c44c83110982112426c88ff0a121dac2ab8519116b18b471244d9915e15dc482816311320514281852509b115de2248163098222641bf88ff06de0dcc3d688e50c0615da458d10b238203fc39a920102a11eb63d68667182e137c2fc8f071df517d621a85f4915f059446b48ab8cce1cc42fc8c16914b1a5c71b48a3866613b244ec5f912dd225e40d8402904b47ac3168824844f141c11348058c06201226cc71b06ea0dcc26c879125cd219e29487670aad21961908f2090c70244802485f842209a2418c6850029205625893009017478c34b900e900320046ff83a91c1920061e083b51bd91ffe1228bfa8f770c7c74b47ad8a1a447c42380ff110645bc7a9477f8c16005239cc06303ca0f547c042238e0a16ac1518609044648fc16986ff8a1e15ea377c349058643aa2f2c347064e144c2f246cd88ea11c468546a9808a489a346c7fb103e1fcc718833b0a3e13ec3548bcc8cf71eb444046778ece162233ac60315e519b66858d1708e2343a330c5ab0de21762006c00d1329196e006893a8c8b00344aa45e5801a22c22efc00d116d15ee00688bc8af300344614575801a233a2b7c00d16d1159e00689248abb00345a9455b801a2dba279c00d101513b6006877e818300340604365801a24421a7c00d120d0c9600686608563003447a4109801a042214bc00d11cd09ae006883084af003446f4175801a1a320b9c00d11b105c600688b882df003445a4169801a1ffa048c00d115d00e600688aa806b00344514023801a227200fc00d10bd006e0068814802b00342bd400f80460036048801f001e0714336803502c6003c04881c5007200d40b782d9003605d40b48015001a05c40b98c3f011a112400f855301d600c47df877123c6024401c801f02de003c0e282d902ea006c00a80311f7e1dc413585750ace13cc30e41698122003c0e2803902de0b642ba856706560ca419681690c36247c4b1860504ad05be00d8091058205ba01ac0910072059c00a800f02e205cc61f809101d600c40778035003600e400f817501ca0a5c3bc877706662d5a14bc0910072007c2ba85670e1a1c0414b877512de229430e4297803e024437a801b0aea15bc1a587bb0a5618fc3af426b82ea05c47284035801e05c40b98c3f003605d41a48eb68037007c048800f038a00e416b870105a2006c3858035052e0d3c3b3894d02cd095e007817302e236a46a281c91ab9006e007801f0122071401c82d70e160c94168800d02ea005400d88fb04d6095a14bc173046e003c0b9817101ce30fa01acb6b006a495a135cb7702cd00d600f8091001e071401c82d705a200d45c04257812200e446a409182e6003c0b8815d003e095c3848091038a003400a89731ae634e46aa8d7d011a0f541d08d6d1ade408402d8f551ead095e0b9800f02e205740e28364812305cc007817102ba007c0e2856f0ace) (q (ReplayFast.packedGroup 6 0xce440a89fb257a13e427e8a83137a12c4458850b149527ee27c84fd09f62d0459f89fb18c222c41868b0e902b103c12f823b102a2a6212fc25f09f229a212fc23b21f614dc41c8e3120ce29ca11dc25f193628e411d92bd150a0c4c62f423b902a08ec5414c9d8a3a4db211dc76104760bb44564c9b84be153627c854c992b180c5e64c9183f207ec1fb4c81902a38745304b2b94e229bc995883b1c6617fc6408ab084bf097c47dcb2b0a3a29a447d8a7099032ffc4dc4ae58652435c572893a91f714dc41d8e331036180c2ff88fb0e3e26e45238bfb81423bd212fc25f14690f2e34e86c30d7e1b8c30083ca84bf097c534851d09f214dc41f878d16c330b4510425f94d214ac12f90cf0c4a0d2c3638b610662147427c8537107220f474687af17f6145c061815f01fe31de28e8a6f07da12c4211813f070a04648864bfb8a3a14dc41d87b517f6312e4dc85e9148d2fee41f878d0c4a0cc42e08a6f1cba282a2e0c2bf030a3b140d88bfa84bf29a428e84f90a6e20e452b8e8d07da18c42118385066214ac7e485170186057c12f8a6f0d6e1d847d684611729097e06183310a2e057c07f851d09f214dc41c8e8d07da18c4211883d0f5e20fc3c6883b0fbe080c25881430caa194c2e085c30b8a17e46258a0b12de44a4333825f148d2b960c282d6940328045728985167d319e194893a98c312c49564c5f8a3a231262ec30f22b130b63188c2c98ab14e418f9273107530b63038652984b0c3c7874c1d896200be28f802e9837067c02280430bcd304e25c8f4e981f18b41c0493b9c6624ea602c5ad0929300601f803d0f4a45aa5fec31f26d907360e68d4c927741fc49d4bfb849e18fa5a9c0150c022d4a5e1d015019e2f0a4b9c9731a312fe642882188e2f17ac8b042818b2a0a0217ac2f506463c6c1b545e3868e15e2127c1fb21b103360fb80cd03ee178c0d68257049e1c5a4d6c52b0ea2127a0c3c00b030e26b239bc7370c1a411a5fbc26904312fd6363856489471c8c25143fb8d3a18941fd4b5b889e2d6a5f7c58f2435121e26d848697cf4afc7fa83e697cb0fd404f4bdf9ec62f7a5f1c52b219d2f860fc809e97bf2d4c31f41c38386125a5eec3d117b92d667a88b5897bb0f4c97b4bdb843e2eec30c4b5996b22d5e0f68b5703cd213e295884f1d264a8a5ecd229043d07266b18dad039235325ebcddd18b6072c6b24bd383ee0c8c8418e7c8f87157c7e6414b82961f0a5e5d04104392f260c290651ca52f1e6728c71026a3492502ca19081e28125e1c2190cb22eee10f859704312ee648f89a495db13ec27c8aec976b0904083825c975b00f43114ba787920ef462f4277a37e09dc74d4ba5889e12ec7e54ba18a56183430988cd0aba3b525cfc55d130d2e760868e9a96df1d445b74b9b8d3246fa5c3c44f092a01b47a74b8586760cdc5324b81934a3ce25bbc51306c92dbe47e855c884b14741f6843308492dae12b857496d347047d191d096c314ac3b090d096af164c2ec47178e2e02f40074b5383f6087a365c72303ee1b2a128c55f0ac615841288f00966f14ac227849500da14442328fa70216433c0944b31919a0252579d14b0eb92ac65238a71106629ba4f9c127024a003a4d6c2510ad607024d5c62d1559269630a860f00291c5e4d2800e8e231c441398716935313848b84801a1f205fc72a8de68b97172c2e8801480a7200402949a590a23bf24d1c2c703cd266612586d491ef1a8447b428b83460a2a0ded093037a1ee24cac4fb0a3a18c4298932d1cb926361c883e09317086410e858f207d25de0c28e53043a1cd48324973826a33624b3c4b115152596333858292c7110c26083e092c30cc402e495f82d24ca24adc24b001d255e4118aac92ab26b4329437588a60dd24a6c6311e69250627e84f913e51806309860d00290f664ac83d88b83170430086568fdf158c7c242878c5e07c414388788f031e043f7493d89f614dc74090be92771ed471749338886130460b4925a1ae1fd248fc7251d91088619d8a8e8197032c110466b819619aa002c0cb00091e1606587848ef7032c3bd47ef81961fba404c0cb10111e060658780923b0ce451d49198356248c07381ec92233a641f146338b861b9a269ce330e36135c78684d304a9169631987470b4a108a483c31d17092416740932a91ff0b245f448fb86324db2455c8ab0e5d23e61228b7291eb171432b48f388024c342b248eb906a38ec8d848e796c235ea472c33109d92376220917291af3e8c13d48cb8c6a38923c4c7891065231619c8ef0917f0b2c03048bd89421eb2410c63525f11b8621d93628d1b065c82589a486eb042c74d43738d1a4b9a1b7cca917210b7e0bc8260819720841b788bf06de208446588dd120a14ac35b88dd120a0b7c41084fd019618943188ed511890dbe16f882109fa1b841b792ff11ad0dbe473836f104222fc25888bc86df208416f84fd06ea0dcc1b788ff0e36051428e8fd886df0b7c41084fd028a0dd41b988e511ce0dbc2ef85191fb1239e46e890491cb2374410927d11ca12c44d448e58a1e20842bd88be91bf1b1c200436f86de1d945fe48dd90420b7c27e837506e6443c60348d98d22470245dc50f00361cea45cc6910c41229615e80609133093412b45878a1e1cfc39d82ef0c22182c0b7856f0b0e095a22ac3270eca) (ReplayFast.packedGroup 6 0xfee1a681f717423fc471480bf03222cc21aeca711082288200bc161002d0bce9058a0881a3181c47a4017802e229c068802f05e649f454d42f385e6060628f927d03010b863da82e08303255c5c888bf1076060452942f3a4fa271200bc0d1005e005c4e189c505e61bfc4e342f3896210fc27c851f183a14c44db8839107e38c4746878d05e6196c4d8860711ea26bc0d582c3124608dc1fd8fae85e7034c4d54017868a13e43a3801705e60d74258843f265620ec41e87b50f1630b45be82e10a561d941c5875b05921a7484a8a0286bb147450042f3952e28b421f8b0f16f9005e3a38345064607dc179872106ba12c421f932b107a1e2c00b897917690d7637f8a9885e707dc191874709f22a6c1ae8a970a5610fc71182f3107620fc41e8061059238cc3c6878b1952171486d85a125552c3e3da883b26551d1e27c851f161e1d1c6078a01096244041b78a1e981f1c8428f834509f20c8c0fb8c0f096244045bc89791489303e27c8a61087e303a3a3c4f914c61d1c54b4b0f8a3e13e40c98957140212c429a8839107620f471887b50f162df417082bd161e15cc62ac69d1ccd2c3e12284b11406171437486670a1e46a2500c36f1455255e1b78a2c83270d1427c832303ee2294500865b01a6037432286d5123e08fc1258023032608640db817903aa189458784b112ae14d2587d26314a128065298b79152d25e60308907a242464c2fc8613004a392c7b2802301ba022200bc3450a561d9400b875b0c721a7435f8b0e8b431a743338ed5066a189412b864f03224832170c5e916fa2872068c0d1005e229c17089c70a3e10fc9b69363193e22fc4d842e1914e1ca44c282e1145e147c21f8c9b0f750b864538729117e2ff428f8ccd0b422952068c02f01a2241c258897914020b844d84a01896210fc62a49798e460d141918c9d1076206c719888721c226d430180610e3e02847254907920e270c4c28a2a81a314bc394876f005e13e406884b112f220ec7198a01217e17fc4d84a019c6643841918887138e26d488084e9136d03464838a010a3e2ff406889d6993b12c44bcc43f0a71241e28e8323172220ec44389c2909f18c44834747887e30722e0c51f12f21d1a099d27d13f100be0178a390b8200bc099884f09ee2a1c2bd92bc909f17040178133109e229c543484f826600bc42785c1005e04cc54286ff150d213e541843b0962388c44e883b144a38cc8708a4b132a283c0c290d7109d17060178a39193a00bc099863509f6170264ec02f1472419c448881f087614e42588a828c6b0d0431a8c6988762f4211dc62f04752fd65bc89bc967f0c840b082bd048a2dcc4de484f82c226f22e0d27d150910de31a843717a100be21f802e86bb12c454b402f826605840178b3f148226cc18f8c9c805f04cc0b08133005e229c59f84f906ba13e441d8e33081e332a017c13302c22cfc01784b1152e270c301851d0f7500be2e08cab167e04cc28e802f0a7220ec7198ceb06420d1c295883f0f1a20e4746844f0972213c5fa8aed07da18c45568a2d084635641c284950d861d446608bde97eb180c411c63118d100be297876f005d170659f813317ea14ac5f186c70c4a208c0b085c0904712842278495070a14741f68b911046108a2e0c133167e14e441d8e3319d62f8c36385c1080133ae1798c9f18152fd627c852f0ede0584017840f19d517062e08bf499d712c454c4cd9895e28da669c4af14f933465b989c6999b2a6c92a8a54998303b46ce4c9f863e327a655ccc119563672017c539107638cc27c802f1997271c2ff8a9a998f01ac0944bc3978630b2662c4b1095e29e2660c13319560da46b84bf5868e0af45fa9005197f16d488b4cab8a5e112a654ca170bfe26ba2f9c0f100e2008a0cac699022a06522e0c2c906420d1c2e0812717ea09140d8863f0be63efc0a691f10061327e18c89b485e7294c17989c49937180c3038a2c992b26cc1798a3098bf09ec2fc80250429064e0118601043e08740fd8851032600525dac9c705e629525c4c115001d070e0e18494967f2ed459f81330a5e10ec2258b890c823b9c1b4862d1ba12e265da8b3f0a5e112c099843b0c822e2470b863114852e2652183690c622e22616ca2f16fa271a017c40f147e26cc01784a5146613a45184bc389f2147c2078a1b06de26ca5dac43f026649f459f8bb50c822d046d94bb5967e04cc5e184b106d22ed25e1ca3f09f2103c54c4bb59682190425c8dd4971319046bc4b7f8a3a2e425a0c6310c5a290a59fc6ff02652c3e3b28601220a4cda576c435185927ee1978bc2830f001c0c348d58a1a2352405c32d101526a61b48b7e933f0c5c5da427584ea26a244ec51d0dc121961a1886490b70c3c7134573869215ca2adc31f133d0bee2f5855a84cf0bec13340f7950626f407b8a8690430ce451c4815867228fa285c3390676290a12fc4b10eb108ee258908c826710ec11d825f0a1604cc5768a43266a2902099c50b04be08ec51c8a4309f20cec28f8537108a1e449908a31026622c44d941338266290a285ca3504bf08ec285825f102a4af441084f909fa132c4de868910b625ba410c4f9150d205612f8821102a097c11d833915363254543481584be08ec285840f150e14745c48631118a20fc18683110f1a29544e386530d162272285c23b04be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47421f851b07da18c472e8aad0846035423c83870dc6199c4b785f90e3e009c2bb90189563146c2538535107638cc55844338302001427c87ff15ce26ac2194ae78a36129c29a883b0f6a312a219c43309f2146c253853510761ed456e83231c6633ac3b2838b0ce616842e28da71b3a3ff46d64add938617a452847ff8ffe2dfa4f4cc9d151526ae1918e6a8fff20ec3da8a4d222626fa110c9e90bd22c020c9c83d0f1620fc3c685c51cba450c9554181830226ac0c984f9000a08843ff8a8f0a36129c29a88450f2228bc62e8a648fff2ffc5c284f90ffe146c2538759061a29523ffc7ff162908860c089ab032613e40028ae7163a2bfc27c8add26260c3c110825f13da2d1a58ec005032626ac27c8aff162a08843ffd3130ffd2b9e27c8ae715ff146c25392ff0a692bee285932095cf030c98982210ffe3bd458a410981860afc0c28e530f4a07e4084807f035e42b23ffc7ff264118663da8618940b129c3aa49ab832613e401b47ff8ff6207c5c8468b8d161ffa414c6ad1051256620085650a8e01ac79891c68a6306dc0ea41938302064c174c16114e50b968bf88388327064c002851f09f210fc53584a70a6220e441d8e311d1a0b92105c31502f6082c10480a105d226aa3d4c1b500fe079a0c9c161030314bc0c0819302cd1c760c28bc917da09fa0c9c005138e064c09684f926262a3c2538535107638cc6658a6502461c743b68d088e3b299409186cf15321a9469a840f86d2345a0c9c4f926262a3c253853510761ed42f48b7d1c66103c11285ff15ce30b49278192881f13e49898a8f094e14d441d87b5087e2f0c54784f9087e4c4c2538535107638cc5da8ccb057a0914274924f15320dbc502869703e90dbe2e28d711ae625646ba4181800a14bc0b3818109f2147c2538535107620e47468e31087e0b920c0c9bf0a3e13e41b78b3f096210fc5c8840f107638cc51d85ff03010dbe28f84f90e3a2e441b7883b144e1ed44528afe8e3b13e421f840f14750b9638e83ed0c5a399c843842308ee0b943d44ae7963a2bec4528ae6967f13e459f8729137e297421f840f220228ec0c0c18115152cfe27c8535107638cc4df85ff15192cae2ff8a6295ff17a4526493d9f760ada464c08101e10b86170883a861749f40b3402f94d62a340178a4c826729bc54b8a51005f0af46334005927a0c2c01780051f42113c28884bb02ea118a002c005150e001409988c910b6289249cc43b21712326017830b127a232449c8fa10c6e1092464c02f061604cc00288c914022bfc1868005061624f48d58a4a95ff269c1ab87f31c622a1c9058a5a919307dc061832f043e17e446489a7179a2a12564c4611bb1269e19b8a5a927b04cc0028897150523260a480a709c239144d3413382660014534414b8296045a3a2c5e915fd03de07b8a68861704cc7e442db8eda0c2a099c00505b6229c543816105b604cc002843b1c4618b441d83810f6a296c4e6924f1279177e740858485b7058421d82db005e001454389bd15064cac295851d107623ec19087450bbe2a123a2ce33106a221c51244a5944a0c6c56442db887600140b0851f05b626f447d84fd09d2232216dc7450a5e1dbc25289bd15064cac27e862d107623245e887b505b62b260aa80ff0d2e1882464ca831192296a4e6c9bd0bd2292a252ca83137a1294525493d90762cfc54248fb94962fd45414841a4162b220c5c18b03dd1e9e3da8c068c3320ec5bf44038a3e0cec12f43cb859247fa088c1ab124608dc0ff8faf0d9218ea00bc3491e4100165bf80050222210401788450f220f2c2018fa1127210fc31b84250a3a005a212c32f0186398c0548618880721143c888391c622e1499091ab23d629521e5c8450f220014088843f190102a619781f701862eea053c1f701c9005e00b89cd25c2456200bca1f127a298a002cb7f000a044400b8a57005e20e4718843f014e24e447d40a7a41629ca002c02f002e21040888005193a29ba002ca57107638cc595843f14de20e4718905514e620f43c587af107e1e3440d8e8d0962234c27c822507da0f2c510860711ea100c38f80a1014e02a42f380ff027e050c08f811b0ef600143ca87a700fa03641d48424879714ac53784b101860f2c2f38ed501fe189463b411196fe4bfc08849aba4ba179a0b8c34902920cbc0fb80c301ca398c4bc89ab0429044641d8e331082052400b802f022205c45388517089e187625d868908c505c685f8c0b14420c640b88a46822300bc00b8841087e20fc3c6883b1c66206c41c8e3114de2cac5008a210c0e1c7c47a80a11416179c08885730d3a1b1c7338a72822303fc5058a6f096220f43d7852f028601cc08845778ef61e52088c1ab06920444607929103d615dc7bf861d03fe08d2607d0c312de1ddc340869304ae2f8a595c43f09f229c459590bf14412e86088810b1663036c06e800e961f03740d68236940f269c500c349029207dc32d86d5135703244adc0db01ba256a4d3c32f03ee030c06480e51cc62eec84086190bd649624bcc34902920cbc0fb80c31cb6247c5dd80889083005c7e4474786260c444e243fb869a14ac87286370af21d6c35f86390e4207dc19883fb0c02269c8fa45a1942a26bc2528a0687f70cc41a681f722420fec2718025263217e405f8e290e8602540c8868304ad) (ReplayFast.packedGroup 6 0x15360c28e5317923e8c3d243d787ae0e5a26bc491046d1336280860701562df48268406894b05bc3af43ff8ca20ffc72e447d8662184c2c8874288f737c470783bf18e50f5e49783d6887f07dc1a4899888074bac2a28b8c87af16cc7a8823686e70fa42d683e08617084c3d2428197960bfc14042a98ece41aa147c6b70ced097e15488b282830f5c2f4407581620a3c0a0825f039601d4017800514fe129c28d91b3087e296c5348ef501862a0c352830b099a11ec512882b061e167a185c3370eb20c3c5124291899a1e4a12fcfc903970a3c0a081d30161050603a802f000a050453f851b094e29a44d38787150905060a0828f1d4a02c20a0c075005e00140a08a7f257a072a0a0c1610281072e28d8a85150629a418989a704bd05064fc8005005e01d453f835d107a1e2c3d7883b1c661ed441c88270fce129c28d843f14b6238454289bd15060c7c8c6872f22821a9408286690cde0a4423e92ab0282169c02d83b5039601f43cb85fb10110a3e1b98075016200bc002812d06160ccc28b8161051e1d8453f84a7087e34b43838d18851f00bc03a800514fe292c53489a72642296c54187f304821f9c147430b800a00bc297830b14fe146c47d437386e601d4002802f14fe292c0b08a69134e100a21fc12314b5100e253851b061a4af43ac42e589f6135a03ac02f000a0b9453f84a700ea29a2172c161080614bc172816701621d9427442e5805e26f427e802f000a0b9427e894b1611100e7e489f9000a00bc53f8373137a091415e832106ba20ec0178b7315090dce4fc8005005e29fc172c35d10761ed44e640b1805e2a1c058802f000a0b9207bc4a70a3e0cfc356854d099a25a2058c0f706e602c40178a6901a200bc525851f116902c62d0840306e603dc017843f0d1603fc25289bd06ba02c4534443f894a26f453489151495100e1b980f7005e00142978777106e100c27e89e713ee2f144ed440386ba100c741843e8b430dcc0178005164e250401b45778a1e1a5c8d44373805e00141b982e594fe00bc253851f05ca13342a68a5a85cb0d741728a5a86e7058407b802f0aee0dcc252c4fd13790dce4de835d107220ec71887b50a92273451c88a5094903de01780f7150a05841b98a6881ef27e40178577137a0d745428839107638c43da8e3316da15244e6883514b628e451288a5065210cc07b4577805e001453f454d96da048c41444038806129c1ae898f108a1a7c3c892371619100e5848b39061a100a27cc4b10f1113960fe800e887f1d144f34433858223e21ebc107235d0e2e191924c830f09040c3436f8246295a017c54d005d0d7628d8b5c867b0afc8c2428b894214e2105c339264106068a5863f0b6a1592099c2bd1fa9034612281131dea1dcc15f880a805f04cc068802f1f92001453584a709f2146c29a883b103628843038bfb0e3d04ce0c080d1005e082c0e98161026508863b48c78826713e4253851b0a6a20ec719813317fa255a105c02f000a058428e8b9110761ed44df8b7d144d03460c0802f01a20584110828b05aa10ec10542d5866622b2105c4f90a36129c29a883b103620fc3c6883d0f5e0b541a6851706661f7c3ea8a6f1442291c303820b0e3e282c05085e701fe2e8483d813f14ae04640d58923046e0bfc27982ba85c303fc60c42d596c228d2145c221005e03440b0851b094e10ec1ae422181a205840028a6a81a314bc0b3802f03020014110927d0ffe13e4253851b0a6a20f43c5883b0f6a03442198add09ca199c287845481a31ffc28d84f9094e14d41938765051620fc3c6883b0f6a19cc4d8843f15ba03442d0428b89f2129c28d82e10a6908860028ab10ffd04ce4d890bf138900be0998bff005d061e19e828a805f00bc0998fc902c206040e98005025a13e40c384a70a3614d441d8e330442048c684818709f2129c28d8535107638cc1108123000a04b47554221965626da0c3c181000a061c0e9c765106d061e4df8a8d087e17fc441878f103e4634995853901fe2a2c2509110826700bc0028133044229ac27c851b094e14d441e87af107638cc0618a570246291c4698e3f0bcd04ce01782d502c204cc27c851b094e14d441d87b503ee0c8c0c08005025a2ac43b2838b087e10cc0918b971a521b2c07680e91cfa08640d4818703a64202099c00502650b560b0802f09f200140c08133094e146c29a883d0f161ebc41d87b510721f9c19183470a5e0dbc3b2838b025a10fc64a843302460cf469681411a5201cc93e812d0866048c5cb82d515ba1394352828f0cce0a4411f84c907ae1cf40d0821503d510ce4db85e914890dbe0028ab1026705843ff402f88662ffc7e48161086600bc27c84a70a3614d441d8e33057a09140c08005135613a41c581331386271421f860306de1cac89189ae826713e4253851b0a6a20ec71987b5048a0ca41298005026610fc1b78ca9030a07d413c869901fe266c5e5402f88660af40c08005135605841c589e904a6001441d802f137d10ce2bb8a070865088611084f915cd088627c861904412ac627c84a70a3614d441d8e33087e33aa2bbc181000a10cc0b08a6b065e15dc52388ad09f2146c2538535107638cc469d25514e115de06184f90a36129c29a883d0f161ebc41f878d1076206c41c8e8d1562179c07f813f028629bc51a88d30242)) (q (ReplayFast.packedGroup 6 0x47544e08a4f150214040a08a91095a2a2203bca4f150209640b08077138214042f487b31c6228f454a9197210d051e003811681af17a43db87e1020e0c5c01c83310e42498c12e81790cce086428780bf02963a3a03bc03904b205841988765263e19cc4e08a4f020e2a0428085e9147a23bc5098a9115121ecc3db83ed086a18c42e284ad0a423a340a387af0f1610a421181410286035c06a8389093e047403b878509510966536816705be00e45008a5f149e00e406181f701ca05e42f380ff061a090412c87df2421027627a87370139127e2388479027d10162278b87232a127a16fca6d150228f45278339080a270401c80c30bce2a045278a3d01fe0c343188339086a4c843fa87f90fbe1e3432985f912de087433382de8af716d43a4457581b64422093c123024d145e0968d1889e70304209440f8cce264a1f7c2bd048a4b8c2ed8f6b0b561592148c2c70f5108ae22784a282fb2bdc59181a3157d054626288d4824f041c256907b0d4a14840a082910f5500e601c8a288223140486085e8807300e42ba8345022213cc0888127152a00e4548816113820fbc0a88a5f0d4205f436791d5025a08ac69a417d94be18b4905888f0f1a1a5c0be91e2845747542074151807215d40888a9102c227041f78513048a0af40a88a132352171434a8d751ed63f042b24151857a09142b981ab03b22dc2088c03924fa293c18a8127152a08ac4e0811114be0cfc90581511115044611589c1149e00e419383ef0a26044450990c926920da49504111807215d45278a91045627041f78127152a0c541938673058618b40d58a4f020e2a542bd82e312060444544869f095a1ccc445888d0fbe1e2c12c86e702f2145a2bdca950a4a06ac52781070e9a22343d7890302222a242568991225e050a2bac127152a28f431780390c8249246d944f38eda31e2207c6cf025a47bc20743ff820e335a0ecc4e9057a0914193869723c618848f381d901ea42dc1ff82368223113c28981ab022203a407180e703ce067c20980450e6a11aa115c1610071049e09381d3007300e45364127945215d401c822b149e144c5368161064e15ec22a86671382297c083899f0f62049a115ca4f0aea144c18a84f317e60c9c3b290df08aa19cc2fc86671426041c0bd82610fc61f5c10481f1045628f22bac4f307df0fbc54044f3807213ca28bc5bd03d113ce53681611381138e2e6801489a30cdc187835302a21fd2115c22b0b0e182c308868104ae15ba254c66b0dc905460a28150866b1a5c8e042e181c603a448085130d2e04547a642bf895612b459a4151820e09040a8426b82f6284a01cc0391be909562548632845730a42c388bb0d2618e42b74205840a182c3088b6b0aba1a0c19a42058a264c1c6148b770d2a18e42ba41518fbe1ed40aa815104b209742688207040a0952068c0d10e75068628984f30bee05ba090c34d0ec21a1c090826b05de068412b85f7002906863b0867d1dbd04862b4863912bd0346305861102dd00e65148677061e0ccc0688fdd057e307c07f8a5f06a61fd43ef80390ec246cc5ca8965149d00e61998c1f01fe297c7ee830f06a61fdc3d781270ff21e343fa87df06a22a441158a3d00720b4c3148a4f02420684312857484570c3c1a987f90f1a1fd43ef83330c6206844588a4e8343160c333899302fb47042fc8a770b861942093ca5f151241ec4568a9080730d3429584e300721d7a090c0c50c22321a068c33302921c841a582bf183e04842958be30d8e0d6c3f987f50fb21f7c0688a4f024e05f430341278c4a28f419c81f11e6a08ac06981a1147a0ce41998c1f01fe031418781490e42293c28b891f06123bf411f82e104b2199c0bd89931426240c01a8567024e01fc0384121866622b45448333183e03fc54884ad06b61fd43fb87df0f5e1e2c09f81190242034454884ad0666307c1a58351149e1ab4879817d81fe0c3c11f82ff04b205ec5098ba1124504861998c1f01fe2a2451e80d1152212b41ad87f70f5e04fc08e81210232050c3c588ef0696293c35681f106720d6c3fc878d0fea1f7c3f987d9061e0d443188f35045603540d082b705760b6411f81c505c20964333817d13261dec2fc87950ca2371c32946ad8d3a1b8c33389031326182c0b746078612181c0fe81270069181e184822f0575145e0a48fff1d7d0afe15f8a80807318e431b8b770072184419a8b6a89c70ccc28b86bf0d8613cc5b585f70c222dda15fc2bf14510b867279320857f19dc1a8816705aa28a415f82e11fba138a170ca9106a2181c18782bf1fba0d543fc878d233629dc3fb87af086a23d432b8a130b7a022c35688b114be04b48ea8a8919f60b8483d46ad85a618a40f7468b947a005c527467790b62a5215fca29152220641ad87f90f1a2704303919b14ee10d4576865711ea28f42de8a130356022c0f581ed057e18a61998517218e306a17bc2f701130bfc12480888bfb05ec55544e394522dec4e04365866207dc10d8e63069a1c8c8908191012a18e431b88cd09c60d921ffc0db001d0fbe2668a2883e717141ff414787de18a42fe81f3028d16d631785b48beb0fb431685f489db0afc13d44818eba1d6c7be85b122961b4424085f0865b0cb42764619825a34222dac88f0fb622343f488f68b430d240d582c70122496a2cfc31f12e1) (ReplayFast.packedGroup 6 0x478c34b890306d2182c206827f033605cc23484c917ba020a104c075094e0c840e9820909f60d7441d8e330422091415e8b73087e30344e18245064220ec15e8b7300ea074c719843f00ea3034122832110760af45b984fb0e0d10fe611867c842313ec1ae883b1c661ed403a846f025a0844606843f138645048c6884b108e17e407f80a10bbf199c8ef443f80ea031c606846f025a13ec1ae883b094e1b544db86330e6610bc4ca8a088423084436a8a1e842313ec2ef835c8413074c1a38075064211bc2978a970dca091415e8209018e4c647df9135042210fc200856511e6151c0358fd512563b5a21fc6c50d8210fa108c24509921114108827b08c23f52104c2bd03a60c8451681f11846271434a8b4d063620ec41f87b50faa38cc3c6931702aa028407f8fd502f208242fc843b0c6219542e181010d151b96237812d14c61b560918eac8c6b2ffc0b341938656307a017c3f9005d00162198213000a01d40b08193151a18d451380c7064226fc39984fd0daa0b2c49d888b0a923a9454746d594222a2c2588755151e0d1c36a82bd14ba068c1b491691ac51b565088a8b0b8a0c846ba886b07de3dac83a8a5c8c6b064c4278a8c83270c8416d896702c226fc27e8755151e1d9436a8740800b084c2198193114e001416d86ff02c21b9431a855b800a271c2ad88d919a5156e286855b132d1bfe37280050da212bc46c8a7a8dcb46ac34a4193842610cc37286ff0e3e00140b086950326147438e8b69198a10ec3aa87bb145e2a642fc80c72252265450c471d952e12c436841938dca1bfc38f80050a1a064c5b48cc5087614e441d87b51c66463442380ff0cce3a3a0c9c44f0a560d1c39181610d2a0c8454b8a2d018e4c6428e86310876388c75f8193107220ec1f58a171d1a1ed421182c9030a44a472983850e3a0dac3d2861516de118424a47338592153238fc00502c21a544e189b1138a12c4383c0c70876265471189af10760b248948e3326ee2f2237fc6e502c21a5400286ff0636080c44e86310876388c54b883b107e1ed4719878d02aa195407f85c323a21a2a37fc84f13891b96002833523c6331436ac5f90cd51b463aa8a9a8d5b161450b41c39d26070a34ac4fb09fa2712345ca23106a29ea33ec9b10b0a2712219ca310cfa084c7528a4303960b6c52084fb064205844d9850d1c4620ec219855b147603dc519468787e601da341c433107519f61098a3f039612c40b0852f136613f433e86830ede290c274910114651a0e2588347012605844d9867d1482227450d80c726320c8441d893b21ae23a4138826f23bd19f60b089b309fa12c40e98a430a3e440429a8a3310761ed4402869714361884010c31b004106ee0dd886c8107173c04183e2842701d46118fc88423084c108841285b7144c16d423b868208ea33bc15d1fc24afa335c43b104518ce28687b51c6646344258847228203fc05086670bf21054303c4eb191517de07784128b6b063496945879c661ed418f884b231a1cc405080ff0bf2477a2c1c83b095e14d22bdc4fd0f4d12a627d8baf1d85127e22287ac87f70c441fd449783f23bf221fcb81002910a618888ca87f713f41fd43ff89f613f44ef43fb8a3a10ec46243899c6622aa16fc691236d0afe0d58349058e1ae478c929321de43b4936825701b6037407d85d31306003a146c52b09763e8435b8639170e0032135c307046909767b1855f1ce9096626282419df60fc420991cf11a906ce0d981df83be2e9c23d41df876e0f0c1e28c6280cb0194760802883674ad46384189865e059a0bbc26b145104ae036812a822328a41358a4e80ef021c040800e807300e403b861723c600e403b8111101a0da401c807702220cc406386171cc63234925864102c2293c0bb83ff138105de01c8331022201dc06386171cc63234289924b0c824cc499f81611cbe116c80e8045115e1184311844501de39fc5ac84e7092e37540a5c2bf0f362d0a088c03900ee203472f8f41007201dc4068761007201dc0638617022244a40a54111807201dc088814b926a059a093c4451fdd044601c80770c2e031c72f874b05f207ec0fc811105a6006c0b385e7006a01fc0d98e7f03da139c8bc4111807201dc0638617043a06243a581fb05f20bfc72f816f003606c47d782bb02ce179c01c8077018e185c10e81e103be397c92388af08c2188c2228b37206a305453b40d7a55e05dc65b8139186101de03b803906621c8406b811103ee01841a28906822301dc41b803901ae044403b81270eda1d9451e8a951522297c2bd8a12824f0b240a58247024d052e1648977030a07d483e86830d2a07ec00a80eb231642b20a0c2f903f615e2093d1e30d2e25dc0fa8023049201fc30081b32159044601c8077048a035c15e834306621a5c62f91e281af059c03b8bff007101de12c927d149e052c0a0825902c2270403b8a5f067e0444540407784b201dc1a2803903ee05845a58b3d1646049c280824101ae2d120a5c14100ee00e412c81610eca0fec4e08a5f1522049c544414180ee00e40fb822506621c8432d80dd0c8a1a2c01c825902c201dc1a281f70cb6037432286d5047e0cc421f8023043205e44e08a810a02498a03bc25924fa293c03b825902c205044e08a3d1522297c18b828d0f664a745404141952a01dc12c81610dfe))) (q (q (ReplayFast.packedGroup 6 0x308c0b3821300e2178402984a116664b04041844f259e07347f681c880a70254297807100a613246d3405384a6001404a852f1846059c10980710bc204341a2883700a6039c07580ef127e45940ff8153039236742208a0c82a703ac8b1855f0c3617da029c44f04a6001404a852f1846059c10980710bc20d14190836b0a1a054c945852b0c6e1d6c2f18699173611ac244826f00a60734506415384a6001403880950a5e308c0b38213021a0d14190836b0a1a10ec22785e10a7220e441d8e3302a6062c00381a5039a066c2cc826f1d1d069671882f2831711b42f081c10abe062c0e6903b25a9062e2f0883700a60baa0a9c539107238c436a82f280e3094c00280950a5e308c0b3810d068a0c841b582130172111438f812d1f6201dc03884a106e60fa42ed85910b1e305a038c0951b4e094c0028095106e14bc6118167068a0c841b5871f017204340968fb100ee111410980710e3a0f8c24886d5040901c61298005012a14bc6118167021a0d14190836b0e3e04b47d88837017201dc0c580c101c60284222821100e20f8c0d285910b1e43c430380ff0d2a4c4c0a98535032b20ec719867c82a713f487e81528317111477d841301e20fc430d858f01ba157c488410d86920c8415e836a815f1f2405740bb888a232204acc230a5e2fac129800502ce025405d810d048a0da41a28321031606ac2b9833d112616d412f818d81ba210a0c5c245068a0c8405c92f50e661d4436086c5216e0304018800f032a231a086c52f04a600146118167012a09141b483450ede15dc0d5857303b20cf205dc24506d20d1419080b904022f8c46f86c30c6e14b44f940958a5e308c0b3836904a600141a28321017204342508095166604b40c584451f62074c03b824107c20fa40718491046608dc17f92e3081902561b4834506422fac227820117360b8404a80ba817307f406d83f30172027a044c0dd011104366118253000a14bc0b38321068a0da4086812d1f62062c0f48249081a06540c681ad04621b42124c575161e03040078115010a4b620f4c52f1846059c1b4810d049207a434c855f021a094c002852f1846059c190834506d204b40c5851d03a63ec4192830123b203fc34a85871e210c96073808109c90c06222852f1846059c1b48253000a0d1419083e3064a12447c583cb01e208cc07f866483d314bc611816704a60014190834506d20434096818b03a63ec420681e9049313246b942058a3a225429a883b1c66152a0f4c575088a01dc10283e303d2124421f9058840b176c8bd85690c36121a0f4c3e907c61184248843f046a09e481181ff238a104a0c5cfb117d61dbc8f1869703d217e42bb91e704fa09ec012827503fa003c06e821108b904362978c2302ce0da41298005068a0c842868beb089e080436186ad017602542b181950b6a063432a8301035a24041f984a2812b1b0c04a85d881771b0c1a2832103160924073807f01d6099c05d8901001e236c32a40958d8608141a28445238212e48e886850482020c0868257060e0252356c253000a14bc611816706420d141b48201040a143417086991d1e03fc049883b0b0f38cc3da86950cfa161c0aa831b14590f2e1e58895132e1ed42c3933a85c31b0c37f92d10d5908065f5876f23c61a5c2fc860b004a07a42bb91e704fa0c2408681fd001e037403f81ad248107a68f185f9004a240c17f808901b60374170418d831a07a40f3859101ce0802399c2450642256235fc547238d0926190834d031630240f681ad04ce1afc124890f04ae15d235fc6c3069a231c18486bf045e1ee237fc34d0ea21afc37f46c38c721b0c3dc463b8a7618ea38fd1c104e6474238ed17512923ff42c784870eb51ab612b87b88a971ab450142f385e6286200bc245002e138413d44078c06101a2a2c4c5237d117603f81ad00e1100e97584030a8a11742a54707888a0f7a368c6d1001d1bfe18390028dcb03ac49f41cd9b5a073462646d5989a4a146d646d1818202ea0c5c08503151b3e11b82330b520c1a352c97318b508060b581e3040113968da84e505fe479a345cd9d23ae3282272c4e52369199617f90228cab0bfc2da83068c670c6c27e81548c43173c2ea80148423124410882368a5b479c0ca8830881b095c228840c887f0bfc12482570469103643b866504ad0f2e4e8889d13910c961b492bf08da0f8a175cab3139620d454e421386420f2a108c2331cde39b42d98306841307dc19482ea84034194119417380ee0f8205dc1fd1df9020e22791e0800b084c2198005010602ec0b9824500ea0b6c16584a7064211bc45c89ed11e61a5434e835d0da24c6c668883a82e70c8473540bb80ea084c219800501060b6c16580bb022613ec1ae883b1c66129c19087550b0a28bc606893b138d044e53180f7153502ee752808380ea14bc10480830176201408940bb8106082403a846f0a5e02ec089c76f09d102ee15e82450a1a0c8439091e30d2e240c8d485f90c1618848f3827b021a23cc05d886d1e620044100802510c902ee0d781b1001e15b41f9852d0649020e10484a708de14bc09686cf0226020c3b786e509f61d5453281230d4a34d2041c46f025a3ec403a852f100a020c05d411394c203dc54c40bb894e02ec07b875509fa26da05dc6d514c9020e77a80bb021e044c77a8321106e) (ReplayFast.packedGroup 6 0xd3428a80c5065e0dec06480a703ee398c5d0908104660334859423d80ea04fc16a800d151a0886468814282b7056c1844143827e01d40a1800d8d6e14ac0a48723089e3afc25d849507e20fcc5c3800d006a16cc9658c1e8343111412c41438286024c0d08221113a2b3a110c09309f60d7441d8e330b0a28820d0c1430126097c535809300ea031418c832f0a2a13ec1ae883910763a3471987310bf2398c51a85f900ea024c21d86311fde105c22283eb1b4a299a0a1c13f05aa0f6209fc143034204fc1ad87f50f6a444c4e141a1844204fc03a8333183e050c48181490e46234421d8a8b0a563afc1ad83f107e61fec2ae8035103e0a2c5c3414388d604fe297809302ce225c110833300ea307c08580ff1206083c06281490962024c391843b0a7220f43d7813f0286046403981a114d614ac75f83f107e615740078b87080a304c2308395050622da0d0c33300ea307c07f84b1012610ec29c883d0f5e04fc08c883f0f1a042c481820f06de08f451a80b917420684007423d8c6219ac46e85f914ce11149ad41ff87060fcc1ba41a1834206d411e889903fd08861c5845d012614bc110846b092e0cdc3f68a60892f01d418c84fb06ae1fd4719872f0a3a199c3c391c1198908861c5845d0632048c03a846b09ca088427d8496844313ec41d8e330e6217e41108c211455139627d881506ae1fec40f849786ba2a2a235c09314dd0e2e1c5845d88ba2a5a1bad1d109720dd403b898d0069117644b83d888ab0dec5d0897887b3024c538438b89f612c487089271105048e7e48093824601d40b0809306460224646838b07fe294c6038887136905a6063819503ee0c8c10f860f177602241a3876912ba05a43ad8bd309b6139c003841101d246d21c5c093024601d406381f70646087c2fc838b09f60c647fc438b80ea05840498c8d08b906561a381cb0c7214c2049c1610042024c4da8075032a17942958093004229340918075032a0c9c3b281210e82024c28984550c1600842538b4d107a1e2c1c58a508127065403a85e50a5605840c389bf00ea048c09081870eca0c9c3a0860b0a2611540b084a7012620f43c589c30717199c3b286e30d3a4ca431c801a832b0f644538195071611ac010889d158511ae0ca816100420e2c1ff835d107638cc2c28a1c871711ac0cac38b09f6253c711816103290f6621d83d90042058424b8519265620ec719858509ca274a28cc021113a2b1a272c021265620ec71988351439125e1ec846b8042294a1ecc43b02c20e2c27d851d0a6e323c1ec445d830e27121ecc45d26c6275a109c21314390e7633982c3035635c41ec8d72839707dc1918e7d26322ee2091c123064e1d940e5843300ea00142f287410a5617e452684a70cd5072e0e581230bca14ac1ce8161137e048c0b081cb0eca0c9c3a085f9073a129c33589b2873b048c93e81230396254c2f285190a562de45454123800a058409189b508d6229c5298a4d073a072a235c16107fe294c52881cb09620c7c28e843b113a388c74b9119143a20ec2fc8667018e1ed48c680ff23bd0e765a6883b0a1a1ed4719918d1096211c8a080ff0142199c2fc91dc82470584091839d08d6229c4df446b873a0e2c0b0843b08ba270a1cec94f071711ac0c3c57b2225048e24b84fb06ba05844a9839d136620ec71988390fce1da44a9867d12ba0e2c4d789b70246061a1cec49702c20e7224bc95308d705844e2445d920a43821cec953073a270a21fc5af056d10de0738faa881f1334510440d89ce1d6a14bc383098a0fc414b84de87f70ce43c343ef818e185c1988e628797129c28d8535108a1e4457d8a7286cb29c45e28a96867b290416e8a38864b41cc31b8578837b06f46ad42f78e460d34104912106ca2cc42fc861305ee00947214301869a10fa086c59302190bce0e2867685d70d2487442e186420fba16dc30d219500ee01d85f683bf12840ef42bb8ac61682104c0bf041100161298004817b02f424b40cd8462033205ac1c517cd02ce29285a4800302d400080b2856319c4865426f97564a0212fc51b14d5092619c8a4084830ccc861860b0561088644e8a9684272274529421194aa15242194205868210da100c3fb086507fe1a582ba83d3462443c41d9887618b42e041d38b0a2cba0e6c84115a906b637485f9081d06967428ed307c9062e19f85f482a70cdc53141138b961c52086c1d70d9d02566848da708ea36da044c723069a448419480c701124c643654089865207dc06380b90412087c5dd8089001d00862978253000a008403a8635065207dc1a28061018e4c645fb405386761e1a010c075184614bc0b38253000a014c010834504410086190809500a61a5408681130042289c4d88a2d0d060d72010d3130d2a054c54689c506ba20ec45c87b50041044e086824500a60b2c1908253000a1af42b981130d224162089c6bd048a0b2c19092e309763b1a086c0950d2a0434989811302a6289c50f80f7145d054e2c29363110610bc40f835d0a6a22f44df411382262a32086c0950d2a014c086851f02a626c451686910a1a470422784bb0b3e160c51141538a3e014c04a82df01fe10ec34a853726c620ec4e287b52611043604a869500a6156c54d409580ea308c02982db1f91014e029807480e3114c5ce4053812a094c002852f0a1a)) (q (ReplayFast.packedGroup 6 0x145714151859a2fa20a1c62308d104fe66e8ce7074e3382091c1f724d6398a064c6c7019104462f6862081ef11941f08453025502c61838238815f1c9439380148127131c2248430811f0d34814407b8b263a7a03acb570bc1014e1768fe2806f00148438a94806b06cc0ef803508f60eec6fc4035878e4bca019c005022100be0028a6c804300142fe8aca800b008401780750066001401a80370a3e014c529831f00f61eec369842f117901ee2fc860502262872029c033006e001401a802f09fa01d41f78a1d00a610ec3168e23070220ec41f8a450f6a1e34927863314a203fc8e888dd1491014e017803309fa293425380f7148a493c528869f03b100de019808e806b00cc017808f09fa00dc523402f805e26d4019c187006a00cc2578053063213ec03a84a1005e0014049851f00f610ec44e80371d2e275405789e480f70c6427d807b00e9024e27d8075005e024c03d89f0815f17e4089407b9c4611141c4883a80a700bc4e2403580f649f40c38033005e12c44e14033806a147c01980350a3e02bc03a802f000a02c409180af006a02c428f8053067e00bc4e287871371014e28f802f13c6014c4f040b1805e04fc19389b701ee49f4058413f800a01d41f7802f1362216c4dc40af806a147c0198035015e01ec28f8075005e0014091c9c50d2a0c6436985350bf220ec719867d0227031c73e40af806a01ec193927d015e02c6002807507de147c01789bf1362270c18a843b0c5a14e441c883b107e20f471887df0f1a1e2c3a682e3009226ec2e181ad0c9d02be01a807b24fa0c9c01789c308761a7c237802f000a14e441e878b255609542e289bb073a26ba03dc02f1f9100d64a88093005e271a019c4fd191e14d2017c093016200840178033094e12bc002807b015e048c09f84fb067600d48518112827f2c4c0a18b04806b001404980b1004200bc01984af018a02e428a837b174200d405d8a4882470fbc42d81139586050c56040af962a050c5834033806602bc091807b005e008450e893914a500ce0578123012602c40628005005e008401985f9022613ec5294123815e0014010802f00f6216c04980b107de2872089c07b005e00845b1883b1c660b9452940af805e0084047c09314a901ee0108161148e00be0178093016201ec0a1843b011e024c669930080f700bc03d808f85ce48da03dc09311a22a3a017c161005d01268e89275238100be01783190226048c394851f012602c403d8049095e031404781a1113a2b32047c0930162031400280330bf210ec74b4049822600bc091831900f613ec394851f012602c400285350da620e441d85f91c6238cc3978667018a10ec047804900664d8c0e640498a2a1154057844f009102be0e98ace811f00bc089851f012602c428a8005262a1b8422a8a2080f7024c0588005018a023c36985f90c0a2b4c019c32f1cc500be017807b14e2024c0588515004229ac227861d0065012625d84628067024c05880c50bce14bc3bb82d3011e2b245ca402f80f6024c0588005005e29c406280b90666083c48185e70d123bac01a860b01223f4400a8a6b097627cc1ca8f78805f00bc04980b1000a14bc3bb808f14e2031405c8285029e08941208b952186179c2cd81b70cce11845d08035009200ca047c093016212c425792a702862c92019cdfd19260aac65a808f006602bc0b6407b82263cac52b84a7012602c428a8021000a04fc05c80c508aa29c431486890bce03fc01a829114160544533844100f63b6429c413f82263cac2538021005e024c0588005044a14bc3bb8365172a430c4068241066618a4333859b036e02e40628c1f006a11840248c931aa60aac6fe80330b1a1f12089c09305d103362628112800b024c03a80050866290c28f80cd136613f48898b790f6a28fc3fa883b15f614d451a84a119b249f424f8a40819b024c0028a430a3e10cc0b08a35061a38940498b40800b001403a80cd027e081427d8201136a28145268b6903fd081609f80cd0a3e001410089b514a613f41028429148d081693e823b14a1080609f80cd0a3e0814100830d1195081609f80cd0682024c5a08205121613f434a8891087649f440f932b13850816066834101262d04634420193722f3c88941ff840a292209fc161000a04fc52380930c86084209fc0cd0a3e024c09f816100ea419c21d8891103e14e425384af14d6050c533413f861a2d0471240cd800a01d40498a550a3a033454d84fb027e271c4a99113151e1ed45b4883b19a614d209fc093019a2a6c27d851d000a295403a816114e60f2c1fd8a8f0286334a066c0930a3a001452a81ff138e13f409f8b79019907fe049800514aa05841998a731682142c1868afb08761fe4630878d12aa2a620a1c0c5088a07fa09fc00501262954539850b171d048e27d851f09f1033693e8a98819327cc24c40938042048c064821300ea031c0648123019a0ffc0498a53062626d421d851d1c463a5c41d85f90f6a38cc710886f01fe177a066c123019a032403a80a70425048e06680750242024c064889714a1024e0648093148d03360648433019a001409184a914a5048e06480cd000a048c528820105aa26d2091c897019b03240498005148d03260918143047a01d409f8253001a088406480a7113a289a064c51d09f624742999320814f) (ReplayFast.packedGroup 6 0xa4200ec047029e1ca400582c3058a005c00e809f019a045418a929b05210456394921906ba181486e92991b61027e0fb8323069200c4322891f00161c8c00e829504ae038c5dd400b802e05941ba81650072002c17586ef002e011c04f81070dde045490a87bd110a20d416a411584760b9494f9348813f059401c81b7036a005c1a48f2d03ee0c8c32280e901ce038c0e58bd31cc608642fc84e1008a041c152821710ae10d420b404782ca05841c4400b8692002c48b816506d60c9c17782b30356090404f8165008d027e1a4800b06d60bbc15981ab122e005c0b2928305aa48141ba403b8c0a0c32005c03b00620d9c005408d811a2a8c55b408d8c0a180c54f403186924222005c165007200ec046800b013e00c4023c61f03bd00ee1178fae8063023400580c10062027c00b804712464a0c49183490466247c0b08017022a03bc01e803b05264d9a08ac165007203c422280cd135217843b49052819b08ec12a82012536097a023c08d0016030404f81650072058400b80e901ce08c406684f303ce17e494c82f3008e08ec2968200819b3cf40f692990825027e0b2803903ee008c7318bbb032a3e92046c34902c2005c08a82ff049a092c08b800f166202e4119893112460814046802317a502360b28039032e08b430f82af01d60234133809f07ea0332157c61f08aa0c0a133c0eb04cd033617289b1243203341484267a6920804083889e840b3fcc149821b040908b6186835d06820842102c1650072077e22a8d76822b099c0b280390692058400b82b3056a06ac118822f0c460c2448f84e112860dd417e86670b02045407589a90402041c2f341158cce0a4c11682e5136247f41ae4017869222941908245057a058427481650072081407f81df0aca15cc0da8115045e005c333901d2056179c4d480eb00623c5c48f8699109904560ef8565036e045420041df83be0abc2f281df040a059401c84e9057a0c844528751045e005c375876e802f06ac0da824504f6449c00b41df840a059401c84e9057a0d248c2856d0ea215d47988fbb00da1dbc37986f103bd15d63a880390d7a1dba2b6c245057a081408a85b10d9242dc7984205857a0c8445283490ada08142d885b9046e039c2d58574840b0c84122856d057a09f432e91ad040a0d2446383070bc606349184575848a1b242dc918503da1afa2b6c321057a3f541028565080206d40db856d10ca08bc08ac245057a42dc19083490bbe091415e90b7069215d4798811513e5179e11d911f0401077e1f281de8bcb091415e90b706420d242ba886d036e178c7d88b888bc709141a485df840a3f5413e91ad0ada1a1446341a79ae6069c66145c19a12369c09b8cce8b6b37146858139189d0a1e30282870e611696308877e8b431dd42cfc46b0c8236ca140c329043a0a0410c459b8c063c1a1a0c9850681163633d91408b0f176c1b985e08b0b34bc63e813519d9160e68986491a2915ee6868c510272372a2bcc6151e7515de0b782b28903154c240455b8c6210c22a5c2d713b20b6229ac6cd1b9112961a584a482ff14d4400817f0f4115266938d230746347a29cc603185e17fa29bc62d15f114d6400853507760e8c635453598c60ebc6f5437182623d742c44305860a0dc2299c1f9016e027c1fa8bda8a631414294828f0d6e219c5c38b5f123514be29482f903ee07ec57990288a5b03fc42b4481890205bc814405d8ed6017228fc50912d91476284896a8a371a4471b45198c0a215a289cdb1251a36b2285c1dd0d9d13f627e934b189113f63e383bf076636020f4c1e9106913ee01c82e489f3083c12d821089cb0a440bd831489c721748a044c78abe46ea181cd1319aa04d462b42b19872343c09d8cb884f33abc31d423d993628943028a84840b0c0c270827883ff4124395418b840a07fc0c5823c832b00e40b0811303660e242fc8503032a22fc4d08374832b07dc19180c7043205e40b08389007206cc18f81130bf20dbc8a0887f0fc2131c3b78089032a0dd4158837a898f07dc19180c704324c640898039068a0dac4748161096b0e241ba81b324320dba258c7151fa2174c27144af818e15320efc40303da4afc0ef44a980721de2241c329061224044c480bf0905129e3018856892f06cc1c485ff0701120e1779176814f0224053447b8696095c86644098812120a002c00521c5052e002814a88d70014925417d800a05f20bbc00502ed00e6002803888c3001455d445d800a475222ac00515ad11060029196887700147ee4433800a2c7a218c005147910a60028b48882f001459d4405800a12d21ffc00515f90fee0028b2087b3001456c43cb800a2a221cec00511dd0e2e0028a76871300144e04381800a2a021bdc00514bd0dd60028a4e86df00145484365800a2ca21aec00515890d060028b0a867700145884333800a2c0a18ac005162d0c360028b1885d3001458d42e7800a2b2a172c00515c10b560028a28855700145684291800a2b7a145c0051571097e0028aa884b300145534255800a2a82120c005142508f60028aaa8477001455e4225800a27aa110c00513fd084e00289f4842300144ee420f800a27f2102c005157d080600289ce83ff001455a41df800a2aba0ecc00515dd074e0028aea839b001457a41b3800a2a4a0d6c0051529061e0028b3c82db)))) (q (q (q (ReplayFast.packedGroup 6 0x339465d8139186908868558038806b00d41f480ce8427033c2f08034842310f406741df9aea077c6b8420f9bf2383c1d18e088403226c39a892083bf192c6bc41d5830a063c2f082b9027906ee096845d19fd0666096845d1a0105de1c380ce80b3075402c836e82d3002c0ef405986ea229c0e283470e4600e4100800b0d6a117409681bb08da07048b18f890026001c0bb832302d23a745e980ed00b248ac09e405980b209447d24177838a06640e2817719dd06ee4538201001604b422e81c502c200e40dd81770712041c677903d196d06ee0d4816901c606ea100c8a7038a0d1c0ef845d025a45a42188cf103460dea0efcf3f118232fc74a41d5868e31e41b741bb83ee0d141918e7d0016048c3e1900282ff0f9c38180ce827b0f8c0bf80ce82430d8c1b38308823b321c16a41038b6a15ec1d583af18a5033e08180cf14cd040e0b2838a81a3113c7c340cf8716058c0908a75020604741c5844706fe1d8c40680cf096e0dc451b8a2301a2034c34541219376048440c8a2282430474198838b0206239417c8763213a199c2848e890c1a184c2fc801f14b226ec280852902421fd43fc87b50fbe1e3413692f101fe028410c817905b604f46c483fd0ca63674312855101de03a43ab92a906ee15747ce413d823a040c1c58763066242740678ae9217a06141388a790bc2457c5524121823a040c1c5801f14b204f44dd411d819e29ec08e82dd110a1e447618a36823b29d40dd89ef13760e2c223811d06720d643fa8e3314f623ac8a08a230bf23fba08ec0cf146d040e08e8a7c81a30ce46128bf11299033e08e8a7d019e0e2c294834d020629ec3b1850911460cb43ad89bb14921a7440c8a750242111c53c837f094221cc268866701a22962081c38b037626ec47583370205033e08e8a7d0716058c1a6838b019e239451140cf819e1fd453d89bb06220e2c8ac810382062962067ca7b069a1c8c511803103ee38cc16e87df0f6a29d40678a48823b04740e4c3111c4d047608e838a8377058c1c541ab8512358a0cfc4dd268904fe09f819f19c60e8c66f419f875a067a01dc03b1a4e34741d38d20833f0ee466d411d82c626ea067c313242a26ec0a49015065e033c07f8309043208fc82b4103933a058c4dd85a31446140c18987b51c66435c90a815510960b744239141149203fc0508a750cce17e41228c67065206442829319088e014c85484151fe244d4160930b1c4e120453e40f3823a090c081844d01e5027e191922b1f8a163c04f418d9eee21ea0a9c245068606ea099d06703590226190813280d301a47dc40318e4608241a6808905ee44845988e9d0c6e109401889c501120bdc1a682090e4644845988e9d0c6e109401889bd01120bdc1a682090e4644845988e9d0c6e1094194819702ca00c409180a1137213fc20387f105b900c60cb816504121c8c1a69121166207dc17b8089065214cc0c680311d3a048c050819f14e22a140a986a6833f065c0b282090e460d348908b3103ee0bdc04483290a6606340188e9d02460284281819f14d2269c845419f81120ca417b834d04121c8c8908b311d3a166c091419784121c8c1a6912116620bdc04483291d3a048c0508637084a065c0d98381206614e20cbc2090e460d348908b3105ee022474e8637084a0e220c6c6450905061e18f892506a9050e189831d0555008601083fe822b0d3412b826a822714341b2409f9ed6075203ac1ef2162079a01dc54907720eb468d400b82ca002a00bc0af118d002e0b0803b00ea06dc00b800b04420ba408388570bf2180c08981868017027c4458c550015027e03a832303ee0d140188645123e06dc00580171c66027c108831924aa084c08985f9134a1cb435d8671041d027e1918887036d01d603a8241013e0b146bf8017001601d404f93530d7a1bcc34689a901ce03bc0198faa813f01d40db8017028606dc00b809f06e900ee01d8d7f007200ec00582a1022a058435c8075036e005c1508039028603340cb8fe103be07220a1c039019a13e44d8403b80161d4c3a886c70d721c8c03a81b7002e0d141b383690076050c0fb8e7321660634153414386d200e40a190d31aee4a0c22a414382c200e40668369135203bc21b84e50b8a35d201dc0390c1245ec2c7922b1aee050c0cf803b06b9067e3388d7a8287181414840758586067c03a8142833f0b0c0d5800b002e0d141b5891705de0bc45b88923219a0e7c07380e90b6207b40f38593033e151c24686bd07c22d5a0a1c161058600e4005801704020bfc5b8876f0d7a1bac3798547028508060d580391246039c0f681cb8de21dba03ac1ab00160d1478c88c10d8a01d433988930ea2039c11a81ed03ce164c183407583563c64178892308f6246407385d500e906de01c81b2822b002c1a2832303ee06a473980e30b6239f45dd81cb1f49002e0b28039001606ca023cda90c9236aa00ec5090071002e00e80470016005c1618115040209bc0db4205820e0dd2100c14f0e5208b422a8b8283bf1ca416182c5207248741ee849f08d2115429641b7858a1ca4161876f006635320cbc6d5206e464208ac2c50e521dbc161834903ee0c8c01886450482045411c823501c606dc14c8bbb015d04561a48fc71cda04540db80af0531045611980e70da9007600583690039027e08392190a32) (ReplayFast.packedGroup 6 0x1e44761802e8523181416a428f807a45d2146cbd505a9014e17c923300a50a260ad8267142901f61d0807c84e30e841be426f87421012067c3a1071901e603c80ce84d70efc06742678b8e033a12fc3c1019d096e1de80ce84ab10e406742518966033a126c3bb019d090e1dc80ce84770f1406742338956033a118c3b5019d08be1d980ce845b0ec40674225875e033a110c3ad019d084e1d580ce841f0ea406741fd874e033a0e5c3a5019d06f61d180ce83630f240674197878e033a0bac3c3019d05a62df80ce82b7170c0674157862e48220a9c76902d1052615e8152828f0d2c2bb40c98a56032209fc00d0fd904ae3a881ca824f03bc21b40f98a1e03e203dc5af00f504762b882ba822f147401c41138a3e00e2081c0af122503de5968adb10b62d1a009c013028d02762a38622801b027400640df876e033a049c42b09aa109a006c093114e00347d081b701be03dc1998225020e12ec0ba844f10ae118c301811281ef024c06f81b706ea0e24281927081bf003406f8fa10c6e14ac35b84bb1e9e2e1c71c828c81bf003406f84bb02923e8431b834d0a561adc39181751e9e113c1468511126207f40ad846681bf00347d0863701b60a32006c1b701be0c4c002809306ea10c44be8f0f07121fd4719800d05ba0e0206fc8a7005d024e8d588a702ce1adc3b384bf0e261adc3b384bf0a361c44049828f0b520aa41668f82817f4094761409d897e14c204ccfaf0e320acc1778bd880eb00e40d9807504820b240b083890a9a12bc0508947070101d601c81b300ea171436b81c5032e10c404c837b034602740de81ba813b41442f0809d1aba180c0938380813b3f142ad8d5e81330af41708d7480eb0dbc3b4805880bb0e2416a81b3106a21fc3f088830f1e01741ba832111021f5c00582bd048a10c4471817911ae022202ec1b30a060b5418e836f04a619c412d810702ae09844cf8241014205e41bd82c311ce0472023c77d08e611c4683403d8b5625ea01dccf90efa11d46c8401b9e5e011c797864b0c9a36ba003c01b01de001a00fc08500fe003a00ec7051141001e01c801b0892033c0b1801f003a00ec2aa883726ba0e6481a8013000e045c0ea401d8072006c2a880390a4e007c00d8449088e0074198872100ba113c943830500ea2d6c01e8b59203a25d201ec0cf092a39c4201401f8072006c00e83311f6e00e400d8541003e1a5c01d80390036111c0b1801d0e42119401e85f90c1a009427a83f70012006408b403d803a00e400d8331007901d601c801b088e007419887210c261664744821b0a7e0c1200fc01b00720074198801f007b1554744401f89de08c400d80390e6a03b403a803d003e14bc2a58e5305a501d639a8960807b00e400d803b0e6a03a432f8601046211240678837089e114c22d82d305b2196c0d88641007a12cc255837715e100f6496812b26b900ee01c85510035008e0118bf880370cc400e80390076154c39f880d0a7a006c07593190e4200f410c8c9108ad00f6198801d007200ec2a9873f00363b8c01c803b0aa635fa01dc03906fe006c01d861707de397c99f8641100a3b8c1b681de807700ec03a80390a86006c075801d06621c8422783050402087a01dc03906fe00ec01c81650442058c4e18a6f0622389c54c403b8036027401e803b0d2e03ac03a80390a860264073822109be2f8403b800f019e3c0c03f84b30b861784107409d80761a5c234403b803603ac03a80390a8602641bf822102c60cc4907803b08d21a4c39a821d043e067403f885081334c6400e83310e420064229809c80eb00e400d801d0aae149c03a808b019e3c0c9ab407580720594110883716e900ee05f8085010e00fc2a38219019e3c0c2f081f7027e00ec32081371682368a00dc2210072007404c803508fa01d400d846908ca067c39a80df003a026400d87eb16b603c4011821301ee01b40814213803a026400d87eb16b603e4110803508fa01d40ea81db045e4c9c2f941d5856224dc09b81391865037e071821d03c24aa200dc099006a007423e822100ea006c07c822f01be4c9c081c4fd019d03e63408ea680eb161c01a401b807202640ea80df003a00d423e822102c60cc4109801b0ae215a42ec8b5321fe02fc903401b806a01d42318681003618842d68103019d01d622880f90c4201d2109c01d23c61a5c0c281f50c1a118c03a86630465037e0ea80df003a026401a847d0072149c490889b089e080483b88250d023f043308621045e0e4432285f1188247942c140df81be075404c8b6683ab0754457801d00720cc439085271136113c1008697060a172410f41d580720264110816306623cc42a3812d00da188c1f08697048a0754276821281bf007404c803516b6037c07b80cf201213f206fcbc7045a04dc09d8c3a8133007401c83310e42037c07885530a7a3a2439f85f90132009422b42398b7616bc09e423598b2345409a8cd681bf037c06e80db007222bc110801d096e13041eb813d08fa17642b483f70a7a191400e803906621c8422b823481bf00e425b84c1125e007401c83310476191439080df0136154c29e82388477007409e847d0072130411085d90ad222bc198872100220fdc07185530a7a4c6411cc4570e7d08d62a9873e846718840f7423182ca00e2117c33103c218843069156845b)) (q (ReplayFast.packedGroup 6 0x25e02085d50ba6157c5ab408f812e08bc1358dec80d3083c705405b834a47fa020c1e5057617540208d8300b62ef46ca8c47177e0b6c7a38cfb026a332422f82df03ca1754020805b057636546c18591188e0b6c7a38cfb026a33242c7855f082605649938eb500260b2444d8166808301a40f285d50082088c2e985910abe3ad46d3855500721de41648161002611a2034c5910baa174c2b0855f00d24c9c75a8131090a023c7bb82e50a9e00e420c42e58ac2174c2ea859100d2157c75a808f1eee04c499389870aa208e62358db2811f4c9c242847f02623fec0ed808f046e112c43e8039069a1d6c3bc82c902c2004c64540698aa207942ea85d3047200e403442238082088c6c6408f8a9e08dc3588131011d0b7e2b0855f00b63654623820f1b164c9c75a936f20250b6e623820f1b150b0e6d885531b410aee2ea825482271a5c08942b9944e216c54742b58d2e118a158c2d30a2d068606281a084e7095470b88a90c6205dc29b8e0702b64c9c709427184e206f41128c6484e331bc1268dec84df0d2c8bd41ff99fe33ec0ba8cfc826f016c6c28d95049a312208fc86d0b6e159208dc61f020b11546d840bf86d20ad201bce31006d028e1bd8389007206cc22e80a3035a482c44587b51c6648548c6849706ea03fc16f813681470dec08f811b073a0e2401c81b30a06117400684b506de09bc138838116d2094412a80bf05aa181442b913903fe163408280a30cde19a4313862b0f0102fe01880750862156c05f802e84e3180c4c2843505aa1634018855a84df00e40ad85c516d209041c08603130a251c42b82d5014203fc0c28280826f00e41b781ad067e1a8409b815b23a2125c7348036826f00dc445888d0f6a1e2c8c681370dcd0996783854c84c3455466342399b12364c1078c4c80af05fc2aa8057047208bc1188e1a847731d41078e06847331bc7038e0d0aa206c470542239892083c6c241a585da3dca0bdc17b005904be990835306260c32093c1391b4d03d690b8671063220cc13084f723a5025e63281cb18dd015e63d8c7d045a31ba026ccb104b6328a020c041264e0944020805b00ae402402686f9012e2d445a785ad1d6a004407a848f0a0a112a07ac3f70ac239c204bc6f9089e46fc2c88e70809b2094026836e80b7016c62380df1885016e11d826b1b05015e1358139201233da020c041045e072c6214051800e1f0a026c70b18990106622826b1b0100b602d8d41024e30f4016826b1a7500b601686d7024e30f402d8d41027604e465e8cef1a72010469e804d1a961b7436d88491a8635346a488171da60da413987cd1a6e148c16c8285038a3ca2026c041024e016c1f28127187a016c6a08d39027233bc09d8cbd009a35241398222809b01340208d3d005a0ae402d8d41024e30f409c8cef1a723b4c69b85a7019e203c7438ba91a75010602d8d41024e30f409c8cef027632f407a8d390082352c24982a3025d01060938c3d1732015c02d8d41009a04ec65e813919de34e40368041190a009c01686d70dba1b6c6a18d4d1a920f341b482731a7634fc16c83fd038a09c4401807c809b00b40938c3d00b63504026804f00a233bc69b8d3d1a723b4c6a186dd057500b60938c3d005a33bc02d81391a8100b669c8097005a08e469e4097805a34f40d28d431da634dc2d38127187a014402d8d411a760ac4135402d80b635040938c3d1a7609ac0d28d4300ae2e6403683cd1a7e04ec65e8d39008232141fe802c808303d402085c9001e025c1328128805b049c61e805b1a8234ec13581a51a860f3403690ff024e30f402d8d411a7609ac016846f04dd06960938c3d00b6350469d82c3034a1e6477f41a5824e30f402d8d41036216f40e28c3f034a34e2161c5bd024e016c61e8d4103620f942ce82bb873e352a11cc46f047204b2158c0cf05b6204a093c2bb0116016c6a0812705760ac41ea8d430dbe35246a686dd1a9634e478a8cef026e32f436b8f8c856334f40778d3f083a039c64c426f858609ba093c12701de34fc15d805b1a82039c0758c99190a107469e82b1100e0b6e417826e824f11bc09342c3905a09c211cc05b1a8211c423982391a950aee161805b1a82037c69d42b980b612b46a04239854633ba02dc2db00b634e422480391a9a1c34034c3690ef1016e7238d3905ca34ec15d8d431a7e016c4298e871112038c642405b85ca016c69e82bb1a8634fc11c8d4b091201a47eb42398576350c69d857f04720ae469f82db0b3a457436c864d1a9a35247598d4485cb08e469d82db00b634f41e98c3d005a0aec6a1857f1a7e32647548dc685730b6c15d8d430dae1bec8ae859d1a9508e616d805b1a7a0f4c61e82bb1a86071461f82391fea11b469c901f19de0b94078800b02ce056415c42e59a7e21c47eb405b85760e1409e812705760e1409e82db01160aec1c2813d08de34ec69f8d4300b6326402a8bc101d6321202dc46f0576350c0708c851782016c69b88710836351a16dc2bb1a860b6c61e825f1a750b6e07782bb1a8634fc1218d3a858703bc69f42bb9c8e35343848d4d00721de41b48d38857304d465e42b1873634ec4448d4284cb0a6c13242af80721de46a642a988ba08a66788d030452325a153c66d054e371423c8dd6854f11cc29a42a59f6644c4745429584aa099c32b4293910a) (ReplayFast.packedGroup 6 0x9ac2d0410d8002005c0f280cd01b2021408681250d7a09945989292821b008400080391f760434176811b183e059a086c001002e079406680d900820aec13280e70a15036635c834b001a019415b40cd8042000400b81e5019a036411140cd8042000400b81e5038a2e4c073816100b6033406cc00d08ba145a066c0cd01b2199c99e40d9871206dc066911f01fe1f2a010c02102c2000400b81e50de2008406c870900721dd40068859025a00ee434803b0865036601c82b702c21dd41a5800d00cb0acc022c24b1da1008637880170b9a00040f2804100423ebc0b3834305660aec1258015003e039c0758be48043000400b81e50e121bc41c486fd00be00e443483fb05ce181429681a6802f005c022935300421c2c38486fd17662ec4000838900e601947d782b710ca04640db8099a4460dd2032c00100be028c67a405f80be3a8c234402180022e4c0169353008a005c6bf87050e1e0b14165802108d22eb40d5404582c2005e091816726a600040228099002e019400681b7028618140b68e27055501960008b9300ca0b04195893d1fa9026628a80c50072163c263861b0bba17b41ed841080cb00045c98032808b00e422a861f002f36c43858d76800300e400b80450002059c0328099021a40dc7f48981021e0362086c06500020b94120409980ca005c0b38001008a030c5f7810d0326260404c81c70e161c2404892a90d5203920e3cf5b1e7d02660008193008a0d2c4c086b9002e00e409f806502ce030c10e8099244e1aa438585472305064e00b810d04c9047638b811c821b005c0b380450692029c0e188751ce5019600b81670002011402082c7021a0cbc0618091043e019405382e880cb043400b816701860cbc022800100820b1c048821f0b9a175c01c80650eea35fa08ec0390eea08e2032c039027e1ae478c82b7134a019422580f0821b011400089a3058e005c01c810d04ca04fc35c8981056e151c873410d808a00044d185cd0bae005c01c8349023a0afc086877501d20a0c0524001802e12a401c81670002046c0acc0c5095232246bf803902b201040f082af05aa081c6d884c70c3617641f8838282b312a40abc03903660b7c1488db0823f12a401c8db1009f0a440d94001802e059c5ff801702ce030c1978203029e12a402282850072358c6268d7f1912013c16c8027038a0784157898b07f200043ce87a30ffa1f042ac8f98808b005c0ab84a90262005c0ab81670952011411180390a56056408d8d63189a35fc062804f05a60b5c6448253032607140f080270a460abc08f807d1b6a162c3df4159865e030c5f7814101ca087c0ac860f1eb62e7a0acc2db03c235fa0abc0170245011600b80450247088c071c00d015304b422e8cf50e1604c2053c0390386029c60880a91f4901162548223008a0bcc020805985ae35fa022c4a90261005e00b828f02ae002c07186d7035a00343b48059025a31e402240e3801605841c4803906f6056416a83231ce606a40ca80e30245056601c81e90365055e0b08389002e056416282cf0de206dc0e3856506ea0a3c159810710ae17e40ab8099206d055e0f38179047e0e24083850302ad0b3e46082c508d648820acc01702b20a360068769026101161208769059e257402286a482b305841c481b70b3e0da40ac81c702f20a320acc1b7071204cc0ac8179038f079c0e38240826710c40db8c67111604ca0acc3890a060562066c64108d600e406682cf1bc50a3e1af828e820b028c6994017820a005c147c3631afd0a361468430802f005c0b08105051e0904181803903ce061402e4017820a0a3c12081e70072005c3b7836b06460c8487380451e8a1a9200bc16105fa005c0db4115899a105a00bc32102c20414147824103ce06140bc804107120b545ea86050862009442b80ff0602045417592cd002d0a3e0828039038a35fc0e383630ede164c8bd828f0a560c1422e812d19e90c1617082b70a8e489a082c36906be0c140e291910b2645d42cf81c50b26176c2b5887b00721b3c73980e901c60b7c209810482fb10c40e28d631b6618bc0be430586060b24120430382c20bf601c84b485ef1c2c25442f3869a0c92175c00b0b9e1b0c264845d029604b469541158072131c3f7811485d321d492c42e5a3221c2c0e342df807246f216dc0390f863f0a15dc6b324b50aa60d6837b0e9e0f2a135cb7112b648d211dc2c916aa17e411d420f841e0b52019c0330059099601c85a0844700bc0a2c1b70626389c0d6413188ba1862022c1e703da011487340d98eea046a067c0b3087e1762059c5e1008239c2052c2710261015618f8c0b11021e3440e88791d1a38c4301871b0a0205141f684350c5a14944a38e670166419c55690970fa6193c21180a503fa11dc02a80d91022033a08fc2230bc201041a68e71023e1d5a11dc2c904c9088e35180410bc102ae16a80ab0701083e85f83808387396c0b3409183f602447d741a5889e070a0acc37b18da0dd209ac2a90861040e08180df04b6365a081cd8302ea361a047c68f020501a60478dfd00d231ea04fc031013d047e2d48f770bb1025e430811e808f011c38686f50075011e6b7809719e900ee023803a812f11cc23c8d730de635f2020c09700820aec6b84131847637da04bc0ef008235b42ea80971ea20104620820f1add))) (q (q (ReplayFast.packedGroup 6 0xe40a2802d02ce0d3400084a9023e0dbc6bf8dad0c3e056c15180c5081a0e0a019c039036618141a88167006612a41b78db106b6187c3fa8c231c6623c41ba4033807206cc0a2802d057e24341208375118605ec27f9283070100b61a8802d026212a4096845d05aa10ec01c81b3079623ac30280470712066467a861f098e1c3438080c511aa0e5a016c2d5061e10ec0a28351007200342548d7f02ce0d5416987f51c6606cc611820e802f192c6d94001802e05841c48045000200b40eb803903660dd490a81070f7a215c44285f90c0a125c99f82d4802f00cc000802d008216bc111805d0042017c00b852b0972069202fc05d09520114019845d056101760198122808b00cc022822301c6000401681db00b60116000802d03b605840228389036e153411d80a112fd0116022805d01fe05841c481b70522215a02ec001005a075c01981db064209840ee85af0f9609fc0ea84b920150116000802d03ae00cc0ed832104c2117467a4033807200cc022802d02c20e2400081d7011203fc12281db064209ec333911f036501160228033048a000401681d703b612a437e8e2b02cd00ce0168001006600b4000805d035e07740ed803909521c243ba85d7027e21849548f310b6a31041178d7280bb00e40b084b5007206cc016816107120dd408380450de21bf4384800103ae076c42b83670c0a180c25882d50702093c47e4045805a0004019c1db1afd00b600085af005a00cc02e800b058a4d040df911702c2017c00986a50b5e445c9a0804480bf13a4378840080bb00cc01680010b5e414423681c1068a01ac0b0805d18f21c24378849b0151017600085af038201ac0b580330026460c022c7090e160752019c02d000200e4022876f0066414404f805d000216bc01981c100d611b40168039008a1dbc7e1802106d235dc22a84451cf226b422e8eac80bb00042d78033242641440168039008a3b2c03d905b05fe0bc40b0836904f612d2019c00100f600b41708033000216bc016800b222e00e4022876f068e3f0c03d832304360bfc02e812b017d017601682e1000205842d7800b037e004c2189117268201141b486310469011600085af1f8601ec016803902ae0c8c10d816103ee414417084b4805b00b4022805b895235fa022c02d1afe00049a980390eea00342488709005a35f46b98d6f08e20f2a01dc031044500b600085af05ee407c01d802d05821be4387846d093604c2016c03b04a6000417b8039036616bc03d8fc3005a36c46c486030c0a060a01dc0010b5e407c17b82d90e1e011401d9341189a049c684404585b21c3c00082d1054216bc80f82f7206e34246d38095027201942e08c4d0e723de201dc03b000216bc6a781c280770b4400081b50c8a07dc16c85af0ba202bc0c482988043178402085d8802f003425482f28003008401d8045002e000407580e70352016c165836906da08747ad80cc80b7058400b800101ce06a41918021008a03ac02d821d04320be41b587690e121bf438b805f0862028c114405b82c20e2400b800106460084022807306da016c17f82f918f21bf40db827d01fe028c827405b8002005c07381a9064603ac10f805b06d60d1c38b80cc80b7005c00080eb07360db427081610712039c0d48021008a4c643b487090de204840db824718ce45f4445846b09360aa2010c045000203ac00b8021064649341a182c50de23ebc762836d043100860108045002e00040758bef01ce059c1978979023a087410f836d05820242010c045000203ac010801702a6260406c8167014e0db417b81c70439011600b800101d62fbc07780e7004200e443d85db0ad216ac022805b17c612942b784db09ce12a41b3836908220c144c5405b846e00e402d4045802e00040758bef0042176c2d5856901ce21ec11b85e107ba00e4022808500b71dbc0664045846e11740968cfd0452076425681cc807700841118059001a1174096813105ee33d2010c00103ca008401d80d9001a04b400b895d0b9a039c0758167014e0cbc5ef81348077008400081e303ca010400b80730076088c0b0838901d606dc051854d013100ee04880e502ce0c8c35740218002022c0f280410bb216a402d80410002022c2ec85a90ad202cc0f280850992052c010805d008a051a010c45d025a33f200bc0010072005c01080810082079404585d9016615a42d485ad098e00ea02dc0390ede088c073805b019b0ddc218403b807200ec042876f1b6203bc6d986491b3902165cf87b9095100ee09684c9007502060108001002e00e42f082df07b60f5404083dd019a04b47518059010a1dbc1a3852b243e45ea067c0eb0201033600080170bc20f741ea83db05be008401c8059010a1dbc06684551a02058405140cd80b20d1c243917b0b22305a042c0391b62115408080e10d15016625480588043000400b8b930072008402e85e105be0f6c04284a902ce36c49ad8454810b21b4019406585160f640bd833a80bb01040f2808b019d00860008017007200843b784a90696017402081e501163c1405987b900c9017600b80210952002c01c876f0002178417083dd243a01747dd846880bb06345f14021802e008401c811b02b2059a010c03902c2017200bc01700420334042867306860bbc9a9926c810b000400b81e5019a03640428039021a) (ReplayFast.packedGroup 6 0x24e433800081232094000408f92420002044cb650001021644d800081030dfc000407fa68e000203ed339000101ee293800080f312dc000407589860002035c4c10001019e25e800080cb141400040618a52000202fc76300010176224800080b7111c00040598886000202bc767000101462ab8000809f1554000404b8a860002023c5410001010628380008077037c6dc403980a2122a01bc53d000100ce7c584d6805f0594000402d8002141c2d48f5b0a7618fa014c0010a0e16a413c4027928a0002011c1630001007e3018a688033154c00040098aa20002002c00102fe10bc02b400392c600060018161071200040018009005a00e40d98375032a47ec24b4001886206dc000844100120dd400181610712000490a80370f65000e1118001836e00b400080031356059c061832f001a00241ce802f07960dd4288817102be10c400280ff021619d41c0855b00320a5c26284451df61a1c1b940198a42082c3fc878d0fea03cc3f98e8d062608cc12a81771856387c3298093084601e402581690bf6035426787850196429a001c0030072002425a400382c2000401c802d01860cbc0048171005e001409787f50fbe38cc0d9836f06ea2e8c2fc80f480030024000800305a6016a001c00906060006146800d003204b422e86d7000204c40dd8cf50e1a1c0437a8d051a0e15f42ce816719fa000400181b103fe03bc61b4003805a030c641814f038a080c045915d186e214c42a80270f3e3d2c056800300f90066004812d08ba0b4467a4009805a2ffc0b38009004600cc01680010072006427482bd048a0d0c802886d0ede1bcc37586b30d7607d404791671fea4c64076817e803306dc0b080a30712002400c802d0072007c012913910ae028407f802905020d7c1b488e91a6100a6011816100760e2200fc0190c060e02004c02302c20e2401d8023006600241208019000200e415e829f06d205f436a863d01de144a004c009005a0ca4000818511fe0b248aa801e804701d40164019801200b419480010032061401188ff0592007c8aa8fb08047088c01680c70032394c93080090002008c0148151059a0034600807f025a0d3c0b34029805a12a40a08130804700b40848166803300640b38bff0059006601680c7263200240198329000200e400c80290046010427482bd048a0d0c5f5876f024244d40c08be3008e11840a580970992382470c84211965011e01680c70002111405d801b1e620c2a020c023001200cc00c8029005a435403a80390c821dbc0be837704b1008e00c816107120b2c011812d001a00ee01981330059008e1658033005a0ca4735813280330584016803b05fe0be40fd8023059631e4347876910c60062011c02d007607ec17c80330072008c274814910da0af4802876f03721b040b789a503224cfa011c161004500ee0b0802d018e4c64194821909c22194011c0a31d590066019864108d6010416580a31a290026019802d065200240088019029a07e401184e1008e21940b081290076190423580a31a05010601c876f020900ee02080470022006401683290012008c270814d03f2219409480b70076026c1a3827504d2039c074821707060952023c041005a07e419480b7043e17e4729814d003200440198039036609947df843102520164149800d228211741c489fb19e9010601681f9065202dc5dd821f1ca6053400c8011006600e47d2804104ca3efc218812900b2003422e86311a050106019802d03f202dc729801100720ca410f87c3037e00ec0048019004613840a6800110ca04a4020804704ea039c07492bf00cd011e0208011003200b41948009004613840a681f910ca00cc05b8e530072087c3e181bf0076034c00083470316011607392be808300b4194801100120064011814d03f202dc5dd821f00723e940198269068e0d8411c403b805a00e405e8532806700b41948039006602e406d8532806700b40198061059200b40188039006622fc3b781610016028c1a281f7007603748dc8d08807700b40188039006622fc3b78345001608240fb83290c8a243c8da82f5042a1aaa019c03b005b01ac032804f006600b400580a300ba1c8c02f8389008e00940008039036612d442b804101fe090428682c9008a056c12882551a22376c6e98dcd081204b2035c04f0712011c03580ab227101ae02783890072045427d406586de017e019802d00160a3402ec2d5009e0e2401c81b306f607a40d6404f82c200b2023c039009d00b6016802e806700cc21840458002111404591d103da124409e404180020172019c0410066000401c8047008a01742144045808e0b5402283890066181441a88810f1a0dbc2e2855b0ca101762e2837921b9011e019836f05aa01141c480410066000401c81b717aa05e40238241011607bc16484b4808f0b5402283890c0a056c12a84e2808b0584020c03305aa00b401c8a7103a612a43028db104ba1a6a019c02d005e10c40b0838900660d1c3b4800d18f204c474a809d040a333a019c2d502c20e2418d8039036606b4302850317aa0a1c42b817906f603fc083808906e900b6016800505aa06dc4758389086207c430291b1041a1fd405084d31dea0dd2016c2d5028a00e41a8802d02ce06cc3028033057e09041ad88c30ff213fc3c6838103420a52019c03306a2)) (q (ReplayFast.packedGroup 6 0x1ac000401d80462714003805f1362006642d89c680030014004810101d600d41b9807d1cf2010429d802300023a6c37e8ecb0c421a1432e85c90026024487f40178ad6002c01c4011800a024c137400980220064004400d800a36740738ca123ae00241e783d5011635fc017801700c60f541e785130b663a6437b800d1715002600e800900c60014061401d802201d4002800900d200ec07380b3004100260088009005600b42de801d011e0e5a016c02b005a097c0cb8df6805b16f400e85b318ea192c63f402b805a31d4138802d005631f2016c02d006e384a016c02d006f00ac052402d849a013a015c08f264d00a6035809b1d35006e03d80670139005603280c108163dba005c00b012d003e03092c28017003c0058002801f0714002808d0016003c01b83de801f0714007802b0021003e007806d038a001407584131df60f7402084e700a20fc42e5802d002a0da402b82ad119d00560e2806d000a0f7402080eb1df6139c028803d07e2172c007801b08263c24014801509d600b4005802f054e00fc003877122f20bb417c805304ee086201fc02f0c36017c39a8b4101ee37546ef86db1bc100a60e283f109e2139c002802d025a3b4407d84a5005e2d043b886171ffe35e48a8829b093a131a00dc1c5000a002c00d8037002201b403d804100a200f40758f751df5006e0e2801b0022002c383400f812e002c0e28005001e006c1ef400f800a00a400780e7046e05ac2d78349016100a62c79342801f095c014400b838a025c01f8043001e002c2d985bb006e05740e2838309ce0fc42af809d00b20da402b810109d601040228735119d015e02b84a505ad01163b887010a8900de0e2801a8017025c01f8101038a010c00780590b4a0a5c005803707a6019c7c580f0806f0e0c1f984e709d601640e28035013a3ccc0ae83690ee2011416b400b87060fcc2758059038a12442368ff500ce00d40058037008b021c064400b80b201040238be300161dc2021c5ad070604041f885cb1f8500fe04b803f01d6028c04b803f01d6016401a403f812e0f442d6839b001e016402081c5007e005429d85ef0bd6176c021806f1fea309c476404387360b9201fc5910b1e0002007c1c5012e026401f8059008a157c1c783930cb2010c2fc91310cf20e0c27583f3001e00d48188077244a091c07e807f11d1003e0e2855f071e0e4c021865900b201d40078bab1e7a131c00c8116801f0714898838307e613ac2fc8679005e0b6416b818f11d20a6c7c9800e8087196402c810121e239e4021878307e606740cd800f04c6217c07e807f853604b2022c1c5012e01640228099002a165c080807f07a6028e03384910145011602080448133016402085ad0b260054022c3f10a7644c477d403f812e01640e280ab0132011405a803f014e3fbc84084eb04ed02663728034808b025c02c80c7082602644d285670b76011411b40ab812e0f4c033849100322f5a053c059014d028e00c86d4812f0714046c01b002101fe0758034802f367400b8dac80f3158c8ed406d8b1e033a034c005011d017605b8a8680b729c44dc9139003f007c538404f98ca065c6ff404d87e20fcc00a8395001d011e03d806700a100de02085b304f10076023801d006e089463e40479c26381c1188c74806f088400e401b80d6006c023805a805701d42f0401b80360064002807900d624bc02680f0803701e4035805d000a4c9c00d805d000a01ac00c8079006e013c99380c300da00ac07585f90816009422c8ce90b0a03141218c6480bb011c07580050279016e002803b807602fc0de82431b1d013e00c807500d6013c2f080050512384a027c07500d6178400c804f04ce36b2027c211141d013603180c2808f01d403585e08077001405e8d96803b38340cb8c6e80373d7400d40118076013400e8005008e039c1cd8010809b00740028035009e013406f817501ce329a026c04f000a00d400e80e70099013e0028035003a24a40028035003a039c6598243194900760238005003a02ac031804f0076107c7d38e19048637ea00ec01d008d013e01d80051b2900ee01d8047800a04da01dc03b000a0e6c057403b800a040a00ec39b000a00ec00e88a10e1601fa008cca5195a06f4657400580ba0024023800500223ae49938085170e113c37680b8802303bc027800900ba01a2002c005004603bc023800900ca03b402d805d1ea2025c7ae8bb71f4e113c00880a31dc2004c27a92cf056a009498c914f03d6023204bc047009e0024032805b00ba025c065802500723ad41cb8011015a113c87a872109e9032e6d880979b5a191c6d9400580ba00240778004804300842d785a9046e025c13940c580e633a40cb85848187023c1cc40bf9b06361c1108d80817b362c0fe8d82815702ac05f8175017902fe05f821301be37aa05fcdf10396381205ec0ab045a096c6f340bb8082053473040ad80f602b205cc07b004202cc60240b7903228ba056c06501a100ee05680b7042600ea05bcdbb0396370a057c0af0426037c6c040af9b16072c6c140ad9b8a372c0de8dbc815702ac6f78de9044237e2055c0ab1c0607f470740ab837a090c704400192660002054c2c30001029e152800081473ed4000409f8402000204ec2270001026e0cf8000813315e400040978b12000204ac4d90001) (q (ReplayFast.packedGroup 5 0x38cc16e89c501020062005c00b0392000a005c00900d600140058081000e000c000805c8017003400183110016389c54d400b801a000c18880010016389c543400d80060004006800f150a2064516400f8002003411e8003256e4502006c02f001201ac0028065012601840018311000200345418a852432140c525803110420d5c601908b0fea17e40508187012a2b94894819114fe283c00884ad2189003600183110002140400680ff094e055400987b50f7a294c3fa888500623c3c19e400d801201ac00280650126000c1888001001a2a5c0098a530062092452083570d4e1fd43fc80a10f6a1f443c6828104da05e40c28191142e17140e881cf03e601cc09d81a30c4a4aa46cf8a632022003a009c50124e10036001800ba56e17fa001c00900d60194000802f004600144dc8a69000629c400f805b0bfe215c4c28025014221fc07f810714421f3c523828102f20614505800b012600c45378a350b8a07440e780730276068c95480d70152295c14d88e88017000c0178023137200045388a6900aa29ca001c02f000229a401189b9000e103a000c003005e0004538800b001201ac24f400b800600bc01189b88007000c000c0010012001403580f90b4a0dcc00680eb0e6a2352001c013002a11bc004806b00020104002800b119e03ac01a858f0005002e004806b000200142ca80030116285c00580170cfe01e47994003801201ac00085f9000a000c1b98035121203c405080c7145a39d4106803314810056004806b08de00042fc849f002a199c95b8f0c802b002403580010bf201040118005119e028407580c700060dcc01a89b12532083401989b28027004c00d80410012001400a8047106e2a3200ac00900d600042fc8025008200bc0028015151a021438f8ba50b2a1a143b8800b05f608ac50b811103bd0056004800702260cd415c4013803600042fc80250082008c004800500d60084014804b0026007454687210e6a0054467401d804600a40098021009600240358001005e001404f8085089e00743a38a530b2a0a740138499070a0e3c75186230b92021c77d80f1052e0fac2f680d30ee21294312802d26420b8c02487dd0fca3a343c7802a805b1fcc3fa8e8d0f6a00ae21684cb0bd100a6010800900d6000400280891d3611a407584510e6a160401a4021801201ac0208023000a00340238029002643fa00dc01b062600042fc8023001201ac24f89bf136a02143338f0d10fe22143f0879100920b8c990401b8e5200042fc8025008200bc0118009000a01ac24f8071137e01ec00d808501062e9422787710b2a1a1439184a3009a02ec0b940018012) (ReplayFast.packedGroup 1 0x80230006002c4de8005000e1d1c4e292b71815001600480030002002c011806b136226f4002835b0fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30917 : (runProg 6 (evenMask 217) (s30917,get4 s30917 0) p30917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,Z5191,Z1091,Z1091⟩,⟨Z1943,Z6570,Z1943,Z1943⟩,⟨(R u56 Z2746 56),(R (R Z7762 u64 64) u98 98),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u72 Z174 72),Z3877,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1358,(R (R Z5280 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2218,(R (R Z6905 u24 24) u88 88),Z2218,Z2218⟩,(R u106 Z2978 106)⟩,⟨⟨(R u12 Z460 12),(R (R Z4248 u15 15) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1494 93),Z5602,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z7338 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3091⟩,⟨⟨Z907,Z4604,Z907,Z907⟩,⟨(R Z1736 u42 42),(R Z6190 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2526 49),(R (R (R Z7643 u24 24) u88 88) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R Z5211 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u39 Z1996 39),Z6638,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2785⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,⟨Z1395,Z5322,Z1395,Z1395⟩,⟨Z2242,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2242,Z2242⟩,Z3006⟩,⟨⟨(R u12 Z521 12),Z4332,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1527 93),Z5700,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7362,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z936,Z4706,Z936,Z936⟩,⟨Z1818,(R (R Z6401 u24 24) u88 88),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2047 56),(R (R (R Z6818 u24 24) u28 28) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u72 Z286 72),(R (R Z4196 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1443,Z5433,Z1443,Z1443⟩,⟨(R u106 Z2279 106),(R Z7216 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3038⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4436,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),Z5816,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R (R Z7505 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3208⟩,⟨⟨Z986,(R (R Z5068 u15 15) u79 79),Z986,Z986⟩,⟨Z1834,(R (R Z6466 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u56 Z2639 56),(R (R Z7692 u28 28) u98 98),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1333 u28 28),(R (R Z5255 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2178 106),(R Z6841 u98 98),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z380 72),(R (R Z4217 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z7257,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4542,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1639,(R Z6026 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2507 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3291⟩,⟨⟨Z1030,Z5127,Z1030,Z1030⟩,⟨(R Z1866 u98 98),(R Z6522 u28 28),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2679 u120 120),(R Z7728 u28 28),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),(R (R Z5196 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1953,Z6578,Z1953,Z1953⟩,⟨Z2754,Z7776,Z2754,Z2754⟩⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1380,(R (R Z5298 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2223,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2223,Z2223⟩,(R u106 Z2984 106)⟩,⟨⟨Z491,Z4254,Z491,Z491⟩,⟨(R u93 Z1499 93),Z5619,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3095⟩,⟨⟨Z922,Z4618,Z922,Z922⟩,⟨(R u39 Z1782 39),(R (R Z6246 u24 24) u88 88),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R Z5217 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u39 Z2001 39),Z6666,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u56 Z2791 56)⟩,⟨⟨Z266,Z4152,Z266,Z266⟩,⟨Z1402,Z5347,Z1402,Z1402⟩,⟨Z2250,(R (R Z7136 u64 64) u98 98),Z2250,Z2250⟩,Z3012⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4352,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),Z5720,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R Z7376 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3158⟩,⟨⟨Z962,Z4727,Z962,Z962⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3403⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2074 72),(R (R Z6822 u24 24) u88 88),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u56 Z2843 56)⟩,⟨⟨Z290,(R (R Z4202 u15 15) u79 79),Z290,Z290⟩,⟨Z1450,Z5443,Z1450,Z1450⟩,⟨(R Z2293 u76 76),(R (R Z7230 u24 24) u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3045⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4468,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z5866,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),(R (R Z7509 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3233 u64 64)⟩,⟨⟨Z993,Z5073,Z993,Z993⟩,⟨Z1838,(R (R Z6474 u24 24) u88 88),Z1838,Z1838⟩,⟨Z2652,(R Z7703 u28 28),Z2652,Z2652⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R (R Z5259 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6849,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z2947⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4230 u15 15) u79 79),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1477 29),Z5511,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z7271 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z830,Z4553,Z830,Z830⟩,⟨(R u80 Z1651 80),Z6046,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2511 113),Z7615,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3297⟩,⟨⟨(R Z1037 u88 88),Z5142,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1870 u98 98),(R Z6534 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2705,(R Z7734 u98 98),Z2705,Z2705⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R (R Z5202 u15 15) u79 79),Z1127,Z1127⟩,⟨(R Z1972 u98 98),(R Z6600 u64 64),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2777,(R Z7802 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1384 u28 28),(R (R Z5304 u15 15) u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2232,(R Z7015 u64 64),Z2232,Z2232⟩,(R u106 Z2988 106)⟩,⟨⟨(R u106 Z503 106),Z4278,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1503 29),Z5638,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7347 u28 28),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3099⟩,⟨⟨Z927,Z4682,Z927,Z927⟩,⟨Z1800,Z6258,Z1800,Z1800⟩,⟨(R u113 Z2550 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5222 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u39 Z2031 39),(R (R Z6752 u24 24) u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R Z270 u8 8),Z4178,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1407,Z5379,Z1407,Z1407⟩,⟨(R u12 Z2261 12),Z7146,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3026⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4366,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1535 93),Z5774,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),(R Z7391 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨Z971,(R (R Z5058 u15 15) u79 79),Z971,Z971⟩,⟨Z1826,(R (R (R Z6450 u24 24) u28 28) u88 88),Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R (R Z5244 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6831 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z298,(R (R Z4208 u15 15) u79 79),Z298,Z298⟩,⟨(R Z1460 u76 76),Z5459,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2300 45),(R Z7240 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3049⟩,⟨⟨(R Z692 u16 16),Z4494,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1606,(R (R Z5984 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u80 Z2479 80),(R (R Z7521 u28 28) u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3242⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5086,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1852,(R (R Z6482 u24 24) u88 88),Z1852,Z1852⟩,⟨Z2668,(R Z7708 u28 28),Z2668,Z2668⟩,Z3512⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨Z1348,(R (R Z5266 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2197,Z6856,Z2197,Z2197⟩,Z2959⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4234 u15 15) u79 79),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1486 93),Z5574,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3083⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4580,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6058 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z7635 u24 24) u28 28) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u29 Z1044 29),Z5156,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6542 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z7742 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R (R Z5207 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u98 98),Z6614,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2781 u120 120),Z7819,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4123 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1391,(R (R Z5311 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2238,(R (R Z7083 u24 24) u88 88),Z2238,Z2238⟩,(R u106 Z2992 106)⟩,⟨⟨Z512,Z4320,Z512,Z512⟩,⟨(R u29 Z1507 29),Z5645,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R (R Z7352 u28 28) u64 64),Z2382,Z2382⟩,Z3105⟩,⟨⟨Z931,Z4691,Z931,Z931⟩,⟨(R Z1813 u103 103),(R (R Z6354 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R (R Z5226 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6768 u28 28),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2831⟩,⟨⟨(R u72 Z277 72),Z4188,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1411,Z5403,Z1411,Z1411⟩,⟨(R u106 Z2270 106),(R Z7177 u28 28),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3032⟩,⟨⟨(R u12 Z574 12),Z4418,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1555 29),Z5804,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7501 u24 24) u28 28) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3199⟩,⟨⟨Z982,(R (R Z5062 u15 15) u79 79),Z982,Z982⟩,⟨Z1830,(R (R Z6458 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R (R Z7688 u28 28) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),(R (R Z5248 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2166 106),(R Z6835 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2893⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4212 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1465 u76 76),Z5494,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2312 45),(R (R Z7247 u28 28) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3054⟩,⟨⟨(R u80 Z708 80),Z4516,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5996,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3259⟩,⟨⟨Z1023,Z5100,Z1023,Z1023⟩,⟨Z1862,(R (R (R Z6489 u24 24) u64 64) u88 88),Z1862,Z1862⟩,⟨(R Z2675 u120 120),(R (R Z7717 u28 28) u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3873,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1354,(R (R Z5274 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2209,Z6864,Z2209,Z2209⟩,Z2968⟩,⟨⟨(R u65 Z441 65),(R (R Z4243 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5585,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z7334 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3087⟩,⟨⟨Z883,Z4588,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6122 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z7639 u24 24) u28 28) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u93 Z1076 93),Z5163,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z6562 u98 98),Z1924,Z1924⟩,⟨Z2734,(R Z7748 u98 98),Z2734,Z2734⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R Z5193 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1945,Z6572,Z1945,Z1945⟩,⟨(R u56 Z2748 56),Z7769,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z177,Z3878,Z177,Z177⟩,⟨Z1359,(R (R Z5282 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2219,(R (R Z6920 u24 24) u88 88),Z2219,Z2219⟩,Z2979⟩,⟨⟨(R u12 Z462 12),(R (R Z4250 u15 15) u79 79),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1495 93),Z5603,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z7339 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3092⟩,⟨⟨Z908,Z4610,Z908,Z908⟩,⟨(R Z1737 u42 42),(R Z6191 u28 28),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),(R (R (R Z7644 u24 24) u88 88) u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),(R (R Z5212 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1998 39),(R Z6650 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2786 u120 120)⟩,⟨⟨Z255,Z4140,Z255,Z255⟩,⟨Z1396,Z5325,Z1396,Z1396⟩,⟨Z2247,(R Z7129 u98 98),Z2247,Z2247⟩,Z3007⟩,⟨⟨(R u12 Z522 12),Z4334,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),Z5701,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z7364,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨Z1819,(R (R Z6402 u24 24) u88 88),Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R (R Z7669 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1260 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2067,(R (R (R Z6819 u24 24) u88 88) u98 98),Z2067,Z2067⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u72 Z287 72),(R (R Z4198 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1444,Z5437,Z1444,Z1444⟩,⟨(R u106 Z2280 106),(R (R (R Z7227 u24 24) u28 28) u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3042⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4446,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1580 93),Z5854,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),(R (R Z7506 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3209⟩,⟨⟨Z988,(R (R Z5070 u15 15) u79 79),Z988,Z988⟩,⟨Z1835,(R (R Z6468 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u56 Z2645 56),(R Z7697 u28 28),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,(R (R Z5256 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z6842 u98 98),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4218 u15 15) u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1473 29),Z5502,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z7259,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4546,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1642 80),Z6030,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2508 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3293⟩,⟨⟨Z1031,Z5136,Z1031,Z1031⟩,⟨(R Z1867 u98 98),(R Z6524 u28 28),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2680 u120 120),(R (R Z7729 u28 28) u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1118 u24 24),(R (R Z5197 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1960,Z6586,Z1960,Z1960⟩,⟨Z2768,(R Z7781 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z186 72),Z3882,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1381 u28 28),(R (R Z5300 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,(R (R Z7000 u64 64) u98 98),Z2224,Z2224⟩,Z2985⟩,⟨⟨(R u106 Z492 106),Z4266,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1500,Z5620,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z7344 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3096⟩,⟨⟨Z923,Z4619,Z923,Z923⟩,⟨(R u39 Z1783 39),(R (R Z6247 u24 24) u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2531 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1170 u24 24),(R (R Z5219 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2002 39),Z6694,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u56 (R u39 Z2793 39) 56)⟩,⟨⟨Z267,Z4156,Z267,Z267⟩,⟨Z1403,Z5358,Z1403,Z1403⟩,⟨(R u12 Z2251 12),Z7137,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3016⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4358,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),Z5723,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z7378,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z967,Z4730,Z967,Z967⟩,⟨Z1823,Z6426,Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6823 u24 24) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u56 Z2846 56)⟩,⟨⟨Z291,(R (R Z4203 u15 15) u79 79),Z291,Z291⟩,⟨Z1452,Z5449,Z1452,Z1452⟩,⟨(R u45 Z2297 45),(R (R Z7231 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3046⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z5867,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),(R (R Z7510 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3234 u64 64)⟩,⟨⟨Z999,Z5078,Z999,Z999⟩,⟨Z1839,(R (R Z6476 u24 24) u88 88),Z1839,Z1839⟩,⟨Z2662,(R Z7705 u28 28),Z2662,Z2662⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R (R Z5262 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6850,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z2950⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4231 u15 15) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1483 29),Z5537,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z7277 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3079⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z6050,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z7617 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3302⟩,⟨⟨(R Z1038 u88 88),Z5143,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,(R Z6536 u98 98),Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R Z7735 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R (R Z5203 u15 15) u79 79),Z1128,Z1128⟩,⟨(R Z1973 u98 98),Z6602,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2778,(R Z7807 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z201 1),Z3938,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1385 u28 28),(R (R Z5305 u15 15) u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2235,(R Z7021 u64 64),Z2235,Z2235⟩,(R u106 Z2989 106)⟩,⟨⟨(R u106 Z504 106),Z4280,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1504 29),Z5641,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R Z7348 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3101⟩,⟨⟨Z928,Z4684,Z928,Z928⟩,⟨Z1801,Z6270,Z1801,Z1801⟩,⟨(R u113 Z2552 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R (R Z5223 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2032 39),(R Z6753 u28 28),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u39 Z2804 39)⟩,⟨⟨(R Z271 u8 8),Z4180,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1408,Z5380,Z1408,Z1408⟩,⟨(R u12 Z2262 12),Z7152,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3029⟩,⟨⟨(R Z564 u79 79),Z4368,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1536 93),Z5776,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2457 u16 16),(R Z7394 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3183⟩,⟨⟨Z972,(R (R Z5059 u15 15) u79 79),Z972,Z972⟩,⟨Z1827,(R (R (R Z6452 u24 24) u28 28) u88 88),Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R (R Z5245 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6832 u28 28),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z300,(R (R Z4209 u15 15) u79 79),Z300,Z300⟩,⟨(R Z1462 u76 76),Z5461,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2301 45),(R Z7241 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3050⟩,⟨⟨(R Z693 u16 16),Z4502,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5990 u98 98),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u80 Z2480 80),(R Z7551 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3243⟩,⟨⟨Z1017,Z5089,Z1017,Z1017⟩,⟨Z1853,(R (R Z6484 u24 24) u88 88),Z1853,Z1853⟩,⟨Z2669,(R Z7712 u28 28),Z2669,Z2669⟩,Z3522⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1349,(R (R Z5267 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2198,Z6857,Z2198,Z2198⟩,Z2961⟩,⟨⟨Z429,(R (R Z4235 u15 15) u79 79),Z429,Z429⟩,⟨(R u93 Z1487 93),Z5576,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z7324,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3084⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4582,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6062 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z7636 u24 24) u28 28) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3313⟩,⟨⟨(R u29 Z1057 29),Z5159,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R Z6544 u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R Z7744 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1983 39),Z6616,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2782 u120 120),(R Z7822 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4124 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,(R (R Z5312 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2239,(R Z7084 u28 28),Z2239,Z2239⟩,Z2994⟩,⟨⟨(R u12 Z515 12),Z4322,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1508 29),Z5646,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R Z7353 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z932,Z4700,Z932,Z932⟩,⟨(R Z1814 u103 103),(R (R Z6356 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R (R Z7663 u24 24) u88 88),Z2575,Z2575⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),(R (R Z5229 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6771,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z282,(R (R Z4190 u15 15) u79 79),Z282,Z282⟩,⟨Z1412,Z5409,Z1412,Z1412⟩,⟨(R u106 Z2271 106),Z7180,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3034⟩,⟨⟨(R u12 Z580 12),Z4422,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1557 29),Z5809,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7502 u24 24) u88 88) u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3205⟩,⟨⟨Z983,(R (R Z5063 u15 15) u79 79),Z983,Z983⟩,⟨Z1831,(R (R Z6460 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R (R Z7689 u28 28) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1329 u28 28),(R (R Z5249 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2172 106),(R (R Z6838 u28 28) u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z329 72),(R (R Z4214 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),Z5496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z7248 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3055⟩,⟨⟨(R u80 Z709 80),Z4518,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6002,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2498 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3260⟩,⟨⟨Z1024,Z5118,Z1024,Z1024⟩,⟨Z1863,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1863,Z1863⟩,⟨(R Z2676 u120 120),(R Z7718 u28 28),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1355,(R (R Z5275 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2212,(R Z6868 u64 64),Z2212,Z2212⟩,(R Z2970 u42 42)⟩,⟨⟨(R u65 Z446 65),(R (R Z4244 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z5586,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R (R Z7335 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3088⟩,⟨⟨Z894,Z4598,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z7640 u24 24) u28 28) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3317⟩,⟨⟨(R u93 Z1077 93),Z5164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z6566 u64 64) u98 98),Z1936,Z1936⟩,⟨(R u56 Z2736 56),(R Z7750 u98 98),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z5194 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1946,Z6574,Z1946,Z1946⟩,⟨(R u56 Z2749 56),Z7770,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z179 72),Z3879,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1360,(R (R Z5283 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2220,(R (R Z6947 u24 24) u88 88),Z2220,Z2220⟩,(R u106 Z2982 106)⟩,⟨⟨(R u12 Z470 12),(R (R Z4251 u15 15) u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1496 93),Z5615,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7340 u24 24) u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3093⟩,⟨⟨Z920,Z4612,Z920,Z920⟩,⟨Z1765,(R Z6192 u28 28),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R (R Z7645 u24 24) u88 88) u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z1148,(R (R Z5213 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u39 Z1999 39),(R Z6652 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2787⟩,⟨⟨Z256,Z4142,Z256,Z256⟩,⟨Z1400,Z5330,Z1400,Z1400⟩,⟨Z2248,(R Z7130 u98 98),Z2248,Z2248⟩,Z3009⟩,⟨⟨Z554,Z4336,Z554,Z554⟩,⟨(R u93 Z1529 93),Z5714,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7370,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z959,Z4722,Z959,Z959⟩,⟨Z1820,(R (R Z6404 u24 24) u88 88),Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R (R Z7671 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2069 72),(R (R Z6820 u24 24) u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u72 Z288 72),(R (R Z4199 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1446,Z5438,Z1446,Z1446⟩,⟨(R u106 Z2282 106),(R (R (R Z7228 u24 24) u88 88) u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3043⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z5856,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R (R Z7507 u24 24) u88 88),Z2472,Z2472⟩,Z3211⟩,⟨⟨Z989,(R (R Z5071 u15 15) u79 79),Z989,Z989⟩,⟨Z1836,(R (R Z6470 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u56 Z2646 56),(R Z7698 u28 28),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,(R (R Z5257 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z6847 u64 64) u98 98),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z2942⟩,⟨⟨(R u72 Z383 72),(R (R Z4219 u15 15) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1475 29),Z5507,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z7265,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4547,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1644 80),Z6034,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2509 113),(R (R Z7587 u28 28) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3294⟩,⟨⟨Z1035,Z5138,Z1035,Z1035⟩,⟨(R Z1868 u98 98),(R Z6526 u28 28),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2682 49),(R (R Z7731 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),(R (R Z5198 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1966,Z6594,Z1966,Z1966⟩,⟨Z2769,(R Z7786 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z191 u76 76),Z3883,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1382 u28 28),(R (R Z5301 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2225,Z7001,Z2225,Z2225⟩,(R u106 Z2986 106)⟩,⟨⟨(R u106 Z495 106),Z4274,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1501 29),Z5622,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7345 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3097⟩,⟨⟨Z924,Z4620,Z924,Z924⟩,⟨Z1789,(R (R Z6248 u24 24) u88 88),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u24 24),(R (R Z5220 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2003 39),Z6723,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨(R Z268 u8 8),Z4166,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1404,Z5373,Z1404,Z1404⟩,⟨(R u12 Z2252 12),Z7138,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3018⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4362,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1533 93),Z5740,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7382 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,(R Z3180 u64 64)⟩,⟨⟨Z968,Z4732,Z968,Z968⟩,⟨Z1824,Z6434,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u56 Z2852 56)⟩,⟨⟨Z292,(R (R Z4204 u15 15) u79 79),Z292,Z292⟩,⟨Z1454,Z5454,Z1454,Z1454⟩,⟨(R u45 Z2298 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3047⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4474,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5906 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2477 80),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1005,Z5079,Z1005,Z1005⟩,⟨Z1850,(R (R Z6478 u24 24) u88 88),Z1850,Z1850⟩,⟨Z2663,(R Z7706 u28 28),Z2663,Z2663⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1346,(R (R Z5263 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6851,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,Z2953⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4232 u15 15) u79 79),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1484 93),Z5557,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z7282 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3080⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z6054 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7633 u24 24) u28 28) u88 88) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3303⟩,⟨⟨(R Z1040 u88 88),Z5148,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6538 u98 98),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R (R Z7740 u64 64) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,(R (R Z5205 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1974,Z6604,Z1974,Z1974⟩,⟨Z2779,(R Z7811 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z3963,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,(R (R Z5306 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2236,(R Z7030 u64 64),Z2236,Z2236⟩,Z2990⟩,⟨⟨(R u106 Z505 106),Z4296,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1505 29),Z5642,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R Z7349 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3102⟩,⟨⟨Z929,Z4686,Z929,Z929⟩,⟨Z1811,Z6278,Z1811,Z1811⟩,⟨(R u113 Z2553 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),(R (R Z5224 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6756,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z273 u8 8),Z4184,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1409,Z5385,Z1409,Z1409⟩,⟨(R Z2263 u42 42),(R Z7157 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3030⟩,⟨⟨(R u12 Z567 12),Z4374,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7397 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3195⟩,⟨⟨Z979,(R (R Z5060 u15 15) u79 79),Z979,Z979⟩,⟨Z1828,(R (R (R Z6454 u24 24) u88 88) u98 98),Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R (R Z5246 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R Z6833 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R u39 Z316 39),(R (R Z4210 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1463 u76 76),Z5463,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2303 45),(R Z7243 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3051⟩,⟨⟨(R Z694 u16 16),Z4506,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5992 u98 98),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2481 80),(R (R (R Z7567 u24 24) u28 28) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3245⟩,⟨⟨Z1018,Z5092,Z1018,Z1018⟩,⟨Z1854,(R (R Z6486 u24 24) u88 88),Z1854,Z1854⟩,⟨Z2670,(R Z7714 u28 28),Z2670,Z2670⟩,Z3528⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3866,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1350,(R (R Z5268 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2199,(R Z6862 u64 64),Z2199,Z2199⟩,Z2964⟩,⟨⟨(R u65 Z434 65),(R (R Z4236 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5578,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7332 u24 24) u28 28) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3085⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6078,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z7637 u24 24) u28 28) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3314 u120 120)⟩,⟨⟨Z1065,Z5160,Z1065,Z1065⟩,⟨(R u109 Z1917 109),(R Z6554 u98 98),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),(R Z7746 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R (R Z5209 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1984 39),(R Z6626 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,Z5317,Z1393,Z1393⟩,⟨Z2240,Z7099,Z2240,Z2240⟩,Z2999⟩,⟨⟨(R u12 Z516 12),Z4323,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1509 29),Z5652,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7354 u98 98),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z933,Z4702,Z933,Z933⟩,⟨Z1815,(R Z6358 u28 28),Z1815,Z1815⟩,⟨(R u49 Z2577 49),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R (R Z5230 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u56 Z2042 56),(R (R Z6794 u24 24) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z2835 u120 120)⟩,⟨⟨Z283,(R (R Z4194 u15 15) u79 79),Z283,Z283⟩,⟨Z1440,Z5410,Z1440,Z1440⟩,⟨Z2273,(R (R Z7203 u24 24) u88 88),Z2273,Z2273⟩,Z3035⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4426,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z5810,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2468 80),(R (R Z7503 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3206⟩,⟨⟨Z984,(R (R Z5064 u15 15) u79 79),Z984,Z984⟩,⟨Z1832,(R (R Z6462 u24 24) u88 88),Z1832,Z1832⟩,⟨Z2628,(R (R Z7690 u28 28) u98 98),Z2628,Z2628⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1330 u28 28),(R (R Z5252 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2174 106),(R Z6839 u98 98),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z332 72),(R (R Z4215 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1470 29),Z5498,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z7249 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3060⟩,⟨⟨(R u80 Z712 80),Z4520,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6004,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3261⟩,⟨⟨Z1025,Z5122,Z1025,Z1025⟩,⟨Z1864,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1864,Z1864⟩,⟨(R Z2677 u120 120),(R (R Z7722 u28 28) u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3563⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1356,(R (R Z5276 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2214,(R Z6873 u64 64),Z2214,Z2214⟩,Z2973⟩,⟨⟨Z455,(R (R Z4246 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1492 93),Z5593,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3089⟩,⟨⟨Z900,Z4600,Z900,Z900⟩,⟨(R Z1734 u42 42),(R (R Z6186 u24 24) u88 88),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2524 49),(R (R (R Z7641 u24 24) u28 28) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u93 Z1082 93),Z5184,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R (R Z6567 u64 64) u98 98),Z1937,Z1937⟩,⟨(R u56 Z2737 56),(R (R Z7753 u64 64) u98 98),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5195 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1948,Z6576,Z1948,Z1948⟩,⟨(R u56 Z2750 56),(R Z7775 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z180 72),Z3880,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1375,(R (R Z5284 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2222,(R (R (R Z6971 u24 24) u28 28) u88 88),Z2222,Z2222⟩,Z2983⟩,⟨⟨(R u12 Z471 12),(R (R Z4252 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1497 93),Z5616,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3094⟩,⟨⟨Z921,Z4616,Z921,Z921⟩,⟨(R u39 Z1770 39),(R (R Z6245 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2529 49),(R (R (R Z7646 u24 24) u88 88) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R (R Z5216 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u39 Z2000 39),Z6656,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u56 (R u39 Z2790 39) 56)⟩,⟨⟨Z257,Z4146,Z257,Z257⟩,⟨Z1401,Z5335,Z1401,Z1401⟩,⟨(R u12 Z2249 12),(R Z7131 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3011⟩,⟨⟨Z558,Z4350,Z558,Z558⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z7371,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z960,Z4724,Z960,Z960⟩,⟨Z1821,(R Z6406 u28 28),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3385⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3765,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1286 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2071 72),(R (R Z6821 u24 24) u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u72 Z289 72),(R (R Z4200 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1448,Z5440,Z1448,Z1448⟩,⟨Z2285,(R (R Z7229 u24 24) u88 88),Z2285,Z2285⟩,Z3044⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4464,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1583 93),Z5861,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2473,(R (R Z7508 u24 24) u88 88),Z2473,Z2473⟩,(R Z3232 u64 64)⟩,⟨⟨Z992,(R (R Z5072 u15 15) u79 79),Z992,Z992⟩,⟨Z1837,(R (R Z6472 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u56 Z2647 56),(R Z7699 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z5258 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u106 Z2185 106),Z6848,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z2946⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4220 u15 15) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1476 29),Z5508,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z7266,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4550,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u80 Z1648 80),Z6038,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2510 113),Z7608,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3296⟩,⟨⟨(R Z1036 u88 88),Z5139,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1869,(R (R Z6530 u28 28) u64 64),Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R Z7733 u98 98),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),(R (R Z5199 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1971 u98 98),(R Z6598 u64 64),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2770,Z7797,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1383 u28 28),(R (R Z5302 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2229,Z7010,Z2229,Z2229⟩,Z2987⟩,⟨⟨Z502,Z4276,Z502,Z502⟩,⟨(R u29 Z1502 29),Z5624,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7346 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3098⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨Z1799,(R Z6250 u28 28),Z1799,Z1799⟩,⟨(R u113 Z2549 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,(R (R Z5221 u15 15) u79 79),Z1187,Z1187⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,(R u56 Z2796 56)⟩,⟨⟨(R Z269 u8 8),Z4168,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1406,Z5377,Z1406,Z1406⟩,⟨(R u12 Z2260 12),Z7145,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3023⟩,⟨⟨(R Z562 u76 76),Z4364,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1534 93),Z5741,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z7387 u64 64),Z2435,Z2435⟩,(R Z3181 u64 64)⟩,⟨⟨Z970,(R (R Z5057 u15 15) u79 79),Z970,Z970⟩,⟨Z1825,Z6442,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6830 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z293,(R (R Z4206 u15 15) u79 79),Z293,Z293⟩,⟨Z1457,Z5458,Z1457,Z1457⟩,⟨(R u45 Z2299 45),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3048⟩,⟨⟨Z671,Z4490,Z671,Z671⟩,⟨(R Z1604 u79 79),(R (R Z5982 u24 24) u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2478,(R Z7513 u28 28),Z2478,Z2478⟩,Z3237⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z5083,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1851,(R (R Z6480 u24 24) u88 88),Z1851,Z1851⟩,⟨Z2664,(R Z7707 u28 28),Z2664,Z2664⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,(R (R Z5265 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2189,(R Z6855 u64 64),Z2189,Z2189⟩,Z2957⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4233 u15 15) u79 79),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1485 93),Z5572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R Z7308 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3082⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4570,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6056 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z7634 u24 24) u28 28) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z1041 u88 88),Z5155,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1879 45),(R Z6540 u98 98),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),(R Z7741 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z5206 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1975 u98 98),Z6606,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2780,(R Z7814 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4122 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,(R (R Z5310 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2237,(R (R Z7056 u24 24) u88 88),Z2237,Z2237⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z506 u76 76),Z4318,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1506 29),Z5644,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R Z7351 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3103⟩,⟨⟨Z930,Z4688,Z930,Z930⟩,⟨(R Z1812 u103 103),(R Z6290 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),(R (R Z5225 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2035 39),(R (R Z6767 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2828⟩,⟨⟨(R u72 Z276 72),Z4186,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1410,Z5388,Z1410,Z1410⟩,⟨(R u106 Z2269 106),(R (R Z7176 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3031⟩,⟨⟨(R u12 Z569 12),Z4388,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1554 29),Z5787,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7489 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3198⟩,⟨⟨Z980,(R (R Z5061 u15 15) u79 79),Z980,Z980⟩,⟨Z1829,(R (R (R Z6456 u24 24) u88 88) u98 98),Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3801,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R (R Z5247 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u106 Z2165 106),(R Z6834 u28 28),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R u39 Z319 39),(R (R Z4211 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R Z1464 u76 76),Z5476,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2305 45),(R Z7244 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3052⟩,⟨⟨(R Z695 u16 16),Z4510,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5994,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2482,(R (R Z7570 u24 24) u88 88),Z2482,Z2482⟩,Z3258⟩,⟨⟨Z1019,Z5099,Z1019,Z1019⟩,⟨Z1861,(R (R Z6488 u24 24) u88 88),Z1861,Z1861⟩,⟨Z2674,(R Z7716 u28 28),Z2674,Z2674⟩,Z3531⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3868,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1353,(R (R Z5272 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2203,Z6863,Z2203,Z2203⟩,(R Z2967 u42 42)⟩,⟨⟨(R u65 Z440 65),(R (R Z4242 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5580,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R (R Z7333 u24 24) u88 88) u98 98),Z2329,Z2329⟩,Z3086⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4587,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6094,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R (R Z7638 u24 24) u28 28) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u93 Z1070 93),Z5162,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R Z6560 u98 98),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R (R Z7747 u64 64) u98 98),Z2731,Z2731⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1987 39),(R Z6628 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2784 u120 120)⟩,⟨⟨Z244,Z4130,Z244,Z244⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨Z2241,Z7103,Z2241,Z2241⟩,Z3005⟩,⟨⟨(R u12 Z520 12),Z4326,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1510 29),Z5693,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),(R Z7356 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z934,Z4704,Z934,Z934⟩,⟨(R Z1817 u103 103),(R Z6360 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5232 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u56 Z2044 56),(R (R Z6806 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u72 Z285 72),(R (R Z4195 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1441,Z5411,Z1441,Z1441⟩,⟨Z2274,(R Z7204 u28 28),Z2274,Z2274⟩,Z3037⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4432,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5815,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2469,(R (R Z7504 u24 24) u88 88),Z2469,Z2469⟩,Z3207⟩,⟨⟨Z985,(R (R Z5067 u15 15) u79 79),Z985,Z985⟩,⟨Z1833,(R (R Z6464 u24 24) u88 88),Z1833,Z1833⟩,⟨(R u56 Z2634 56),(R (R Z7691 u28 28) u98 98),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1331 u28 28),(R (R Z5253 u15 15) u79 79),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u106 Z2175 106),(R Z6840 u98 98),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4216 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1471 29),Z5500,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R Z7251 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3066⟩,⟨⟨Z722,Z4530,Z722,Z722⟩,⟨(R u80 Z1638 80),Z6006,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3263⟩,⟨⟨Z1029,Z5125,Z1029,Z1029⟩,⟨(R Z1865 u98 98),(R Z6518 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2678,(R Z7727 u28 28),Z2678,Z2678⟩,Z3564⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3876,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1357,(R (R Z5279 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2217,(R Z6880 u64 64),Z2217,Z2217⟩,(R u106 Z2975 106)⟩,⟨⟨Z459,(R (R Z4247 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1493 93),Z5599,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R (R Z7337 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3090⟩,⟨⟨Z906,Z4602,Z906,Z906⟩,⟨Z1735,(R (R Z6188 u24 24) u88 88),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3321⟩,⟨⟨(R u93 Z1083 93),Z5186,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z6568 u64 64) u98 98),Z1940,Z1940⟩,⟨Z2743,(R (R Z7758 u64 64) u98 98),Z2743,Z2743⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30917 ok30917)
