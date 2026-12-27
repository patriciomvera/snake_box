import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 1071984262045827120) (lf 57349)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960776290452) (lf 10402988040) (lf 120960776290452) (lf 120960776290452)) (node (lf 16040911023) (lf 9076770936559321677832) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490004101) (lf 3408255) (lf 1153051260267364422) (lf 13490004101)) (node (lf 11437512784544503480342) (lf 138553498501216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056395) (lf 738675560972320788) (lf 2056395) (lf 2056395)) (node (lf 69827109511223) (lf 78069889368078) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1543675913) (lf 1144021519011135528) (lf 1543675913) (lf 1543675913)) (node (lf 17114325167) (lf 8265042159511796252716) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 129752774836272) (lf 7047258149) (lf 7047258149)) (node (lf 141304224653533) (lf 1153012774138593302) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486322024707362447522) (lf 918844280247222339) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147913) (lf 9372026952319524274228) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 135250333057104) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162383) (lf 8707836070477622345764) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490139) (lf 14496235600) (lf 1597587)) (node (lf 1071961176664227982) (lf 139649654702126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 140754333794312) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510795824) (lf 7969732107153134878732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11610988677) (lf 12215148598) (lf 11610988677) (lf 11610988677)) (node (lf 516139) (lf 7379481348182792060968) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 8560181040999756775438) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1835200) (lf 1116987276527599660) (lf 1835200) (lf 1835200)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 15973179502) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887615) (lf 134150485868566) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10920940888539839889416) (lf 1135019269370642508) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928551710733) (lf 9150503900445091135552) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1130537662727225452) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 17181229094) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 17181818990) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 131953610063926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288969) (lf 891797947766325260) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 891789696731480076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 15033720928) (lf 11745222791) (lf 11745222791)) (node (lf 2056363) (lf 9371846801737359360040) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 1130533259848810532) (lf 17248821471) (lf 17248821471)) (node (lf 66528306077785) (lf 9932505108) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88255274414894044026257412) (lf 1116988376039227438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 9371846805035894243374) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 129752774836292) (lf 16577781927) (lf 16577781927)) (node (lf 141304224751841) (lf 747687701318516772) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11611234443) (lf 1135030262339436640) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 9150548943038434689100) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 9127198728) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178801) (lf 557104) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1071975465952673860) (lf 11208302727)) (node (lf 134702322573477) (lf 136352864600136) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 1130494775464869902) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 1153051256375050252) (lf 16443662517) (lf 16443662517))) (node (node (lf 172037) (lf 783718705078321192) (lf 172037) (lf 172037)) (node (lf 16980123837) (lf 7527055302971760164908) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163)) (node (lf 1121531563521933528) (lf 8560181044298291658772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 30239724216359) (lf 918834384642531382) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1062958374113345606) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 11006509092) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238057828838834188) (lf 100066832859176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513271052884082760) (lf 9150666047623862812768) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826438324271) (lf 972852292208853000) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375425) (lf 108857020432432) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1108016358136594480) (lf 1106053)) (node (lf 61026049810471) (lf 138550008840236) (lf 61026049810471) (lf 61026049810471)) (node (lf 134155184308372) (lf 891797947497889800) (lf 134155184308372) (lf 134155184308372)) (node (lf 62129856946281) (lf 1153051256106614792) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 3539327) (lf 140751984590928) (lf 2885787659)) (node (lf 105015642742935) (lf 139654083887216) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 16845537300) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162455) (lf 9530015758) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 153933104447496) (lf 878300894926897196) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028284) (lf 8265060173910305767468) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 17181925424) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345000124) (lf 82468741185558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 127556839325832) (lf 7896071254737473241142) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 1071975468972752984) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 1153049058962374692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 2097232) (lf 1409359877)) (node (lf 35737416622121) (lf 112162266251316) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116066455) (lf 1130484879725854732) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419363561) (lf 747674509326467084) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918828891447050372) (lf 12885450816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548467) (lf 7379517376979811090472) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 90170355744804) (lf 1843423) (lf 1843423)) (node (lf 140204310192311) (lf 1062927584633421838) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 352291) (lf 1144008874291871788) (lf 352291) (lf 352291)) (node (lf 11953832472922519257092) (lf 8855247898978539700270) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927719) (lf 16510050422) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099197104318) (lf 82468741349398) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104447402121) (lf 1080981569252753494) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 9298167925027583557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 630578719991365640) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227943) (lf 1044926379994939430) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1044943972181000260) (lf 1006706695)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 1044920335097200652) (lf 15101272279) (lf 15101272279)) (node (lf 68727597867109) (lf 1062926485121695756) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155209) (lf 16107044931) (lf 1155209) (lf 1155209)) (node (lf 4362575925) (lf 9150503887250951602216) (lf 4362575925) (lf 4362575925)) (node (lf 17248821465) (lf 91269867372582) (lf 17248821465) (lf 17248821465)) (node (lf 1693419988130267224) (lf 1098959680723877908) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 99517145063557) (lf 864790095440904244) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 9371909855430677545006) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642313) (lf 134150821412932) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224555201) (lf 8560036937906308562980) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15771984011) (lf 1135039058432458864) (lf 15771984011) (lf 15771984011)) (node (lf 16040845455) (lf 9298167931624653324364) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590573) (lf 972852292208689160) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391797) (lf 15570108464) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 1108013059601662020) (lf 13355835527)) (node (lf 846776247694688404) (lf 123158993305676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827037) (lf 16845488142) (lf 1827037) (lf 1827037)) (node (lf 16712114405) (lf 675618012652552206) (lf 16712114405) (lf 16712114405))) (node (node (lf 98966046916740) (lf 900812289282998307) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 7896017206044386557996) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1107976778201088038) (lf 1892547) (lf 1892547)) (node (lf 1040507) (lf 1153049057888632852) (lf 1040507) (lf 1040507))) (node (node (lf 88859811084653856798556166) (lf 1116992774085738550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 9298059832039456702516) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 1098987171132375110) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 130303739125901) (lf 117659019165736) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761491) (lf 9372081019704308629600) (lf 1761491) (lf 1761491)) (node (lf 132507192090799) (lf 140746615717896) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506497) (lf 1107994367903711280) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 14496235588) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 105564793733166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254295) (lf 972862740790706184) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913457) (lf 666609713886167052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624270987) (lf 11544059948) (lf 140753058463824) (lf 13624270987)) (node (lf 1107989974220161190) (lf 6420241649148895789096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1024093) (lf 1044920335634071572) (lf 1024093) (lf 1024093)) (node (lf 136905775538359) (lf 17181032462) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 153937533632520) (lf 900827139401121836) (lf 153937533632520) (lf 153937533632520)) (node (lf 17248559295) (lf 8855401020266358947884) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 16845946950) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 1071939182068629526) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663433) (lf 963882483530252364) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181279307) (lf 8855401025763917086774) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 1130533264412213352) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 140748628820006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 17181638744) (lf 2483134469)) (node (lf 62125695672361) (lf 136351522422836) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 747682759690207244) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507124990184) (lf 76971183046668) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1215997189164187654) (lf 13423370312) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564851) (lf 9150404808059149271080) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 90170355908644) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968232630) (lf 1153040261392826382) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 108862053597252) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002337) (lf 972859988790345750) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1044928033423917192) (lf 1117010368419266646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 9150548940839411433544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 82472499068936) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457321) (lf 7969885243834116915238) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 118753162035268) (lf 1543626759)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 1071941932861472780) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724936103172250681396) (lf 8560181039900245147660) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 9150548923247225389096) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 91269867536422) (lf 942181) (lf 942181)) (node (lf 141303956299993) (lf 118757188632596) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 125906229502117) (lf 963869287243235380) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 9372026949020989390894) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 17180876868) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482770506747171700928) (lf 972867685371478052) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 24741897609229) (lf 1135043456478969976) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783528078) (lf 9372062994310682837068) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368016167084) (lf 9127460872) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408183) (lf 16509747248) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 1044943972181082182) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 139651667968076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 85221681266702) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 6125057700878335901710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 918841537642201128) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 9371756731943835041836) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 10402431024) (lf 1925283) (lf 1925283)) (node (lf 2056435) (lf 738672806824542230) (lf 2056435) (lf 2056435))) (node (node (lf 96218610196615) (lf 900825483422752832) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852041) (lf 8855355988668131672116) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 118757658394704) (lf 128108474212521) (lf 128108474212521)) (node (lf 3514795) (lf 972867685371641892) (lf 3514795) (lf 3514795))) (node (node (lf 1062952877763674276) (lf 138549740404776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 698134917183275016) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 1153030365385375752) (lf 17114734831) (lf 17114734831)) (node (lf 3195205) (lf 129749620490288) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 13288210502) (lf 1204363)) (node (lf 855780147877691534) (lf 123156980039726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 1130533257969762312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722499121) (lf 738667307924226060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5167751181) (lf 11677491246) (lf 8707908156658962727000) (lf 5167751181)) (node (lf 9076653868811560468630) (lf 7895981175048344272936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810637) (lf 16845553686) (lf 1810637) (lf 1810637)) (node (lf 136905775440087) (lf 1044913185855406094) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 156136825323532) (lf 1008900885470511148) (lf 156136825323532) (lf 156136825323532)) (node (lf 565315) (lf 9150593961442522431532) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 15570526312) (lf 16443547813) (lf 16443547813)) (node (lf 115457101795695841518534718) (lf 10066984982) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128485) (lf 1080976068271767619) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925323) (lf 9150666024534118629430) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 130857722298476) (lf 9463472261)) (node (lf 11216124826914795126824) (lf 109963377180726) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510288983) (lf 10403020812) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 108861046964236) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 13691805772) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 8265042157312772997160) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 972867689868099620) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 90169885884436) (lf 2039929) (lf 2039929))) (node (node (lf 29139809902597) (lf 918841538044854318) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736550504384708614) (lf 8855301942174068244526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 118757658394692) (lf 16577847527) (lf 16577847527)) (node (lf 141304358969537) (lf 8707836062781040951318) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 9298239987019668127816) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391789) (lf 1062940778772955174) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 135247849717828) (lf 4764917767)) (node (lf 11363716799950764785700) (lf 112163608428616) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16711885001) (lf 1130538755796418572) (lf 16711885001) (lf 16711885001)) (node (lf 16712114419) (lf 1044912086343876620) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 17046986878) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 972868789379727398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185305) (lf 891794094777991188) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8412490009117514285188) (lf 1135006070465912884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 9371765743541136310324) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205353373736) (lf 972886381565771846) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482761497348356702400) (lf 1107975676205858852) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 9298239994716249522262) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 130851011411976) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473723) (lf 118753161936944) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 8707836089169320017990) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 138552827412566) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1071941932995690510) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 7305649321597894688782) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 1080956280485314600) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 10402529328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 91269531746326) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127004935774343) (lf 1080969474624847936) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 8855446060660679245876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 129752774836304) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293449) (lf 8560181053094384680996) (lf 3293449) (lf 3293449))) (node (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482329) (lf 747682759421771784) (lf 16443482329) (lf 16443482329)) (node (lf 140203773485231) (lf 140746615816200) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342661) (lf 1062968266563715120) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 140753058463792) (lf 90117)) (node (lf 61026184060967) (lf 123156845821996) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269854691476) (lf 16845438984) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114718383) (lf 1153040260990173192) (lf 17114718383) (lf 17114718383))) (node (node (lf 13490266249) (lf 3441023) (lf 1044953867785797712) (lf 13490266249)) (node (lf 100617327796375) (lf 139653010145376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 66528440148023) (lf 78070694674446) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5972877333) (lf 783720904101576748) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 138004547862576) (lf 7852630117) (lf 7852630117)) (node (lf 141304224653501) (lf 10066722838) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486285992611741450374) (lf 918844288233209928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906121) (lf 9372062981116543303732) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579047833768) (lf 17181139024) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211535) (lf 9076770951952484466724) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 15570108496) (lf 7158066364012550996100)) (node (lf 26941189365801) (lf 100067638165556) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441649815) (lf 698136016963354636) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488242360368) (lf 8560027917512914272268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758472325) (lf 12214362166) (lf 13758472325) (lf 13758472325)) (node (lf 417835) (lf 7527055300772736909352) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1071941933532561430) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 1153030365788028942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1335331) (lf 1116999921515298860) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 16846274670) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099734106334) (lf 135249997512726) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920940892388331913224) (lf 1144026466477916236) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928820162629) (lf 8855401031261475225664) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1130538762373087342) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 891803990382641190) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 17181868148) (lf 11074183301)) (node (lf 12282405043) (lf 136351656640566) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 85221547048972) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 76971183210508) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 15033172035) (lf 9597722761) (lf 9597722761)) (node (lf 2056347) (lf 7896125290236420390952) (lf 2056347) (lf 2056347)) (node (lf 141302345474265) (lf 1071946881670430756) (lf 141302345474265) (lf 141302345474265)) (node (lf 1693419988264583272) (lf 81368424251412) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99517413531813) (lf 1135002774548742190) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 8855355985369596788782) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 138004547862596) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751809) (lf 91270471270436) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15772000427) (lf 1144037461594194016) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 9371909871923351961676) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 74771354484744) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211569) (lf 13288128560) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 140751984590916) (lf 13355786375)) (node (lf 134702322573461) (lf 138551887888456) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 85221681004558) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 81373390077966) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 434197) (lf 810740302842593320) (lf 434197) (lf 434197)) (node (lf 12685058221) (lf 7895990184446622285868) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (node (lf 1153058410315186392) (lf 1044916484390387732) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 30239724199943) (lf 963870386754863158) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852101) (lf 9150449850652492824628) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915945) (lf 1130533262130511942) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293443) (lf 118758262374436) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238059478307602444) (lf 105564391079976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1513271053890756680) (lf 9298240000213807661152) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 1044909887320522760) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408193) (lf 972886377069330480) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 140753461166128) (lf 1204357)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 6051171644292049518604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 136350381572163) (lf 1062977062656868432) (lf 9597722763)) (node (lf 135802505322663) (lf 138555109113976) (lf 135802505322663) (lf 135802505322663)) (node (lf 794717) (lf 85222083821588) (lf 794717) (lf 794717)) (node (lf 69826975031351) (lf 9530114062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056275651919880) (lf 819749701120606252) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047702576) (lf 8855355984270085161004) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 1269828) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513899808129212) (lf 972859988790083606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26940786663461) (lf 1135017065582231619) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 8855337975369133785142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960491) (lf 1130537661385048152) (lf 7449960491) (lf 7449960491)) (node (lf 3424537) (lf 11140464678) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 127557845188696) (lf 2483101701)) (node (lf 62125695688745) (lf 117659824472116) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571270) (lf 698140415009931276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419347177) (lf 9395634188) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 7896026211044618059816) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 137999715532836) (lf 17114603743) (lf 17114603743)) (node (lf 135805189939383) (lf 1071934784022380558) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 417827) (lf 1144021519279570988) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9150395804158429397038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 16846340214) (lf 7986798663) (lf 7986798663)) (node (lf 9408965512754617893054) (lf 1044917583901917206) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128104447385737) (lf 1080981565829988419) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 639585918440816648) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309863) (lf 1062940778772856870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1062958370958917700) (lf 1543577607)) (node (lf 16308953267) (lf 112163071557696) (lf 16308953267) (lf 16308953267)) (node (lf 14564384969) (lf 1130531059214909452) (lf 14564384969) (lf 14564384969)) (node (lf 68727597867061) (lf 140746884153356) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9530605704) (lf 16107724912) (lf 9530605704) (lf 9530605704)) (node (lf 4362575917) (lf 9298077839840896450600) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 137999849750566) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303956300021) (lf 9932668948) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229469349) (lf 918833290969448500) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 135250333057092) (lf 66528037642281) (lf 66528037642281)) (node (lf 141303956250849) (lf 11006246948) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528134) (lf 9371954907919625748556) (lf 130856783528134) (lf 130856783528134)) (node (lf 130307497500845) (lf 1044909887320358920) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424565) (lf 15838576688) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 140753058463812) (lf 11208417415)) (node (lf 1098981675319574692) (lf 131955086458956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810643) (lf 85221681168398) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 675618013994729486) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 900827139132686376) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 140754334040102) (lf 1892515) (lf 1892515)) (node (lf 1007723) (lf 6125057705276382412822) (lf 1007723) (lf 1007723))) (node (node (lf 88859811120682653817520134) (lf 1135007172595253302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 9371846808334429126708) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 1107994370387132486) (lf 132506789388457) (lf 132506789388457)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479))) (node (node (lf 130304812884133) (lf 123156577386536) (lf 130304812884133) (lf 130304812884133)) (node (lf 1990867) (lf 9372063014101892137072) (lf 1990867) (lf 1990867)) (node (lf 140203907735783) (lf 891787498379329544) (lf 140203907735783) (lf 140203907735783)) (node (lf 3522881) (lf 140750776483888) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 15570108484) (lf 1204359)) (node (lf 131403384971431) (lf 109962840309806) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856716849) (lf 666609716033650700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7453250302387237781643) (lf 11543273516) (lf 1071986461069115472) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 6641602578033813061672) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843421) (lf 1071941933398343700) (lf 1843421) (lf 1843421)) (node (lf 140204444672231) (lf 891790796243107854) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 17248559293) (lf 9150548925446248644652) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 1269840) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902529086) (lf 1107967979624464406) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727649128487) (lf 1008918477656555596) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679563) (lf 9371909859828724056118) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 1071984265065775208) (lf 15906726059) (lf 15906726059)) (node (lf 3440925) (lf 11140628518) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 129757942218856) (lf 4630618117)) (node (lf 62126769446957) (lf 138550545711156) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061472918) (lf 1130494775330652172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753663541484) (lf 972854491231944716) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 148437156880390) (lf 13690830883) (lf 148437156880390) (lf 148437156880390)) (node (lf 1564843) (lf 9371765736944066543656) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 137999715696676) (lf 1843297) (lf 1843297)) (node (lf 9150697582724241866934) (lf 1153052356020912142) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1466531) (lf 900815593925050414) (lf 1466531) (lf 1466531)) (node (lf 12027664485213765386246) (lf 9150404811357684154414) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 138001997414468) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002305) (lf 1044917583902015510) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127554691580040) (lf 1135024764781297750) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871693) (lf 9298122893429356281928) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 7969669054559328321544) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506473) (lf 8560181054193896308774) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 127550328799300) (lf 2617368583)) (node (lf 64324987412517) (lf 136352327729216) (lf 64324987412517) (lf 64324987412517)) (node (lf 136903762043081) (lf 1130534357749841932) (lf 136903762043081) (lf 136903762043081)) (node (lf 13724918087124272316468) (lf 8707754992490189996044) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (node (lf 499765) (lf 9298122875837170237480) (lf 499765) (lf 499765)) (node (lf 876647) (lf 137999849914406) (lf 876647) (lf 876647)) (node (lf 136905775456473) (lf 129752305074196) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125906229436549) (lf 1008913530995081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 9372080992216517935150) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 17181925444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770506747171569856) (lf 1044925280483147812) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 26941055082509) (lf 1144050653250650179) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783495310) (lf 9150593984532266614870) (lf 130856783495310) (lf 130856783495310)) (node (lf 8855504637150434525356) (lf 118756383326216) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3424567) (lf 2097200) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1062958370958999622) (lf 1122313)) (node (lf 1098981675319459988) (lf 123159664394326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 972862741193359374) (lf 1827027) (lf 1827027)) (node (lf 16980549813) (lf 738668407435853838) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 963877533915988008) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 7896026213243641315372) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 16844881968) (lf 1990851) (lf 1990851)) (node (lf 2056427) (lf 7305649325995941199894) (lf 2056427) (lf 2056427))) (node (node (lf 127005338443943) (lf 900827140743299136) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 9150503893848021368884) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 138003205521488) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 1044925280483311652) (lf 3547567) (lf 3547567))) (node (node (lf 1062944631225090188) (lf 139649252048936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1130480481410842632) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 972852292208951304) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227973) (lf 130849266335792) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 118760544075846) (lf 1335435)) (node (lf 1071961176664260774) (lf 131953073193006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 1071941932593037320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129454063665) (lf 90169349013516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797121270128132100) (lf 13087653934) (lf 1153049062452035672) (lf 9887797121270128132100)) (node (lf 516157) (lf 8264916056523206393896) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 85222218039318) (lf 2072797) (lf 2072797)) (node (lf 136905775440055) (lf 1062927584633323534) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 156136825651220) (lf 1008913530458210348) (lf 156136825651220) (lf 156136825651220)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 1099008067021611172) (lf 16846225512) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358953199) (lf 118757322850326) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727112224777) (lf 1080976073842098252) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 9372026953419035902006) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 140753058881640) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 129753513033766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 134156257230956) (lf 10000343173)) (node (lf 11216124835161333678120) (lf 112162400469046) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5973401673) (lf 16845471756) (lf 5973401673) (lf 5973401673)) (node (lf 16577880275) (lf 9395896332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171591) (lf 14362001475) (lf 1171591) (lf 1171591)) (node (lf 1466523) (lf 8855337967672552390696) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 1044925283906158628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440393833) (lf 7305649324896429572116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414894044227608610) (lf 1008901984982138926) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14430052551) (lf 8855337970971087274030) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 138003205521476) (lf 16040911047) (lf 16040911047)) (node (lf 141304358904033) (lf 8781623039076013375510) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 7181033515) (lf 1080987066810892384) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097464460) (lf 9372026963314640552008) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 747672309497905160) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457325) (lf 1071947978161913894) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 17180524612) (lf 4765048839)) (node (lf 11363716799950764785684) (lf 117661166649416) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136904298930377) (lf 698140415144149006) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641320629) (lf 1062926485121794060) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024061) (lf 9298239969427482083368) (lf 1024061) (lf 1024061)) (node (lf 1892581) (lf 1044926383417786406) (lf 1892581) (lf 1892581)) (node (lf 9445854497302812360920) (lf 81369229721620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8412526037914533249156) (lf 864791194952532022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 7379562419573154644020) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803303) (lf 1130522267014070342) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 140748494602276) (lf 3162371) (lf 3162371))) (node (node (lf 90673421238059478307651620) (lf 94569274638376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 9372026971011221946454) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 17180983304) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 127550328700976) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11342520455) (lf 3539325) (lf 1153040265150922822) (lf 11342520455)) (node (lf 11437512784544503578662) (lf 139652339056726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 91268994875406) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 117659959222418) (lf 1134999476013858856) (lf 117659959222418) (lf 117659959222418)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 16844980272) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 747680006079299606) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100617059360903) (lf 1116998271643877440) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485861384) (lf 9150593965840568942644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063176) (lf 138004547862608) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326217) (lf 8707755005684329529380) (lf 3326217) (lf 3326217))) (node (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 14832836757) (lf 1130494775062216712) (lf 14832836757) (lf 14832836757)) (node (lf 16040943791) (lf 8560262102494514708488) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 1108004263508508720) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 1071986461069115440) (lf 90119)) (node (lf 61026184060943) (lf 131952938975276) (lf 61026184060943) (lf 61026184060943)) (node (lf 134154915823764) (lf 85221278515208) (lf 134154915823764) (lf 134154915823764)) (node (lf 9372026984762366017710) (lf 9076842994153359736840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 900812293645844612) (lf 3473791) (lf 1062968266563715152) (lf 900812293645844612)) (node (lf 135801968418983) (lf 136355548954736) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 10403086356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 972855590743572494) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972877321) (lf 878297596391964716) (lf 5972877321) (lf 5972877321)) (node (lf 1441187619047702576) (lf 9298059827641410191404) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 138004682096688) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131228) (lf 82467935879190) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322021408760414342) (lf 1080973869248479299) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127557845983430) (lf 9372080995515052818484) (lf 127557845983430) (lf 127557845983430)) (node (lf 9150666052578913616040) (lf 17181925456) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244303) (lf 8707908128071660404772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3318163) (lf 15838576720) (lf 1089541)) (node (lf 35737416622125) (lf 105565196386356) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415255) (lf 1130481581190922252) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 1153011673955860492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13758734477) (lf 13087719478) (lf 13758734477) (lf 13758734477)) (node (lf 11585104751533025017898) (lf 7379508369780556333096) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523604055) (lf 1130538756467507222) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 972855590743834638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 1135001675037114412) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 16375832692) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106302) (lf 17181098006) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 92919941079177) (lf 1144026468625399884) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 9150548936441364922432) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 140754334695542) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162407) (lf 91264834371622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 738671712145571973) (lf 3342697) (lf 108857020432452) (lf 738671712145571973)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 972862741059141644) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867123) (lf 972854491232108556) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171597) (lf 15033983072) (lf 1171597) (lf 1171597)) (node (lf 9224227824150015983770) (lf 8265060171711282511912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 1107975678689460260) (lf 15101305049) (lf 15101305049)) (node (lf 1693419988264583256) (lf 891794094777827348) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 95119098552453) (lf 1144009973803499566) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 8855401021365870575662) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 130852286480452) (lf 1908841) (lf 1908841)) (node (lf 141304224686305) (lf 747687702660694052) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745452171) (lf 1144037463741677664) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 8855446073854818779212) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 891787497708060680) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244337) (lf 655408) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 1062977062656868420) (lf 10134610055)) (node (lf 134702859460757) (lf 139651399532616) (lf 134702859460757) (lf 134702859460757)) (node (lf 778315) (lf 137998239137806) (lf 778315) (lf 778315)) (node (lf 16980582645) (lf 6051207674188580175886) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925139) (lf 819747502097350696) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351)) (node (lf 1153058410180968664) (lf 1062930883168305172) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 56628540203047) (lf 1008906383028650038) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 7527172400960118521908) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 1071965573368102982) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 127554355527716) (lf 3318163) (lf 3318163))) (node (node (lf 95119232770189) (lf 109962437656616) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078755400) (lf 9298276029010826690656) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 1062924286098440200) (lf 140203907735787) (lf 140203907735787)) (node (lf 3440961) (lf 1044943972181000240) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 13288128580) (lf 1335429)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 85221278613512) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 639588118269378572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476770955) (lf 11275624488) (lf 1071984262045827152) (lf 11476770955)) (node (lf 135801968320663) (lf 139654620758136) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 891797948303196180) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672243) (lf 130851414065166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 153937533648916) (lf 819749694678155308) (lf 153937533648916) (lf 153937533648916)) (node (lf 175926223028272) (lf 9371864818334892130348) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 2056260) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 1044917583901753366) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 22542605918217) (lf 1135017070347386952) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 8265060179407863906358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 109412288176133265261412394) (lf 1130538760896692312) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490073) (lf 91264834207782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 129756868477016) (lf 4630585349)) (node (lf 62126769446959) (lf 123157382692916) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191327264458147414166) (lf 738675560435449868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153054011731837160) (lf 76970377740300) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1215997189164187654) (lf 13423108168) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548443) (lf 8264961092519480180776) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 11007123492) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363734) (lf 140747018469390) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 9297969756748374245422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 2097307) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002361) (lf 1062931982679834646) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 92919873962120) (lf 1080981571400237142) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344237589254090412032012) (lf 8265105225299742343240) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 6124985639985762959368) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3326247) (lf 140748628983846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 1071965570347876420) (lf 2617319431)) (node (lf 16308920467) (lf 117660629778496) (lf 16308920467) (lf 16308920467)) (node (lf 16711885015) (lf 1062934733606715404) (lf 16711885015) (lf 16711885015)) (node (lf 66528306044981) (lf 891789697402585100) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (node (lf 532541) (lf 9371864816135868874792) (lf 532541) (lf 532541)) (node (lf 843877) (lf 11141341222) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 108861583835156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905424130181) (lf 918833285130903604) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 138005219033156) (lf 62129453998121) (lf 62129453998121)) (node (lf 141303956250817) (lf 90164517273636) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1417261) (lf 1144046257687216240) (lf 1417261) (lf 1417261)) (node (lf 122059348295822) (lf 9150666036628746534988) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127393965) (lf 9127362568) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506485) (lf 15972810800) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 140753326932036) (lf 13355901063)) (node (lf 1098981675319574676) (lf 136353133035596) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 137998239301646) (lf 1810635) (lf 1810635)) (node (lf 16712114357) (lf 675618014800035854) (lf 16712114357) (lf 16712114357))) (node (node (lf 3691175955) (lf 918826688060915747) (lf 3691175955) (lf 3691175955)) (node (lf 4362592303) (lf 8855247897879028072492) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1269808) (lf 1990891) (lf 1990891)) (node (lf 2072827) (lf 738672805482364950) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952352403462) (lf 1135007169977540662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 7896125296833490157620) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 140750777180230) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 17181212708) (lf 3449251) (lf 3449251))) (node (node (lf 130303739076749) (lf 131952670539816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 9372081032898448162936) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 7969885227341442498568) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 118753162035248) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 15838576708) (lf 1335431)) (node (lf 131403384971407) (lf 112161863598126) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151174) (lf 1130531058946473992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 6051207673089068548108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 13087637548) (lf 140753326932048) (lf 1155085)) (node (lf 1107986125593821334) (lf 7379472340983537303592) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 747682760361295894) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672215) (lf 78070694838286) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 140750441922748) (lf 9298122878036193493036) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 2056272) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902398014) (lf 140747555078166) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 1008918479804039244) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 9298167919530025418806) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1130534363923857512) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 11140726822) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 130857453863016) (lf 4630683653)) (node (lf 62126769446953) (lf 139650057355316) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 85221546786828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753663541480) (lf 140746883989516) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 13691543628) (lf 11745222795) (lf 11745222795)) (node (lf 1564827) (lf 7527172394363048755240) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957162926262) (lf 82473304375316) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 10402529348) (lf 15638257863) (lf 15638257863)) (node (lf 141304358969585) (lf 1062931982679932950) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 127554691563656) (lf 1135024762163740739) (lf 127554691563656) (lf 127554691563656)) (node (lf 129757137707210) (lf 9150593976835685220424) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127639757) (lf 1153003977105915912) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260715) (lf 972868784883367974) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 129749620490308) (lf 4764852231)) (node (lf 64324987297813) (lf 138551351017536) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 1098963530625744908) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250566708) (lf 1153030365653811212) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 9371909852132142661672) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 891803996086911014) (lf 843811) (lf 843811)) (node (lf 141303956283625) (lf 130851816718356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6641602578041397330052) (lf 1080962877555081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 108862053679174) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9482770506746634698944) (lf 1071946878650023972) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 59926672416805) (lf 1144050657881211000) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770662473870) (lf 9371954913417183887446) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368015970476) (lf 127552476479496) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359035) (lf 108856349327408) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899020805) (lf 3441021) (lf 140750776565830) (lf 4899020805)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019)) (node (lf 16443547829) (lf 90169483231246) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 1008898686447255592) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 8264961094718503436332) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 108862053597232) (lf 1990819) (lf 1990819)) (node (lf 2072701) (lf 8707601875600417259542) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707719) (lf 963875884313002048) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745161) (lf 9298077846437966217268) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803241) (lf 127553751547984) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178761) (lf 1107975676206022692) (lf 3178761) (lf 3178761))) (node (node (lf 1062952877763674252) (lf 95669054717996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449555) (lf 698136016694919176) (lf 16443449555) (lf 16443449555)) (node (lf 16175194287) (lf 1044909887320621064) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 17180524592) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 127556637229126) (lf 1597579)) (node (lf 1071952929991475342) (lf 136351119769646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 1098963530357309448) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992464) (lf 738667309266403340) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988683) (lf 12080930868) (lf 8781713156148537688168) (lf 11610988683)) (node (lf 499755) (lf 8855211866882985787432) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 891797948437413910) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 140747018371086) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 156136825651212) (lf 1080958479508570156) (lf 156136825651212) (lf 156136825651212)) (node (lf 614467) (lf 9150666019036560490540) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 15838961772) (lf 1892455) (lf 1892455)) (node (lf 141304358953183) (lf 129752439291926) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 57727649128457) (lf 1117004870861127756) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246155) (lf 7527172407557188288576) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 140754334580840) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 134151559610406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 135255768875116) (lf 11074084997)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 85221546950668) (lf 8120901719) (lf 8120901719)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 1433743) (lf 14362894422) (lf 1433743) (lf 1433743)) (node (lf 2056371) (lf 9150485872852442087464) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 1130531060825522212) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440393817) (lf 91269397528596) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88255274378863047984037892) (lf 1080959579020197934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 9150485876150976970798) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 127553751547972) (lf 16040911015) (lf 16040911015)) (node (lf 141304358904001) (lf 1153049058022850582) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 90068884478223274941366282) (lf 1080987068958376032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129757137707148) (lf 9372062992111659581512) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823949) (lf 747672310303211528) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359023) (lf 140748629082150) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 1044953867785797700) (lf 9597689991)) (node (lf 11363716799950764670996) (lf 123158724870216) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1117015867454570696) (lf 738675560569667598) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549875) (lf 140746884251660) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 9372062974519473537064) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 1153058410315284712) (lf 1044916484390289428) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8412526040113556504708) (lf 900819991971561526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 7527136372163099492404) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 1044943975603830854) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 11006410788) (lf 3187075) (lf 3187075))) (node (node (lf 90673421184014633310388236) (lf 95668786282536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192777) (lf 9298276023513268551766) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 891787497708224520) (lf 62129856929839) (lf 62129856929839)) (node (lf 3522875) (lf 129749620391984) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490004103) (lf 3359103) (lf 8707908146763358076998) (lf 13490004103)) (node (lf 11437512784544503578646) (lf 131956428636256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 1107970730014720014) (lf 2056403) (lf 2056403)) (node (lf 69827109511271) (lf 747675608838094862) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 963870385950048390) (lf 1135014319756378152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 127553751547952) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 8707610882799672016918) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875364007) (lf 1135012670153392192) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 9298167918430513791028) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063144) (lf 130852286480464) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195149) (lf 1153030367264423972) (lf 3195149) (lf 3195149))) (node (node (lf 26941189349415) (lf 109962706092076) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443449493) (lf 85221278351368) (lf 16443449493) (lf 16443449493)) (node (lf 17114718439) (lf 8707836055084459556872) (lf 17114718439) (lf 17114718439)) (node (lf 3211591) (lf 140751984590896) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 140753326932016) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 136350985551916) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184259220) (lf 137997836648456) (lf 134155184259220) (lf 134155184259220)) (node (lf 1974385) (lf 1153049057083326472) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 3506559) (lf 1071975465952673872) (lf 1006739467)) (node (lf 135801968418967) (lf 138554572243056) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 9933119508) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260727) (lf 140747018207246) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972860937) (lf 810742501865848876) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047702576) (lf 9371846803936382615596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 138005219033136) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345131196) (lf 891795194289455126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707295297670) (lf 1080973874818842696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 7527136373262611120182) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925227) (lf 1130533263338471512) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 8781695104366632828964) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3375457) (lf 16375513168) (lf 872488965)) (node (lf 62125695688749) (lf 109963242962996) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 698139315498287116) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 91268860657676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552835717) (lf 12886237248) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 747687708499165220) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323383) (lf 1044913185855504398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 1135014320024813612) (lf 319523) (lf 319523)) (node (lf 11953940561512800755778) (lf 8264952088618760306734) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927751) (lf 16846323828) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099733975230) (lf 891795194289618966) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402149) (lf 1008923977362178134) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 9298122889031309770816) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 630578719186059272) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211559) (lf 972868784883269670) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3359083) (lf 972886377069330500) (lf 1105927)) (node (lf 16308936883) (lf 139650191573046) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449987498056) (lf 1130522263121756172) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306159669) (lf 1044912086343778316) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1171593) (lf 16107462768) (lf 1171593) (lf 1171593)) (node (lf 1548349) (lf 8855355982071061905448) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 140748495478820) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264484952) (lf 1062930883168043028) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036103) (lf 9298122879135705120814) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642343) (lf 138004682096708) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224686273) (lf 7305658340891777351716) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15772016811) (lf 1117024662070427760) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 9150593979034708475980) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590605) (lf 74772159791112) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277107) (lf 14496235568) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 1071984262045827140) (lf 11208351879)) (node (lf 134702322458773) (lf 117661435084876) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844770111562) (lf 10403037198) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028021) (lf 6124994650483552600078) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925125) (lf 864783498371137576) (lf 12147925125) (lf 12147925125)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1098969578946330662) (lf 1990887) (lf 1990887)) (node (lf 1024123) (lf 140747421122580) (lf 1024123) (lf 1024123))) (node (node (lf 88858040197222780681601030) (lf 1080963977066709046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 8855337974269622157364) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 1130534361642156102) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 129753378816036) (lf 3326211) (lf 3326211))) (node (node (lf 130303739125925) (lf 112161460944936) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1107960283043233800) (lf 16175194347) (lf 16175194347)) (node (lf 3473729) (lf 1062958370958917680) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 655428) (lf 1597573)) (node (lf 91277957943850287122169894) (lf 100067235512366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 137997836746760) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 7969633027961332547596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 13087604776) (lf 1108013059601662032) (lf 11476787339)) (node (lf 855784546461073558) (lf 139654889193596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761933) (lf 85222083919892) (lf 761933) (lf 761933)) (node (lf 136905775538391) (lf 135249460641806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 153937533648904) (lf 864785697394393132) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223011888) (lf 8265105209906579554348) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906709733) (lf 13288824902) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 1062931982679670806) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 963882481382768716) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557845983368) (lf 8265105215404137693238) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040960235) (lf 1062977065811017832) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 1107976775717486630) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 130856380121176) (lf 1409392645)) (node (lf 35737416605737) (lf 131953475846196) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 1130493675819008012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837160) (lf 891789696731316236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 148435076464646) (lf 13422362691) (lf 148435076464646) (lf 148435076464646)) (node (lf 2056381) (lf 8855256902879259574312) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 16845668388) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363702) (lf 8707836058382994440206) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 7379517380278345973806) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 2097403) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002353) (lf 8560181045397803286550) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127554691580068) (lf 1117010366271782998) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 8855401035659521736776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 81372987424776) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424553) (lf 891803991053746214) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 140750776483908) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 123158187999296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 1130533258238197772) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724936103172250681444) (lf 7969885229540465754124) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 8855401018067335692328) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 16845684774) (lf 876645) (lf 876645)) (node (lf 141303956300009) (lf 9932767252) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 99517413499013) (lf 918841538447507508) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 9150666020136072118318) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 17181139012) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770506747171700960) (lf 891802890870849572) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 26941055131685) (lf 1144046259834699888) (lf 26941055131685) (lf 26941055131685)) (node (lf 130855441318030) (lf 9298239989218691383372) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007368016167116) (lf 108860778528776) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359031) (lf 16375513136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 972886377069412422) (lf 13356032135)) (node (lf 1098977826827436180) (lf 138552156323916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 891797947900542990) (lf 2056413) (lf 2056413)) (node (lf 16980549861) (lf 8781325797102559870990) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838659603) (lf 918826693899681832) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 2056240) (lf 1925315) (lf 1925315)) (node (lf 2089211) (lf 90170020102166) (lf 2089211) (lf 2089211))) (node (node (lf 100617059377319) (lf 1144014371850010678) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333810761) (lf 8265060178308352278580) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899561) (lf 140754334302278) (lf 136904835899561) (lf 136904835899561)) (node (lf 3482023) (lf 891802890871013412) (lf 3482023) (lf 3482023))) (node (node (lf 846771849111306380) (lf 136350717116456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 10402881584) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 8560181037701221892104) (lf 132507192058031) (lf 132507192058031)) (node (lf 3178821) (lf 127550328799280) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 2097220) (lf 1597575)) (node (lf 131403384938639) (lf 117659421818926) (lf 131403384938639) (lf 131403384938639)) (node (lf 103366625961301253300994070) (lf 1062934733338279944) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695729) (lf 6125057699778824273932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5167489035) (lf 11678277678) (lf 140753461166160) (lf 5167489035)) (node (lf 1107989974220062870) (lf 7527046293573482151976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 10403102742) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672183) (lf 972855590743736334) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 156134677839884) (lf 963864889196724268) (lf 156134677839884) (lf 156134677839884)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 16846094424) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544365527102) (lf 108861718052886) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786647049) (lf 1080976071694614604) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 9371954895824997842998) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1130537662458789992) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 118758396592166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 17181769832) (lf 4630814725)) (node (lf 11215908654132681343016) (lf 105565330604086) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1777753) (lf 137998104920076) (lf 1777753) (lf 1777753)) (node (lf 140753663525096) (lf 9395798028) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1171595) (lf 13690830915) (lf 1171595) (lf 1171595)) (node (lf 2056383) (lf 7896107275837910876200) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1130512369127571492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372058511608756486326) (lf 738671705970737172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078370853) (lf 918829992434565166) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 16844980292) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969569) (lf 140747555340310) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1400875) (lf 1144031964036055126) (lf 1400875) (lf 1400875)) (node (lf 120960038027404) (lf 9150666034429723279432) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104127639725) (lf 90169080578056) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375405) (lf 1044926379995037734) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 130849266335812) (lf 2617434119)) (node (lf 11363464594523139899412) (lf 139650862661696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16711950553) (lf 1130537656284774412) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 972854491232206860) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 499757) (lf 8855446054063609479208) (lf 499757) (lf 499757)) (node (lf 942187) (lf 91269867634726) (lf 942187) (lf 942187)) (node (lf 136905641238745) (lf 17181081620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113757855906) (lf 1080962874132160564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852103) (lf 8264961099116549947444) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487591464) (lf 138001997496390) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482770504547611443392) (lf 1098968476816900132) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 59926672416781) (lf 1144052854756982908) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 9150666042126304673878) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 129751499767816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391803) (lf 5369266224) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899282953) (lf 3473789) (lf 8560262136579375169606) (lf 4899282953)) (node (lf 65424633258023) (lf 136353804124246) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513076) (lf 738668408778031118) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100065692762246) (lf 1008913530189774888) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575607) (lf 7527136367765052981292) (lf 12953575607) (lf 12953575607)) (node (lf 1597603) (lf 138001997414448) (lf 1597603) (lf 1597603)) (node (lf 68727329366109) (lf 747680004737122326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 127005875314855) (lf 1008913531800387648) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 9371909858729212428340) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 138004279394384) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211529) (lf 7969885242734605287460) (lf 3211529) (lf 3211529))) (node (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 738675560167014408) (lf 14564352149) (lf 14564352149)) (node (lf 17114718443) (lf 1107960283043332104) (lf 17114718443) (lf 17114718443)) (node (lf 3293509) (lf 1044953867785797680) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 17181491270) (lf 1335443)) (node (lf 1071961176664260750) (lf 138550143057966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881991) (lf 140747891343368) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992432) (lf 7305649320498383061004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758472331) (lf 12080144436) (lf 13758472331) (lf 13758472331)) (node (lf 516147) (lf 6715398561528040243240) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 85222218137622) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 891790796914212878) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843393) (lf 1080971124496269356) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 16846258284) (lf 7449944167) (lf 7449944167)) (node (lf 141304358887647) (lf 130851950936086) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10920688686960707141640) (lf 1135019267223158860) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1679437) (lf 8855337980866691924032) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 1071986464089030764) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227941) (lf 135251071254566) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 17181802604) (lf 10000375941)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 137998105083916) (lf 66526963769417) (lf 66526963769417)) (node (lf 16309182643) (lf 17181016076) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 15033172003) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 9298059825442386935848) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 1062939682415673380) (lf 15101321433) (lf 15101321433)) (node (lf 66528440295513) (lf 747678906567671828) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274414891845003001860) (lf 1080971124630487086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512007) (lf 9298059828740921819182) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 138004279394372) (lf 16577781959) (lf 16577781959)) (node (lf 141304224751857) (lf 1153056754604359702) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11745468587) (lf 1117015865977405536) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 9372081006510169096264) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823917) (lf 7969741112153366380552) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457327) (lf 1153052357631524902) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 1062968266563715140) (lf 10134560903)) (node (lf 99517816152213) (lf 131954818023496) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 747682759824424974) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 8707836057283482812428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 172051) (lf 774711505823563816) (lf 172051) (lf 172051)) (node (lf 12953559213) (lf 9372080988917983051816) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284696) (lf 891794095449096212) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1368103) (lf 918834390481076278) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 7896071253637961613364) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 1130531063107223622) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139))) (node (node (lf 90673421238059478307651596) (lf 98967321215016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791060552) (lf 9372081014206750490710) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826572574767) (lf 74772159954952) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 17180426288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3383707) (lf 1153049061244076102) (lf 11342520453)) (node (lf 11437512780695877238806) (lf 136354475212896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728667) (lf 140754333843470) (lf 1728667) (lf 1728667)) (node (lf 69827109511255) (lf 1153012773601722382) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117659959222406) (lf 1144006675268616232) (lf 117659959222406) (lf 117659959222406)) (node (lf 17114325175) (lf 7896107278036934131756) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 138004279394352) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 8781397859094644441110) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6715398561535624495238) (lf 1144019869408149568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125705) (lf 9298239976024551850036) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 134150821412944) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244301) (lf 8560262117887677497380) (lf 3244301) (lf 3244301))) (node (node (lf 26941189349391) (lf 112161729380396) (lf 26941189349391) (lf 26941189349391)) (node (lf 134155184308434) (lf 137997836484616) (lf 134155184308434) (lf 134155184308434)) (node (lf 140203773452463) (lf 8781623031379431981064) (lf 140203773452463) (lf 140203773452463)) (node (lf 3227975) (lf 1062977062656868400) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p35131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ba8e4c31909fe47220b5c12702d547f638d86ac830f01ac097828d030d47ee05f8022a367049c8d951c18a4a47028fcc4ff0a3e18442a94779908620943bc8078a2270c640169112908b1dec4228552a3ef21143bd519f80da467a1fbc3f7090947d61e28484a3e70c840368429069547c624c8402a257128c895484990da21228f7c39309090f4e0d48084879f0f3c23a83d28f0321ac3c0485390c2214a8f6c1d70a0a0ea48e947a58f4a08e28f5c03b0109215e2f187ad0fbe215a8f4c4b1217d1f5643f87d505490ef624c83bca3cf15bc27c51c1824e06448e051e58952132a8f1c6390d594786287858f0c4a174a877c4cd0669102609790ee880b10142358408a3b7021c8ed51df85be07ba8edd1db237d477619a91db8162457e3c287fe8ffb11ec23a842a8fe31fc4436805b0ff91e968af87a4a3b30aac10c51d789be1ab28eac39307a1474e2c485aaa33f14d4190837d233d46e68dc8800a3a313241c351cf895a12128e6c31906594486190853306fa4482145c68d09f10a16142828b058920de266915c8fef21b441b84d8830b04bc0c247658eca1fda3fec7fd22dd472e297915ca39300b419651c7838e0b128b2d1650fe147160168432a387049c297816aa38308040b451bf863614ac2068336a37b0fa421a51bba1e21ff28d7c86d235d46e641287aaa36f11d41da47fb8ff61fba8dac4ed0c0946ce101816888670c64284832c86670c6c1994431886211cc21951b187d210ba8d7c7f10659015e13c8056a35b20943bc51ab80be021214bc53f00c60d2a14ac29505620a5a8d4c5110dae160202bc12700ad469e01e91a580c602128d1c0ad23431ea43c2c8610f09467e211834aa33b002c00480f6a337002407c40578a4a015c0b551998d2a1a5c07d42738292039c137c273055209ba8cbc4ad067610aa877c06f21dd465625885f10e4543fe18090fe81ff11bc23482ff0e4d03ee07f801301f5464e096804102a946461c983cc8bb3034407445d58bb213742ea518f90ee1eee42d87ba8aab148c2aa518d8c7219da8c5c2fd051d462627a8022a30f034407c518589b6137430248458fbe21123fdc86b0ff60cd209ec1250062076409e46b58b1e175a358c6b109ce1ad28c1cff11fe618247f75181825e061e2a08186a2ff0be4881517d91121f7615287ed0fb945ee13e88830fa7219c3e951798d5e1ab4146842c8e431c8417c8604a2ef0fac3205127a24e3f228bac1310382008a8b9c71b0c094576027915ca2e3005427c516f8a5e0cd618d8334a2db0c6c02d833690bb215442e516b84860b128b4c12f0a7a13e28b3c7eb0ee91e7603c879d22cb21b43bb47c590c21f128b1c55302d245863f5883ca2bf21ac3e0515d86360cd403c87fb10d61dd28adc1bf043118ee27c86f10c7612128acc5310af9455e09290e9028121c617683068ed721c43b59155905212da8a9c2cd0611219643a86c50edb1db4432432b86320caa8a8c86b0ff5453e2388483076d4536092813ca2970c6427f8365065545263bf879ea28f13fc1b48554a28b19cc3845135a26a12da8a1c499076d450637784af0d521c9a89fc5730c6d445e1769116a27b19bc32e84f8a2771ba433f8710a2730b642d486faa26f12e489ac30b226720bc41887e8a2630bec394470b893a1c2a897c3990de612c42fb8729056616623b0c6ed0e121c2c31c851509f11d7e00387610ebd44b6377868d0e4e11cc320512b89721c5c894c87d104d1e2e433878aa24f3f1c35f8fd0a24b144c0d3857ea247140409e512188420d2a88fc5110af9447612582c4a23719b4370511984860a4288bc2cf061531ee00c80f88e571bbc395485f89321212428c86b10a11d963b2885e98f331ec63c8484a22b20943fb47a390da1e72069c0d305891da63b487a2812704540495113a1c60cb240dc8551035444624a910f87260eda886c1450045442e37781870a7a150439551098a820612883c12f030d035e06b80f6a20b034407b5103837e087a880c499080143ae87584b8a1ff1bbc25886030e5143f60978543030d43ee2cd81daa1f31fcc3bfc8610efd212e430884aa1ef12541db50f5892e0b94879c6ed0e1543c643687f0a1df150c0c2481790fe205a876c79110511ee643987b8a1d7429c414481990622062874c7f7104a1e82873c49d0775439616f90d08e4b1bbc39250e38fe221b441f50e18c960b5437c50df8b1e174286ec7cb10ce21d286dc1bf04351616299857a8b07160c26d8584a1b30c3c43c4859812a166c868476f8ede216285cc2d72171435e43e886ea1970b4c86550d587da008a869c13102660b12868c1bf03e9433e37682e70b9a1c32866c54b0c4542b637390aca1971b9c248864b0df143268588308a18f1f8c3c8c8730f2143168588306a187050c860c2e303dd1f2643987c8a17f0c8c1928484a17b03743218402a177168c0ef50b98922168c37d50b7848642d60df82e3058942ce248811aa163429c3f150af847e09f2856c4910df120d63cd87eb90d61e923b9c7730fd51d763ae883509b11efe42d87be8f7b21fc3de50ab81a2008a854c3e90805429e439887090fb21fc43e50a5812a07d2851c2e303e11e5e185877190fa21fc3f0430f8ee21e5a186c30f05360c3225ec48b059a046a25dc4bd08be12ea850c599057e121284fc3990795) (ReplayFast.packedGroup 6 0x3856914861b22c1382e307861b1eaa3d647ab8f5b11d318e436591fc8f5b12541da416d8726450a077ce751ec248ac0b680ef00c221ac3d681a9010a009401c8537030607ec3fd805103f63d847ae8e1b2476021c420c0b1242e0ca23fdcef31de2385402a8087074a1ece92480b08f5b03bc030886b02da48ac7b08eef00a21eb40428025007200ec3d98f651c361fec7ae47b380a23de47b78e1f1d760c6426a83a5010e03343f787f30f02001c3bf88e9013602b41118f4e8f5b3d84915816d01de3bbc028806110d606247af8f4b01921eb47b285230c3648c419a86b924b51eb67b28f630a46186c19a88410ffe110c913478d81ca036a26ac03322c5068618a82a9051d03be0778e7324b2493473c922b1cca05b47b080c91c1639dc3d6827524bd03be92c854502da48ac039926324c20c6c02a92431dd627940648e17010e06843d9878d015e1e0c3c287ff066a0ccc26a840f01de1d7c0178110a48749840b680c92485499630383e0a4c3498492c5263831249847a1805521c23d2a930d24d1ebd497e52d925d81e228e292dc45d0ffe12cc913525982da06bc92989e4a47308040b4416d9cea3d840b6806110d649628f6c52f040221ca8e0c2a7053115662fa83ce82db05b42ac91791ed905b60b691b9a3da3d82738c087052d05b67b0922b02d90a5e10090ba82db018c1a5851d10ce0a5c7778051035e021401c91c1247246e4043820101621e143d48e7102d915662ac8f60a4b33d7c1a78f5ca4af18a42bd52558a661b348f152539eca3d0c0c98f4aa4a346ec19b524f880248de23d83b68ff700cc8b185230ff521fe40a87f28ab321fc0318867246e3dc41b28f7e8aaf15642668556a49b018c433521f996a32dc24251a19dde39c613c8f6a8f5b487c73891a122de14bc3ff8803102a1eb41f0822b02d9492e1d2832aa4931e0c3c290f10ffe43be877832aa457017c915800b01f1491e55c8ab5248b0f6c55d524380aa45bc3ff8785015e02cc04382011c31490602f80f8a47f385c1d28f44a47b438c9125161a2c2489291dcf5d074a386a91cce2306ca387291bc36f06c63dca91ad22509fe00d4919c83f245b43c48e6522b80be021402f922b10ce06240d48f431cea3d2c7af852f0402014c0b487a90f0a02c404380c91c3548ae02f8f61010a03240c4922d245639d47b28f4b1ebe186c291805510820cd435c87ff102a0f8c259844308ba3d8a918c61b108148b67b0922d23d948be1cd83d0a45b017c042922b90d606ba914c053040214940b45227902a0f8a912c4ff0aa5488e29d834aa3db3d941ac8f5ea3833d241b28f44a3733d4c1b28f4ca347186c3098f86a34345bc8dc91c2a2f3132436c845ca2c70e948a55145805e0e9419450b9a17245ba420c5230aae20f44209151102a0cd41f080551c1639de1d28e76a27715bc36986d70c8213e289cc47308f60f32891c2fd0521442e1cd8022a1c345bc2978201217142ee05891a102d142e640187ad02d1428629e818290ff21fc7bb834f1ee121fe1b183571edd2186234886090e7468c0b6486d89524642435c5430695219e29a834a90c311b41e6485b8a8245e242ac52522c5211e097910a90771bcc850483985b242ea418c049238120be30691ec904b049489148238dce44e2410c6ed2289207e252913a8dfb1b9c37e413b824a04ea0a0c125028104fe092813e864f0c64193432986320ca2197c319065d05b6093816c82cf049c0b3433786360cda0b4c12702d11c4e37487128e331ba438c47158dd21c52388c6e90e21207637390b88fdb1b9c87046f98dce1be219cc31b06711bee37386fa8e2f1ba438b47998fda1e623ebc8310fad2036418882e8fbf20c4406478d90621e323b3c7df0ecd1dee3ef877a8ec720943b14801904a2002405c85b1015201e42d88068f63216c3d8480590ce20123e5c8670f951ebe43387ae8f8f21cc3e3475b90e61d6a404c8731011163643f858c8fb321fc3ec47cf90fe1f3a120c8550481205643088148efb21b43be400790d6001a2c6c8470b19136641d84d88fb720e426c44679046119a3ecc81d08cd1f5e41084668f8f207c23342a58fb60a923dac7d905491d6e3eb82a484831f1c12041bd8f6a06f2003c75b000d1d8e3b180068ecf1d9c003522189da17428e1c05b23850a5e1908296a2ef1bc48bb413d8a0e04f28cac6ef232945be02d916e8e171bb438551318dde44c2892c5372249036e08980da8c831bc432041cb8262072a391c6ef0e451c9e37787268e531bbc3944183825e060a0c0c12f03010576096815c82b704b40ad4157825a055a0acc12d02b105fe097817e8b331bcc2cc47098dda1c22383c6ed0e0d1c16376870486970c841a5424f8266093a0aac12d02a91c36376870ca15b0b6c856510980d644228f9c53f23e5450617f9140a1fb01bc87e50cf893a433a90fc05500b639c290ec2b905660a4290dc02309d2060a90cc3e90855485e3c087ee83f3098c16241f383e60aac0fc521588da0f42909c5f50c6148463048550a41f021c05851638326458a906c37f0642108414b520b8b1e173a85bc2fd216d482606383ce8f5b1f7c3d6520787260ee28fec53923f9458e09382030c22458a902d1610aa5480e2c7909ea21304bc1469108a40311ec21a432d863213fc19651ffa18e0c128d7c31909fe)) (q (ReplayFast.packedGroup 6 0x4bfe0bd80b904314bf63b98868a5c71d1497152fb8cfe1c5297cc1ef25ef145c0ad52f585b612442cd86faa5e7050c97886ff03e14bc60a1826aa5df0fa421652ed868a13e2975c64304d94ba60b0827aa5cf037413752e580ce008a971c5c321e54b862e280a503e94b7e05e917ea5bb01b488252db8b4620748c781daa5b31a043458bd6a5af038c08d50dd847e0b5432587ed01c6437412d52d584e24b4e15c81f0a5a30fa41ff52cf856607c2966c76d11054b2e17c821ea5930fd424252c78d161c52962c2f325871a0438a52c184a6078295fc53703014af636192bb8eda21d295cd2b10211206640c8886a56f19e438a47df8fbe21e295ac51902ad4ace088811b25631e443c452af83de070c2e752ad80860552955c09914094aa60b78218a54f144c0ab52a58a1a48ea951c513007a0562926c38124994a662889298a157019485552a18f3a48ea94fc4cd02d114ae033852aa53b035407447b580561e74948416b8a4a0134420816b047e0bc410887bf0f694a6e29285010c36154a94cc5310c521b542be43f789561c9a105c06707ed081e280802b0a4a01243bb87750f461fac412813f106221040b5823f05a2081c10587d50f6e077a014c02906d6473265bc50d196d4a5e02080caa52b010c28c826702b54a4e27f928aa523140491d528f89fe4a3603c928ba45a1dda944c5f503054a1e3f18308a50b1f1411c52838a460d8401592818a02107a93fc1cb058949f62cb81caa4f7140428f86111eea48ea93cc027009201e2422c0270a3e183c20fc84500f1107620f841d090949de0e982389ddb069c77651f5878247d28d9c529236549d628886d50af549ce1cf92718a1a0caa925c50d249549be293802722b949b612180d6872b0e542cc526b84860a4a934c07924cf459c0b452638a4e4572930d0f1065120064008334a4bf150c0c152578c360d642a9523d902a0f82738c0531ce148ee01881d32299483e1c1803d035646aa8edc51902b5473e12182fd0525468e234842ea2bf00f4042511185c643427c4c0a507793e0e03080849efb144c0ac4f758f4620fc2a94f6f89320e4c06483b89e9b0fa48e74ef183a63bc2779c53124ad3bc6286914d21d24732776c5370a26388e0c2818302b642dc0ac4e1d856607d270cc03d02a9385625691d4996f00dc8e64cb58a4a3852420c525032a05a23fdc52f00b6080c85c47b38a8602f40c14703a21e0e4c23483ca8a57085c29e910687ef085c85043dfa47a1352199c3fb07ed03be32b84f8816739d405983df035201840648537030607ec077838107060d347b0870300aa14ac42083331c42021c1d280330f650cce03081a90a6e060c0fd80c91082386c02a8087006602c43fd8785081e1ffc199484180aa3864776915f06650f8e22183e28a571c0c02a8f6101660f7c0d48061019214dc0c181fb01de0e0c1a69109108238847c180870a564772420ccb51c3601544204cb580aa38748ed8f748e0702cc1ef80ef07023dbc0d480610192387c0198f61074a021c29b818303f60d341e782131e9e43e47bd86250b1e1c0c77980511ce51c0e28781a900c203241c08e1f1ede32dc65a85370306061417e834d1ec20a0c1628033074a0ca43f98f7d0efe1c0c04d81cd0ba138667b8840f1de10f7e1ef80551ec203bc1a68e191ee63d347c280c91c453d4e0f48f478b263d1a7a6cf6101de0d34059806107be38647a98f7300aa468c29e8f4c9f0f0bdc18a4f8580660e947aa4f5f896e1f1c4144f5587c2204c40890f122a243ba7a6c0830192060c71181fb1083021c01988409ce7021c420c3a51081386602a8523066a1ffc40a8e1907c2032491d4e198c363d2a428c24304d11d562a08182899f092c8bb43df9ebe02cc739840900c2150c0c182fd03f603bc190812f069a3d8404080c91c3232f465d8f731ea6388c01983a521f23e1426783bf042617ec30185f50126008c12482c51f120c4c3818755096644441ef85cf102613ec878832a899f3e1c8d183e11026204487888510656133c26685e29c3302cc077834d1ec2386430d8f5d2476451c70d4eed9de23874028920e9c330bf40fd8f4d195632a470c808709aa0e943f787f30f02205405883df07c20144259860f1dda04847ad8f5505060c4c10982c4a4b7071c27c525988e611ec1e8523f88f2120c1e64f7f89ca173a7a4c5971e8f02340e54f4589aa0e9491340b3816639d270bc4431efd02ce0598f42852f19b41ff40b381de0d3414b916f0ffe1e1402a8f4b040202ca14bc0ef069a3d8414b8f411e8e0e047a480c91e8a186c91f8e17228f0f8443f84d4a1f31414043803303ae026c87c832a9eff10e45eb42979ec203bc14b8f5e9c1744e41ff429780a60d341bf83810192382c7108f7f1ea2021c2928193052d382e0298e0b228e14940c9861b24520a5c3f58087107a489470e51478402014c7b98e23010e00cc1d280b10f061e04878877d10220cac04d83e1099a08c414b4e0b9ea63d3470c852509aa0e943f98815228e1afc3608e0b07c1451e7a984d521e220fc9299146a49312cc09052438a62143c312857ca463143c2be522b8746452a913c87f07c1485e28885330d9a15f28b1c49922c30e4c1da4f5985fe0b127abc4970e093aee43091e49cf31e4425e4e7789fa18542a84e73810603ba732c4930801) (q (ReplayFast.packedGroup 6 0x35026b0c42301f1350662880251a8a31361d4832e908b200415682bf03ea120c238803d00860eec4228d4518a2306c64983a903ae31340a48cdf81c62b9a626ca970322067449fcce31b26215e29b8182908b11c424183bb100200f401282ad057e07d42c4860d127e21145f888571862060c28e8537189206749ce48578322215a422c60d03ae21141d48505105e2b84585884d040644541958c3517f20d9c66b4c35830614dc318484583ae301461a8cd10306150c29b8d311a7a013c1b084fd033a211469a4c3584060644548493f804a24fc68583a90a0a20bc4268c17a22a0cba49fc1890c1a162401e8bf110ae30c40d38c490a3e4e7242bc2030a52013442b816890030ab415f81f50906044c15a8471022a200461a812d026a4edc870802307760c849cf8c1703ae4e8c6288c3d188230c49d0821b0c1a080c624893f035615dc5f883551269305e190847109060eec15f82b5189a367c6a08d61182e086c66f8203013224e260bc527006606240d281a7182e363c1aa804f00f218448fb9224a73f0ab415f81f508e2120c1dd939e986b0ab415f81f5186a4ebc65f939fa76a34069d38c4d275a350265fccbf273e313265fc1d303ae32fa63ccc79040a08046714c79890611e4238847f18be080c63c4c35855a0afc0fa848308e234049d48c3490030ab415f81f5090611c44008d01186a43849d4c3b9195207649da83a719f1438661a8d01055a0afc0fa8483022611c408a812d276e008c1dd8cf103120c841d48505006633d487089830656020c3fc8bfd0ef64eaa870c35306aa33f40d58bfc90030ab415f81f50906044c15a8471022a4ea440093bb04324ef49df812d276e008c1dd8321278630c46118c3d1882014c870835306aa31240d58bf0a787075c9e18904a77f0ad415682bf03ea4ea49dd82191002120c23893bf03ae24141dd93c3a76a0ea49e0ccd1040231aa9dfcc31184630b410081d512094ef69d4848308e24efc1dc93bca76f044c08a93b6a77f06249df53bb90020ab415f81f52752120c23883b9277606249de93bf9862062c0c98c2d1efa31229ddd3bb277b075c9de53bb988618649dd8c2d03aa4ef69d393b4a7770f1c6208c43022604540968023187a4e9c1a788f11336260c041857707114ee68b38078a76f056409684e100454ed608981151226245401153b1a762062c0cb8bf8a763329c0c88bf69af335e40cc8193194d35e665d818b19b5200608981151002008c6bc8d40a75f120c23883b89af30ab415f81f5025a32fc62681d3090611c41dd93ad1225200615682bf03ea4ea4626848308e20eec6a08801275e32fa400ccdf064235842978d41006613840ac81891002363c0d58c1706aa4572400c18919be0c846b0805b0a5e35041a984ff100214bc42192571af14ea6241811308e204540978023064213841dd93a9189a35046b08033276232fc0ac8189034a069c60b8d8f06da4ece291915ca76335049d7c1d3122a4eb61d28d78a757013c03c53a988e2120c1dd93a308e2120c1dd81d5122a4e9e9d28c3d0746310a9d1c4e106424e8c0eb8915274b0ea41d38d34a74730f46208c2d0a0a05640c481a5034e2fc4624802d06da185c29192330aa54e866288c4d09fa0ab415f81f5186a044c15a81151862086c101890503aa30b40968023187a0c84620805b06a62152482c113022a24144818022a73f0754616539d987a00f40218bf1184e0db491a482189360b94410539b813204729ccc5b10b7a13e29cbc325064210b29cac51507fd4e4e379859509094e46098812f04314e3e24592d6a71b039c9c5c66d08094e2625186e909161f1a9c3c3e9089610029c2c1c5043d4e0e19183b4a70316ec2d784f8a587197c33884f8a403128c0f19129096d078e17992c283bb078c14e81dc87ab12b490083d4a6ff414c6fa835520e14df61a783671b9d4dee1b383651c0d4de682d8de906e641aa9bbc16f04394dd605d8347079d4c3e373930ea6e710741e653718c060872110c695095e1c9a10ec221056608729b7c0bd0bea087a9b6c06906954dae2e083b4a6d305bc14a53678e764d862f99360a61f4c3c37d536582de487410d53638a2605729b0c3010e514d7e2ed815f26bb0be410d535b826a076a9acc54103014d5e24487eca6ab0fc406d5353868e46429a8c2e121e54d3e033817ea69b10241e7534ba3e621ac148425d85a204dc12e53498736024a9a3c51702b14bae06e92eaa36b139c8da5345891a1bea9a1c6e90d0208fc8be871490cb21948565341896244c299fc06b02fd4cf628b8156a677177c389533982de086a12cc23f04b14cde0ab85190a2e1c32961c4a325854cd60dc822703bd208e2468822a66717d405e83d0a6631d04997c6670e114cb61cd80b701254cae37f81f2a65305ec8c553278b7e16cc27c52fb894a4bea992c2ef0e29437624890dc8833206420c5323828609141345303892e0b9c255873105fe43cc39387290b6e4c0a971c2e725c54c5e0509316a63f06fc05e8603263d4c860df931f8602087a98ec14304d14c6e29b857aa633177c38b5317813a008a98ac14303594c4e121826ca62311d41dc530f8fae21e2862d0c50df14c36183930ba1621bea984c4970e111f7e3ef83aaa5c7125c9715307830243f42fe83cea60b14f40c053038a721d82980c87d0e2d) (ReplayFast.packedGroup 6 0x8c0218cc7009a01e43bb877521e21fac8d98d7d1a8a45146494cc7986a04540898321025a008c0218ca3990604040838c95233e336261ac027186a335c6688ca7254a327e874924a986b009c02680790eee1dd43d187eb2366330c9528d4498270cdc6768c49182635d466d8c9f186a364a64fc04d0322009c8d987ab235a01e41b38d3c991f009c0cb8ef098e7009c0168c3c988b065c6564c2ba292026a613c2ad08e24e8a5b2c197254924fe1a6893f06aa0dac6ae8d590a6247dc2bd493f869a34c469e835f0a6215ec69c86d91a9d0cde19b87b58f6a30341b28c048f6b0db41b98d34866f33b46b4819d066e1ed46228c430c36309a3dacced1ad2067401387b5127e2d9430d8d551a6a013c947493f986a120c23887b5076e33b46b48c2b066e151449f861b18e634e41c783a5175531ce67683371ad21ed449f861b193d24fe6b88d7d1a6a184464747b599da35a419b893f0f6a32b46518c72985733b46b4819d066e181c6158027198e2d949d987b5833a1514241847908e211fc90f87b524f601340248d6519aa31bc0da820a9aff34c48ee8cb096cb009c0ce8545090611c41db838916ca32369d98d3096cb009c5b28d550a46013c9414b65825a044c08a83a507be260c55a8523004605240218b6501c63232663cd6919da0cdc615811308e211fc08a8321198e31cc65c812d0046010c2004c73833a1ed493d80491b120f1c6394cc799da0cdc6b48c2b194632b41dc8ced1ad20cdc6158cc70c0e327e1908113022a04b40118043191e322c64dcd610202326a647c321033a35fc41f90f1191e13540808d61193d35fe8fc8f451af9331e3038ca30642009c0ce858f0c4e14ec93c8777235a43c44218cc7025a145c27c8d4f09aa489421985211afe18e46c04c8f8226045409680230086323c26a8c8aa4f3009c93c8079009635849484ca3833a1ed493d8049009635846519291878e316a615c607033a3114613d291184e30b40158c2b0eee43c461e8c2d005614048e64c2b80f2012c6154c27833a4a441908113022a04b40118043184e0404615cd6118554a466208523009e30f401692838ef2489249fc027127d477602792829ad335a460d8ced0c2230145f88f45181947262418479079535a61dc8c1f0c4e30145f8854519da120c2388c0d076e186c1d28bab186a0e222a3c08700aa47721f1c19925210cde6858ced1802067467693bd0d7e1b0435c8437005a4a4c8e487ef21e2454441f91f907c6489430d8547277635a421e83369ad34efc6b44547809a01e21f1cced277a4a4c8e490f1107e47e43f988150d7e1ae421b847108fe148c292854707fe0f8c9dfc47908fe35946b58d6d19aa1c6c31c885a87c70f8c9dd5293805a4a4a19bc04f066d4ef6600819d239243c441f85570c36344a9ddcc431afa49e41e38c70a76b163c8b44d61822635829d7c4ff19e14eb60a781eea313044c08a84f323114e8e9d093a2a757199438453a9818e0f429d3c6d507fd4e9627285d6a4c301e49308776a2770034007850f057611fc312858f0af644ec2bf53a38db21c22944c5370b01455e28c840687730ee46764c178282305c3d04a97a2ae0caa49fc19d27650ee61dc8d1c908b00ec2004801810e026a1dcc2ad057e07d44008845127e30e4012848308e22a5c1dc8c0d019630140eb83a70c321414944834d18994a2657e83c7069e302254bcc39090611c41dd8a970076322c0eb93a719bd2a5e2388483077600ec01e81d70752337c6408c8f0c322c2c03f8a970316320c29e928899bf00ec01e82ad057609a466f53a18a221b5c2bd4c4da44e0caa49fcc3900e62114626893f074e355461ac3c7019524fe626848308e20ee449f8073108a0ab415f81f5019630d40eb8073273e2bf41e38388a73f0dcc1e38d5c989b120c23883b9127e075c03982ad057e07d419893a7273e0d6c626539f866201cc6ba8361189b0e2457e493f908a2004012893f0a0e065c626804f25420d549cec35b1a69313603980cb078e065c283923b0f4244540128c4ca3ef1b646b64c4d989a34c287cd0f91aaa0dc46ac50f986b60d7c6b84c35878e355249fc84503ae200415682bf03ea120c2388c35127e010c0a483bb274a2b9c870c0e3190924fe0eb82ad057e07d449f848308e20ee47b08619161618a46634d9f865635068b28078986b30d46a04d8f8c323d826a0c2ad057e07d424184710776075c6668d0b0322363a61acc35034e32b261acc35108932fe1d490f8986b082c03980ca95c3213488a832a908b0afc15a8845109f02f410f4845908a213c656493f874e3d82427c84f108a24fc0c493b1032e06640c18537182524fe61c82ad057e07d44008845127e162465f860d0a0e04f43cf884b274a16aa427c2ad057e07d44008845127e32fc4278c2d15c206240cc818b1892215c6184ae18a0e18342c48025186a4532427c471090620041dd82ad057e07d4422893f0c1a162465f884f15c2141c09e8c358f3e212c9d385aa95c332c41d4807f152d213e3068189109e32c41d48ae11616080c61a8ca6909f06240cc818b109e0ea469e885719a1213e0c58507031200ec3068589004a16ac585884f0ed230d40a080e3190524fe65f848308e231446618d41077635141d48a970332062c49f4d8f87522a5a6a0c50718a2062409e87a1222a)))) (q (q (ReplayFast.packedGroup 6 0x151c3be84d507be1fe4291876907c6487a3becd311962148c1f185011ee90ee660289050772151e1ac83651a610ee64828c050bc624e429e818303f630e42ed815f077234c462a85230a8d0ee608a81130bc604bc3be802319da301430d89391872120c23883b707720ab415a83a509aa266c3f98627102a0f94259831502411df66768c050c360ee42f1809b12722f3461c82bf055a00f40f7877c920b33b4602861b0772178c04d812f127214f45e6818318720afc08982ad022a0c84011803d03de2a743becf45007a1df4482808115292a7630d83650bea1df44828a9c980b0ee42f1848308e2026c09783b712722f341058ced18720afc08982ad022a34f41d2923f0642008c01e803b03de32ec64881d319bd2f36105848308f230441e649398136178c49c848308f20f2c0978113022a2a46190807f004524fe1f1879fa50a1e7a49cc5e3057e0ad45e691c8920b34f40cc8cb090070c841e5477d927e30f2002c3a50009178e48282ad057e24e40f7877d19da0ee460285e318f2200c41b8a9107c61e8488a84d527812a4663a820119b520de653820118b9178e60282b5057e0864156893903de178c4818099229e24da2f1c77d19da301415a82bf0432178c156893903de026c1dc8483022611c408a83b7181220dc0118c0d1af22a440e98cb106ca32ea548c07f152130362418479181930263be8ced056a0afc10c85e3055a24e40f7809b0772120c089847908e204541db8837004630246bc8c0da3c20f42604c08100fe2a82602c2bf055a24e40f7877d19da0ee4241847908e230c46118c2d03160f441db8c3d180a478465a8c48980b120c23883b7187a47841b28c4897f30d3c69e4bf78bea086a49fc1d3196124e604d8483022611e408a812d007a008c19083cd120b031c04d48378642026c6768c411a620e94063832119aa0afc15a821918de080449c477d8136044c08a85e31aaa0c843be812d007a008a3beccd71886026c67682bf055a0ad40f78f6103a6062c063821918e20804548807f1209178e198809b0b0f120c23c8337818e0f3204dc5e3181a161c6aa804f18e633b462183371a32120c23c83cb079a1df45f88cd70416026c0c488371ec11df62c385e31aaa30341aa8d348bc70ee467683370b0e34642878483057e0ab423c85e3073e1df463983cb079a18948f081ef127e026c61c83a51a6233445f8c19123951df62f18bf1074a30122f1c3b9066e161c68c850f090611e423885e317e2302461a8bf7076e3014019834f2392163c31285cf079a307c37f8c1d0a120cac3f7915122de2fe404dc1a7041500161a7803307c23e1440980050efa026a633c0bd019530d62c3848308f20f2c15682bf026a07bc1dc8337100634623bfc1ad0afd178e2c385e306b60d9c69845e3987233b419b85871a320ee424182bf055a11c4013877f026a065c2f181ef076e34c48f0926f1a891dfe67683370b0e34641dc8483057e0ab423c847108fe1dfc0f7921f188a49bc6618803a29e47823bfc5871a1e009c6768587009e1dfc401877b00f206240c88c3498ab351462a8c6a986b120c23c83cb079a082c666477f986a33b419b877f1a3131561058cd08eff315402780271a16323c0c88ccd193e204c66387f30efe2004633820b18a23482663c3291a15327e87890ee991f49846854c55834e45bc6664c3587720cdc2c38c351a31314630983e0986b0734241847908e20edc8f083ca96cb013c6874837906e4a822c3c3370b0e34622f1c367193e2d922c3c58707720afc156850f0bc6163c3128c11034e07bc8a785d29823143c190858f22d218942418471057611fc20492430d220edc32086570b9d2f3692f87b3043d178e1dc850f0b0e150c5e6834d0bc618ac2bd86d91826304460683631809178e5e685e3183d304e6098d3906ce35c2609c36b06e234d25e6c3b9179a18ac6964bcd98260df415682b5179a0c542388479099604825e6cc39179a344a60dc1a70af92f36609837d090611c41db85870a86342c1d28ced179a184c6904bcd88e211fc60d93a71799306e1dc850f19da0afc15686b90afa069c0f78c351615304e2418471076e33b41dc8c5117e2303460d8c050c260e946098baa98a311e424183d10b0e31440d387b298a333b461c8cad191e342a61ac1d31959309e2a18c27017a441a613c2b5057644848cf8292982718ac60f4587980233b42c3819119991e9e0838cd88b0f33b460985350772143c1908483057e044c1568471022a161c618804d0f4e0edc6398c3d00f21ddc3ba90f10fd646cc628858f0c4a174c2e781ef025a10cc01184f918aa051432b924290a701e48b391b28f4f161c62183671879161e6098535064230d41a68ced0772120c23883b7198e35a46c0804d040646cc3d387a90f461f142c3885306ce2d947b048539a6a32c430992768b0f01348d987a910a614a41018113022a04b401185870c56178e68983671a9d161e1a6850f0afe15ec0a285d30baa161c61385e30c2635c41b58d349b03335c1b38cd09ad335f41b38d44998f0ee428782bf02260ab408a858f0c4a174c2bf81ef028a04b40114c3599da304c29a83b90a1e0c8424182bf02260ab423882bb08fe04541db8c350b1e18942e985cf03de04b401184f9028a490c32b86410d9e1c2261ac0270642044c08a8c35025a) (ReplayFast.packedGroup 6 0x13e45b284718f56163c1568471198e1c6c3b04b659a3a015c3da850f0b1e18948a785ce8f6b30143da447f88f20ad415d847f0d1a1c9c93a86408f57120c23c87ab0c09214e19590e92299210e2418479108303141e647ab81820f32053c39f0f5500a66768025180a00a4053832d1a1e1ed69318d208f4f031404d40a79a3a015c3d3853708f2120c004809b014e085c01483cc8f4f1e9c01480090136347402b8c05057e0ad43da8531014e20c605e82188f6b334466a8355004a498c67147a78012026c01487b521f2057c0208d1d00ae143c0398c050f4e0e1c31285310efd1ed602680290012026c0128d1d00ae301419687a70a62029c0fd87b5104a35ac2969268904b14bc85c47b59a3a3014014805702be0cb403987a70012026c02086d3035a490a3d3c025009a01e43ba87eb22a246cc8b78d64865b0cb41aa83671aa90cb69ce8d308053002404d80571a3a120c23c85350f6a00a41be913b0f4d00a60268535008200fc01280091a3a3014609832d0052320403c879d0eee1dd40e690f10fd649c48d9839f23c2324a014cc13009a01040128c051a3a01e43bb877521e21fac8d9882500520cac65c8d89073e1e740e691e0904b01046028d1d099a14340b48cc303f6029e006800f0a1e0ab4238858f0c4a13e43028cd70b9e029c2e847b59a3a015c3da882508fe11c4004809b007e1002412c5350012120c23c837d2276309c1e847b580ae002404d803f19451e9e06283d0865b322c0838c9b1a71015e03980570f6a015c69e83671ae905ae09680410045015e68c805702d600b469a416b82d6342a103c04d10a905ae602885309fe015c94584ff246601e40b583c71afa47e467c416b809231c202bc85300ae30145b2883102d6081c19683c71a1613fc91991f91a410cb630d8041007e0c846028d1d065a32c46458c6b0a02012403c8777235a1e8c421813f0aa60954290851f1a92352c3d38d44865b186c602832d0ff243c43bd883f00f24894024804b0a42316c63e828d23391e9e2c786390a2a45a2103c05716ca301467893af018a318c024928c82d7015c418803f00122d944298c0502d601e4026804b190632546b087a682d7015c4188041001a2d944298095180a46b44218bf1040e01340b54207a35a210c3bb90f10642301468e8cc919a2324430d858f0a7610cc9128ce70a421454674863909f105ae2808c050eee1e8c09f882505a246b442187750fd64a6c61a884117de183c0dc820702d52fc66588ca9194e13fc30d85250aa520c65b2885306423014089811518aa30b41cf8c31189201e43bb877521e21fac5f8914b196233440968831004601a46354c4982260454023804d004604b46534c3180ae2d946168853064231546028c31073e30143bb91ad21e2210c5f8914b25363342616c853064231545b28057180a045405481cd185a20943d091ad186301e40268049018a317a616cd1d022a02a40f681cd064231546028ca9194e186c02685250f4a01e46618775235a1fac4218831244a30b25b2c8530642015c0398d1d004a00b40158c5516c930b61e38c6a96cb32c40d98c4490a7015c8e48853005a342a429cb6510a635525b2cb65180a30b43bb8079009e01240628c6e985b301468e848308f211c423f811521e21e8c616914b073e02a40e681ed104a214c90f4c2d980a32325b2cd1d0b1e02840518041007e3014616877716ca01e2616cc051a3a1e8c8d78c8b1afe32c43038501027e174c12a85151a912fc61cf8cf9229633c2429cc0527651eae0e680a880af301404d8c79193e019c02b8cb50f5630c466a926f19c51eae602809b193e019c02b8c79196a1eac63985250136011c60280790eea1fac4208d210406457467a47ab8136011c67e8c4919b6364c013885280af026c64f806718f230b402b8cfd1aba312466d802717e1015e63c8c9f185a026c0238c0500ae1eac8d68c7300f1015e6028c79193e30b402b852318e6457202bcc0518f2327c66c8d1d013601940338cd5193a015c6b58539197635b266cc0b9013530b66168d7506c2355266bccc719761d82663c479056a0aec23f86410dfe1c9a65dc58f0e36189c3024cb5996a0d841ad8d74996b35741b98d54993f31e491f4c9199b6338c8fc8cd098f301cc04d80690195302687586fa980b34740c48c05181231160208c78980b30146008c91188a32a2648c19719d92ff69d88cc9195206345fe4c8f87fa1c225fccbf91ae931e628b81ed02b12fe65fc8d5c8bc7044c08a85e2980b301463ac0c901353016241847900ba301262ec34d239931560898115025e01bc011479d8a1a00dc3ce914c988702ac1e64529841a14a485d4c3d8f0202b261ac18d06e614949404c2d86b64e7a43fc87f0655308e02193b6983f13f40ca85528aa3154487184d4983b33e46be91b319ad304624882db0df53036037925e9813120c23c809b181230140654c098176026a602c06307992fd6241847907a12f3605d80ca953b026c54e80bb17e91e9610187a523652a7605580ca9523143c2bf49398d2a10aa19cc52f0671241630889868efb00dc28689052549178e27084e300450ee62928e708137344c04d85e3025e33b4089811518720ee40c481a9034a2a443be8d3d197635741d2803303a614348a6834f120b43a4195477d890611e4238847f0c36)) (q (ReplayFast.packedGroup 6 0x49de33c85db0e2549ce2528bf8996b16fc65a5269a60a49a2938c48d074e1bea1eac06b07a949be89c842ca4d343f49a783cea497090c8c590b70de2492a930c2eb0611497e12280d104d1496e16786f8a4af1aa43954a9d8b861cfc54e52518d024cea89dd13b0e25067e0b0819ea497090c85b82fd0de63342921c66d04d948f60a181f2a4730cf41c34d7d9afa10b2919c3990bee1662908c161242148b619d8386a45304d4135521f8dfe09ba908cf8b257e3f228b3c5f122cd481625891d4a3f7170438551f999d222228fbc33b079d309e15882b9184d47b62ba862ea3bb04d413751cb826636028e4c3a9201d471685387910922209437d80950b3644428d9c2b104d146be37981c30589462e17181510cd609aa600cc01041d46262ed86309267166c4995171857209b28b3c4b10e51457624886faa28b08f43ea513b8546082413d512b818247ea890c113048a42d2889c49105b643bc08d50f9a69e4c1a877d0d9215943ae3dd8794a1d301ac0c1451b8ad2054428d50e38c861b1285dc58f03e142e617182b904be07ba7c2c1611f153dd625887269e8b0ae415582bf1ad13bc615c82ab04d526f61238640923709ac136804302b1246648c891b09f126ee4dd89bd09f1364e2d18b089b130e642cc4d81848a008a66fc49919be0ffa685c6a71a1535fe24c83b49afb11ec1e54d798436359410f4d6b86021bbc35386a11ad3434c92d82c49acb019c0c24d61a18e0c326aec2470589356619083849aab0cfc1c6451b8cea146a664ccc904e1352e16290d3038613e2401c3231005352603588469a8b05440f94d418546083a690c08f039534660a781f28ca7194c42e87da9a1f17fc27c4d0b8d4213e267eceed03e533e61f583fe99eb070c1ca4cf185d64322674c7730611339e85680dd0c861012671c5f90729337e23d83b499b716849a24cd9829606d266ac66d0ae6335266bc159007a0e3a66ac4590dc9334627c8cc502fa0a42664c2b903ed331e2c982c4998b1a4434d84f89987179c2f684f89977050c0da4cb9895a0f4265ac2e302a217be0df81f08bd317a42f784f899630b6c96d4ca9869e3e12653c05b23d9328e374912a993f12a45f8428186a60a02294c0530a51307e2928c1e993b148c92b43df86ca0f7a5fcc2f526311dd628f877482cf059c5fc4c9b85a64b5a64ac2e325e11ece03787b29927019407c46eb80a648e22c6c6eb0b1909060958240837b04a40de4c9185ae31aa620c2f31881323625491d4991712a46024a9d85ca2a72412c2db10491a4e2588692990712549034c81806e49c263ec36b238931e602f918698e7064c9144c5586423152638c1ab254521ae037886a98df121c1ed84b898d7123c9cd4c63891e0c24863939a98bf122c1698443096e43b49c74c5b85b612443c890a702364bac8564c4982de462a620c4a5258d30e6348869b273130d625582ff0e4d30c625184b6985b19b42014c27848a214a60ec73d2261304e250848b096d301624a84ca980321f438982770fa92fd615381f097e30f4423684ca97df08b44384bad896e44a438a4b6585fa4aa254ec6670e0d24ce15c82a9028607c2429c21b043e022c972484385c64b4c135483785c6050c96992f0904b124408e46938bfa1a4c39147ab823a1e6443d86fa8f53019c8c0479d8b9a1c2a145c69305151dfe28a93b48503148c01684ff2226155421e9251239909fe140829f04fd1dd627e92108b0f12641c98f4c8a8f14cc36985808a5b1114221843d175905ae089811502d511fe01b922c82d348140b4432d865a35646aa83631a610cb61968d3906ae34d2196c351069e35c202bc50d00ad009e013832d00c631d2238c0a50b9d009e0138c00865b161c01388431539059e2a38d5506a634d2053c05b1049015e01b8852809303240d64029806e14348a64027804e0cb401480571a3a120c15f8479056a0c8462a8049013601a410c847f07a101260628027069a3474190802918aa015c29a850f057e11e415a821917ea163c312847f0c0a15ec60986d922421c9a013c0491086009a024c027018a0c840148c55014e01340248c5e814f0ad4190802918aa0afc10c8ced022a044c3d48023025a462401380571a3a30142388625014e31ac6688cb1040200ac49988e100f20cec2bc87751a9e1fac8fe92390a5a352a053c12d064200a462a8ced180a00b403c87770eea43c43f580a702ce0e7c938832b106e4a7a0b3cc0500520c8462a80571a3a04b4053802d00f21dd43f582b5057e086429a8ced0a1e01cc08a80a9039a1dfc3ce833b106e23840b481670af214b413a86b31989029e08a8ca70f56029c3ce47a9804e015c68e8321005231546768c05057e0ad408a804700d2086423f847103da02a41cf8d0b005a498223fc0150a6a0c84287858f0c4a181427c833f08fe15ea238c7a908e234d460e802d27711ea608a8cc31a8a00ac3ce8079039a1ddc05490f124e511c608a861308e20734054839f0f5646cc91e87a88f57329c668802b1a8249c2238c7a5194e1e74668402798f2301467687ab0136453c0238015002e347402b850f1882009c03c87750fd648fc0338cd5236635942c786250a62173c23884f88f571eac0138b6518711eae3d58b658662210a3dac01722e11eae1988d1d00ae143c04d8017002a1ed42c786250a62) (q (ReplayFast.packedGroup 6 0x123c64d41fd8dd228fc50c82d3047e177c7e9822714061e74534848f193652143c781350faa07bc0f881ff03fa03142db8e7b274e3a32a14ca7d145a50a4a59c2df296550a618a94b315020acca148a3ea96b3e1c17082df296952de0b78830a96b28b453e94b394062a04a58c49128322072a57c177036552b69fd8a3ea1bf143c86f54ab82de48745b252e98a2e057214cc133003e005407c82988cc7172433187069a8305846a092e8a59b4b34363540780d6035a38cc2f30e312c5e56b8137162d464e95a933d23264ab4a0354a98d3a03e2a36c2e105ee51b2a53c2e1054552961068f90a9470b2412d54a1889a1b6aa4fc2c9061552761d18baaa92f1a3ca4b549b8d1e0fbc21554998d1e1a6499354978d324e6231dc53f0c7552560dc82d10eb5524e26d851727a9094e3dc875b04a6076aa34d0df0b1e51a26c9cbc517922c6c2d28be2978b2f142d08d92978b2f1458b479d85ce1e72a48cd611935523e17382c4a5a715ac969548d83de163ca45c5170b9d522617f84b1290617dc39554878b3607caa42c2d301c65096a128c9aa90712c427c8d0b0bfa1caaa40c03f01d151fe17d8739062918fe31f83f1049d51f61258290a42b11a490a53f985de4fe2a3dc3f30c8151e615d9176a8ef0b7c2e18747093643caa14c23f285151d62bc8459071d51ce16494668e33129438c54598bb210ba89dc23f227542ce85990ad01ba5162a38c2d519b551be9db8c9aa75704b409781ae8547126c9d5420f854608f4107546d8e860c52a35c74d062951a626d8604a2f703c48bd542981c60b4c2489429216544ee37486812275519e17783088c9b127432652578c721aba385c1b702be0862326c5c70cc61c12323c2ff24ad03be24e870b0e1216d42e380ee89b3191c32684d8a8cb14d427c533585520a4a875c6650e0931ae99a90eb18d5518e24d8760a8c319fc7e8545f89361c229f7c16f16ca087415c93eea8bb15e40d953dba7b62d92a2dc2ff0d2e1ce439354598c864f2a9edc2b918913dd617f86970e723dd29e8d3db0f25085604a93d0811f0854047420f8522057c1075433a86650ba8bdc2f30d1645ec62054578bb619e4388545581c6096aa21c5172885514e0bd8218a8a30a0c10c544f84920b12a26c1bf21a2512e0f880412893144c0ad54478496511632c9176a88700f40ad544181c64a42a1fd0cb21ae4beaa1ec57d2877144420254398a2215f42738676a86f144c0f95435a20211ec8a154338f3221ec86554318c861b7aa17c4911935359629b8d64a85b1f8c930485985b612443c890a710b109f611f888111061f243e9876d04b609f408186c4a85700ec07454298f261e643e5887b04ae1bec09a859b03e1509e26d867690b3209442c86faa84b1e4c3e58256a847144433b5421812a0ef2a0fc1b70fa9507617c8314a83742b4248941990f20c3c64d46698cd213e2975c49105b64bac412541783ea07c402091daa82b06640cb8dd497ab0c941ff4655808200fc13446518ca22f9c3418bd48ca31a043458bd289a319542688650a8270b2c0ed4d0f8bf2343aa08c2e527ae1c32a07c26d008609aaa06c73321fd502e17286732813126c386540789320eec23d8406a80b17d48ea4bc58b522f12a01c3930c060f421a0c34107194b9e32192e6a803144c288826ea7ff0cec937c4ad24dd4ff62ed821ca7f703c4539534da69a08720a9c15304dd1ace2a086b2a7f347e438b53ef8e364fba9a4c1c526914fde098812f04354ca60bd932900ca08729f0d12b27c14fd61cc8f4ca7e712bc3954e2b9f963d2c0ec8e2a8337066c6e053f184d24f640ac47198d161c62668c2430cd6196c66851c78de6471a9f7c21305214fb62fd860109f14fae068826ca7d30fa422593e789320ffa9f2c50f0afa4f8e27285d0a7c308749c2817b004535763788d5ca7bf00fc020826ea4fb087c10c853d0309023e047927c90330fa42034415903210529eec2cb06154f6e3c5810ca5db0f441e7839925d9264e4c9899500454f66134851904d94f5e135851712354f560d781b500c2441a9e9c7471041077e87581de98030bd43de8c00a7a3166c1de53cf85de0c2a89dc2f110fa1f3c89d87d4a79b0394136514585e245129e5c44d2151477606e91dca79315d47be53c7a16242b2640c3a319014f1617a93c38bbe08429e0c53f0d5d4efe17d873d06294ef62ba8636a5d71e6497553b985ea2a0a93fc2fb277102462408091073249fa9ddc47d08de10029dcc73d22cd4ae629892b8a76f431c18452b1a56204429d9c2b904c207c29d8c67319294b3e9678314a4a30bc4928528385c6053c94153af8e6620829d3c53d0c094e8e2a58fc8a73f14dc2be539d833a06447cc539b85b642ca9a2c33d079d4cee29b81b4937b0fbc347865b13794c669938d899b1213e2983c3531bd5471616d91c4a5e3090c147528f812a4a3a3d5c2db09221eaa877d0ef10494bae43d86fca5cb21f462052db8c520f3a96bc66d04d54b4e2af84f8a58f45642be92b98a661caa954d0a721594a9619d84ad07954a8e15c81ee9afb12b46be52a18a82019c0c1529f8afa45642998724a53714cc357529385ea4bea948c2db257242ca947c30f10494a2e0b08db8a50b14e48da86aea50700e40f7528182a2210a93dc0610ea949e60308184a30306d40d780612301) (ReplayFast.packedGroup 6 0x442a9ebd249078a166c013862b011a02dc05d80bd086e536c25982dd0e8e1d34a608c0d273a0c44a7d824322324f5c210853f23c553ee2459544a9830e24a60953d08b95306a9f94c52a760e2422e84ad07d2161c84f94fb0bae008c33a940181ce101a1e2d4db096618c436c95370c621b6404680b7017612cc16e83c50abe538c2bb856b08ba12b41f488032aaa442c8cf878d00461954a84510b9006531484f84f90cc2101c13994ee878b0b7431886d9011a02dc05d84b322160c841e2837d233e1174a99953b09c650040738022a21702340628631011a02ec1de809b2a7e0b7418890d30e8e122c05e80bb10ae1b6405b843729b612cca9d910b2a6a200c24f84b71052429ca605535aa76122c21b802301ce5004aaa85811236112c32192552ade446425b88292a621e4485390ad279b3244537510b8aba14cc22e9119095a03dc8de408da9b612cc1e792592aba032c046862b0db20df48bc919f2a6e12b465c878d05ba0c448ea84830736434ca82824722150236259808d1af31d34090408d8c620f3c19080cb2aba12cc6bc950b036633640da806f0a860524090859b004e0b741888261011a4f34011408d811a4e14a9a82c49af312cc09083cf096618c42cd80270642032caae843729b60b743a383112a76434c6bc809f0146161c011833f08b935e6aae859b004e434ca9d8095079e0c842459577274a35e49ce957f096e20a43c889db2b070b5c08e510b879e0c84256910b25da4f7e33a93de9af3060c0c28d790caa4f82ac0c2e9058955fe25189f2aafb0a9c14948fd802e060c9ce882511f92bee16b8afaaaf728dc6208a56aaf317147c44349864253346ae83490f6955de00880090151486e097921aaaeb12ec25183d714e155ce9db811caae302341624f939f2606446e6556f8946128453d556d9fae371c1aa8fe0aad711dc1e65569a1b2208aab3c2b3243a49acab2c06b230d558e3c88825012a0b8c0fa82b918b5429662d882505724292ab0c86b079d09863308261198e13e2aafd4e30b01442e1908cb9068e442aaaec47709020f42aadc4ad08595566036834aaaaf150c27c555582663622aa9cd5d19852ef622184411779554665c834a9b130ae41238d88aa9f442421541c983921662a8fcfdb06aa3f92a8bd5171f8d4c6627c81c32631372ea8e8de12a3e37ea6e2cdcb1b860d4c6e254cba996221aaa6d301104d552e2519324aa930ac4153826aa26f128c1779136aa4304b4a90554785de328aaa2c9ef13c248044f95527aa4e33baaa1c3212a7d55062458a6114724804532553f88ee12041e5553d895a200a6bcc2b9048635e29e6d1cb27992bee16d8afaaa77002c12280e527e154e6096813103dd54dea058752aa6b090c88355338b02151c29a91bcaa63282c4fc9201140d54be1f6878ca9e3091ca78552d86da4142a95c6f30bad318e16b8c62aa53170ca0555279806067468d54d598b620a29ced39d29a95496a618fb5032237caa91c2cd02395476a8e905d06aa41daa90c13103e1547e1a98decaa3b0d841b69046a79f0b3c9e7551b8a2e175aa8cc1b30c624e9488354ff8b36009aa69c54327311d569a7875524d5396ea698ff09c0307540e98e5a9b6710c46fe8db31c0237b420994feaa2f374c0ce902aaa2b1444289826aa18b0bbc862551385ee0be487e53b385c64ecaa88c2e525861c32a62c46929892eb62518baca73b4e74a8881931b7154469ce8dd4aa1f12741da550d830e10aaa85c12d025e06c2a59c2e32965538e09694e2aa13039ca83c1490089541632a80a8aa0714d42c091a909c6101c07380e508ba4dd40115501992227eaa7fca0114f216a453354fd8146008a3c6c2450f1953ee27184f10bad4e9626d93a4a9f302a40738400a9ef14d42c084e30cea101407394eea9eb19d413554f3803e13e2a78c66122ed43e603390f89763110c21c84411761099e200826707fd53be0728022a9db198413652c987f24b22a75c6612799352e1718d4aa393472481254e98f220472a73c4f929cb007c07b54e3825e06b2a70c791192143e625890f90eaa0bfc39552d585c64b526c0c2e303ce053c6c054df854e09c2a6ec2ff0d4251f2a6dc4b30e7a04827acc6ef04863d62a6cc44308822af2a6bc51f0aa553567c58dc1032a3f22a69ce3107523f5aa68c06500ce4bc2a67c37d080e18c433a85d6a99b434c6c0cd810589532e40684b8a99342c418654c782c23e52a62c46d0795431616790c4a9873fb46e483671fb13d467da8203210d38ce71981d91ea1530645c88951046235a21fca8b087e298aa5fc5f1096201744018022a97b203425d54bb88861b1aa5ccfc71b82041c76054b58872110c5d254b38286497a334c6590cd1521e1e8848507d64fb2a31cc91218e4f72897c49b096244bc38290f3227a0a9c2fe8728a1d7126c87547978f2e2fe2635c0990b4a31aaa14c07714b94ab6035842ca3334ab4760515d85ee43ee1708314a1bb126c89e87089d1b05f4300821c9cf743ec90341fd83fa28b23cec2db0f22429c412915d012a521a0fec1fd09620bec39391310bfa17dc87f8a7d1cf63a343ce82e111822314a314e8d85f608848cc947f295a0b7c7818a19044e280a73dca7d1f0e0b84a59479d947e29fc86e8a8083fb52d4a148a2d15060b8418a82f905d20acc0fe8a7c83ff))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3a2d8c0bf26910936126947a8a570afc013859b055a07d221fd3f710a50fe60288c3c87e30b3c98743c9895a4dca1e2c2f32685099e17192f283d30d3c7aa40a380ca461a048c4891811023e1669572811b06640c58fb680e301c4a94924900e202343148cbb05c6189ca9085e70bda17d42ed94db09661d34047848b012202ec18880a3273a07a421b8d5529b107a6abf9545096e446441388290cf221f4ab1871115bd028e3148cbb0bda17d43138c0d21d24c14430913924d6028c93788e904ce210a051c5e70bda028c3da81510cea210a051c6a307121172048ccbb03064e740488cbb03064e74abf848b013a028404a82e3062212dc414879111fa4c5c8e5954522324bc41e480f30d59023e65d82e32a42176c06581f303ea02ec1e3820b0622053c0a8939d0916028c15c82e307e253ec27c83c922e9023604684b30e8e0482046c4b3024201c4046808f0c5607a4062923c83d30234062808d0176023c03882e30c5654841a480b703e607d40a782b903d20c8429a83c483d31d34038808f0c56122c17181f505720c440f9808d017602f442b80b729b607a41fc83230042200c1c392a5093e10dc07c84b725e2209c43e88d1114a4b1446e43f9811e1574038814f05c618aca908349011a02dc05d83c580460f1498c43c9a2324bc431c93ea878b0b8ca7541e9a98a122c0a7885705c654841a485810a660a440f484371b6507a6aa2954100ee07a4523928b144107a625184b71052558c54592011489023e046848b018a023a048c437071e5362047c0710c62166c0138cbb016e02ec05e82e32a720c4404781e9273a223c038939d062218c42cd802719761d3417194db2396008c1e28091067a53ac9934091a9b20244aa243c580460b8ca9f8d8124be4bc405194fa83d30b8c606818324361d54a9f84e91b02497a047c07105c6053c0f782b901ce09a2046c07105c60f3caae80cb06420c44050809d011a18c4a9085350692555498c808f0cc23252047c3cf064201c4aae80cb0622028404e808d0c6214d4171952124b248543a684b3011e07a21a4c511250107a61ff86750cc24c62047c32106fa540a046c2e30b3616cc2df81e9004e0d22038c08d0c4e502c046862900e206cc66c83c5011e12cc090852b04860f241e380bb0bce17d431485db29b60b743a682f7018a026c1628d5d08fa45a4245838907e210dc5d8885b08550fc646e826305ea226a1e2c08d019601c431481b5029233640d9950b096604842fa8f490c4e0b7418883c501520fc41908c552aa50fc64309191270611e4aa943c5803a0454aa942638946553425b426188465562038c4b300e20482051c437071a5362038c07106221d3416e808d0bea18a4a6d8389181a0cfc19d939d09160e3c21b953b01f210fa038c3110e9a0b7404685f50c52536c051807104164e74a6c848b2afe551425b82431052316c4f840a3981a4e7404894d929f501c604685f501963d2418882dd0c4e2184130809f014646449c1847708f212b416294cd04864c1407d807084c302342fa80cb1e920254188874d05ba17b431494db0966122cabb8183273a5364abf84b710521e4447e82612272218404a83c50801098622e84ad079a120c240839b1aba533486993df1985024688c91f325e10236924809104c6166c013862b04c202ec05e874d0e8e0b7404694db06220fc42d88d211aba1ecc1c7939d0366122c16e94d907f2331ca7d47b3864204bca6943f1a74a122c1f8838f06961ecc663d11908524bc21f8cc0d07e23364a9547b3a1fa54649ce94d92a891e366f083651bf50246131862b04c202ec05e874d0e8e0b7404694db018a0c44381953f071a166c013848b07e206cc1fc939d095a53641e59545048602421fcc1b31762545c1fc843fa5e255121f8d3a50b36009c0c1910719b2090c66385d684c7098c13080c50779098e31882630a6a0c84130874d0e8e0b74a6d83f10aee15a419d87b32aaa246c92a82dd06220a4421f8443087229da2dec44308722c4a21fc48b2ade12dca988f4710510fc631882630a6a098405d834b064202dc3a6874705ba0234a6d80c50b7a538c2b58d891afa052401183f101ca1e3420280f30c863e4c5de84a3087e316c856888110f20c3c86a8c9114764b1453650d58886281a7c9c48b2a8254c47a388292aea12da7a3c79118b64f326bec2692a1253ba2dec32129ed098e13094c504c603149034263811a0e1c13080c504c202ec05e82dd011a026c1888263095a35f41e5926d0121098e3a3953f06220b7413080bb0136434ca628631016e02f43a6808d29b6098c2af85bd035a05246d9c267064a43522dec1a7220e090c162826b04d24954ab3426385ba215c13183f999260344005824527e1098e5d892f129f61ac4aa09525298636cc1b38f9284c30b7404683cf2aba032c18882630b3618ac01382610726027c05185b10b7a32e41a4838f10d608747a342618622032c16e808d2aba496490a826084c7032c16e808d242a4964aae831104c50f1606e811884c74584130c3ff080253e413181152ae10236259808d078a4f5c090862b036a052466c81b32a16166c01380b7017602f416e87470e9a442c190854321fa544c8e5802307da0394062878d04da108c9a5826107f2443c37994cea217542ca9f838908ba12b41f48587274a) (ReplayFast.packedGroup 6 0x346c2899464966b20f42a281b296670ea41954b3196662cc433f8b34993309e464c4d4d8dda1bbc264874e98a31a2c695483d907a31446a68e2118fb31f469d83651ae538869068c689a9b314441e81a5031203240638d811a9a334c6798c3f18da14847384d8186ca345263ec36f1a2931ce35f8d2a98d334441ac8d1498a306ac68d483d835620f468d4c1788de11f4375483d818e069441e8cef0fd6333c6398c6890ff1afc68b483d99de20f40d281ab0312149468d48358a060e8c19346eb8a320ffa292cccf1a1a1494912861b1a290f961d1850510fe0f92014c52f03161bac41a80288e930b843a44be383aa45320b4c053032608040b44bcf83aa38825d7c74d28392e7e1ed85a101210cd627f83530aa900061a783a30a0a0cd4000832a973b14c4314857e97171b348c64b7989322da691b840682d314940b44b5b8572514214ec2ef09123602108c2ed045a0c2c14e821095fb177c6514ae185b2168c0484adb85be2162567c2e5092e4cc242fc39310bd2a5e2868c16905f017c8f5444784ea470a183c30720ea413c1b1907a860f111c1839062888f0cc41ab84468def1b3c7e990170da640c4366904300ae376c63e87f90ef600b45e7881b1f421bdc027804b203e3c948f9857922111bde03c81890ded206e026819100f11d9602184048def04148848f2480af1b3c7e98bcf0d9a1b3c82190170a121b4c81880570a6640a40648e3f074a0c9c3f787f30ff2454440a87690dee1d9440d901f070249942bf481b80660e9462890410fea3e8488480610306082c79281fb1d22016473947f58a5e45b23b2c40b249a407c2078f25221245bc7d046f7831206ac91d8f6c8b5b0ea40198ae1105d135e80c84d186a2403a223d05b06a241d2219c6191ff90c1e1a7908880af2f3c02b413984aa3b3a02bc0570ade143c2b686cf027243ac55f41398d9e144c7b686cf0d9a144c02b8307027204dc02b850f09f61b3436786b92086405c81f91cd0fe61fd4425885d0c9e135c2d683a320510c1e27d86b92086405c7b6803709a21d948e640578d9e144c28783070866405c81f8f6d0b42168c02b4433860e1b3c36986cd0ada144c2878afd0866111c11a8fd2888f2d6c821903f1eda168412a8b9d1dae45ec24c83ff07760354a40443384a213ec80b903f1eda16842d18037152d0c1e219856d0ace2bf41838b9e886710cc366851304de1b3c2b6856f0da640c480b921b0076111a183c6cf0da61b342b685670ade40c41838abb159e110456b43078da610cc9c686cd0a261b3c287856d0ace15bc8758adb206214cc80b82cf04de0374223830724c2431c9cd4307860e2e2c34e8bae888f0d441b5901f234a376a183c307088e1a5c21d8b8a888f10ec5dd43078816137c33c870f05de129435b9325048622248c5826b0ee62da4183901f045e0d4458144338da6159c2b6843316ce1b3c5bc44338d9e1b4c366856d0a26159c287856f15fa43ac56d8bcf15762e7c821917b20620b5433c9017207e1bdc9a58f6d027210cc3fa881b088e2f8c5c5869717760bbc252902da3f24c92223c6790d724c2c22384a329964c925f1c2eb05aa51ba5e7c6cf0da62de6818901706c640a258bcb1716f12da615382a923e621ac1474adb8ade143c2b3856d0d9a1b4c5dc8adb00ee2da46e99011205a2f8c7b78bce97c70e8c8104b69888210ec5f1926d17b12bf62b7850f0ace144c2b686cd0da61b3c8be8afd16d14b1624983fe96d342a496292cf17722c141188b0116d24bce09b8f4aa59f4b3c98792f3023e4b148548f6f16024d241ee9088a6932c6c5be8bc9026e0f647b0530fa152047c2208a80a59f42a408f8be3259e1104979c0771ba52bf69798afd0a1e159c289856d0d9a1b4c36792c52152337c987811f1b254c3e20280dd22f640c4987901726924d2e6bf836329394d2624484b910524d0e3c8939aa61f128c250844126172eec34a8baea59f101401d8085002600ec58080e8a2f711ec23683fea21711cc2654b0f9da640b40838dd696030b74aa4831495ff375c7e581971ecd2bf6367850f207e1b3c3698afd0d9a15b4289850f259e168c937917b161e2c0421c910b15fd2c3e220843b22162c3a57ed2cf0a1e159c289856d0d9e4bcc08f85a30b424c2c962844115f94c2e9628bc4a5e7143c367903ea5a301840c152cf8da61b3c81852c585be4b3a90dcddb06d6405a8bec6cf0da61b342b685670a1e15bc90d8cdf22f94a0623d8d7ea4df02940f9517d823e49bc55d917d15ad49be93785a1207d49be55a917d15892b3e21d849307fe0fa4567521b8d9a143c367856f0ada1b4c08f921aa4db124c968521ba1522afc56c917d888240c28bdc495236e132a885c49925a142a617087069f27110c25d47498e921c227aac493089242a2664c2e3028633227a3c07706f537ee41482158f22429c4128215182136ce11f917a9b1308cc9ee4d81859e30c4674cce91065309e12393ed184d35f616782330b464c2c9ee4d558e864d42671c6210ede20b266cc5c11811331e170874723f531563a194a6987b0c043924c098e7e43aa1cac5b507292ec62e3866f0e192bee164830895bf1ba40dc917d17f123f60338856914b55441e7488f85ea2eb2429d51f06da0d847ea4281809e0a023d9c2cd15f5198e17386628eab071c67145e785a6)) (q (ReplayFast.packedGroup 6 0x23ac61240038aa2181c6348d0d000a017405388f31b2233fc625800118ee082c66e819101863052000c50500aa0f840f488131022000c42490f122a21e0400080b109a6088c2d548f398d21544476c331090211dc1e688eb800a029c10588eb11da332c0ce80c317f523b600281950326030c5ff48eb986e064c61947fb8662120423b8c428aa333bc2a88d0d0c0e23ac63484cd00ba029c31b8523228e1fd635c809505820abc0fa86f10dde364463b85051666075c10587ef161a33748a887f5081619fc8fe8d988a47148c68d455198d2189c3fd45238a4613fc2a847fb98d2029c3fd8ceb1a1200140c98d1a91d70154654484b98ee31940c98c608ff70cc4194c48108ee0ca23f5c6f30dda522a33dc331088f1204ab5432984160f32002c0051a190c9e314953e800b133418d805d014e1bcc37886ed0dde04b41938035000a141419485131a2a0e8c55a8acb11e223b4566832b09f21fbc28e85610a6214cc2ae8ac9158e182c2ce8da30cf61d72194c32701ba11bc23e9157000a14141938035099a0c6c02e80a70de61bc437686ef025a0ca42238d7707462b2c47888ed159a0cac563859d09f21fbc305851d0fd636543ae91690a7233746cc86872385111e1948005099a029c22383a30c2a2b1a223c523000a0c9c02e8cfb0c2e48d2194c32700ba181c1948607000a14141938035099a0cc402e80a70de204b46bb83a3156a23c419583890fe600f44258159039a474c6618d94800b0c9c266805d0de61bb40028d7b0a2e173c3038d071aee0ca62919234800b0c9c06e93bb064e0374266833100ba029c37984810de211dc237847d025a101c28c83290ff6111c0028ab508b22b22002c47709020cc41e5812d08ee1bc424086f3014e017419885190ff6111c1e6820b000a116422b88ea800b029c15b86ef057a00145688add0cf21a2c1488ab091d723ac55c8cc324891fee225844911d62ad455c84f907b62aec2f683ca888f1ae428c8331014e1bcc24086f108ee0adc37782bd000a19e422388f315aa1a04555829122d20f2a223c6790de61bc415b86ef057a19fc341890115660a448b4953e800b146402e80a70de61bb42238c450b9e175c30381cd0ff6001462c47fb8de21bbc92a90410d5a33fc66e85390ff5111e3778d9124aa40f2194c6f30dda148c91a86070c36173c6814327899a0174053846f0dda1bbc23e8c89252a0ffc68a832700660e9455a88f1159a0ca422c844b08aa1fbc8788ac915861fac41f867f194234ec65284470a460f7c64e86070e9e342269dc6f30de21bb4096851309f214cc2ae85cf2079328602e8d591aae111e3778d9920821ac42238cdc864f34540538c89252a11f423783ff099a017437886ed0dde32846528d3b0b360e8c55a8acd064e1164225845521e22b24561883f0cfe35646ce8d990e9e47f43184d598a4618549124d3b814e347c6228c3a994b13fc2848d969943029c94a83311aae32946508d3b188a14246d04ca58a2601740538477056e1bbc15e847d0706483c5608547086a0a4c55b8aa924ba1a2c6524d3b80ba029c6508c451a7630626abc51300ba029c37986f10dda1bbc09683a3156a23c456684590896115427c8ac9158614cc2ae867f0e9e369269dc04f005a4a32599c0331665341e3158d849943144c02e86f30dda2fcc627802d0b9e18949318c5298d30cc4a9f4c0f8ae635623bcc6bb0ef2362a605c779107b11f423783fe8ef3029c94a93ba850333ac0c88d0880bb0174140877906b60d5469b4779981e0d3c603428180ba0a046058d3306ce355a266c0a7099a3114240846f07691336240846f076d0176266805d08ee0a0424083cc8c1331a469f834f1aed13361a680a722bd0cd619a84cd1ab60d3c6b944cd86c60d446ab43359a6634dc1ab8d3a85030d3414084cd014e469a140c335029a34fc19a82808aa7162430485aa899b301c19ac33506ca0db41a680a7234e303a19ac0a7029a3a4460a834d234d053609685131a45029e41e80a7034e053419a84cd1d223052266c36d1ff90cd66038d3f05030dcc69b414d9a2a0cd405381a7031204b426687790502148427d814d0296341c65086150aa620fc8788c4d1a19328669f8ca1005a0e8c0258d9e9a0f06242ec8d1b1a1a322430a923485030a046884c4d805a48aa3bcc7790a2e347a3bcc281014e04b468885218de61bc41909556899b0cd414080a7034e1bcc378812d0a3a13342908d5f1b220c8428b84f88a43029c0d38281066a147441e812d099a148437986f10a3e347c28b84f906420e246b389870c4e35ba290c2810de61204161847708de04b43bc861b0a4233dc6838d030642145c31d47798502029c0d386f119fe357c6c886130642145c9da8d94899b133430c861519fd133668684cd005a0e8c6264335907a300a140c83d1806029c0d38d1b06c2148c027818919de343427f82810ef20cd49128c9d0d72181c7108d2e8ef300b43bc50418de21bbc2a086aca0631bc437793c09ffb0d946074e9186ce35da3fdc7fb1b2938fe30687a49c4335346b94d238de61bc41909464814f029c6864b358a6a06ca053c83d036620f46018b351a220d54667818919de029c2988d22814f33bc6678189014e348e3fd8d22814f062405386291a5d029e37986ef0c0a07ec0534b358de61bc40968321166a) (q (ReplayFast.packedGroup 6 0x18ee21b85578896155a2d5c9950932147a2abc67b096d015e2918321070a155c2b980570b56218c3c48545070e01cc4df863b01ba4e6c08481110f3203ac21e887b134e42b49cb864308d22f5231dc321064a1014200864308d21b0c3648679087a10ac4d345ad810615f22abc0570a461bd427784e909c2008400b800f09e600744dd85050b9e264c2ab85a1202913de26084c7217d015e02b85ad0c75015e1908387093e128c02b88dd09ee0c84010800f06460074a5f83cc80af127c19283210cf610ac1c2838709d2138404180570af919ee25088bc8c770c841c28491096e18ec33d85730a0a1bac21c89908dd70f6c21c89ac8cf718ec24884b7088610e44d8463b892212dc31d867a8d830b6c35fc791214e49c4412467b86420e1419285050cf615cc8cb8695134a0f6c4e7467b8cf60f6c19192a5088627542f889c68cf7110c4ce463b8b5622041918325232e515c95245ad905216ae3c890a719ce4e6a2abc3a507461eaa2a9d0d9182115462f883ca8a470c9424985230802149632180dd2225148e19292c48a431bbc25590be8a3f0c8c9c183b70b36147604a87aa8a0b0c8c192849907fe35fc1db86430b36025497544ff86420dc41af904488273fec2098f0a89fb032426ace571ec2074c7f644d38b1e164c10f44cd89b613942e943e5a9c6239a1f0c8531b890f7e16c85a309121bea1bfc6cb0a2a1bfc8c6432b83a600c41d3813d2292200214ec3a50ef908ee0eb8e3e83d307a44f6854913dd081e0cc8fc483d315342a78a8482d30d3c3f88c80829b125c3a440a78d3210aa02ec87f18e63632026c2db2192304201accef005b064c6674005885a1ac2001c04d032238fa000c12d06fe001429084fb000605340008d1500ba00d469f8cff005a0e8c1958619244d00d61bf8005014e30340fd800300023454266805d0dda1bbc6868cef189a43c441f87f30f8a0e8c0168615033a08ec5668acb0aae0f94221829c800b000c1bf814d0002345402e80050c2a13f401a8cf319a605a40268c6d10aa0f1c6a340359a2a000c02e800106fe05340028615189a43c441f8c1f1996067429240059a7e33fc66e802d0a0a0e8c0f4832a8007347c002837f029a0c840008d15099a017405386f1025a311428b87eb00064c9c290853b1a1a0e946258c53186e30cc27f8206800b0dfc26680a705820adc09680051a860f8428b85db0a4233cc01a821b19a6080c551400586fe05341908001099a0174378812d005a0f7c6c885170fd6000c993852119fe147429d8cdd1b2a080c00243df800200b41bf8d15099a017427f914b21e220fc01a8d1f0fd6134c30394d6806b00d41bf814d000204b467f8d03032a145c2908cca806b0dfc0a6832100021334378812d033a06446c88cdd0fd6000c2a19326800334542668001025a00d4289814d1a660f7c26a8d63074654fc37986f10a6213e44cd86291add1356000814d099a1fac3158d6e87bf000401a814d19ee345426686070c321fac6b14035806a0dfe0008d10806b345426680a7025a00d468d837f1832301c62285170fd6134c5f9852117fe181c28f83df17f50dfe1bf8c0a89a70c8468a84cd014e1bcc378812d188a145c3f5852109f2181c28e853b18a6341467283df83260f7a1f0c3210de61bc40968d431a8e145c29d84f886ff018c01e80a707c100d602e803518060dfc69f80c718ee032467f8cbf18950dfe031803d014e0dfc6a383e1025a1bc437983210a76305c27c437f807a029c269812d06fe305c290437f9a2a0e8c30a859b0642133405386f30de211bc23e812d09aa14ec27c851907fe018c237847d06fe47ac20344d599ca34143188193158d134e03183e186fe021201acd15006a301c1d1860b0bb6166c26680a70c62549c56340359a2a182c2ed859b099a017405384d309fa13543188523074616b45d5837f0aa2030c01a8c470a320f8462b4551958e176c16082b7043e30345a182051095148e27e860b0bb60b0415b85230186087c6368c0d02d2334a291c59b05820abc0fa8c3f074e075c58544d59a2a133402e84d50a32148a1f0c3e11069148e30585db0b3611bc23e8cf30c620e8c5d5837f07fd135668a860b0bb6166c19084cd00ba1bcc378812d09f233cc31883a3067a2eaa01acd0d007a029c0ac81cd08ee0c84096846f0de61204161863b0a3e13f40318d1500ba0e8c2a9884d1092445441f84d5245639dc62c80350d7e1de4614837f23d5134e68a860b0b3634fc1d18cff0bb6133402e846f08fa18c45d5837f0dd601742668bab0bb6029c15b812d0a42335c66e90db04062d0a1f0d0f10d8220fc3ba41e9a2ca206a002c191009a499c40d40038de61bb4a8d40019a2a343400284cd0662017405386f309021bc423b86ef025a31a400185130a6213e40078f7d03d200043028281817a0f32000c2c1055e181c31481f507c20e8c684800118fe082c14080c318410f86681867b041633840c880c3183107a637986ed0c4a173a001cd0d014e000c1d183a503d236446228c4a83d331a46868003074a23b2001cc691a1a1334198805d014e000c3f581e91b22111c67f80ab0c322eac1c480c31b3a312c3fa852283d3133400187eb18d23434198805d014e111c10588eb09aa1fbc3f99151102a45bc1f0861519c1000e63480a70aa2000c6228c4b0ff6) (ReplayFast.packedGroup 6 0x204e82d83a91cb920461679260900b090c17b828e8257015c4d084ef09c2003c00e80a90bae249c04c8c911c9639843c883a30255200e0a1826e900343b425d47fb9306026448847f593060f6c4c347f185ea098a3f7c2ef17591d7689484b4865b124c196463b86464daa196c63b0eba12a419686290995056e0d5815a8c7712a40b384ef09d20c84191877d079a0cb405e86050e6e132c06383870c751df63ae84e909c20c842bd857d01060e1a3b4c49709561cc4265475d86420e14361c167116118ee24b805713191826304899b0b52247a304c5a10b462452209c4131fc5135e7f38f4f03b238ba18bc2f922b5059e0b38321062e0d5c26b4317862e0c84806431782ce0d441b183168b57141c5f14527892e147e25384ca82cf059c808834f204114260648e4e89ff0bfc9f744f783a6397a268d4bd10f10f26a8e835f06ea0dac824439f86a20d746f1437b85ba4efa19ac037152d0cb6254880280af015c001830786f60c841918325060e18ec26484bf098a0d3c6b68d6f09090c1e1908335065a0c1a19ac32106690c1e19084f7060d0dee1908323064a0dec18384c709820cd4196848486f7132425f84c51aa6353c85f413d83a600a2001c0570642000c09e831706c6403218bc321203104f602b835709a1000e02b8003027a0c5c1bd832126f90dee1b2834f064240743f7901e862f000c02b813d069e059e190901a827b000c27f8057064204f40b3906f06aa0d4c6f99083035606a47b08fb51fda031c27e80291d49059e02b834d09d213841908167019208ec9bf831706aa37e436c857b018a4b6a18bc095104a1e6443d8c110b3642b432184ff09220c840078323003a41d436c89bf0fda254c6bf8837015108ee1b6930682cf13fc02b84ef09d2138419084f30b56059c3cc887b1822208c2cd83a9123239341aa835303e636a40d58e5882cf16ac27f849109de13a427084f32736324406e89191936254c0a182e321860ae4134413d8312015c19084bb10521e4485386c3273620948568c11005e0254284859b077a0cbc3fc8769027a3d84a17894f028624540eb8fe12ada0d4c0d58fee8007000c82d8321208a414402b834d09d213840b380c9018a377c1b090530db2147a0b3c0031a6a34dc82d8321208a414427f818900ae0d3427784e909c20c5c00b800f09e6390c0b38ddf009e0d8482986d90af63bcc31590571fae415429385890476075c7d28eed1ec207cc0928507027a2464491879b09761d7441486452551059e001905b00ae0d3427480170646031c0b3837b0c4e22921bdc16700063f5c0638e4320b613fc82a81d706f612ec4148791214e42b4321939b01ba18221bdc2db09220f243be9433137d059e0018fd700e6015c27784e909c213cc0b39055073e1e543c8880710520dea1cfd39b01ba000c0b3905500ae01cc7eb839f215a190c063860986420c944308406879313bc27484e109e6246491e8952873f13bc27484e109e621d443c8805101a0dee1bd84bb0c2e26ea0b3c6f509de13842cd85cf18220e7c43c880d097616aa001c0570dea13bc27083210646059c8279047000641241b98ddd0192031c7ea861b079218248a185ce8c130c84304862720990f261908e41209e34c4699904b074e0f22304c34d09d2005c19185db1149000e0b3832100ae411c82787ef1bba13841a684e90db215ec3158ef3209a000c062860880070c848258fd51a6234cc00b800f1c820ef41d381d70006245467e8fa28c13059c190904f09c2015c1a690470db213a428fd2db0af5059e27f818900ae0d6c1ac81671bd241ac06481a9018e392c7d68fdf1d3a14bc738416780ae40441ac835b06421fc40b38de30c12031c46283dd07ae0f2602b834d06420c8c430851f079204844cd874d08b91fc602b901106b60d3427484e106421b642bd8ef30c561fbc3f887f3818a0f3a3f8cde5077a369c1d388b88fdf13841a684e90db215ec19080c725b51f7e0648e4489ff015c1a68017001e021402b832109fe1f7c3f58ddd06ae377a3f5c36306a237aa3efc34d09d2138419087df1be6377c6fc8deb06a61faa3efc34d09d2138419087ef069e0d946f68df10fbe37ba3f7c34d09d213841908de91bc237741ac87df1bc513fe02b834d09d2138419087f10fde20a427f84bb06ce0d6c1b9904f208e1f7c82444ff86d613fa3f7c0570f22429c3f78825182202542cd83bd00ee23c23f8c05700ee23da3f7c057069a13a427083210d821b0c27f905b208a0d8482887eba6fe1f7e36c85808aa7154c9cd47c584860b8c98e477d8e6a1d344e2897705de51ba3bcd56919211dd616f947e8eb7127c25c412b905212ea094c12902561d6a3a4c2dd175d1bae11691168cf712443ef8c108c77132425f84c51b06361485f45ad85ba148e1218c5a8a0b031c1c340578a0a015c31d88b08a0b015c29188c480af015c2d688b90cf612ec21b85048cf716b46fd88b88b5b19ec2d688290d871e448538825075230422d6c0571162124427484e1064212ec25c8437093e128c36188dd0dd60e1c2d683848dd70c8419185508d87128c250849f06420c9445e893911b919ee02b900e8aaf132482d40579162015c2ab863b88aa23122abc057086e124431d86c11052155a31dc057092219ec414863a8cf71e448538825182202542cd83bd1171)))) (q (q (ReplayFast.packedGroup 6 0x49aa361c4a317f118ee221812a8c130bd457e455185f624d2282ce87294a402a277c2f921b513a67c7820d201113862ba8634896b0b7ca0e43258eba078a191c95328ee000a190c0dd02350a0639991308043494c010819903163e620b3c2f515bd003e05e821c8007000c00b8321001e1c0a00ec5730c69003e00b83210fe5000e18388c5002e13bc27083210646141400183cb298a12b400788d1003a175c31582e10e121b0c36b845c803b0c1c46285050006003c191801706420f2c25686330e9a22c422e8166801f0a043fa40038006409418384ef09c2174c2eb84b50c5600742ba8505001e059c00180270f5a11742568324803b141425a84ef09c2174c31585d7001e059c170801709d20c848d494c50e11003e007801d01521fec72e44b589de138425a88d10ba512d60018505002e0c84839909320aa422c1a988d1120a3fc2001c003123e166c00b84b50c2e460a25ac0030a0a005c2cd84b50aa2244448f8307118a1384007899b0c76235c48445518e8e18b225ac00311a21822001c59b060e005c49586330e8e12d40018926896b0c1c495859b002e18cc3a384b50006268225ac5051256166c00b86330e8e22ac0b38437060e23144bb85510b52276425184b49257166c282801709d2138419086090af653146aa491f91a2005c846891f1fdd244648889830b4a261a48fc6090b361384007860d123e0754484cf612816057246bc1d50c2e247a45cc1d903a63fc244ac8b907b6232a282c321002e0c8c1e5849f0a0a10dc18388c5091612dc41487911172324444a48d1802e13bc27086350c621d1c2eb4505802e0c8428283ce9157260c48885a913191dae3b586fa900300047b081d519f51eb600b954289e70b04279432d86b20dcc6ee4017802e2314183c32d060e115445845218da618da02bcf431e9606446db40219f16063c7e44017802e122c01085210bb6328c17a80568043008445c87ad07ae22c23d6c5210042005c2ed85f51172226c24382f504c610dc607844311a11df61fe82688e3f416c83a83551bf118ee19083d71fde3f5c1a98fe08a43005c2a888dc89870b747c343bb83aa3892108c2f3194504ae40085e680af17d444d4021802e18ec46b84b30005005e19180210dde005c4a9849d2a1e166c4ca4017804222ac46280570efa005c001812a802f12c4377801706460c841e680c501360c92095c9a107b6272a02bc05712120844010877d001e0c8c00e812b09860eec3d680a88987125c29082ad21e504ae48482110efa10dc462889512a60c8ca87897280af2424095821100421df438f892b0986231402b849b0eb125ce25d88290f22324445c492b8dde42fc68e93831172232c2d288949213008410889090b361bbc4ca490989de13844e785d287771bbc25584c509de13842e88323217e0eec3048d1c8257008409588138e66254a25ac94f0969182630489cb124e16944d0412b92120084377877d02560c9424d94ff26a104ae10884ef09c217443be84371026124c24c812b1189204e409811f1189204e108877d086e0c8c6bf8812921312c4010481389de13842e99351025508460108603004222ac462805711961df42ed84e909c20c8419184b1079a08442bd80c7134a22c2108c8c500ae12c41088437097612c41918321079a204c06389c6902720b43b785450c3a166c7c488b912a61ccc062881284230c8c19083cd118a10dc25d882d0ede084406389c70a8a26c43114211815613a4270857b138a08444b948bd84564332290c4970a4122ae010877d09560c8c19083cd002e0314262809b0a41213667184ba8043008427484ef0c0a1df42ed84e106420c8c42680bd10c20f341db83b5095202942e88c550241213621b8321064602f443083cd076e12b42548095014a2314468884d137224ac60982d7091653a4414484d917a207c8948c1289e700040f840218042254a140c3dd07ae266a127d37b26f1008627784e9050212a446284ad093e11e4302877d086e176c455812105f20b843a1848b096e20a43c888c5091613a427986ad0dda008422e8aa30bce24240df82c5049e213485c8ab181ba2aae04a8118921313bc27085d328162422551c021002e03e427484e1001e4da41498295239e15f415c8e23138e03240f785e7121122ae21b88ab05f243ea455c8ab090e22e2455c8dd1156098a425c2e5265d0a0627484ef0c0a0c8c1908280864b0c8c19283332592212a455c2ef11552a5e16b8c6a93ab128c46e493585c21ccc18a421190661dcc41387bd130e084449a477d8efa0cb402b88c4939f12742e849c786420e224e2c0c7134926fe1678cda93771e442f349b19196226c11688aa80af492402b8c5511ad26b616e8314934b0c844d2937f06a6269e1b08dde934b0c84822823b20e126761818120932b009c8f44991a9b6459a4a7d4e11051081e10390229213253c648890892ef122424389a092a7015c46b4939847e5212491c0e30219154619083230962154248cd1b30629245617385c30e0d18ee24e863a920304443c587e5061123de39981fc91e71d1c2e193508bdf170c2f748f18372089c65848eda5fa1b22475c6831e45239e16e887f8cda4c4a42ac2dd2625214e172826c909b0c94339884b8936101a424c5f10c6520d634081611f3d206e19185cd014a439a40ad0c70235) (ReplayFast.packedGroup 6 0x7bc313843e88ef0af4000826b090211dc37686ef0cd64ccc3a74c278d3a52aa612c4ad06764642610c2ed044a518a1cac1c70729307e2ed8ca290e308944384c198c0645fa60bc439096d30565768726981f1a9434f829c981710e46094c07812a430a601c2ef0ee34bec3b8801697ff0b3c9864bfb8676556a5fac1bf2206086486888ab03dd20561668815002d2fce06e934297c70fa48cb4bd5895e1c8a5d7c2ef05922eae248946e96ff125c8f24b758f22429c9cd90bd0df12dc61728708968712ac24b872715da1ca2599c5fd0bee0a720f5c1e703d60b12586c5330c7a0a72585d139232d022e045803f00052bf62d1881d10ee21e43dd830f282647749cd4aed8a7243cc2c7832695cf1a5c61a4adf837e2fd486d4add8b1e14ec14e4acd8922023c566804c95a320946088acd812a166c6414acb894e4862564c4b1073217dc1e84003800642aa563c003184d2b0e0018d4a957f000c98c4abd8006544255bc00323952ace00194cc9553000c86e4aa58006521a551c003225d19a60018668952b000ca414a938006525a4ecc00329312756001948881df000c07749cf80064f824e5c00319a1271e00193ec938b000c68749b980064bb24d8c00319852696001912a9343000c6b4499b80063d124cac003249524660018d0a90b7000c6b5443f800610fa145c0030515213e0018c3882d7000c0b5482f80064ed23bfc0030efd1dae00193268bd3000c2f44761800633122aac00327011406001939889f3000c961447f80064c5a23ec003260510b60019174866f000c8b44329800644f2193c0030ec10a7600184f88047000c01141b185ba24620adc03d02b500d664c8cce800b0c9c0028d811a19001600283270a8a00040d78327000a00d202ec48909461daa002c3270a8a000400281b503610016697800500ba0cda0d8c0051a5e017419480051a5e54fc02ec86b0362113402e41b18a8621ac15e82b704c2108414990fd0582213a02ec2bd10d6108415b854304c20a4c87e85f51a9900164178005064e06c42168d0d00ba344414e819919dd017637884770dde11f435c885b00b90a76280847f0aa906c60008caf000a20bc1938d0d19de06640d88cef0332345414e80c9187506c667785450002120423b81b5181a345430d93331575001619380050362345c1ba8c0292570b3c678925a83630c9c2a28001000a06c401ac03513c920f643c830f0bcd20be63e8326800b0adc15e8d2f064e20bc14780010a8a06bc01a883d000a31f4495400588ee1bbc23e86cb20620012495c6ef15820adc15e828f155211dc23e842f18a22ada417c0010a8a06bc237847d105d2006400892b15ce1684576492b8b52168c5b8480196ea2bbc2d28b7e885b000465743279a3634bc00086f30582120437882af08de1bb42168327123e24ac36c8d4d0c5607c44bb8cef126a300c40083b51a2a26544cd83671a19266e3768abd157e2a5432581d51b4126560008cb319820d9c1d18ab49003000416082af03e22a94549880106ce350c0ea8cb292ef000ca7192d2926b300c0008197195d24ae37686f11a5e0c9c48f883c864f000c00086f30de20abc15e826b2a2a1b544958d2309f214dc19381ad0b050c9e2af8326925713acaaf491f8daa508a488c001195e349c12a8c888efb143c4c14447800224d46558c3703b2340a216cd1b1a5e11bc23e842d088e1df40d4882f905e10023becd2f085a111c15786f30de20adc23786ed057a11f43be82910d9e24443148ef30b06138ca8a8976922334bc216877d057a0adc14891f32a7d22964958cf68efb120423b86ed0dde1df4452874f0c524ea2452c77d0de61bc437686ef233a000c02f8085023e1d4407b855f0ad653ca3bec6f30de24674001805f010a158c2b794e6888f0004157846f057a11f436c877d04d6101c01d85d8885b34bc2408477056e11bc15e847d085a1b648bc8d4d0efa18a42038447051e244421a853500c6031c452444780c206a48f5442d9a5e120423b82b7057a11f422386cf1222247c147842d035230349998582931b14dc0d49278888f031c22349878316333a223c47708fa10bc9268446930718ac2e84977800625dc2b191e692ef508c1ff49118d9e24424b9c491011d254e0cc818b19b90cde2408477066d20064008d7a926b00044a989351981254e0ea81d3189d24fe06481ee907f189ca34447f88fe20fa49ac1d7185d24ae6658cfb1a0605a467949278002332c655818d17fd0c9e1938582923f1bc437785330d591df600086f1055e1bb415e877d2845244637886ef253524261f4844907fd241600181f503e2022c88648dd80060bf40df8243216e448408a852b0caa008ca68945291af0bec9f948d185720aac13448cb8332074c49f41dd826e0772462c003013e53f2458c22f046a2c2a455c0030a2e4ed244dc00302d6026a44ac00b2335206e40d88951cae0e8c7224895874e0ea4828481ba10a397c1d2905e9027037425e47fb859a49823fac8212a521d5a3f9c48b0f5b30c48998016860f39e4414400380060c1c090475d859e519a191c4ab0e45005e166946680071d743d68307118a1fcc4ea84b9104e21f41918003002e23745fc92df11351fce409801726810c8e19188ca8f5b0c1c24588c48ebb0c1c46283230006254c40d88948e07110c44746d785ee)) (q (ReplayFast.packedGroup 6 0x161c4d4414d829a097c46041cf98aa05364488643076a00b4153814d06221c1a0a6c3b509ea00b417d82f709d61abc2cd88cd0c860a9ca2f82fb05ee0be4321814d11820ba427884eb0e8e1c8446c86e90946073c4b38947125e089c5fc82d10372094c44041cf894604b434081e3110a1efc0e7812f125a25540dc822709d24f0a0e7c68105a20f147e881cf1ed50ed6469806f919a192c44e403588aa4792017c5db0c6500b6017806f005a007c00680e909c613d4376867712222272016c06f04be00bc15786ed0dde13c427183150e9a174401a802d275630e447d88ff11ea23e425185a315c2340c30d8d90806b13c427186ed0ba20014097800d09ea04cc48f86cf0af20a441da844719de10fc47188e5122234ac2ec8034887f032449a43b5825e04b446f8cef130e32ba037c02f055e04cc096848300de0c5436a826a80df120c01782af0dda13c42718133025a01bca71831504d609a44c1864301ba03242239113124901be241802f09020abc23786ed09e2138c0978133025a006c18a8269130610fc452806f076a261c2238c2f122633041d48cb2914b13ac27185810dda13c4097812d1956249c684838113062292483c133025a0eea241d3ab005e00b415786ed087f04cc09688fb077709ac2928268805b04bc096802d19fe32ac0c78cca805b04bc096802d12a632f2017c131026600bc17082c5004e166c006801b002a026c05484832a1d00be483802f0b362ff41dd8925087e24742d08f6f122530ce38b860b097110fe61c82dd09c613d46198677087e30da619c5750ae630ca61cc12f025a30e261bc31320850eee48383bb17f930ce006801501092ff60988015026631d416243bb8626241c01780c907752ade4b585a312cd0eee0968ab7077638d455bc12d03b2075c7ad4907920e0b74a718ab711192b460b08ef8920f0c54098813306260b14096812f17fa241a017c027005e434a4c4cf671f96074c71e402f85ba04bc0068015025a26240c48021113a2b4406380c9010a0d341c0801f001a03a4097802f026e0f847658e631d823af40148ecc805f04bc0968f611cea3d2c75c8f431c363d741008053005e39ca568c2dd13122ade44e82dd025e04b455b8ac780ae06366e0818d1f152ade097812d00ae007c00680e9025e04dc0c5819707c236b24c4c907111a0b74039889d023e2adc4e08083091626240718c9b08824ac255bc89d156b12444e1d4191821241e097812d035a223242ec5cd05ce5482426c015003e03e2420c12f0266448a417c91d1046265a327c4a90c9d1fae3ce942c8f871e448538ad08f47115c8f2468785de2362327c74b0995097e12f859981c6227212fc11f04be227445382d311a62ebc9cd88d90f221cdc57387e30b174984450451f8926147a277c4ab08f3124c22b84ca84bf115c12f44778e822dfa12fc01f001a03a43a084970cca08268858402837b125c60285c126210226236889d01c6007c006846d01d23b5c11f801f001a11b4074825f0d7204bc0988133025a11e416282e908ee038c1698c871d723af4277859909f62ebc00b845f0fc21f8c43e87d50f221f2438a8717022e528c34382090b160744044850b0c9e21740de45998622229a277c2e909de13ec188897e89f70b4ca3744ef891612444e1874113ad11de17d847688f3038c64444778e6e048212fc00d003e11b40748477113a007c00a825f01ee04bc0968ccd195a325c642827904aa34a469286cb1a5911de00f825f001a11b407490e1128d097e15a812f002a007c099825e88db04cc09692d6887f2484483864b12490f86071890687931b3c2be425f851e52a41484237854e0a3a0b5c5af02d61ca4234847521e60aac2cc416b854e0acc879846d0b3104ee0b79118822b044c08a80230f4e4e42037c03f076a02a2033c2f905ba06fc09d8067057611e4241852b04d205ac037884083db3c6476781011ba102fe10f882f0431019e033813b05f20b7418a80bf046e07b490f4237a81602fe03382f908ee42d416e90d3037e02fc851815100822b1a05fc067014a04ec03381ed04de145405f82f90b9e031426940bf80ce0be40df82dd1aba11dc8698cb50bd203148bf406788ee42dc17c90b5037e0b7486181ef029e019c55b80bf24f9019e16e81bf03de0be423b91110a2e357486989c722fe019c277413b837e11dc16e82f9027642e429582c480df01a4037821882770be40df813b21460b7423b825f058a050ca9088dd018a0864204923e827711dc2cd8027216e07b417c81bf1866136c28780c5043204ec11b927908120e2c0cd89e5073f0f246e587eb073e377211bcc330a1e08da09dc1bf05f20b7461985cb018a086428784db09f611dc2cd8027216e00fc890843f062a189c0f685db039a09440fd813b046f032465d413b899210dc181927908120e240cd83e1046e1f0c3d1813b2372491c7b043e187c22aec55a8ab907b621320cdcc371f92066c7a54c37a82a3d940ce8db698670be423b859b004e42d416e90d3007e2b1a23bc2dd057a0004134826b05f20c5400286f305821bc437686ef023e11dc33680e701ca1d3c6148c33186e111c61d93f70c62157414e4c3b80021bcc37883370bd218a461cc1af0042237a61bc0c5087e0cdc10c4c338de60b04240846f0dda175c313843f076d30a600082c109e6) (q (ReplayFast.packedGroup 6 0x25e411580c907c922862cd8891026204b40f782e705c625f455a89488b331664448812f026204b445382df115a0c5a2ccc8910b3204c4099812d111a228437682e710ba54840f788b50b36025424780272b02023a450c2cd025a04c446987eb11421a1e17e94b68b330b340968235118e16641da88d30d0e1e7494348ad818a07ba238c4f109c604c409681ef08e2548244bc03118564532445c22d132e2136247808e8ee304bc096865380ae062c0cb8db88bdf170ca90459985ce17ba236c47b077e10aa14cc33b161509de567825e82470b34247811a81fb00bc4e040f9805e2672037c7911052302a017c06f089201bc46980f9005e04bc099812d04ee241c07e82a705221aa446c40fd825a09dc07e890b12de1de42c4895f105e259a07ec2cd05d649840918720805f00bc32940f9805e01bc271800d003e13d42cc80f911a500be469825f08da0b8c153806f025a00bc11080fd04ee24a207ec06f04be11b415382e3053200be181825f0e961cdc017868701f90a663bc825f094e04b41108771053208bc0e78c0511dd1dc660287708b17190c2c5477193461de4494465380de138c006801f09ea166633b80e91ea903f6096829901f9140e39b822081f30b8c483406f81f2234c28185990e7622942cc82cd026604b4037889705da1c8418487e30c861e449cd80dd29be459a2ccc65300df1244166859910f601bc37c45998f3216649cd4653826204b43b88825012a430432947718f3221ec608859b026204b48518653918e22442c4c23329922072281c0f9060b1cdc277402f825e04c4418802e8533124486293cf0247190c3f18bf304dd03f624889cd1afa241c171892881f3048c12f84eb025e005400f84f5026603f435b846d054e03e4147427785de0b34248830481fb007c00a812304be0a6407e82cd025a11b417182771366258c4db849105d60c1639092e7102909de166812f025a140c4eb896f12521b9c24882eb01e23c8c7778ef904ee1624182822f039e23fa2c4c7e10fc61f543c881d12b05140e17782cd025a0c243f087e310fa1e44620896b1216013441281d9156e1d2c7b64299825e1dc2091c2cd024622b446c82ef0532222c4e889af094a2ebc00b804d0e421f84281887d0e2e4c942c486890d0a194a3b8c84d05290a6646c82ef05321dc44d9429991b20bbc27a84eb0d5a0b340978133025a12446018721102a190c32580dd12a209c41538298915b23641668133025a0bbc00b87e10fc621f43c890a7115a4bec4d9804d0e424e6c41290cb0b36190c06e809512a209c464182e3131e026448b48ad935e31044b4482f895620ba452c4ab26cd21a633c9196906b1a545f1482f8e763012390d3c706111c1e22192008d9b110c3f9451f8892147a2c5c0dd1ea913a610682051f19120e2f3894a890345ec8a1446f8d8a4bf4186443f9d6e38440ec8ec6876b0c04097813117ed073e0e794e3010622b20e7c1cf005a22441da88a729c6005406380c9275604c400f80f716ca13ac271834d0af604b444b82251c5618ac7e943b5a9c6031c03993ab087e229c097829509d6138c1a6857b0a8a0b2c4668445076a11bc1f08225112e17cc10e446f825e0a5445043b5825a1a1c1da830912021f9406e876d0d92190c13780e3128d0ed646c8681076910fe9d58545025e04cc33c843f051e0ba445388cd059611140f1c1e3061110fe33c88a7119a0b2c22283b58d8e21a43b9858a83c74bf436341cfa9c64eac016812f026204b42ba81e30daa073c01780c70769073e9d5857903c61b54367857529c6005400f80c7087e03dc9d581e30d9e1b54016812f026604b40e78290887f00b40978131026604b414a83e1087e256c485895d08de09acaa482e5043225ac49781b915f911be12f896507ba3f1221fc12f052a0f844b341e3a75615d4a71802d025e04c409680c703c63f4c01783b58432073eaa481ce83c719b401681cf84be0482017c02f120624c4119893c805f00bc487822d123900be112822712f100b60e7802f005a0a9c23641cf805a0bec46c84f5005a0bec17b84eb0d5e073c09781e3076a0f867e88f0304f23e2a1dac01529c9078e096802d054e00bc099826904d613d417d82f709d61abc0e782f9025e078c1e283b5124220d446f43c5825e04b44a088e10d023e7c0c58f6a876b088c33980dd0c86444c47d41e3825a00b4153802f026609ac32181cf2756078c0b3857711a623344568681088a21920b3c4e329c64eac275816683c700bc096802d054e04cc339826a839f00bc01682f7054e04cc096826b04d219cc06e8643222625aa0b3c0830af500be01682f9112e2244017889d05ee22840f1888d003e005417d88d901ee0ed411388c709d613d49d581cf0aea1abc46681670d023a3a1dac2f711420bec0978f8b09d64eac7818fcf04f23f44366925683c704bc096822302c204dc7a041cf89e213d49d580c712ed059e00f800d01d2138c09784f5025a006c1008ebd1f3a0f8433b8cc701523d0c0e98e26805f073c01788d2829b176c2828205040639fa017c1e3029a1224373802d05f20bdc17d82e91122227446c88a1112e0b64251823f0372059c3ea886f0df6166c0178717292a22020b3c89711b2059c44841e3862200b20b3c23f05b21b9c17482b7056a06e4a4a81670faa22044378c41105e) (ReplayFast.packedGroup 6 0x2492466c5150b22008a006c00d125d231e006890e918b00344904599801a16622f7c00d0bdd2176006885c9117003444548a1801a2282045c00d011523060068adc916b00345994891801a303a446c00d15d903e600680f8909f003446e4841801a24123cfc00d1189000e00680028ed700344604761801a2af2357c00d155119a60068aa48bd300345514555801a19a2280c00d116913e60068a9289eb00344ec44eb801a2752077c00d01dd138e00688cc88ff00344e3447d801a2712238c00d118d0ed600689b0865300344d24327801a265214ec00d12310a2e006828a84ef0034427425f801a1daa0e7c00d0bd1059e0068760826300342aa412f801a1402096c00d09f10226006847e80af003423e402f801a0ca2016c00d064d008e006829c803f0034011401b83d6056200ac59b231100360b3802f025e04b401080150c52007c006801b026208c44bc401f82ce04bc017812d00420054314801f005a1d0c16f8470802b2544044800d825e00bc096802102ce007c36c82770312003400a80571f8e3d2c7c58fd1010a0e041a68fc11f8632dc02d91bb237d007e13b812f005e04b4010854502ce062427584e3002a007c2be858104be18ac31483b510824fdc56f82e905f203dc4488057039e08bc1c083830862250a13bc12f005e04b40108167031213ac27184f50d9e15f4314825f076a4fdc17e86ae84bf073c044c01b0112073401641cf805e0624097812d004213ac2718581069a059c2be86290c563d2c7e58fc51f9a1e7c7e04089826202220b3cfd3005e04bc0968f6d03163e82098c02f045e006a044c02f1262088c00d404982063c0a017c02f02422234097812d0092259a017c88d039e00bc13b808902cd00be08f84e309ea04c412f867712de00bc4be894912d6003400f80e901c63b22098c88d0262073c861812f025a01224b7c88d039e073400d494392fe25ec4a1897492d725ec325894892d30c2c3ce87e292cf04c409691df005925960dc93c492c70e8c7254897810e225a127d379049e42441b68df892bf1684026495b891a2ffa4a9c87d0d85252e24984550995234e2ed93008ee317c4902418d89122ffa02bc12f025a015c3b8818c8583234c2fa895d095a254c05e83e9089a0874160840912964bba160c44d0d3a0bf48d8821f120e0aac15f82c112b525761f4844d095a0d14053495b838e51144d086690ace1b824aac4930c9d254e2fa8951825e003a060c17101820872469c575242615d4469844d0bea1a3c9d580bd07d248549ca88c691a712b446983992665234e256844d23620fa4215834712a217d400f800d11a603da4a8c3e9095a113421583450aea19a4370494b8812553a4a3d30526b21c8a4a2c6350b1e18da4a1c67f25f610f49664941836600f40d7428985120a0c162493d819a0144003493b84924d5249bc15b18e2144c096924d0a6a0e042bf8581137a23023cfc3a31902182c91345ab8b5607543cf49358cda1b7a497c49b0cca1cfc60485bb0b5e1c2436d82a90ab645dc14e485f87d6217a496c64321dd24a624d89278a22143c3824925807a3e0a490c11308fe14aa48ec4a327f101be03785e6922f16843d54207840e3d82489c4f30de60bf488181bf04321bc419b850f055e2fd448980c92a4d244e17e9391055e1bc45fa81bf09e6166c4878b65012a1eac4f8490f85fa06fc10c817b0dda0b9c487847f0226513a487c2e70dda0bf40df852b223a2fd2485c2cd2269242676881011ba522e645c8e3091a70bf4469446d88ea11b20f5c00103d506f63a281bc84770d9411d490785622d6a481c0011dd900d6249803482d71cbc0b5413382662c32480c62521bd23fe2248aca91f70bdc88c48f98926242247ac03f0bb123be24e8bb091cb14445c548a78566229a471c73715cd056e289815a89e70abc27948e18b7233d2129c2d104a5237e16d90b2853f0bc46a0420f853e083a46cc6e91801234e9fb89ce919b0bf44e548c7895a26e2460c9b1157d22d617f8a94915b143ca4943498a1e0d22453c2c1133522862c3923f02260d1c462914e911712bc607872690bb12bc2f7c2e105f616622e2c3e908962fea2ccc733182a0a02278c4ad2809120e39791fa84430bec39c822087cb0fb420040fd99d212da07cc7311685022617385ee8037224427884eb025e04c4099812d0b32006c16f952103de166c01380fd01f2170c44e860505ee0c4404480c5078b053475982011f7d022616f95210b36009c07e8131025a07bc27584f5128a24bc064808929c61abc1e240fd826204cc37782fb058903e64698131025a0b7c0f780952a42166c3d5401b9122006ca9082e701f2229a00dc599112204c4096859b07ca03f415382e903de025400d848310ba222c4268936803704c409681ef012a166c2e185c5109a006a07ec59b004e04c4099889d01fa120a44ec6ed291d120e23882c705c6227424182ed045a2eac4e44483805e250c49d883d182103f62cd8131025a170c2e2802f003603f44a1893b0f56304404a887903de0c3c17188a081fb170c09882cd05da08a424180fd11f6213418480950fc6430c3c888a18bce2272241c2ed0b36013200dc131005e003400a801f0036267c49b89930f563044114809510f223bc18790c309050f962cd85991122228404a83e50f5625f21f2c9310b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6349e7458b929e31ba233c74d1f0d0c7e22b895486331e3c413886f104a49c425c41bd837a217418c88c312e2110c4b3431988ce0c6446d431d8896256a18cc8c309160c7c18e831911aa1b9c7af84a10dde22ec93f88c9076222dc2c5867a8633230c245831f063a1f5c42e83190bde127c7af485d88ce236a3ebc467118631543eb844313a51f5e24d88c310ba25c22f4c6a90dad06f60de812086330c643998d5088cf119c461848b063e0c7437484a31ebe110c46744679186122c2338799193617a4461848b08ce1e6414d811d012a046c06e88a909460c7c18e9389105212e43748f5f086e1f5c43c8c55286a255c473895924e225324abc8c30916119c3cc829b023a0bcc251831f063a4e2441484b90dd21f5c43c896d24e225822f4c8c309160c7c18e86e909463d7c22088a9271220a425c87d710f2220438b85e912ae261462a860b1822262a4abc5e913520c7c18e88c327122204251871709161ba42338799193620a460588a909721f5c43c89570c1630444cc8c5513692666461848b063e0c749c486e909463d7c21b8881130d255e4d589571332269633693e88bd326a418f831d11864e2444084a30e2a19e424586e91ebe110445483030fae21e430389a50c8642b44d785e893530c7c18e88c32712220425187150cf2122c3748f5f088222a43eb88791352269432190ad135e31544c549af91521d3418f831d11864e2444084a30e2e176c00e49a99186128c245831f063a4e244148c6f0dd23d7c2208c0b086e22044d5898713092696461848b063e0c7437484a31ebe22a421b874d0dbd22a618f831d11864e243f180171151268e17086ae933f126c017870488cf230c245831f063a1ba425184668d331a64347802282d717940b548c3837a230a4cdc87d130d265e19f913881170fa461283932202022c8a1498786761c5c38a85db0cf2261a4cac71b111926061a3955a92e310e445d49678442233a457c3e90896465a450c0bd1141228e33f86c48bdf126c2f7459989621662449c4b10bdd17a64b889851302331c4c5458b837a230c1ed927f11910eb60b0827e837b06f44ca43ab81ba215218dd2b90af5078e85387912736162c85641bd83c606f445741e38636224c0f183ad07261324262843709521ae499985e908920eac46d86ef159a265a0f1c893099210dc1d686b91192152422488bb0756236c16690ff0bd2078c33c8683186a228a18dc31b116d224e18d8893191622da449c31b116e06f400283ad0d7211144cd83ab11b6226439888c911aa162456689671125266e2c383191a71265e46a91fb0b820ab49648704875b0eb4467490d8ce6433a1d6c45709261cdc46d831b075a22da44fc7410a3d0eb624a8457113e0eb432788c8875b22ec25282ef19161d041d688d4913f06f41f8c0050763161c45080bb0f4d0eb624883f086370c6c46483b10e76147c1d883ad037a226639d84ab0be246545f884cb298a14fc9b643b1863623241d88493075a1d148f24415891e13ea1d8c493075a0c6c464864f11b606f445788d5091a233c222899707550eb61d688db082a227c97184c90762224a2f4c2ed11310ec62478319063a0264648879510160ec42cd85e8913f235425584c9082a4d8444c82ed109a01341d39028882b0c6c46443ad886e115c22483ab919e105445d43778e820a8a18dc1bd075a0eac24781bd06320c6c33d88d511b622bc17784fb113e2b3c4678549088a0ddc00b480f85de13ea1d5c3ab037a0eb61ec88ae87570b342478319063a19ec1d682a705d20c0446a8899092e1cc411690f307560c2a1d6c67b091e0c6418e88d501f2266c173890d101e0eb404c8892921b0b343b9879919224984486467b86320c7433d499b80ae224c4c7c2331ac232421bbc7e7100e0dda1d5c7e30b360eaa0dec9a3037a181c4ca830311b60b34177899f119e300c00b88bb0fc61e44249851f0ea2266c45b848f024613ec06e898f113d267e22a899f08ee23524cfc995037a268c46d82ef0922267c1f849a3837a265422a876911aa16244ad8893116e1684026896785da4c7c44c41bd837a12ac464873b129506f646488db132a06f446a896708be267e25289971175259e4ca86e9063e0c7424887c70fc6005a0dec99525c6224c16582ef0e8a125c22a84cb094e22ec60188cf159e227c0718c6312ce22dc04a81bc93374e1c9f480dd0dfe508408b441585de0c7c18d84a50cfe105497d495b92b6190c66f917b0b3614748a1499785de0b3c40a858b0e41265608f88a89327190c37d859b19bd263e3398f54901317347c443ab90120eaa4c3c7fd2549260e041947492ff018c00f48878b42304233dc5a10cf50fc6373831f063a119c3eb83f10ee6221c9e7860d0e2d1cde2558737099525f616e916a92f7198401149798a6a0f3a4bac235061901060df82a9049207c48688041003d214e121885292df06fc0e791ed282d25ae0a1918092cf4edc08b409185b602424adc499222642b406e8879251e493a4a8c5b50045252603488669287125c38648b99c0222e2498c49b10b9210e2b1814321460d2442181c30cb6008a497c2fd26c924968ff811c9243143c2c0459985f60b8424e85989233010ca24418d8fd220343f0887d05de128c2448c3303190c8e39b8322921f16844ad49058a661b3c2bd48dd834a) (ReplayFast.packedGroup 6 0x282c54b8a888aab0cec65883e90b8a112c8cb8555030e02ec4628a8d144230f422183c31ea23fb265cd09719723fd247ecfbd11fa3ab265ed577019532e610182050c6a3ef4756857711f932de1158b8a996b421c7f682051d4932ce7f98fbb04023aaa658c9312491318639989a921c642a24a3ca6b07ba2962323c647128d022e225808a8037145c00d4c29a36a3182282c73d0a09185e30c86168a3716fc28d4aa58b7e2a92585c2d316152a76171932292cb089c4b2497d85ee25f2141c283280d25be54e896e82770bf409d4937835624da15bc2b718511c861668720822b0ad408a484f85c6213a657ca6d0d9a29c2656c2ed142917968fb85e50a720a6264ccc99130d32ae17682ef144132a624386cd09f6318c51a9529141532961768a1a9943024c00f4c9d888603f2381ca1114a61c0c52b4c8788a6321a64cc6c111011afe16d86bf1051325e06391f69913110c1314c87867615cc1c24c8185c6148a41accdb10f2203425d8f93086e110450e8835142531fe3bc89fa97a3326c5124b2196421de45e848df8f22429c46f4c7d9d5a3ef41008ff498ef12cc3ab882098eb08ac7c24c7385c61ed2636c229061931ae16680fc8c4316943104871859621c2634c08903e918861138620864b128c192466baa9226f4335802283930e740e44c65a1fa441c2f683ce98c346144604041837e010262ccc3b0c6d313e25690fd189e556a4b8c2031f791ed68538970885b0b7c121897d235e10b407a87b498af176c8fb47b58f6a49aa629c03d007623449414c519fa63e840c88dda928f12bc8a08946811b02347b0464782fe12b460686470a7a43a421a4971a5ea25c23f8c5df0fe1313e87e950c97571bcc9fa4aa9895e06cc1108aa8952712b432394dd1169179619d923f0bc9222e01189a91525179619d84ad23ee24ec89c8baa8a0b1794445418183024c1429b862e878b0f142824c4d82562e0a625c6350c660f3c287833b068a1602623c44108862cf2302c56b0045063e2c785310c4a1812046c08d031d09c628a8270988b3b9c79b81011bf1222e17d888a831f3e340c78fee9887070c85d404182f6010444d82c4886b12bc38d843481af019406b4041849605f40204c3d8dda30f261fc6a911f530f624d8f4c9877143ca1b4c3988d246da61bc39d012530d625786468ffb14cc3fe420b841643e21bcc82d100e0de2619ca1f141a4d5c50e4c2f946a4d5c5464c2b895e35240d98aa9a5722aa259ad0fd166924ee19d88608c7f03cc49d414783e607d40a18147057210b431f80da982b441c5544b35966a2aa22aac4ad079e0f343fe83990aa9303e456858f0b9e1ccc3024aa983662aa40d64c09836606b42898ef28aab14e48b9453b895e211c87e92ac814f0fa431a85550a76029a36dd44b03e9155631b894509ea155436d4c018b1e11c25ffc51517e126d64da8f2497fb06fc16f92f921c92fe66088a8697ef136c7bf4bf397e6460a5fac2f9037e0b7c8728b4309a6173a5f9c6172116184484946178c1a185c84640d38226034a5f8d2af03e52f8e2c88cb897ab050c77890c287ab12b42298573067618d431b949b0bda097a0bfd0fd269e4c140bf935907a92ec688280d7279646bc2aa4423884603240f64baba72618125c8c53109ce11c25c5c9f313ba18244f64b5b88d6274c96e842a968707d428b81ee8b7325ac2dc463f87de18fc8d78022966703cc2168288961b18fc215842f068e035a585c23f28a90dd61ba83691bbd2bf631a86330ab6097a576c33724392b9e29f853307192b864488bd495bf0fa4215806d23612b764ae876a95970bbc1758a46957f16e46a24761893a1d8255ec6a905292ade0718a0c9553144c2bd4aa58ad618c2551c9150cae1dac1da855b0c5d2a561df841c9527070c0fa49d99ba23e540c88fc490830ae442049d783ea07cc021842c93ab03d4079801e93a711ac8d145b98b9616e401147b58d561a8c3da49a7a6fe08ec4d3904493a3041481049cf828a01122b0c5610ada008a0fbc1c303ed19061f78640939b092444e49cb80e606b24e4c44b130d271e2298986853f1a0414f49c5a60a4d6446b49c1829e4caca0749b98286430c0f986ff1de126de2f68634936b040476b49b3888629da4d8c455070d26be2c883d092df1cfc17385c3122a198c32b896e93570e640174925859a2492145c28b187926a62e485b7004526660f5826a8d672f6c96c8b908c7b0a1431e86b29327137c91048d98bbe06e446c886e907320748c788389317127cab789858e7a4d824b8c791214925b617782eb172525ae378911c90bf1bc442f493d85de29ea003c0070f3506f60de893c89b306f426c4767837a1d9a003c1bd000d1fde0de87f68fb706f43ed4763837a1d8a3afc1bd0ebd259e16f846692c3196c33583b492b3420c842850f0635255e22d91e492ab15d488d494f96261de45e0494d8bb6084246dc74d13591cd64c986f88be31cd42f848d58dae559447d48cf903a42c46c4404184be0102464c2e701f1230e2ba896b0dc522ee339840487770b8c0a18243077522de292826a8f2f0bbc1168796802b122402e801504c522a621b895a90bb0b6c04891370c1a551a349c24329a91a362b988668be346542f8868d0d26097c3b585670c591f5e333874316011d960aa92b50ec919ee1558f86831b)) (q (ReplayFast.packedGroup 6 0x20a485387a9986616b450f464784be31a2310c9b51bb5023627492490c8e12bc04691310bb60bec1a28315097620a485382dd05be18844b84647a4920d14046863f897620a4853848719a218465478887151103de03580f68a7b330c4cc408d811a13a6221844114c1108e064932c84c332cc0a3c4e91d06080c73e408d84c2051c1a2924909661d3c1f48423138a12cc3a7858307d214f404689d9007a46ac0428347086914f625d8829214e09ca211c4b30e9e1c6c2ed84bb1052429c17d842312e2191c25d8829214e0a5490e829101ea03cc154862104e602240f789d9288607d2211c2fb0f510f3629e90e884e727c444389ec84c312cc1a2874f2492051c61a89c50b0609cc13083cb8256277a139c27309660d143a7924905f612bc39583e926ea188c2108425213e53141e5952f11220e6c33a9401003d054e33a80e702a509ce25983450e9e49240a38c35138a160c4ee826180424e7401e93750109051e92484bb1052429c25983450e9e001413989710c22211c2ed81470c4220b4856864305be0fa421a82fb095e09841e180bb018e03143d38aa918560ccc4e78b3284c30fa421a84af10c20f341cd8261233a0a262ec840684c303d407980890512007a0a3c4b3068a1d3c92484bb1052429c1398971000a184442385fd04c20f1c1a383bf0e36176c17d84af0626108c064807f01360ccc31f8c0f028e188231fc2930c7e0ae46504423800a2cd4065829305760ccc211461187d20bec2578d711fda188c18985db0e362b7c217842b078e3a9431082011f6a313c59980a1051301fc0654273a4920fa425983450e9e0bec257800505ba0a24423871b0bee17f44ac843504e601ec063807f247e0f341cd801f156652cc0e542898c22492416e83e909660d143a782fb095e00146b88fed0c461c6c56f842f08560f1c75282011f6a313c0798289153b050c044923d17fe2f52308d24909660d143a782fb05ba0fa425d882b0f1612bc0028611108e1c6c2fb85fd12b210d4075827300e601ec063807f021648fc1e680dd0736007c5598a9d039509ce42382fb05ba12bc5548c2b050601ac0798b29078602dc3d3801f259209ca594c3cd01960e6c044950492b30b741df834704c21b5ca978c15019201fc04d801f06664b248b8932c908f0bec2578c350e564dd4423842124122aa2308d24905ba0fa425983450e9e0bec25780051ae23fb4308871b15be10bc21583c70512050c92f80f7011230fc065807f16650a261e385d50512032440d428985ba0bec55480cb166a3d241444611895e421c50d860d0c222562416c12b1465188625d882d0ede20a43c889c10c422ade09589f6934716842d28a0892e304ac596888716511ff617d86a9186a1ea661f926b0bfa43a2311cfed095e30d43959087196a080c3d48fb4868b492462a83448b770bd42aac2630bb625c47fa93750406441c7de4345a492188c3a382e10dda155421b849b21e61c242cd85af0b7619744d180271e9a0ed41a287fd0c69155692486230e8e15546588487156e0f5c5978a650e8e121c25182f5096e098c41485db0f2218cc2e18c9113f92cbe5a08b3d0946480459784c318be2c9255bcab72492188c65884bb10521e443a382e1093651dc87987090b5e16ec32e80231332121c17a826312e3176c31a93751fea157c42b8970956f492455b8622976f04ac5064ab78e8e0b84844849b27a61c241fe8ab71dcd188e9248c550aaa32c42438623177a0f5c1ed8443176d2ef65de8c47197318242208a5e8c47155431183d707b6297a311c6232492334c24384a3096e20a43c882e1150a2704192812b148232e45174cd3890e1824666c2e1090e287466183250256283c5068cb985ee502c3398243139309ac2cd802703d5188e6588a210c462a22466c12b1469188e65885551392126c92482e10c46360c8798709187a2eac32e88cd1fea32e484b83c3274e31f265cc6110406424429b8fbc8c4732c42aa89c9199a461477989c9097620b43b7849b14ca2a3465c85490176188c7534ccda6ea32e625d88290f220fa424d8999118a04ac61e8a35073619cc20380e5183f039c00f46238bb646143118ef3040235d47db8bab274d27261eb83db1775248ea86955a8aab1554446cc552491155692482e10aaa1d1c4918437005b126c1f490f3232e16bc446802d0aba18d2491d249090e32c42aa94771246128c25b88290f22272417a8c1e9393128c25b882710fa2722491d4770e8e26643c9878b1042171451a80eb1245307e64889f495cf0bd460f8cb8933332445054555996249242aa8999199a121c6c18ae719a3334450e83250c76283c2618a0c99a318244478a850d0218ec52084c3145d26662aa8999199b0f6c6668ccf88862a12666c3db0946121c25b882710fa286c665c2f5139126662aa84a3090e12e4413887d133210dc4c382f5198b110c50e49998aaa121c4cc8cc3890e128c25c88290f222704304858b13e927066488a049333492417089c1143a0c9431d8a0f141a0bdc121844b281619cc6b8899893830b8417a8609111e328c54286790d02176c31d8a41254a4dd451782f724d603cc1cd8243003e02244e04555a49232c42aa8cbf1b063304573c4370bca126c1f48bab018e465c57389a29983112c84445559962155465fc3db1511155665885551442) (q (ReplayFast.packedGroup 6 0x12b4046807114d61b0c2ef8609110622146448263128e1f4c3df8a6d086e0cec2f280ab01760fa49778965232e03ac4ff86790d3a0b7c51d80d7220a42bc9218a28814f177c644408d80e22854924927f00e229c4245808d249201c4053408d811a4924038848b094629bc53687470886480451d84c318be28a2046d24900e2023424480a7814e11046438a58814f1d3417a82630bb64dd431a857510ae279c0a680c718a1023624484a314da110c90084b7147620a485393570b5a28a2038c08d07b601c450d834500e202341ed9249014e2a1c1ed816304422a22053c071014e02341ed83d7068a0bd454384a305b2208c2d4886f00ba21f421b898714bd01c6924807108e201c492480a7011a0f5c1a28165190e1de459f4071a492029c1a280710ef215a2038d249014e02341eb834500e21de46438a6280e30bd4243807109460b6441185a910de017443e8437130e13a2053c08d07b6029c50d80a724920f54238d27f14410f5692480a7011a0f5c1a281650e9a27d41ea8a1282cb121c2518a1d198a480425b8847141d029e04683db2492029c0b2822115120594053808d07b60d1454382f509460f6c1eb85bb14bd0596053808d07b60d142388a8702c70f6c1eb8cbf199e2a1452f86c10f121f4443183e9089617148cb80eb0cf21aa4520827f021a043c36286c702ca058c0b080e10c92107a238c0a7011a0f6c1a28505150d029e0468345249214ec053822107ae11c46438b0688e31d3411083d707aa2992053d249068a02341eb853b014e11c46438b0488e31d341ea8a62814f0bd49248345011a14ec2519249011a0f5c23880a713fa16ee3608881138d029e21b84ad0e9a259c053856715ba26f43478659161a190229dc3d7090e14ec0388569a4fe2a3a038c32505ea128c25b82631052176c3c88a8b2402298c52291f70bce01c4519453b8a0a15a4221853a8ad30f5c29d927f14ca0cec360878910c60fa422585c5232e03ac33c810f0d8e01cc2a2838c80e301c4261453ba4fe2a32282c471086e0bd42518c9909d111c625184870d7e12da192c44315150a0e1cd8332828f2a3c4118a0a811b02340a383451436287c2d082db012220d42518a20811b0a0c046845306760fa48cb86f707090a0e0a3808d068a0a0c21b8ccf08860fa4545888710f20c3c19d9197273603749168385080a020c90b4283828e02341a2924905060bec1f4844b232e188c38d9088850712cc3a7863e849b20b416d8cdb150a18ec5174147811a0d149248147050609341108a20849b331414184bb1052429c50f8a211866208c2578c1d0a0a09344fa4283890e128c25c8829214e0a0c50f8cc5104615cc3a683250c6a25345074283890e128c25c82831051051e9248345011a121c0a3822108a615cc3a6913f15ce166c54787ab013230445058879014e20343ad4147a4920234243814708e216ec21b855507d212bc17d873d183a141429d856918fa031c1c745bb85ee1554257873d0b7515562218a8c88e310dc25182f50972266c4134147a4920d140468555028e11c466045bb8d521c9a2aac555011901c606380708aab128c25d882710fa332a046d249068a02342aa8829085a12ea2aac283085b1104509432592ce27d2141c791143e32445db89f505ba1ed2046d249011a08842438283064a32e4216432584420c94216c44114c90c963a682f51946176c7fa8635040608142ba88fc850749240468345097620a41418325214e08843084325a4920c9414184bb068a121c304882905ba2a1c3da8cc2864b0a0c924808d068a08841924283850612ec4149249011a08841a284870e9a10b416e89ad05620ba42aa8c5b151d15562438554885b0884466874d0b750a0e9248345011a0a0c25d88290f22088400283250d3a0bdc93580f301ea090c16e82210a7a462c462808917e2053c2164325897620a48538487064a0f2e5478a3528e22a22192c609025628ba141c4bb1052429c3a68967098620b44118ab6849b05443ce408d811a40a20a3c4bb1052429c0a3824d105a208c4b8424d85be4efa0a3c4bb1052429c2438282811b13a40a39249011a1cf41268a21090e283c1928a1c85072a341418a8e849b49241a2808d028e09341e5847185ba12ec41487910e7a25621e5c4bb1052429c39e8487189a20b4141c7ed1469093624382f504c6176c126807126ea031c6328260849b20b424382f504c6176c4478679097620a48538823062642b416d89710c86017400a93750b360a0c552855f0ed6441c126864110820982141c3cb02fe098406389d8828f13a43d484bb10521e44924808d0e7a0d140a3828305ba256417b8487111e0bd413186790bb623ec93590e909ce136c03880c708e10a0e25d8829214e1cf4243882d104625c461782db05be223c17a82630cf2176c9ba80150c561b6c42b921c828f1ea425d8829214e492417b808d0e7a0d142438891105a208c856864312e20b7c6178005111e0bd413186790c8e03d407988c50112051c1418b330c8246bc03f814512ee06d20a3d21d03ea18ac0a380c70365191e149829505720924125817702ea191a4b8c9f70c76281a448c7910e7a0b74448895993321ed4547489185ee121c44782f504c619e42ed88fb24d605d407984ad00e201fc063922f003d1ea625d8829214e0d143d49248908f) (ReplayFast.packedGroup 6 0xa4c14885750ab643a2229c7910d8202421e5c8290f22326c64883cb174e2be46408b5e8797259c500434588a600b4243956f068a0f2c2218c5f096e209c41487910cf618fca3b89988cf721f422192010f522e249e98b54879719ec5464345aade121c4488443096e20a43c88c91068a295c37a848728ee0f2a1a2d56f1122110c25b882710fa317c498867f25261c0c1a28a0c926324c457493d315f124c62599477024122464488c0b10521e4464d8a53068a28c2448cba5109f1d1c8ae47a9a526283a33dca771816209c43e8c411485114e0168453090e55bc33d87a90886210625b88290f22266233dc4870cf6110c25b8827105221f43c88c910e1e4a4c4fa470f9922280233dc5fb181620a43c88c91140d17ee4a78bdc8aab10f433f888e88a700b4ab7848708a62a3c546855514ae317c25b82df146a16b63da882888a7121c22984b7181626ca229c827105221f43c890a71936114c2829293143e31cc619450594f231cc5154453951631cc5184327864e0b0c42743ab85de29c21bcc0d301d10b0664d8b5c84230b2ca33408d995e292a016c02d249101c63a1884a805b00b4046822114e200b403882c1011a122c05e84ad14d60de410889470c760cec22985fb293615841c242119476122c25182f90972084441485db0f22429c88189ff108e20744d6874314dd0de653584ad09461a7461389e707d211348cb842b128e296419884b9088201dc2a68378811b01c405e808d058200b45358a7121fe180c3998c190c7629bc4ff89470e1d02362518071058200b42828947106a18ec245808d0bb617ec30084b711fa098c41485ad05361e4409683ab023514162518a6d106a3e4c245882911fa21043c885ad09c327fc16b811b01ba19cc42a44718e9a0be49b7867b09c10b06160802d08e201c42828a7088e311c4016893088e301c4238802d112224c624588fd94da1c1c51d48918e8e122c25188910b5a023425b4891894620d2423cc9b145116b641485ad14dd21062518067106b28a462f8a6c8fb30f9c3ec4803829206d23fec08301951fe625182ef19391ea65908bec8e1f0f7c43c880d0e1e12ea3b3ca050b522a1a3adc13503691c4617e916a8ab302f42ac44e18bea1384362470f8c8e13a2362c0bd26991afe1778a8c8d3f05bc041945c80830004020402d805a4922347c96f105220cc34787731596454a347c79114aa47145e846478c0618ea320c3db1f2518fe5238a8d14ae0bac654463b817a47da2f7c23125e5024664d8c9115dd00b60168221012201c42f7862318aa2a3a311c4a318aa2a1c1eb8c6f00ce20a44dd8a328bdf0b040164281817a17d49a6402d812201c401685ef0502188c31d863f07b63e4c41487910aa2266231fd40d151118eea068a8c8c472a1c5458a0907b618ec64842818bde188c31f84430c820f6c7c9882b0eda0a0403388cc8c8324c4544463f92622a32311c5ef0c4518ee3c888291f25188e98f8a8e8bdf121c25185ef0bee14ec22192011482162c4fc45f78946121c2fb84432402317c0338a228bef121c5428a4307b608442ed92de8bdf128c243832507ae14ec22184b7104e20a4415887d0f221db464889c10bca17bc0b7813b0cf21c442ed800e8bdf090c22189db0a961b24321849b282114ee542858b140d0f5e543858b14110c9603383251466317c545428185f212bc39982810e4e17fc33c869f18c10c9605e88c6805b01c42828091005a2a3c2aa947713321e4441484bb07ae14ec532402d890e128c13c802d10521e4464885e51412281c86a87472402130c4fc402d890e12dc21b832509d20b843a3802c8bcb326c64889f68a7702f42fa91f6879732442f28b23068b1d1c26140918a760d1403882210dea1de41e58a0b140a128c1ed89a301210f2e11086f500ce17bc25183cb107a28d22f7c2df10b220a416d82f9090e2e7c25b843708820fa452f80bd067625745fd9197062e24ec91f806b0d3a2ec218cc2db090e0c622f2cc9b19222bc22ddcc9b16b114ee1a282c1858201c21eac2ab26dd0d1603883d50a760d1498f84d188861de450283db09a2221a1a2d31f068914ee1ea80710a76110c2dd88290f22429c56d8825110e4aaa2ddc487096e12ec2518cbe8a7714ec59084a30ad31de416d8b9f163914ee37a80bd17ea02543d585a115090f5603883d50a0b12bc4c24471817a17d49bb8c4a87ab01c417c83d504f24dbc15c82ab0886121c3bc9433141627dc25194d5096d0f560388279068b1de4503427985f206fc9b741df8ece1fe20b2c3b50c65058e648809903bd053616c85a90dce324404c878f0f2a4bac3ea87bb2581035e17b869d266a119a046c44314d901c60388a1501ae4924256807114e202342f78a6e811b01c492480d714e20884536808d02c605942e2919d286628a419d84ad07d2112c0a6842b016e000c34f86a504f219d445a909f004509e6225840482cb0cec37a822114da12b461a85f70b8a03cc07a943314520b743fe824301062a745948d210f4e3d620b1c071249208845368443011a29ac52c89470a923e4c414882b214e1e2c3b6935707be28a44ff8163021a043c36480dd00ee190c40189e682c7088453684ad01d617a451d86c70cf209e48de90fd1f290536256833b07d210ac34f91f7127622d433a83fe81af122c17a870f2492)))) (q (q (ReplayFast.packedGroup 6 0x121c016800d053610e425084b710521e4493f83250e6603ec12683db079603c479b43cb9936288a192c02d001a0a6c93f84870872128425b8829214e1e4412683db110e20b214dc55124fe084653a8a2b107a17ea0cfc4b3033e0844120c06702410846924819f042200342a8837b090e10e425084b71052429c3c8824305c61ed450f8a8707b60a6c1398143192a09a433a80dd15562fc2108c19f001a00b40a3855106f60904128802d0a0a20a20cfc00d005a121c0cf8319028e084218cc4a1087212dc414879117a1084624384a1087212dc414879104220f6c93f824d993628ba108c487094210e425b882905be429c108824d0e663e1a108c2df0e7a3e1a0cfc19f0422127c526927f28b6090653a864114ed084624384b718de08440a385f11745051e16f8146842352d493f8e16833f20a43c885e71455051e39c8f8681fb32ac57d400d801a051c01680fd14f6121c2508439108103f6243821101fa128421c8acb18d503f624380fd05c625b45c982cd24c2023c3f187e9012a1e44853880d097a03741208bdf0df6067c2cd90d116910906a948bdb07b612ec21b88ba833f0b3493087e30f2212f406e87e9101a1f9c3d890a7090e24ac36086fb0c8612ec2cd8107106e4b5456a81350452067a07ec0fd094210e425b88290f2231ac17585ba81fb25b407e4211890e084453d84a1087212dc414879104820c0c25984bd01ba162c3fa4241890e128421c84b7105209041718a8f10b22882120c2ed18d508462438211094210e429d84b68423121c49e80fd89f62dda006c1470c12003200ac2410fb500361e585f7028e00b407e84a304221f8c3f48791101a31bc18c848704221fa44068c31088610dc17784a30fc221f438b85db2a9619e425c87e30f22005419284e319220032271c61112aa1b1200ac48704221fa44068c31088610dc3f0887d2a9619e400a8c21001b0034589421184221fec57940fd8bee051c01684a301fa005c3f187e90f222034637831999222c4207ec2ef090e03f400b87e30fd21e444068c3118c612f42de80dd0b1503f612182ef0946121c16687f9002a0c6417e801701fa4fe43f087e30fd210dc2ed887d101a552c25c86790c2202f49b79329079e071c34684e30dc10c665718779168d00562518487002a1f8c3f48791101a12e464886c11629005624382cd0ff20bbc251887118da2c4c58a8a99063215d443e80152a9610dc33c8954879717dc0a3802d0c7e19ec381848708721fbc3458c31105254a441987730f22199c5208975079606fc4f082cd180e04721e5cb3107962a7a333c48708721fbc3458c31105254a441987730f22209c43e830318da1b0c5578c770797199c1e54703aa52128c00b87e9101a31bc53a467b8c7e17dc0a3802d2a520c0c25980170fc619ec3c887571026162a347c1bf0d0d19ee25184870fc21fa443e880d2a9630c46378679086e24d470b463f8bee051c0168609002e1f8c17187b514f1188e18192488c231b045ee45f7828e00b42fb8609890e10e43d645f794560bbc24384fa8bcb10e43f9458b8cce214a20cc68b083114f636b88fb112a01ac8c393f0864b3244571421fa5ca209a0eec23103b9051e0a384b3043e0c9409043cb82862f54558826e864b00b4243956f14f610e425b88290f220c941e5853b00ce266229dc8290f22326c51a43cb81f6121cab78a7b087212dc41490a70f22288454483db119a26643088a4701e20f2c3eb8743028632dc78a43cb948e03c435888eb15190c96243956f14f610e425b88290f22326c64890a7079607ec29d88870c7e2664a3683248a772e040338b1e8797121cab78a7b087212dc414879115120f6c29e8a7b1442121c54483db2ade10e425b8829214e2334308824305364ec45c5429b84563f1210fc147005a12cc09084a3090e0f2c21c84b7104e20a443e8791214e310410f8a4119220f6c304888713f2283c31185f6843f0bdc24384a3087212dc41490a70f22209c43e8c9b0b16221c33d8623064a14ec1eb85e525f6207c05e82e10536176c746811b043e03740e3802f262519ee24384a3087212dc41490a7104e21f43c88c9b0b16221c1ed8609143e51b4666458b8f22270451782df00ce286c3da9293150e51b454243cb8946121c33d8a7518de162c4148a010f22019c1e5467b890e29d41ed8609142d18fe5c28b5300ce2c8a2fdc88714f1114e4438a448797326c5154345817601f4065427988862f720a3c02d068a051c2388279149a302c41487912a0109e6243896f149a302c41484530d1d051e1a284b302420f2c60585fb0ab620a48538279028d17ee60588290f223244413887d090e310413c89f90bca090c16e84c318b61d1c50443cb805a0f2c2adc2e10e8e50721e5d56f090e09e42fd8443096e20a43c8870e868b0d14016888d2ade121c1e58a7b181620a43c890a719362a3c0a38a570ab628d21e5c4870796302c413882910fa1e446208c9b1922114c5228a2313f228dc2adc2e311b60ac462d44538f2232442298a5513f632045e844538e9a259c26185e487970f2c526874d08a6110453c8a3d142e296c18c82f111a60072229c487096e20a43c88c9b1922280416f8a790f6a28aa1e5c48709660f2c25c84b7086e048417b874d08ce259c4d682a908a622042ad86790e2a0bd450b455b8dc6) (ReplayFast.packedGroup 6 0x32443c987cb09364d4438485af0c8600bc12e8aad0abe26da13ec109109e0482084c10914f9093605e84ad0b3d078612195150afa4e7c29988fa822f09f438a4109940604841e582f90212093408483cb0bca2a0c0908a7f03c2045c51f85f7025b52b409641178242179454183cb021229fc0f0849d0486045c4f594110462152c3388fc9273e485c47d41e185ae29a42d28c91091e026405e878f0f2a21f43dd880b03c228fc34082f318821c4c38a8a730bb6119431d83af07b229720f0c02705c21bb438882431d1a06dc0e381e08213048462a8a2d05a204841e582f90bca2a0c37486ed14fe042451f823f0d020bcc6d98a73114229a464880bd0f1e1f3c3ea870b04f50426516812107960b84084849d051227ac99b85ee851304841e58a2d02120b8424e86ed017a0e4c3438e8d27b60afc0e388ef114200bc334889508e60a22084c0e305a229a42d28c91013202f43ca87930f761e2c0ee810913d50f2e0908a190bfa0f2c3a1884b093a2a5c53443cb8bfa17945418a190bbe4ee4113812114fe0f2c51f86811f9a4a147e843cb85ae06e417082f7048617ec374887d0f7a1f541e587128bfb04842f885e502422a0c50c85df152e29a411386ed03fa29fc5418fcd076246d453991fd28c109363a189ac825b1ac407d86511e45045e1218c4905ae0b8437680bd0d0e3a340db81c7025a1d8442a826b0b36037409a88a118f2032c04a824d022d07860f0812d245117ee3db8673281609ac2cd935a8bef1bb445041098d0e05bc9ed81b701d607840848135139517c63a181fc817702ec3cf83b68bcb17749d781208bbb23dc09045bb8ac6008a0e8c2eb059607422cfc3931c2a12141f7847e88c72acc24e867301ce2da212bc43b087a2ed20e8c0e3293e08fc0e84253826e27aa0e8c7e30f921e4408d811704ae096c23181d903a2094a2cec8ef096212748ea8ac90bfa265445a802f28f2217a2c6c58d0e090a2e25880bd280503be180872d0c9a0a2c07782a90b3a11f41cac39500451676396865722590a2e27285ff051516362da85c70539162e3cf92068ad3171c3b0455194321c4451640bf8572091c05f453b8176007a292c48f124914162ef822d2015138e0e1923282a3054445b93d88383070499644e1873220ea20dc54b08350e461f6801e83770e442ee859f0376163214fc5df053d134695d86c685cb0f642a4861c81f30b9407c44bd81f63c5214fc8850f7e220c3e9829e897725241e844b9a74a2482201c4930805127e04481f2890f0b6c5ba44538286430c5ea852511a104c632f8130883f1c2487985150ba6163c4d7441b8c3e0e9c45e4419889e48b21b0d3b3282d0c9617385c90a221c32191d05321060dac6fa43078dfe33e44d4429b837e0bf44e6427f874a3fd2138cbf1057209c210fc64b0e41065634a832281ff0a1c42d40e181fe326a046d249001b0034192821e801b0a6c245808d060e003411788330ee6292c537881114750236070821f011a043e17d827281c3122c016800d060e299c117882b0eda1e2c41490a70f22209c40b87cf087212841eb8a3b116629bc53682db27361be4608868301c21914324827f083652ec087852f00b60d840ca8079083e1ddc2ce87f687af03c451d43cb8cf2083a183c3070966087c0908325a75e023218cd27f01190c1e924802d001a299c10f824305ba122c11783191051087e245802d001a299c11788290f22211a046c08d001a29c2046c21f011a00340168a6708720b043f98b86858310e425182f30d160f2c2308bac811b0a6c046821f07ae0034160858b01ba122c117830714950b062458a4b101e28a2046c21f07ae0234006802d09661d5c410848b045e0c9487682c087b7126c3399410843f003401683db14ce003421c84a3043e11841e58a3a843f08bc10f8a3a87b70f5c046800d053629ac245822f104e20a443e87910d86211c50a806709c10f5e245808d001a0a6c1178a6b14de209c414887d0f22429c6208847103a28ec64089fe879731040788418864b0c9421c822f0fde20cc33f877328e62dca192cb6d17820b243fc408d805a00340468a670bca29c200ac6e905ea223c3ee86850d120052046c29b001a023424583250e7e08bc41487911042211a192c48b045e209c414887d0f22211c5258a7114de0b742918c41147502362458325005a55bc0068835011a1d1c26183ca864b0a6c006848b011a0c941e5c8fd14e10c96006802d2ade122c41a84c3048608bc41484b30ea60b7418ccc5b14dd0a6e016800d14cd03fe07193d0812305ac47985c3122a03fc048829c849b1e543dd81e0845f128460b4211940a08bc4f6410d98be29da048c5110c6d00363119249001a02440868211275e003418c82fb049a09ce39c89ac849b12841eb84d10ad1084614d8090833f02f40b79370812312cc090810d001a1544243802d001a49fc0cf8439094212dc41490a70f22024464d88011821067e2a88210821b067c1269249001a4c7c00693af0536121c21c84a1096e20a48538319064a03c401680fb10561e2c139814305c6043478c80dd07b609a44998bf884e703ec139810f1e0606449348ef8864b114c5204319a4fe003214dc00d005a49fc9d78a7514f20f6c4438879061e20349cd8f930976037453b843727150936016824d090e0c64526424d833e)) (q (ReplayFast.packedGroup 6 0xb7408781a5039610b40ed89f9002a291a0edc489045e203441486e705e20b0450581b905b2316c11e82a483970694244822f1052429c21c82dd0ab61fc41ef87b51415069652282c1151d043e087817482ef1bbc25891ee82eb02340ba8cc724fe122c1178dfb03b505d604684b303ca09e40ba890d02ed05d613c81e5011a102c259817502ef1d3c26141758486126416e86ed281619cc47794110b3616d442a826b02ea20148c380110396009c4be417585ee0b740ba81a502ee008c44d8d5d1ea63484065427983ca023421c840b096603ec358855b0b4e0dd43a7827909121fc452380f10d063cfa1bac40b01f6023448683748b4f290c1608a8c8ab729041608a8886eb10e41ba848b0fe10dd65238a0b044e0dd20f2c55b03c9161e41482150119156e0468555891237ec117437581e23c0a0f2d3af05f6023421c82dd08162a1c545827904861554052852b1eb246bc0f283750dae23ec46a889500d621444818143224e08ac4f843758d4e1a841ba41e58486079413583fd10a115569d78a8709320b7450481b9044e122c60582d710521e443dc95830236025406e8851026a39ea13cc40b01f629140788f03044e08ac50489f1014a050c8618bd51e360ff446841db951e155454541298aa249240ed812924fe55bc18c808d04f210b621688da84f3122c53c8279011904a604592490aa2076c2458319011a29e416e837b2ade29ec17a82790e9a19b418a82b118b6503c44092b7025109e613c83f1842a45520edc08b249215440ed4279886e256c13c41db811a29d41f88a7903b6280405282dd14ea114c2ad87b511021b0c0878a7a8ab727a453a8a770a9608ac16e8fc9069207849cf8f851479076e16e83f114f20b6c37381b9044e20742d1886f10ee21e43dd830f03b64e6c09a80dd10a209a48a28a3c87e301c44d9849d09161fc44498a7a805b0fc40164551858600b2291c6ef076112b654387f1151d10b615982a725c10fc64d283f08587033c16183b0864312b49a94319998e0c62045ca0d064249240878a21094600340388a1f09120b7424c8523045e12dc50b808b0859148e414852311be285c1608a0e864349241908a1d001a331c93f848b08860b7450f8a2109461c1c25b8693141d0c869248a1d001a110c259848b064215443a78a210986480450745518886286c1908a1f0aa227d4052852b0dde156c6098587142d156e50d8321143e15444fa82dd0b5915462d187ab0a5b0e4c04a91428643122c221849d112628842519201096e283c4148791121a19cc4fa885503cf0b5c19041e583ce07941de4071893a01c2273c4e7284d029e17a80a689b3008470c939c890706bc4a092e88797039c42843af829653d2131c43727cd04a636e93c92a91033e2c380050117022c2e2401585ea1ba40dc82d70916304c131888f00ba209c41488330bc21a2c2d387d50f2204a400a80cf02350de64148441096d0366a9780e501b247c2097c5ed0726217c0978d7e86eb2afc011430788b21cd2172c691288d0a6e245890a84cf229c10d425d91ca463428a862e84b74cf4953862e84af1e44a17420f848a083a129c2a9238109161228375064509161b1836f06e2378a107c78d1be5082e606820b079d07fe501825314590426040807d003d012e0848809009506ee8178ed5020e3762096c2570a5a2f4a07ac0a11a31012e02581090242019c02588210212048407a804b025a1d0c3a3873314322a0c53f8a3f13d6097453e412d8376091409641bb9372050c64a82670cbe19c40e1802301924cec98a41798a72008a096d40b0ce626e464a8089048e01ec4d48179262903d6084804b0486048417b82e70ce62724a05404b8242012c2ad85f1145a0484025855b03fa042409080f50376012c17c81bf05ce1bb40ff86e9147e08fc09682f314d2123ca4283af026a1bfc380837903dd07fe084812101ea06ec02582f9037e2f2c5cb848f047e120c09641bb8796012a07ac04b021206fc0fd82e70dda231c05c88c50aa20424090804b05f206fc46380b9118a227411e82e7053602240f7813514d20246247948480970424090804b0e86198c2f885c31545012e084812128ee28b40258091143229fc51f82d322761e3c0ff8a6881231774541404b82120484a3b8a2d14d20424090809105ee0b9c2478c9b0f1e21f453e8a19117e2a0c53f93b90bbe1ba440f871314e619e433e81fd009608f424d8a8314fa28642ef8c9b0f1e1ef4071810905ce16bc5d5820f05260a4411580eb01ea03cc9d389eb01c2022476a8177086e0c1c4eb404b891e326c3c781bb0f261f2c3c587950ede038c169948504b60ebc35e86bb09b2166c07081110ef6187c172804b005608ac03c45af82262314642859f801203a2241cc9b0f261f2c07182d302120b9c376948504b604d432181ef09360de605083791031024608481210e6602440fe4465817a11fc10e43cba63e04221d7c0e305a6521408d81350f1e507c0f8429f804625dca57425da4a208ac14f410984ba04249e98120801f17d400742d18b821cbc0b58483133e0a9c2f587250a6618b2144c49b0e0a18cc337865d039d09f605a9384846f0aa411b416385ae058a12eca0304ba04240908cc705c21d1c24d87090c8628b458587cd061e3244534425d8212048413e8b57198e2e34170874701c6) (q (ReplayFast.packedGroup 6 0x29c4fb410d8aa201bc00a808d059227dc16b848b1456302c41487910a5a0472006c06f0019028e037800d0946028c16d8a2f144a079c0c6891c814701bc00684a3011a00545178a2514660bbc16682c9123a27dc2ed80bd0466385414d8439145500360068a3480df01bc04688a9014503f61618a5a80df023403780a3002a03f422185e70f221f8c1bc82b7001a2f7c5ee947308e22e9a07ec08d0872110c22080fd05862eca07ec5e70f2a1eec04682c3011a2f745ec898315a6458c0b6859b012a02940ee8b1480df492462a808d014601bc22182c314ed029e05290e48147023424585e70f2220a425b82c3001a55ba020c1bf05fa25ac0e781bf05fa25ac86d817d0082097c0f8408b88b2028a00ac00d011a00540458a210946122c2f38c5f0f2228743f1882901fa12dc508843718aa256c50f4015802a02341ed80a7091204341ef82b708721fc4517410d814e0b6c24483db09460234161810d06320adca1782150f3220a443d84b7060e0f7218cd42f00de1e3c4a98a74814f0f6c2518015011a0fc4519848b014e289436682cd14621e5c66c8a2e814f0c6462a8a2f014e28c21f8c4b3133a0234161840107e23154086440180de29e2086c3db094601bc08643f180de29321efc2c314550f762208a5a87b7023400a800d146a0b0c0378a7a81ff12c406083db017603fc8ea43db818202ec2ce400da4920034145808c825706fc16f90e50a5616e2006c00d0b320232006c0150256003451985550a4628aa095c12b04420f7c2f3879910f601bc006927f14ea207414f8a0082570f7c037800d24fe179c3cc887b1822166c07191130c8650cc542881d0256148c7c485bc825704ac1ee83db27d229821efc06f07be088453c43df801a148c1edca79286629da1d7c53705290e5e2348473123210021cac0c701650de605e84f086c30aa4abe427784ee148218ed3d5090622b40ae8009220d0b462fa800f017a55820c6c61303190b2605285cd05ce4342160d29d07fd0ade21c84a105920b0415b806f005a28ca160c43909420b04164c4890b0e12da160c06f005a0b0418c8a32858301bc0168a2500de00b404682c119b228ca160c02d146a300c51842b785a20232152ca1b143e26fc50a429f814a05b2139c1c10a75079618081e484cb062426c42638932162a0f0c2dd03c1096615c8360834b41040d2424d85920962122c039077908be21b8244843755e48c940c189320302094c0a1025107e60458b26802b094400a41c1813a07020f3c48b10b9076e2348b5a834b0ae431e4177855e0ada0b9c8b91ec105c60b88e3303ae2f3a0b8cf8109ee3fe20a9c5150ced05361768a1e82331f642434113a4b230a489c40ff855a217c45a85c722c503660dc814c8183044c1f68176817f0bac52240a38ac21b82038c26503f100b62598251002a0904046924900e200b412880150e92028c21c844309d20c7453b40a3805a01c42448251002a0b0c4c583f080e300b4663802d04a2005417c807113222a3a038ca0905ae122c0168251002a1d24545844305f20b742519201096e291441482430f220a9408e80dd012a4c4c42893d90cc200040e793290136471c4d0817d043a23ec40280c70d56225414f93f0805b02342598121005a094400a80a3017e0b7403880c1150e29d460586930ab503060168251002a028c05f807109162a1c54484a30cda12649f488df06f2297a016c251002a028c01680bf85f209ca016c2dd00e2028c245802d017e03045008a090d2608ba060d56f0916030453c822f1052239c3c881e6817f00b412180a305ba094400a869d027602fc336891a817f1a7412182dd2a2a113488d402d80e2122c016956f017e030450089f90582282a060c3df10f2203445484b6817f069453c402d805a028a038c08d014601c492440a3811a094400a80a3096605d409040a38966076c128801502420be405f824302e203fc3a780a30ce60f6c21b8263027603641f591fd018103fe12182f905ba04640b7813b25e213fc1d780ff017302e43d3411984860be416e809f2a7612b438d86a10d4e4ca43cf809b003e054c4d040a38966094400a8121017e05c412182f905ba1d3c33988ef07b64c4c0b7813b25e203740518c79036624143fe80952ade122c25b88290f2204620b8c24305f20b7404f8171186a17a419085f90436275204fc1c5016a0e5c04f8092817f094400a84b302420b7417c824d051602fa060c27d01821e7c00f80e700fe541a05fc1db0e9e1ac447780bf29e205cc1ed417183b61d3ca0586730b36009c05f83db281e09b416280e5038a007c05c807b02e210b410e40bfa816166c01388ef057202fc05a80b9018a118a0b9c46508fe05cc1ca44ad84860b7429e449d912a4fc2126c251002a0a2c12643218bfe1a9446b424d8966076c12880150e9e1274256824d017a044c190879f013512b626d84dd0ad110b66128c088817090c388800104d50dd603f880285e3545448d42d9807a4a5a152c2d70916046a13cc5650ae2008a10dd40f02a625ea0f2c2b9048e11f410d41db8dde1bb43a741cb81ca007a0bac2dd283904a60df82e32759043e26f84db0d6d02ee24c839301750056924808b025205d400a810f0e9a130a087cf7504860234038843905ba122c11794d5095900560469249011604a40ba80710872) (ReplayFast.packedGroup 6 0x6cc48083bc813f0bf40df88c5011225ac86881ef168622ac232408b85fa01c407382b904960924074801f0652027c10c890716ca0564045808917f9022e08f804b02aa04ec0be8115019202140bd8093073a022a08ac17d0bee045431485ac82f703240bd417d8c4e1752045c4ad2866022c24c417b81c6079c21f4159823e012c48f91db0efe07c42118114827712dc278877909d104560cd85f708e212242d4846881cf045408f804b05fa01c4148829302de085c10985d9058a25ac00089130a462444321891f01ce03240cd80e308b1039e321877f088e12b4a0d84f080e30bf403382dd0486130c08f804b04fa037403888fb027605ec07382130716190c94a929908b2066c064809b238e25ac33a833681cf01c447d817d01ce1b5a038c159051a19dc0ac816f02f609f406e811f0096130c16e806705fa1c6c109838b0c864a5431c86cb253211643bf874f0336073c064803b0bc601c4223911309590e2e0b7817b048609ac611840a82b309f408f804b0986090c16e806705fa4bc424e85410e361094474918718f22254135806d02b21d3c36886cf0715056638d874d0c521ab40d984df02b1109638d82fd25e2012c34e8429084a1d3c314838b018e00ec10c81c513a91506121827d01ce127629c86ab2652461a13ec2dd00ce0bf413e86710a72150410e80c70a661272338c2dd048609f4136863927b209a417e89a1114e19c405c9452893b090c355854125e206cc24e427d85ba214413488fb0dae05ec0be889b12fa084c073c24326520b74338824326520bf413e918701ce275222cd11308e10e2e1c584588cef090c99482dd05fa09f4402817d0ce254bc60f467184860bf4134885104da4f6444d8661134119be2ea85ad204901267e380491d8118162498f4c8be317c438f8de9069e37c22afc55f0c09199e7b18eef020a36da331d01b1e2e04146e74657a01e40641aa8dd08ca3168c46c86fa8b8f171c4a8464d8c9a403c808836f20251936326902106ca40aa326c36906c6408a324c5a1156909c6171827103e503d617180f5029e09c613881ee85d30ba44648caa8c8b170c2c14641895211e231ecf3d1c0e040477444fb8a9640da1fbcf1913a23742196c29d052108ee44a91aa845f08bc4d3823b06590f2e171814f07950f5e80a9025074a38f2186c3d714cd08be4d3822f06ce0d3c6f7422f9bc60d6c8244211880a48e488f838e83ef0b9c2db81f683d3124417780170e421f8c32190a7045e1b92047c43709221bd416684ff0422013427d808f0e420c2451786430fc61f9c3c8880708ae11549cd8a5f01ba2b3404a859b14d60af41d483a7199227b40f48f4684230c3454486ef09fe0bac6528a4111c62a14a198a2f08aa297c1088a6b0ef2281434790b703d2160c2648d9a842313fc264821109fe12fc1868a890c7a0ba41758ca507ee1ca452086a108fa0ef433a859b16f218fe06e85528c7b2b3427f430d89fe005c3f181e308ae29d46018a84842302540528491140a13fc1ed88250f56023c54487910b360ba41758ca50fc61d541fb8a41061a0a7410881d502963db208cc4910dce1f8408c87e28c7719fc317c2ef205918b624b8b708c470e843e3461f8456089c244461d98e61f8a30bc14f17e1184602584ac8c131d145bf44d9893204dc26c45ff93aa17122fec43d114517ee26d93e28bf312548b045f79e3a3b4c0808dd6820f36c478d81071d6917c6039871f06b60d9c82745ef934627fc2d18a6e857b1d9c5354269857a000413440a78096029c21c859b0922019c4e185228bd7148c2ddc43928661452267c6e1099e15bc2dd40c1814a114a05dc0c101761dc22f4c5770365179e025875888b30e7c0d9939d08b117962d085528bc347d406545dd8c2e2fcc309861b2139173621c84ff110e14f22e1c57d22b24d12096c2a925450036006812c8097003402545c1801a2c5a2dec00d27f516e600694ac83fb00340fe45b5801a50a22d7c00d178916b60068d928b4f00349dc45a5801a2e3a2cec00d15c916660068a188b1700345a64587801a2f922b4c00d179115860068bc68ab700345ca4555801a29ca2a8c00d14b914f60068a688a77003451f4523801a28b2290c00d149d14560068a7e89ff003453e44f7801a2ea2278c00d15d513a60068b6e89bb00345b044d9801a2dea25bc00d16f912ce0068af4895b003458d44a3801a280a250c00d161112660068b18891700345534489801a2a6a239c00d13d511c60068ad888d300345624463801a2b5a22cc00d1571110e0068b4a888300345f04439801a2a02216c00d150510760068be8880300345f34015802a22243b9875c87e3115420243df9db63b8c1a98ede87bb50cc5d78a8c87b70bbc4b943798b3616fc0138040864706fca4690d0863318dc2f68580860f024c08442c98a1e482a15bc4970e82132a14dc6f10de6008a117c6f72862496a10acef91e0606446d8420f8a26306a0ffc2a71c39079e4c481d503ae386a0eec3c10839063628981ab0afd04760068a73150649cc50c410d814a320a051c5a514950236107822f011a0c8c1b3905c811b0dcca96406f801a07fa02ec6250db500b62548484802b0bbc97d400d805a0054046800d06f201bc00682b714550036046806f002a028c0068a2f021a28cc16d811d1152017208ec59b0b46))))) (q (q (q (ReplayFast.packedGroup 6 0xa8e1278014844b1bb410b804b25c612a42e487310dfe0892142c4c9011909fe77989790af509f606491d0844b166c013840704fa11ec139822484fb0fb4203427b97224e8212ec531079d093619e93450a6203fa122c04b0952166c01386ed042e121437f84c922f508be64784ca844b19a4089421f81f616e478642098c0e07f417d89ac83af130c0fe41d1a866162a067c0cf09d1073e26b81cf1c3e075472941cf83a6075c7bd41c58cae4df46e6835b201901de03b8014822f0e341cf8014821b0f5c71b83a31c7503fe1c4822f002903e630e911680af0bcc08b4015802a015c52440ef82862c0202bc11f0aa1005602b8a59002a03fc086405781f2015c4c789fc80af0434173899d002a232415987312612190c02b8a39091e03e40e287e30f221f24a91809503de04d412680ef045a09fc7ef40ef821a00544ce873101f2181c0778b25159e050c530858309f62a820e2c10d002a267402b87fb1471043607c80ef14c604344df887b0ee61bac509410d94b203e44ce82cd03a20bb4116830b0fc61f0c5314015802a299207cc0f914be0054532899d0e763f4a07cc0ef038a073c53080f916762ee4176822504520b3c581810d157503e607780f9142507460778a1281f303e41768a63133a1cec026859b109103e653080ef002a2d045df82ed044a08a41678b071582087c07c8b6a839f0054532899d039e1d2c27741cf802a26741828bba838b297c07781c5044a284a0e2c99d25c627f2086c1cf01f30eec0a187eb147103be00a8a65021a267425588a50602297c11981c514c61cc424b80f90e4e289c33c898f14b203bc5308769086e11bc0e886430b1a28e20e2c99d119e0bac0e28a38839f2ee410f8b66821b0054532931f13f903f63a08478802b043407e82cd002a0bbc4ce89fd14b20914509822d0bbe149418581cf0fc21f8c3f3820910fa1e443b78a610246106c92880dd13ca28e407187c5144d091607e801513fa06fc0868a59059a0bbc4ce80bd12be298c10482e7118e298451c868124c221343f0809510fa319c0f7871311ba4ff2086c0fd002a00144ce849509520e4c4fe810d101202942e58a630a561f0c3f186eb142602f433440fd81fa00544c78a5881fb00541778d890fc221f41228a6125f603f2122c99d08ae005417788cf133a12a415b8a62802b297c00a824514c226743a292e313fa0b2c0e3851f14b50056531801503d30b3c17783090fc6078c4ce4015933a297c00a874b14c6115c0f4401594c2298c00a8a5a84130c0c24b87410cca115c1048a490cca115c3a0876914ca0a8c163881508be18bc33c86de84130374104425b88d6442a122c6f5048a095211fc23f07bd091639f84970f4508fe11f8ee1069e3b7211fc35906ca3b6210cc3a9074e3b6a103c59715d9073e531890f14b1071e252863a838b16244fe81c50fc61bac4ba8a130d1e27920e2d0a7137e1f0c52c41b7877e18120cfc68105e61ba411f887d0f9e44ec3ea871304f616640db935e833b1c6ca78847c83370b74428417d8e7207f20aac7450a4d04de16d8968822b0c0423e826681732fac96c8b98816b06d498d81ac80e3047c038408b85362682038c17d00e206fc04f88c505be022c17c80bd0432244c1424071816a11cc03880b50172022c37b81151fa640dc0ce81991bb638647b6411580e2022c05a80b90dee1a7436887650336031c03780b2817302e4038804b039d02e605a82550096022c33c80710d2e02e425a8137022a13fc0aa8fd2826f02e425a808b0d2e02d412a804b00e217cc12e825b08e6128c29181371ed2192c28a4155846213c424c90cb0c96152c95e40b981161c7438d873d0d521a5c37780b504aa01c417c8313033e05540df90db264202e41424155809604540e2933d02aa09148c985ac838b012c08a819b072a081c2e084d90a963f243099034833f012c96385130a1e51340cf8fcb20723d9c2e086132049067e095943301cf039c278412b8932168c22040b58256067c05a412b85f204ac18a40b58096022c03882f904fa0ae462480b50e9e1a7436586d1112a176420240b585f2022c13e82b9189207140e38313009605bc05a807128d60cdc9bb80c7036606b44bb856b0d4622540ae43378a72098c0d7894102ba27548eb427d82de012c5b29339018e06cc131c6cf0c521d3a095c2ab0d0d02d604582f905be06fc18b90db018a02d429c90e5168604ac1bc920a84ab012c21c424b9ffe182c8004217892e012a0e7c74f03f9022e038811f0a46073c08f804b011601c496f84ff01c624bc10b942f0f3221ec40e84a2842f11c4256823123324bca0f3c41d286610020e7c11f02fb012c0be874d0b76047c038852282fb0bf41ea831482b3079c715408b811601c42fa811f03f9039e25b85a3145d022e0ac809f0626022a016c495072600b204fc2fd25fd022e08f804b02b201c4045800b013e039c0be81cf02de05ec10b82450bea16b2122cfcb206606640ce8f67007a375a10bc17b02fa04ec3149299254e16b47b3903b026e09542a984ac839f0bf40ac883082f711c4244877908d10566109921c81cf022c005879f0136039c17e821912d6032c01d82450efe2de208ac4710912122ca58846281cf022c005879f013e047c0258071018e085c0738263035a166c4808265008a18fc23840e7a326) (ReplayFast.packedGroup 6 0x546171815086b70cb41ad42d5a01e0b2c80c42b5856a0cb436440578d02192c16a805686e7089c32843718a76012c21c85b901d6181c1f482c30a7a17342d0877910f6154c3d584a30ee6037407180950382204429180f50a4254bc00f80c11302113428a80eb085a1a041b885c5055d0dc6075860700960b0c2e285cd065a13421b7c51d08a503de92f80f682fb1ce417d89ad02f90db611192f2837306e4113883886d70a9c8ec4247848e196c1784279a5b63aea101ce431cb20cdc72b4131826209e20e8c44303a207e205cc0b9040619fc5cd436986d20c2c1278dc286d3371c1a78fd686cf01145fb42fd80e20482106c61d0611080e34180b8821f1b74087891a83030604101820504023bfa101ce67040639ba0c0cef71e2208347344105820a2d3a00dc24305c614ac0df812922220bf400d81ee8217314423940ef8e9a1d244b389ad0562462c08f825501de230c2398367030207fc89f80c902150d9e2d9836700ee19b420286df01ba13d42dc929086cf15cc37286e302f218d21b2c625079d0d8e1278dd286bf26f40b2410b8a7616642398077251503be21b874d05be26b408f82550562259c66a866d089a03bc13685b901ba4e6c3c9878b021601dc2394155889e05521aec16f04f90d6e15a86c686b341cc164905486af16e4781424b84964a7a1a9c8f1094505e631c817886a30d4c1a889ee86ab05cc0b882e7039d0d4e15a82af13d90d4619f8a84869b3f947d9818b1ef101e67d48fdb03163dca03ac34d00f1005603a8014869f0dac00a433f8a9a005219ec36d00290cde1b48014865b111400a432986ce0052192c36500290c2e1b88014860b10ec00a430386be0052180c35d00290bae1ad801485d30d6400a42e786ae0052169c35500290b2e1a9801485930d4400a42bd869e005215dc37300290ade1b78014856b153c00a42af8a920052142c2d3284909fe17f832c84c71c6c131417da4fe05f213ec0830bd1069615d81a48227126c089427b8c4a0b22107c537041d09a6157826884f318b402542738922121a12cc29b1585086677282191c25004e009859e844322542ec41958442140c15a819508a21a54377846d0c09093e1b1801484430884090419fa43a446414882a90db503060258439033e11cc22980c1012a245c29e419f833e152c35c81890c0e4c7c2cc822b0412484429d420983c23f220cfc5150e72082202bc05708be1be40cf886e849b104c207840d1e25092e29983c8844b3c1c20984111fd108462f782bc81e703cca9741f78bba2fcc1258bf30c1e185480241dd898a07720cbc531092e132449384bf08aa15ec3128705133e0fd49c941459ec237440cb8fc480ff01fc03d801e820f0ca410e4019803203a2082cb4516a2300c59c400b8016004c0424103820e242408181051b5d044e32e8cf881fb150c29b80fe816b376478f81011da90236046838f002902467858f310c263cea022c091014203f40a281f703e601fc02584a9042e0b9c02281130e1202d426483ff071e0fac13c4113842e012c37f83fd099502d604880fd028a0b9c050804b06ee01fc0f985c925c602d207ec091009612a49718113007a010c07e8211002a160c142824e8227024402580a125c607cc2e48113049a089422a838f247215f2108c45504210936089804b01224b8c0408225802a160c32684c92052405c1b290368227012c25480fc81ab0f6400a4091809612a497180d504e6032c0488083044a0adc08984db067a170c1c24113809612a41128769042e132c06a82730196024404181c125c60b9c126870d0b92044c1ff424d8a560b9c37686ff03e607fc12c851923b6197c561422581221154025409181aa09cc065804b09524b8c10b82e7012230ec11284cb0e1209ec9d0823fa49a0972089d1390226018c1f9801e81230244117c64d002903861f6897f2271024600a804b023e085c1738437099243cc38485b70b92190c13f844910421abc1fa83fd0cba0244460847f047e038c51892e3049a28ba048c04b01aa09cc26484371012032c254811f03824b8c1e78063241a150c00f8723043a0244075804b25c6202408f80d504e603841e7833105ce085c3848643019601cc117827d049b15241268a24845f038c08587870f121e2c40b87910fca326c22f8461091e105c5259473178503865358a2f091e0382048c0db047a04b409a822f14d60244517422f843a40dc2a4827d01c608ba13fc04b09921902089c11308fe4962139c04b095203f4063827301aa14ac10b86ed04fe03fc1f691f484ff0b2c13f8535018e07161c381c500290b2e13f85350096031c2648035054717c400a427f81aa30ec02580c704e614ac971821705ce1bb4445857b07e647d44d8424d91da093213ecb2b16c614145c1424d85d2454a122c3a72391035606280d4845f3b3c1b28eca844b012c3a092e3042e0c9413f40d581aa012c10b82e7044a43cc0e080c9099208bc13e833f07ca007a06ac04b042e0b9c11290f3128612a40e086ed018a0324117824d04fa0cfc462801f01aa26ac242422f80961d049718217002a0a8c1928284844b0324117804b0e8208942e481c125c60b2c13e833f003e035412242cb818a0a8e00a827f050908be112804b0952085c173822e844b16dc02582e7044a032406280350d5e0a8c163c53112f1)) (q (ReplayFast.packedGroup 6 0x4440bc822500ae03642ba804b12ce1d34241863511561dfc0da86dd0dca01cc0638437241a218489c840701ba10e4958939a82f30b9402b411182220b74090411180ae03642cd804b08ce29542a980dd10fd036602b8d792779034e1118f8a80af05e421680d90242095428a853b0d02015c29180d305860fa40f3853d086e0cb43bc833b0b8a465c251855901d6061c2cc8c7304fa1f4408840d38b7203ec06941e78a2a036429d825510ca190c161853d0ef2128c0f58473050249a42cc816118e6079c7cb41eb906e166c1b741e78896218c1ad4111875a11ca06cc04b0872048406c82dd048601c40888c5b1102079c28a84a30b324a4c3bc8555058614f20f3c179085903660bc804b024201c40e885a70222148c0f3843900960e34a1980d90931079e291804b02f2079c29181790096048403881d10b4e10e428a943f05861552088c11102f349fc090411182420e3c0258111077610e2088c38f05c6012c0bc931301ba07ac21c8c730f12145423985b5065a04420f5c38f079601c412a8c73110210b428a8599252607042ff855482f30e3c0258643056a10e433a86610c860bdc12182e3215a444c43c80dd061e066c1348825012a14ac8d78259058a07ac2ae80cf02f2081a15ac25518e6218c28a82b508e50e3e02585ea863b16e425e410981a204220bcc67502f104b63a685750c6a18dc2fa85ed063903a697b94490c6d034e3588f228087034c0748043007e04b21c6c569286615820d9c1ad0366010c9b1438b892e1d1426543898b02151c1d7438586b20ebc2bd436b86160b9c1278ddc86b3160c00a858482a7508c0a9863685830b04202431b863600542c142e18446122a0b3c1c302ce4872169c53b1272148a126c24d049e0cdc7f7424d9fae0adc7ed422589ba2ad427b41dd981a248a0dbc24d044904e608083bf126e03241de8101249a34740f981391036361c0b88605094104e609c824f202904e60f98173077a04e408684a0827335ec080924d1a3a1812080c10106b2093c173904a8203421482f82bd20f1039e0db9222819f18c40fb84fe81430284067907d057a422a067c325059641ca050d06520960ba482a40158142005481440a1814213240ee80a18ad6033c00a850f0a22039c61d83490142032420285d907ed039e812804b22c616b2067c56b0ade179c00a8511204e04041b582e10e66144c00a8f610ad613fc28785110ae215bc169826f0272039c25b82df03e2168422e82bf019d0b4e287856b07f645842d680c9187504061708513002a15c46898dd105a6467c78c81011d9e06b417d84b1000a21ac21083fb152a1caa1b5c0150a1e4092170c56b0ade0dac26485110a1e0b821b5c50f0a2215ac2b781dd05c31d3c3ab82e12811077600a85110ae2403c810834d0592077480c4369875207660ec89fe869b403c810834f1ba10b4e807901905a63742095c12b0b0d0ce61b5941c80b7016c19c4335866a41446ef830320890cd619a834f05a641ba19acdeb059237ca119c3bf0665005628785110ad615c4119834d14d6005427f824f07460af41c5833503ba13fa00ac015046615ac2b8834d14d614442b78385071a0da4064838886d303241b4438d8a26143c40d8c3b06aa0cb458e436989fe0da41ef43858ae208cc2b584ff002a0e140d484c9071d0e1600a82330ad615c41a68a6b09fe144c28781ad019213241c283d6802b08cc2b584ff0a2200540eec8f9249900562b8856f0ad61444287851304660f9400a84ff03ba0e34264839e871b13fc18583d9000a06241c68f711d2e34e42d5820504020e747d383bf0c0a21aa0eec5710ade15ac288850f04660d3453583e506160774062881a83bb15c44a482330ad60d3453584ff000a143c0628d0103b90f966f483df89fe13246f08305065a23e45eb43d99fbe13247ec43d7a09641b417384c920bd0e2e83c84c921010da6175830b071e1324823434d8a1e15ac11985f909fd0cd612783291c1213246fe42338a1e458c2b880d50ade29b42b880d50a7a0da41a6857101aa144c2878511066a0e2c4ff80d5065a0f5c1198227166e1eac47c80bd012a074c05980ca87af401c2648ff887170cd41a6851d18750cd61a6857101aa144c28885a30c323d2c1969433066a23e47ef91791fb10da61a6857101aa144c28785110ad6047c1b485af05be07c4a198ef109d10da62a980dd01c609bc274434d8ae203541b4834d009615a21a6c11f06990da62879162869b09542b880d50a26143c288856f06d217e453780451eae27fc264834d02e20cb453643698a1e17e42b880d50a2614442b7861906d208cc4ff8c3b01920e2a1b4ca55174201147ab832d15ee13240b8838d019237f21a6c4c901920da203cc079057a0d321e4c08d07920ef21eac3d707aa0ca41928dd487af403c6e8833d20450f566e682bb20250f2687b85910ef90e7e6ed9017065240a21cecdff210e0ca483042ed85da32b43bc89f4870f116c1c343938e8243aa1c7c38f057a0bac6f4438f9be20ca4827438b87164092051c9fb014629421c6c3290616417a1c5cdd706524052122c5070a1a415205cc0b90d6504361eb824502190e261c4906321120ca470143898712416c1858de88713093c1a78df8870b0e9c72543799d063a041278e8486d30da47ec8fed065237221bbc4c30241) (q (ReplayFast.packedGroup 6 0x40248c7100ee0204090801d09fe012c038880503a2022e30f806f1e95020600e801501060e1203bc0010092007402580770e9e179c17f8081002a020c779835911ae022a040c01d009201dc2f3804b0e9e00042c181e1070202041c19439016e31e420240b7895e1aa44ea842b016e44e203bc077024101260908049000231c407780d70c862c0206bc25501de444c06e81b0814f0f840db85a481170a4402ec24924810126367805d0ac6000400a8049243a048417b829102220924011807f018e032461b404980021b643678c710daa017c024853b003a13fc0258371011610e425185a303a61eaa045d1a11dd5012600e84ff00960f842ad84b30b4618fc024405d82421bdc02e808b0db21b546778ced000201cc053921d052a25f407580d6814f000400e84ff00be0dc4781405f80be4414202408b9fa6017600e84ff08e608c42514057803a13fc30f8121000231c4025805700ba3d9c239850f12021744118859326ba167202ec01d1b1e13fa02bc01d09fe000463880570b36186402e818b1f29015e00e84ff0c3e012c2398231031616747cd82f90a1e17ec480899304cd010e79286d91e35000e07d8356800304840218001003a012c00184a305be436c18b80a7018a0c8a001c04b0872007427f85a30f56025463340018002000c03b86cf04aa015c47d852300860a4407185530b36022c0cf92a6811706b409a823d01c612441424077803a075a001c0010086000c0ca8739063a16e407d89ad1e0236d40c884730e721dd40d9862080070004021801d09fe095403b86d90d9e022c02b81350005022e12a80d9011604d402bc1ad00ae11ca06cc599003a09546398881262a11cc27f822b297203742a9859b0b42047429e81db014a481a045c49105a501de00e808a80870be417b831118a209540218599003a13fc03b8352808731440218077826a06b4239404389223144239931505a5000600e800105f20c4412a810b035a04d4021931503f9010e00e84ff00070d4c2cc4001821e007427f804b08e600540d6807701b25374000814305ba052461f88fb25e20ddc48291fd053a1c7402181c907320f4484f80c500060df41de94b90376184c33740438b36164c0138f58800301dc087847301b2537400a80e905be0004275850109c60a1c2cd8027235d000607482df062a01dc00e810f08e606b406c94dd000200541478295070a2af415c8043022903a603b810f08e606b406c94dd002a00749b181b301d20c54083828f052a0e1455e8115826647f438e810306fa427a083ca93112903a618982372282225206cc01d00961d3c0eb4077803a012c03b874f01170c5416e81fc80ef007427f8371071e043c23981ad0002005400e804b02860b740a4831500ee022c2d683b101f63c0ca9780e9033a041a045c04b003a022c07d84af06360ec42ea8fcb0c8e03a2045c04b1e0654bc78e80e91202041a03bc2dd021e11cc0d68143026a005400e84ff094623c42d18599004e154c06e81e500ee0364a76808a821f0074025818918a2015c188874f0a264b1c12584af021e16e407d8214821f00740f08295112a5122077c01d03f903a600e84ff00961844113858a81b301c42b2832108ba16e400680fb1e7101de00e804b0bf6264c08a405d809611c400e84ff0b42168c234926f0911015e3298ac68043007402593e4803b048493f80570e9a0364010863501d2015c3a68021003a043c03b805d01af0954069d4410a45017602b874d004218d409680d900ba03ac06b92bf021e18cc29d859902c2034c0778afd09ea0fbc226865913a60ffa077c523025a166408780570e9a008431a856701b2055c1b684a281a704b42cc805701de034c251410f81b211ca074c0ef05ba26b4158866d05e1017606c847301d2017401080570e9a18d42b380570e9a036429d89670986055c251836d0a4503a6096859880bb04b42cc80570e9a008431a812d01b209d495f80fb0b7a2b44239402180ae05e4074874d01b2008407782dd135a0ac402e85670c4a091c0b2405d81b2015c0c3810e8043015c3a6812d01b203a4982847303420b7c18a82b300ba008431b41a181b203a4239812d260a086c13240e980ae05e43a6812d01b20bdc4b38467098606d40f381a1112a088407484a3040e15cc369823b03f1081e06c826508e507e6a5c80d903f2038c0378eb883f304b406c82e103f1079e17b8467036a1a6c3a684c312ce428496892a1051a004400480130196040c13b80a8836b0aa41b083cd052105e602b874d040e18940bc84f903ce061c36e4179840e163c02b874d009605e407789ad0bae4e9428b866a82f3081c06c8179267a06d2010c02128864e720bcc057040e13d4312874d2942095416d8491040e166c0bc420780ae1d3406c8637040e086c16f86db05660c5210dc0d9254e06d2103c0570e9a18dc2b3835e83cf036410d9579036b04b406c84730946148c1b68598825b036417e828082231a44a3e40d9933a048402b812d0222095406c857506f60b743a4874d135a22b431a89450562176c4b086dd04da1a6406e939b0f222204216853b0e3215520c3c96100ad04b6088825501b2166c02b857502421d3416d8491025a1b740bcc6430dfa21e4187942f0a4504b602b812d00ae095424885750e9a12d48c0813505a5044606c859b0096) (ReplayFast.packedGroup 6 0xaec82c404b94961684528404390ce0a8a015c4c9000100862248000803b115c000400392ae0006025843900060b0c00040038056007427f85230c9214f2000c0010056007427f804b087210b42aa85231b6614ec4ce852100e2047412b88808003000c0008021028e0482010c02b071d0006015838f0002007427f81950b7203ec09080210e72015a015c12100860174015800300020074025804f0986090c17b926b100a1d3c36886cb192a49ec6068116809f01740158255009e017c60890d700dd017e01582550006013c1b7817f00bd013e027801d09fe168429e404380ba00ac001806704aa31cc440806f00d6013c021800305c60074025824313aa054432a861680df007408e84fe80d700ac99f805e80cf010c00182e30002050c65d925f00fd017e00e84ff0b3211cc63a853a80bb007427f80c10005015e79e861b1e31013e090802b0006007427f804b08720304639888105860472021c1c1000500ae120800280431ce40ca831c8007007427f80030096128c2d184388007008400e804b00561d3c001812102ea07f2015c02b0006010c024c0c902d9010e02580428057000c025802b0087319c04a87ab087100ae00e800300560be4025804309fe175425182dd019216c4223804902f608c47e540498002007427f81f70c02009c1ba808300f62acc10981af0142052c1a589bd08c9010e025813b01c6154c21c402b933a1482010c0030002007402586030516175406740038b32000c2518001003a13fc0258227004200ac9d18586805700840c4801d09fe128c11381210006000447881b90132145429e806f0a960824161821e8043000c28a84a30042095400e84ff0a5a06e2010c01d09fe128c1138001009616b42ea817b1ffe0abc0418021152e15a2010c01d09fe128c000875b11e1000e090859902fa128c16b801d09fe012c21c842d0b46124447883730aa604d429d80dd01c6066c29140018042000400181a7003a13fc02584390a4650bc07187990aa621ec2cd85a30b9a49bc25140218242000c010825508a607ac04a892c804300ac01080dd003a13fc12a85530b46128a010c0010006069c01082dd01ee06a429b801d036209bc081844b24e900ae0008003034e008416e80f7035216e401581ed1e06000400181a9003a13fc02586130c3217dc48080b48057012c06e80490002000c0d3802105ba03dc06e85b904a206a41358b01005615e436c886b0cc636c41818042805700842dc8001034a3c84015804f1e361af4791404f803a012c2c3812b0aa500ae00e80010a6e00341be80210b72000c0d381a9031236c4777850b005604fc3d091ad222a01d462e804f1e4d00860008003034e012c010824302420b740cd826b01ba0126321911308710086090838f009610e4001852301c603bc36786d50db200040d3801d09fe154c18985a30b42133c251853d18862382001c0010a6e00740908021000601c40c190e90092004c0fe853721d24b4402b404989861b3c36b4003804204840008537131a4afc6b28409030a0be4004806b00923df402f805d135a1b6436784310b72000c3338f1d03aa128a02fc01d0096143c26985d080bb000429b818500d626340108121003a004c0fe80578db2040a024c0010a6e06140048d65257e048402582df00ce45fc5fe944d014a09ea010c001003a012c010874f00924afc98f8057000214dc024818500d610244c6801d009600843a79231041e13fc2398aff0b5a4a040a284350c320d5a02bc0010a6e01246b292bf02420074025911f041e4b2c15c82ab04d617aa024c01d00960004107812109fe01c40f081d10116000429b812100e243a400e804b00421d3c17d9231041e0b7c0f882b90092098c1494049803a0484000804b00e20084105874e8043000429b801d2462007427f8fd3207e1864814400d8b0600542bd40018242008400080c7062e0b7c024800d0192007427f805703e607bc15983150e721b6436a818f00be16641b8818080af008400082df00920034039801d09fe056c02b82b9056626b436a825504da03741b8929080af000449b8021018e0c5c16f80c903ea017418a82fb00ad0176010800101920b7c0fa8937018e0c5c006873900af063c1e74049801a0004064802102420b7c7c382f70d9e487488c815b03dd00360108001019230ec063800d003a1912006c00d000206ac00a802100e6007427f8049019209541b8845301a501260b3812105be24fa006c0010106005400e857b0a62029c00a801d0002020c2bd853109ca0d6403e845d001a0124040805d04fd012600e84ff0b7203ec04840218002007427f804b009201dc0108015010615ec1ac84e50a6214d42fd8057014e01f42dc80fb08ba003479c860d1e75029e00e804b0e9e04840638339078a166202bc01d09fe012c02b807d0e9e401c805860b1fe901f600e8ae111ae179a02bc0fb08ba029a010c07700020124638801d0096160c010838100fa0e0c06c80fb220a015c7a580b701ae1d3c17d84af28764b1a06cc0010092008403b8c7101b23dbc00e804b0b5a03a477e8ef5031605ea074c01d06e213fa06cc001009200742c183830702008403b8c7109fe012c7a580d70e9e03642d683711e1d036605b82fb003a30e4963851119bd035e7ef8f91200e3fd40b48fea816f00742f38fd280ef)))) (q (q (ReplayFast.packedGroup 6 0x67429a8105011a003c0ce8535001a032c1a58157002602840688297014a4a04035c90101a500de007808d006e067201cc03902fd00de29a8036807300e4035819a807300e4035c06b00df003c0804039807200ec15b824f005a05ec69f8d3d00c602140c480c91c8e021c29480e720cd00e615b824f20260b9c127800f005a057c05580390a6a14c4299817d043a4134100861301ed00e60078037880a054493a813e805b003c0168037007201bc12782b705ce3ea40808fa280df003c01c8fa5066e0b247db81011f5d00e601c8fa5069e36f201cc24f061636ea01bc00f006e00e415b824f001e01bc8098537035250ec2bf406f807601bc80940398072066c00780ce8073003c01bc08d01da0672016c00f007202c47da886b0a8603a42a1886b001e041446e886b1ae235cc01b8f31084e00b40648f611fda420c0cc90510a1a080c26a8897103601c408340379ec23fb4841819920a2143401b8051019213f4101914d010e1e6c3c080ae816302c4192902b001e00e4058832901e2040629a8105249903f628681d3034d03c6007808d1b7e03b607e810510d502c601c800f1f4e21ac2a180b101d3041404640b18a8621ac7ec800f11ba3dc4058905d0c3603a487e80c902da391453588cb10360814038819120c245048c240e99fb2417430d88dd1ee207ec46587de8163003c0824039801e05ec0ce817d01d203b47d391250a6e06a40378f710afe2a4402e803918760ef4080881b06aa02c457b88b1065503b6074819d02f6003c15e80cf1f6103a60ce817b001e3ed4067c537035201bc2bf803b287502c672b8e45057a393a056c0ad01da21ca056c1270ebe1e0c056405b80aa080465380b101e21e143ff805a80df01841e9400f801e03240c280ce801f060c074806f001e067a067c0e902960672007c00f0182033c3159160801f55e408780c9033a031443580a70186458c069800f000220fa0c1c18301d10616074819f01a1060e068819c80a7080404380530c0e060c7b081d30b561e9482a862520ad060e1008c71035600f40e691ab04723ca41fc87c0830306041928fd881d305ec046806301d2032404d8005023a01c40738630823b029c0508076820f426c8318325211103a6024808c81a314d40c18107021603a40c280710c52144400283e9018202841a384e10046198431c842f11ea034404d942b0bc1041e0c180a10a6a219c9268949014e03bc083811d002200245e6862901520f4492c917b02a214448f1801329e21daa0c1c0a10a6a00340828867249a252405380110012032c03b80a900e249d41ff82c124b20d244218b9c820b042c93a80e881ef0c1407b8b4481ff225408140b9855a0afc2f181f12aed020611f800c80d301cc62282bb0c79019e085886b00be01741a5922310ce034c29f806703ee087439183c50209013e05080ef000a042c02780ff00be028403483c10f4e0d2c96480670e09013e02280cb2aee017c0158217004203fc435834b24460f4429f89b700ce0e6c0278723083e07dc05480b9112a094a03ecfd71fb60ba47ea407180fa060c287862b00e2480c2e980450b9d01f603e8063010206842cd802700e201d4015800507d2061442281ad06fe516203ec07d00560232040c07d005602340d086ff00e201d4015859b000a018c1a5922317ee02042738027035a031c92c41ad890a21140a8839b0395068603e802b0342136c046806301d20d2a0d3c3a5112d069610190831fda3a941dc8fb4834301f403a802b0342189c04680c724b20ffa0d0c07d005602340c8c063018e019c1a58191008a174c2768c008323173c9058be280fb01c429a850f0c5649d4006807d0b9e09ec2c880e90975060e015817b832205ea0bec18302f9067e03783bd076e18ac23a80768297031c0a5419d866a0dac19a819d1bc20af46f6419d866a0bac1949046832b186c30c90988323065415b8190832b0654173824f209106560ca90528337403c81183372041065e0de8f28832b0b24838419182f60c0419b9044830f263c505418587d205420bfc34d02fe0ca41b1417f9b9a0c2c808406b82fe0614173806a830b403c16490188307060c173824f1fa9060e7f082c91fad06061268ff682ff406c81082bd202105f67f18fed057a3f620bdc17b20a2411c174905c82f705ec83782cb210505ee15e832520ed05e67b082bd1eed00061c5800082eb0f240004169a1ea00020b3cf570001039e073800082cb0e4c0004161870e00020abc477000105560aa800082a33994000414b84f200020a4c6090001051e0cb8000828b100c000413f84b60002016c02d000104ee44f800082670fc4000412d88320002095c557000104860f18000823f1cdc000411d9132000208ac94b0001044618f8000821f20bc000410b8a3e000201ac0350001041e327800081ef23fc00040efa3ca0002075cc9f000103a647c800081b31da400040d79eaa0002069cc8d0001033e60280008187322c00040c1894e000205bc455000102d62278000814f12a400040a189260002048c73b0001022e255800081031d2c000407d8e82000203bc4cb000101d6263800080e31304000406f892a0002035c24f2019019e1b384cc80bf12fc000405d823e000202bc001092a443c061886c809f013c02b8df7064a381202bc33d0652423a027d0691bce) (ReplayFast.packedGroup 6 0x1148f08019803200fe0ac804c803300fc00c80a88007014400191e102c90146001801d001e15cc108800323c200740078579207e1b5403a804f00a20e040638e0a80a30074007857902c22bfc7be83c705b1013e4f889e70ef2276a025ca550f56008e0258a548007008c050801d001e15e41ff92990005008e00e800f0a6215b423d83ed07d6008c0e18043009e03144cb8088809f032c1e38160808703240638306807b02a4abb8c7a80770244045811480630e8408c4025826205a2010c67301ba035a005d16302da0a7c062806a800f001c015800a8023030405a8076800f00ac00382bd064a41fa005c12b01a24242004c02b0545001e095904f05d241aa002c00702da001c0509161001202dc00e80c50056008402f80070016030c033806d000a03242cd83b3004e0ccc622863d00d20c946f4400b8b060b4405d91d5031e458a004c007018a017c8c84007816e00c4064800b000e0af471b80b70056013c0058031004208ec06380ab002200f41ca800701620af400480251e0a39ac0288efb0a5e062c7384025805602dc02780310016008405580110012009401d803d072a001c06380b100860af47444043816e0af40928021010e010c037805b1d7e014616888568087021c02c80cd0ebe1e0c0574007804200c4008803d072a049401d8025016e00ac02780ab0192031c11d800b008601c400383250a1a3a847288f2f074a021c02880cd03be0cba003c12500fa41247938e931c82014406683e3010e001a021c021006202dc015804f01564034010800b016e00c411d80c9009e00ac05580430062004401e80b70056013c01080ab019208ec00e83891876143c0e7804d821a27fa021cf17008638e2008c0b70056013c01880210156031c005801d002202c4494805480870e941864011806202dc04280610056013c01080ab0192031c11d800b003a0044021804d00ab09742c0404d80aa41fc15e807d1f523cac723804d1d31015619282e9209d010e2df8c58802302dc015804f003a010c00884df0cea054a008c0b7003a00ac02780430062021403080210156002c02a850f002201f415e83251fc900460108031016e0074015804f001602140308055268e0e54021850f002202ac063805d086e01e404789e680f3066403c408f80e6028424787b301c2101c06e92b280ab02ac06480c7047618dc7be8395008e015404781d512c627fa047ce49057a394a02ac1d300a627fc1d280971f563cb4825805b1d35011e02380a500a70e9c0ec40479c5a0af4717404380861ad418c40438c6a12e43194031816e00ac1cf400b8056013c00580b70042007402f83d50062010c4a48535233e219c0658581002202a4287851309e618cc05c82331889010e015800b006702dc1514031804202dc0048042801702dc010804f005602ac06480c70476002c018808523d6009401e8395024a00cc24f8173048a27fc10c80e302821e6c72e8099008e3a7c02c8e6c808f025c0cb83a9012e06f479a4033803a023c05b90230066143c9444033816e00c40428021009e00ac05580c9018e08ec04780cf104200cc753907100aa034c7f74033803a02dc287858118a64e92018c04f0056007401080b700c200cc05580c9018e18dc31985310b02144c61d839502e627fc72d80291c863a547d280310316014a014c04706d2393470680291c51011e8398ea900523ee2019c061008e02dc010804f005602ac06480c70476023c06a8fef1e123a0c7188fd71f1a3f843128087006614bc13080ac81ab023c05b80210476031c064804f005602ac023806106ca034e7998ea71cb2414c8388fb70a5e021c10080330159033e06480c728863f141ca8e3b1d16403c80c813d1f2902ae03180aa811f013c01580b70042023c067808500c604ac068c2cb20e9033e00480ab05a9023e2a280b707a9013e015801d016e013c2c183512121013e00e80b70b0600ac06780d1009e0cfc11a9002809f013c04780ce81a3279c06a89ec819f017405b80cf01aa292a067c05d14a1013e00e80b70b0600ac02780c70162018c03340c38c6e18d42cd8027025d02c605882bd064a4072058d01305d24032047c08f150d02ae92692230c6902967f382bd1fb9026609280df0132025c3b187a1028101c603882e9064a3b62038cee1057a3b72037cec3057a3b12026c08700b500e602e8a5514a650cc512403785de0132016c6290239003e01b802d001e05fc06480c71c1e0de474b8ea5074a05b453586191d6201c47574037806e0d34117806f006e00b40ce80c71d3e0b2474a4037845e00b4007824f061600dc0ce8dab0a6a04144a4403785ce093c117802d001e031c0808e92805b00e40168107005a029401c8181001e00dc03a910f00e206540674037819200da016c02d006e003c058818d007203240b68071103605c40f989fe805b003c058800d006e00b4926813b014a00e405580eb0186032413d881b027210cc53540cf903629aa016c037001e02c40c68039005a05f40678f71208e062c2978e710fbd033e0be8037001e02c40c680a5007200b415e8179031603f428440b181560b1a052c0ab01620b1c05880391fda41440078037005a06347b080cf014a41ba067c0b100de00da058c02d00723fb401b815f0156420c0c980c90349029627e8028806f02ac01b800f011a)) (q (ReplayFast.packedGroup 6 0x2e00180b7001200140228007000229b4542898f140d002600180b700ba001400680090ea200d2004c00f000602dc00280070002002c1088011182221ec3b989750012013a008c0010029002e0078003016e00140068007014200040088a6f151e004c24782ef1466205442680dd012a07041a280f5001500460078003016e003400380a10002004453883ab175e28a400489e712ea08d43f183db026e09cc04a814f03820d141c840118006221c2f2887b01c61dcc4ba88110dd6004400c8a230d3e277a00cc009064e2782008c00913b9003e00180b7000a0034003800114d62a1c5448779175e2814517800f001227b401b83db0b36025400891111435004611480f8801f000c05b80051512001c050805d0ea22a140088c0314e9003600382cd000602dc00280a10002047c0068a6b150e2a143bc9433140a28bc98f8ca5041900360038001001a003c00aca6f131e2822007c003016e0014000800d0422001c2488c110f5621ec04a877312ea1bac0278083019602f400082ed1afa27d2006c003016e028408f8007059a00040068a6d14de50cc514931f195a0832006c003016e001400382cd0002123c00680dd02361e443cc87e310f64c7c5f782a4801b000c05b80050142047c00382cd00020034545801314664c7c0a68a1f0612213411687e7012a1ec41388135028627c42a5800e8027123c20a9491017e053411a868f13e1003600180b7000a001c2d088870f56154c43d809501c61dcc4ba88110dd600344ef8a230d1e2832006c00104e24c7c0a189dc800f000c05b80050142000402e8a4b14a2001c52a80230096221c2a98779012a21d406e80e313f61ebc5128271026a050c4f1800d023e4c7c5298a110a9608ac007c1a300e652e2006c003016e0014003805d0002008c52a855301c62894025809501ba292c3bc89fb01ea028407781c1068a1d44005c01f07da30b2003c05d000602dc0028a510002292c02280d913f6028ca808a97004e1e3c508887d02ae02f45298007149a30f41f4833b27fe0e6c0e2810902a1001e02e800114962a5c50880bd14ae4becabd881f0542176c0b1821d046205bc4f14001800e458c00180b70226171c91c800101921bfc24040078092000c05b800b0119000e007802b000300d41cf80c7073e00040858063001e007405580668003003c00e839f0216001c00180c7031206ac06480b3001a0004040400da09e41d47f58ea301fa3952004c01d001e020c2bc808c8003003c19880090662015c0068001000f001c007400d86624822002c14900ba001452a8019149631fc002805d001a2934007803b14ae00541798a3705ea28440df809f118a04440858039025242dc0798176801b01740028a550032292c246800f0076295c00a82f3146e0bd4508800d003628941ae877913f60b8c28d80128037192c3f692bb0bf9006602e800512b6295200ac05d000a29544ad805d000a0054526801910f20c3c02e800514962954007811102160fa401c95012736209428d80dd028a198400d80250c56189c12f8c97068100961f481450cc2003c28d83b5192e2c3a00dc0950a56017452580c1001e166c1d393b3247a44440ff89e31422077412c94c7232e1aac51b401980ba00145258015149a003c52a800d219642b46088823144a190c2cd89fb0216035c072801b0192031400c808880370394171834513ad005602e800514aa1b9c007803b14ae003425292fb11021e44853849105b6304441280a104e61cd41f3862314950016006801b002a0bbc00782cd038e0c2453c87e107d221f4002886905de315c389401b859e0054177800f06121f8c3c887212736190c06e813280330d0c96d8116802b003c01d8a8f001e00ec006811107ba28d44ad8a710ef2282c17180150fc61b0442c879d1442050c4f98121045229ec21e8fec802b003c01d811107ba28d44ad8a710ef2282c28d82e3059e49841848a4719560eec009c01b037e027404f88c500810036088800d02922a2a006c111001e00ec02e8a530d7e2a344ad8a6d001a129453b800502420a648fb888124ed003605082cf06120f6c0188036800b05540f480b5059a0bbc18487e30f22031c06280a102160014abc8a6f024603749c34005941232440ba8a6e800700140074001803200b405b8629002a0004433924d00261882000c015005a001405b8629000209ec019815b0352032406380b303e6000c017800d20b600a47fa4015803200b4a978015004900be0b981d5008d00960168005016e18a4019886b078e219c98a8cbc802b14c400280150536017c03d81ab0192031c03f809b0506234413780930cc216542af4019800209ec314802d016e467c151920f0192031c05981f30006003472e836920b500360298e4b057a3952001d09521020af48364001800614c410b804523c20034314802502ce43cc15482a705560ab401f8289005e051c0b58595001e000409f91e30aee0e5c0da80fb0032040c06d8042807f0034314810a807b29c40c38a88801b01140068c71007d0036001803d0a6204b4006403d808a4784a0585310006003402280b7007a056c289820f254e05740d980fe807f01148f080c9007d00f62988003001a02dc026803d010650f201ec04502062254028803d0195014610b86ed078603140328c9301360fb40538484809b) (q (ReplayFast.packedGroup 2 0xc05b8009008a001c0028001001a005c3f1879100162704535400b8002000c05b800d000e002c00b87e110fa0bbc16681c7001e299c457833b0cf2071438980c718ad003e004800d000e002c00b87e30f220bbc16681c7008a263c20a8123140200844fb400d800602dc00480d9008a001c00280010079) (ReplayFast.packedGroup 0 0xc05b800902ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35131 : (runProg 6 (evenMask 217) (s35131,get4 s35131 0) p35131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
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
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7674 u88 88),(R u1 Z3 1)⟩,⟨Z1154,(R (R Z5216 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z5986 u28 28) u92 92),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u103 Z2832 103),Z6867,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z180 72),Z3882,(R Z7790 u64 64),(R u72 Z180 72)⟩,⟨(R Z1385 u28 28),(R (R Z5305 u15 15) u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3006,(R (R Z7108 u88 88) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u12 Z567 12),Z4312,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),Z5468,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z6474 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3198,(R Z7331 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z984,Z4555,Z984,Z984⟩,⟨Z1854,Z5649,Z1854,Z1854⟩,⟨Z2678,(R Z6622 u104 104),Z2678,Z2678⟩,⟨Z3382,Z7547,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R (R (R Z7705 u28 28) u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),(R (R Z5234 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,(R Z6028 u64 64),Z2223,Z2223⟩,⟨(R Z2864 u64 64),Z6952,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4206 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1474 29),Z5330,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,Z7139,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4358,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6518 u28 28) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3246,(R (R Z7350 u28 28) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R Z1013 u28 28),Z4616,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1934,Z5722,Z1934,Z1934⟩,⟨Z2748,Z6680,Z2748,Z2748⟩,⟨Z3495,(R (R (R Z7587 u28 28) u64 64) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R (R (R Z7729 u28 28) u64 64) u92 92),(R u65 Z67 65)⟩,⟨Z1278,(R (R Z5254 u15 15) u79 79),Z1278,Z1278⟩,⟨(R u12 Z2260 12),Z6066,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2942,(R Z6992 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4234 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2471 80),Z6384,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3066,(R (R (R Z7227 u28 28) u88 88) u92 92),Z3066,Z3066⟩⟩,⟨⟨Z908,Z4410,Z908,Z908⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R Z6550 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3302,(R Z7489 u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u93 Z1076 93),Z4702,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),Z5804,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,(R (R (R Z6818 u28 28) u88 88) u92 92),Z2774,Z2774⟩,⟨Z3545,(R (R (R (R Z7633 u28 28) u88 88) u92 92) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7750 u98 98),(R u65 Z117 65)⟩,⟨Z1342,(R (R Z5274 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z6120,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),(R Z7030 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4258,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1530 93),Z5422,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3102 u92 92),Z7259,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z941,Z4479,Z941,Z941⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨Z2662,Z6582,Z2662,Z2662⟩,⟨Z3320,(R (R (R Z7514 u28 28) u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z1120,(R (R Z5196 u15 15) u79 79),Z1120,Z1120⟩,⟨(R (R Z2053 u8 8) u39 39),Z5863,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2802,(R Z6841 u98 98),Z2802,Z2802⟩,⟨Z3614,(R (R Z7652 u88 88) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7683 u88 88),(R u65 Z19 65)⟩,⟨Z1161,(R (R Z5220 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5994,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2841,(R Z6877 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R (R Z7802 u64 64) u104 104),(R u1 Z200 1)⟩,⟨Z1403,(R (R Z5309 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u45 Z2332 45),(R (R Z6192 u28 28) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3016,(R (R (R Z7118 u28 28) u92 92) u98 98),Z3016,Z3016⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4320,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5476,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3207,(R (R Z7335 u88 88) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z989,Z4582,Z989,Z989⟩,⟨(R (R Z1867 u98 98) u104 104),Z5657,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2682 49),Z6638,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3433,(R Z7556 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R (R (R Z7711 u28 28) u64 64) u92 92) u104 104),(R u1 Z37 1)⟩,⟨Z1206,(R (R Z5238 u15 15) u79 79),Z1206,Z1206⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨Z2871,(R Z6963 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4211 u15 15) u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1485 93),Z5353,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6354 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3044,(R Z7147 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4366,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1734 u42 42),Z5517,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2588 49),(R (R Z6526 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3261,(R (R Z7354 u98 98) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z1025,Z4678,Z1025,Z1025⟩,⟨Z1943,Z5745,Z1943,Z1943⟩,⟨Z2754,(R Z6723 u104 104),Z2754,Z2754⟩,⟨Z3501,(R Z7591 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R Z7735 u98 98),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2269 106),Z6078,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2957,(R Z6996 u98 98),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4239 u15 15) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1501 29),Z5387,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2480 80),(R Z6402 u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7235 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z923,Z4426,Z923,Z923⟩,⟨(R u103 Z1810 103),Z5576,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2645,(R Z6558 u98 98),Z2645,Z2645⟩,⟨Z3306,Z7495,Z3306,Z3306⟩⟩,⟨⟨(R u93 Z1088 93),Z4714,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2023 103),Z5809,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2778,(R Z6822 u88 88),Z2778,Z2778⟩,⟨Z3564,(R (R (R Z7637 u28 28) u88 88) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R Z7757 u98 98),(R u65 Z127 65)⟩,⟨(R Z1354 u92 92),(R (R Z5280 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z6128 u28 28) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2986 106),(R Z7056 u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4273,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6442,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7282 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z959,Z4502,Z959,Z959⟩,⟨Z1832,Z5615,Z1832,Z1832⟩,⟨Z2666,Z6590,Z2666,Z2666⟩,⟨Z3328,(R (R Z7519 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z1131,(R (R Z5202 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5868,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2817,(R (R Z6847 u64 64) u98 98),Z2817,Z2817⟩,⟨Z3618,(R Z7658 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R (R (R Z7690 u28 28) u92 92) u98 98),(R u65 Z24 65)⟩,⟨Z1172,(R (R Z5224 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2199,Z6002,Z2199,Z2199⟩,⟨Z2847,(R Z6905 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4194 u15 15) u79 79),(R (R Z7807 u64 64) u104 104),(R u65 Z233 65)⟩,⟨(R Z1408 u92 92),Z5313,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6210,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3029,(R (R (R Z7127 u28 28) u64 64) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4332,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u80 Z1642 80),Z5495,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2550 113),(R (R Z6500 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),(R Z7339 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z995,Z4600,Z995,Z995⟩,⟨(R u45 Z1879 45),Z5694,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z6656,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3452,(R (R Z7577 u64 64) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R (R (R Z7717 u28 28) u64 64) u92 92),(R u1 Z41 1)⟩,⟨Z1214,(R (R Z5244 u15 15) u79 79),Z1214,Z1214⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6974 u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4216 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),Z5360,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6362 u98 98),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3048,(R Z7157 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z6534 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3293,(R Z7370 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R Z1039 u92 92),Z4684,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1949,Z5776,Z1949,Z1949⟩,⟨Z2763,(R (R Z6768 u28 28) u92 92),Z2763,Z2763⟩,⟨Z3512,Z7598,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R (R Z7741 u98 98) u104 104),(R u1 Z99 1)⟩,⟨Z1307,(R (R Z5264 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2274,Z6086,Z2274,Z2274⟩,⟨(R Z2969 u42 42),Z7003,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4244 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z5405,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z6410 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3084,(R (R Z7241 u28 28) u92 92),Z3084,Z3084⟩⟩,⟨⟨Z927,Z4446,Z927,Z927⟩,⟨Z1820,Z5583,Z1820,Z1820⟩,⟨Z2649,(R (R Z6567 u64 64) u98 98),Z2649,Z2649⟩,⟨Z3312,(R Z7505 u88 88),Z3312,Z3312⟩⟩,⟨⟨Z1101,Z4722,Z1101,Z1101⟩,⟨(R (R u103 Z2027 103) u104 104),Z5815,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2782,(R (R (R Z6831 u28 28) u92 92) u104 104),Z2782,Z2782⟩,⟨Z3574,(R (R (R Z7641 u28 28) u88 88) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R Z7770 u104 104),Z139⟩,⟨Z1358,(R (R Z5284 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z6138 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z7082,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z522 12),Z4280,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5442,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7310 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z968,Z4515,Z968,Z968⟩,⟨Z1836,Z5621,Z1836,Z1836⟩,⟨Z2670,(R Z6602 u104 104),Z2670,Z2670⟩,⟨Z3337,(R Z7524 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5206 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),Z5954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2821 103),(R Z6855 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3633,(R (R Z7662 u88 88) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R (R (R Z7697 u28 28) u92 92) u104 104),(R u65 Z28 65)⟩,⟨(R Z1195 u88 88),(R (R Z5230 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,Z6012,Z2212,Z2212⟩,⟨Z2856,(R Z6947 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4199 u15 15) u79 79),Z7818,(R u14 Z267 14)⟩,⟨Z1412,Z5321,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6252 u28 28) u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3033,(R Z7131 u98 98),Z3033,Z3033⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4350,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6510 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3237,(R (R (R Z7345 u28 28) u92 92) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z1002,Z4607,Z1002,Z1002⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5702,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z6668,Z2731,Z2731⟩,⟨Z3458,(R (R Z7582 u28 28) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R (R Z7723 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R Z1224 u8 8),(R (R Z5248 u15 15) u79 79),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u12 Z2249 12),(R (R Z6058 u28 28) u92 92),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2921 113),(R (R Z6983 u28 28) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4220 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1493 93),Z5377,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6374,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3052,(R (R Z7204 u28 28) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z897,Z4388,Z897,Z897⟩,⟨(R Z1791 u39 39),Z5538,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6542 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3297,Z7378,Z3297,Z3297⟩⟩,⟨⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1974 u104 104),Z5784,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2770,(R (R Z6807 u28 28) u92 92),Z2770,Z2770⟩,⟨Z3528,(R Z7607 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R (R Z7746 u98 98) u104 104),(R u1 Z103 1)⟩,⟨(R Z1329 u28 28),(R (R Z5268 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2282 106),Z6096,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2975 106),(R Z7010 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6422,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3095,(R Z7248 u98 98),Z3095,Z3095⟩⟩,⟨⟨Z932,Z4463,Z932,Z932⟩,⟨Z1824,Z5597,Z1824,Z1824⟩,⟨Z2654,Z6574,Z2654,Z2654⟩,⟨Z3316,(R Z7510 u88 88),Z3316,Z3316⟩⟩,⟨⟨Z1114,Z4732,Z1114,Z1114⟩,⟨Z2042,Z5858,Z2042,Z2042⟩,⟨Z2786,(R (R Z6835 u28 28) u92 92),Z2786,Z2786⟩,⟨Z3594,(R (R Z7645 u88 88) u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3878,Z7777,(R Z164 u8 8)⟩,⟨Z1380,(R (R Z5301 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,Z7086,Z2999,Z2999⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4298,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),(R (R Z7321 u28 28) u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z972,Z4538,Z972,Z972⟩,⟨Z1843,Z5643,Z1843,Z1843⟩,⟨Z2674,(R Z6610 u104 104),Z2674,Z2674⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2174 106),Z5978,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2828,(R (R Z6862 u64 64) u104 104),Z2828,Z2828⟩,⟨Z3641,(R Z7668 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R (R Z7677 u64 64) u88 88),(R u1 Z4 1)⟩,⟨Z1155,(R (R Z5217 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u106 Z2185 106),(R (R Z5988 u28 28) u92 92),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u103 Z2833 103),(R Z6868 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z186 72),Z3883,(R Z7797 u104 104),(R u72 Z186 72)⟩,⟨Z1400,(R (R Z5306 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3009,(R (R Z7110 u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z569 12),Z4314,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z6476 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3199,(R (R (R Z7332 u28 28) u88 88) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z985,Z4556,Z985,Z985⟩,⟨Z1864,Z5651,Z1864,Z1864⟩,⟨Z2679,(R (R Z6626 u64 64) u104 104),Z2679,Z2679⟩,⟨Z3384,Z7550,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R (R Z7706 u28 28) u92 92) u104 104),(R u65 Z34 65)⟩,⟨Z1202,(R (R Z5235 u15 15) u79 79),Z1202,Z1202⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R Z2865 u64 64),Z6953,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4207 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1477 29),Z5331,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6278,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,(R Z7144 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z830,Z4360,Z830,Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5508,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6520 u28 28) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3258,(R (R Z7351 u28 28) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R Z1015 u28 28),Z4618,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1936,Z5739,Z1936,Z1936⟩,⟨Z2749,Z6696,Z2749,Z2749⟩,⟨Z3496,(R Z7588 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R (R Z7731 u28 28) u64 64) u92 92),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2261 12),(R Z6070 u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2946,(R (R Z6993 u98 98) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4235 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1498 93),Z5384,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2473,Z6386,Z2473,Z2473⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7228 u88 88) u98 98),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨Z1800,Z5555,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z6552 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3303,(R (R Z7490 u28 28) u92 92),Z3303,Z3303⟩⟩,⟨⟨(R u93 Z1077 93),Z4706,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),Z5806,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R (R Z6819 u88 88) u98 98),Z2775,Z2775⟩,⟨Z3546,(R (R (R Z7634 u28 28) u88 88) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R (R Z7753 u64 64) u98 98),(R u65 Z118 65)⟩,⟨Z1343,(R (R Z5275 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z6122 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R (R Z7042 u28 28) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4262,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1531 93),Z5425,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3103 u92 92),(R Z7266 u104 104),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z953,Z4490,Z953,Z953⟩,⟨Z1829,Z5605,Z1829,Z1829⟩,⟨Z2663,Z6584,Z2663,Z2663⟩,⟨Z3325,(R (R Z7515 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z1121,(R (R Z5197 u15 15) u79 79),Z1121,Z1121⟩,⟨(R (R Z2055 u8 8) u39 39),Z5864,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),(R Z6842 u98 98),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3615,(R Z7653 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7684 u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z1165,(R (R Z5221 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z221 65),Z3963,(R Z7803 u104 104),(R u65 Z221 65)⟩,⟨Z1404,(R (R Z5310 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6194 u98 98),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3018,(R (R (R Z7120 u28 28) u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4322,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5477,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R (R Z6494 u28 28) u92 92) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3208,(R Z7336 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z990,Z4583,Z990,Z990⟩,⟨(R Z1868 u98 98),Z5668,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2694 49),Z6644,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3434,(R (R (R Z7567 u28 28) u88 88) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z7712 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z1208,(R (R Z5241 u15 15) u79 79),Z1208,Z1208⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨Z2877,(R (R (R Z6971 u28 28) u88 88) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z300,(R (R Z4212 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1486 93),Z5357,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),(R Z6356 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3045,(R Z7148 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4368,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5518,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R (R Z6528 u28 28) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3263,(R Z7356 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z1031,Z4679,Z1031,Z1031⟩,⟨Z1945,Z5757,Z1945,Z1945⟩,⟨Z2757,(R Z6738 u98 98),Z2757,Z2757⟩,⟨Z3505,(R Z7592 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R Z7736 u98 98),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z5259 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2270 106),Z6080,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2959,(R (R Z7000 u64 64) u98 98),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4240 u15 15) u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1502 29),Z5388,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u104 104),(R Z6404 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3079,(R (R (R Z7238 u28 28) u92 92) u98 98),Z3079,Z3079⟩⟩,⟨⟨Z924,Z4434,Z924,Z924⟩,⟨Z1815,Z5578,Z1815,Z1815⟩,⟨Z2646,(R Z6562 u98 98),Z2646,Z2646⟩,⟨Z3307,(R (R (R Z7501 u28 28) u88 88) u92 92),Z3307,Z3307⟩⟩,⟨⟨Z1091,Z4716,Z1091,Z1091⟩,⟨(R (R u103 Z2024 103) u104 104),Z5810,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2779,(R Z6823 u88 88),Z2779,Z2779⟩,⟨Z3566,(R (R (R Z7638 u28 28) u88 88) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7758 u64 64) u98 98),(R u65 Z128 65)⟩,⟨(R Z1355 u92 92),(R (R Z5281 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6130 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,(R Z7058 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z512,Z4276,Z512,Z512⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R Z6448 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7307,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z960,Z4506,Z960,Z960⟩,⟨Z1833,Z5616,Z1833,Z1833⟩,⟨Z2667,Z6594,Z2667,Z2667⟩,⟨Z3331,(R (R Z7520 u28 28) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z1139,(R (R Z5203 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5870,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2818,(R Z6848 u104 104),Z2818,Z2818⟩,⟨Z3619,(R (R Z7659 u64 64) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R (R (R Z7691 u28 28) u92 92) u98 98),(R u65 Z25 65)⟩,⟨Z1187,(R (R Z5225 u15 15) u79 79),Z1187,Z1187⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨Z2850,(R Z6909 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z244,(R (R Z4195 u15 15) u79 79),(R Z7808 u104 104),Z244⟩,⟨(R Z1409 u92 92),Z5314,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6218,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3030,(R Z7128 u98 98),Z3030,Z3030⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1648 80),Z5496,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2552 113),(R (R (R Z6502 u28 28) u92 92) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3233 u64 64),(R Z7341 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z996,Z4602,Z996,Z996⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5697,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z6658,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3454,(R (R (R Z7578 u28 28) u92 92) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R (R Z7718 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z1216,(R (R Z5245 u15 15) u79 79),Z1216,Z1216⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6975 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4217 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1490 93),Z5362,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6364 u98 98),Z2435,Z2435⟩,⟨Z3049,(R Z7169 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4382,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u39 39),Z5529,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6536 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3294,(R Z7371 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z4686,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨Z2764,Z6772,Z2764,Z2764⟩,⟨Z3514,Z7599,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R (R Z7742 u98 98) u104 104),(R u1 Z100 1)⟩,⟨Z1316,(R (R Z5265 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2276,Z6088,Z2276,Z2276⟩,⟨(R Z2970 u42 42),Z7004,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4246 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5406,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2495 49),(R Z6412 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3086,(R (R Z7243 u28 28) u92 92),Z3086,Z3086⟩⟩,⟨⟨Z929,Z4452,Z929,Z929⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨Z2651,(R (R Z6568 u64 64) u98 98),Z2651,Z2651⟩,⟨Z3313,(R Z7506 u88 88),Z3313,Z3313⟩⟩,⟨⟨Z1107,Z4727,Z1107,Z1107⟩,⟨(R (R u103 Z2028 103) u104 104),Z5854,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2783,(R (R Z6832 u28 28) u92 92),Z2783,Z2783⟩,⟨Z3575,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7771 u104 104),Z141⟩,⟨(R Z1359 u92 92),(R (R Z5298 u15 15) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),Z6142,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2991 106),(R Z7083 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z554,Z4292,Z554,Z554⟩,⟨(R u29 Z1566 29),Z5448,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7311,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z969,Z4516,Z969,Z969⟩,⟨Z1837,Z5622,Z1837,Z1837⟩,⟨Z2671,(R Z6604 u104 104),Z2671,Z2671⟩,⟨Z3339,(R Z7525 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5207 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),Z5956,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,(R Z6856 u104 104),Z2822,Z2822⟩,⟨Z3635,(R (R Z7663 u88 88) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,(R (R Z7698 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R Z1196 u88 88),(R (R Z5231 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2214,Z6014,Z2214,Z2214⟩,⟨Z2859,(R (R Z6948 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4200 u15 15) u79 79),(R Z7822 u64 64),(R Z270 u8 8)⟩,⟨(R u29 Z1468 29),Z5322,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6254 u98 98),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3034,(R Z7132 u98 98),Z3034,Z3034⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4352,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2574 u98 98),(R (R Z6512 u28 28) u92 92),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3242,(R (R Z7346 u28 28) u92 92),Z3242,Z3242⟩⟩,⟨⟨Z1005,Z4608,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5704,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z6670 u64 64),Z2734,Z2734⟩,⟨Z3488,(R (R Z7583 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R (R Z7724 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R Z1226 u8 8),(R (R Z5249 u15 15) u79 79),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u12 Z2251 12),(R (R Z6060 u28 28) u92 92),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2933 113),(R (R (R Z6984 u28 28) u92 92) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4231 u15 15) u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1494 93),Z5378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6378,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3054,Z7206,Z3054,Z3054⟩⟩,⟨⟨Z905,Z4402,Z905,Z905⟩,⟨(R u103 Z1796 103),Z5547,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),(R Z6544 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3298,Z7379,Z3298,Z3298⟩⟩,⟨⟨(R u29 Z1057 29),Z4694,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1975 u98 98),Z5785,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2771,(R Z6808 u98 98),Z2771,Z2771⟩,⟨Z3531,(R Z7608 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u1 Z104 1)⟩,⟨(R Z1330 u28 28),(R (R Z5271 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2285,Z6106,Z2285,Z2285⟩,⟨Z2976,(R Z7011 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z455,(R (R Z4251 u15 15) u79 79),Z455,Z455⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5413,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3099,(R (R Z7249 u98 98) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z933,Z4470,Z933,Z933⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨Z2659,Z6576,Z2659,Z2659⟩,⟨Z3317,(R (R Z7511 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z1117,(R (R Z5193 u15 15) u79 79),Z1117,Z1117⟩,⟨Z2044,Z5859,Z2044,Z2044⟩,⟨Z2787,(R (R (R Z6838 u28 28) u64 64) u92 92),Z2787,Z2787⟩,⟨Z3595,(R (R Z7646 u88 88) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3879,(R Z7781 u64 64),(R u72 Z173 72)⟩,⟨(R Z1382 u28 28),(R (R Z5302 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,(R (R Z7096 u28 28) u92 92),Z3000,Z3000⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4306,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1583 93),Z5462,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R (R Z6464 u88 88) u104 104),Z2522,Z2522⟩,⟨(R Z3182 u64 64),(R Z7322 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z979,Z4542,Z979,Z979⟩,⟨Z1844,Z5644,Z1844,Z1844⟩,⟨Z2675,(R Z6612 u104 104),Z2675,Z2675⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩,⟨⟨Z1148,(R (R Z5211 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u106 Z2175 106),Z5980,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2829 103),Z6863,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3642,(R Z7671 u88 88),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z7678 u88 88),(R u1 Z8 1)⟩,⟨Z1158,(R (R Z5218 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5990 u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2835,Z6872,Z2835,Z2835⟩⟩,⟨⟨(R Z191 u76 76),Z3884,(R Z7798 u104 104),(R Z191 u76 76)⟩,⟨Z1401,(R (R Z5307 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u109 Z2328 109),(R (R Z6190 u28 28) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,(R Z7111 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z574 12),Z4316,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5471,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2528 49),(R Z6480 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3205,(R (R Z7333 u88 88) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z986,Z4575,Z986,Z986⟩,⟨(R (R Z1865 u98 98) u104 104),Z5652,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2680,(R (R Z6628 u64 64) u104 104),Z2680,Z2680⟩,⟨Z3385,Z7552,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R (R Z7707 u28 28) u92 92) u104 104),Z35⟩,⟨Z1203,(R (R Z5236 u15 15) u79 79),Z1203,Z1203⟩,⟨Z2225,Z6032,Z2225,Z2225⟩,⟨Z2867,(R Z6958 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4208 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5342,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2394 45),Z6288,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R Z7145 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4362,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6522 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3259,(R (R (R Z7352 u28 28) u64 64) u92 92),Z3259,Z3259⟩⟩,⟨⟨Z1018,Z4620,Z1018,Z1018⟩,⟨Z1937,Z5740,Z1937,Z1937⟩,⟨Z2750,(R Z6712 u64 64),Z2750,Z2750⟩,⟨Z3498,(R (R Z7589 u98 98) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3800,(R (R Z7733 u98 98) u104 104),(R Z87 u98 98)⟩,⟨(R u93 Z1286 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2262 12),Z6074,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2947,(R Z6994 u98 98),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4236 u15 15) u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1499 93),Z5385,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),Z6394,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7229 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z921,Z4418,Z921,Z921⟩,⟨(R u103 Z1808 103),Z5573,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R Z6554 u98 98),Z2628,Z2628⟩,⟨Z3304,(R Z7491 u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1082 93),Z4708,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),Z5807,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,(R Z6820 u88 88),Z2776,Z2776⟩,⟨Z3547,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R Z7754 u98 98),(R u65 Z125 65)⟩,⟨Z1352,(R (R Z5276 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u45 Z2303 45),(R Z6124 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2984 106),Z7054,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4266,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3104 u92 92),(R Z7267 u104 104),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z954,Z4494,Z954,Z954⟩,⟨Z1830,Z5608,Z1830,Z1830⟩,⟨Z2664,Z6586,Z2664,Z2664⟩,⟨Z3326,(R (R Z7516 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z1127,(R (R Z5198 u15 15) u79 79),Z1127,Z1127⟩,⟨(R Z2056 u8 8),Z5866,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2815,(R Z6843 u98 98),Z2815,Z2815⟩,⟨Z3616,(R Z7654 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R (R Z7688 u28 28) u92 92) u98 98),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z5222 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2197,(R Z5998 u104 104),Z2197,Z2197⟩,⟨Z2844,(R Z6893 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4190 u15 15) u79 79),(R Z7804 u104 104),(R u65 Z226 65)⟩,⟨Z1406,(R (R Z5311 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z6198,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3026,(R (R Z7124 u28 28) u92 92),Z3026,Z3026⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4323,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5480,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z6496 u28 28) u92 92) u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R Z7337 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z992,Z4584,Z992,Z992⟩,⟨(R Z1869 u104 104),Z5675,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2705,Z6648,Z2705,Z2705⟩,⟨Z3437,(R (R Z7570 u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R (R Z7713 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z1210,(R (R Z5242 u15 15) u79 79),Z1210,Z1210⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨(R Z2887 u104 104),(R (R Z6972 u88 88) u98 98),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4214 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1487 93),Z5358,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6358 u28 28) u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3046,(R (R Z7151 u64 64) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u42 42),Z5519,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2590 49),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3291,(R Z7357 u98 98),Z3291,Z3291⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4680,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1946,Z5774,Z1946,Z1946⟩,⟨Z2759,Z6751,Z2759,Z2759⟩,⟨Z3506,(R (R Z7596 u64 64) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R Z7737 u98 98),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2271 106),Z6082,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2961,(R Z7001 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4242 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5389,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),(R (R Z6406 u28 28) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,(R (R Z7239 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z925,Z4435,Z925,Z925⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨Z2647,(R Z6564 u98 98),Z2647,Z2647⟩,⟨Z3308,(R (R Z7502 u88 88) u98 98),Z3308,Z3308⟩⟩,⟨⟨Z1095,Z4718,Z1095,Z1095⟩,⟨(R (R u103 Z2025 103) u104 104),Z5811,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2780,(R (R (R Z6829 u28 28) u92 92) u98 98),Z2780,Z2780⟩,⟨Z3569,(R (R (R Z7639 u28 28) u88 88) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R Z7762 u64 64) u98 98),(R u65 Z129 65)⟩,⟨(R Z1356 u92 92),(R (R Z5282 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6132 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2988 106),(R Z7060 u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u12 Z515 12),Z4277,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1555 29),Z5439,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7308 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z962,Z4507,Z962,Z962⟩,⟨Z1834,Z5619,Z1834,Z1834⟩,⟨Z2668,(R Z6598 u64 64),Z2668,Z2668⟩,⟨Z3333,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z1140,(R (R Z5204 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5872,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2819 103),Z6849,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3620,(R (R Z7660 u88 88) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R (R (R Z7692 u28 28) u92 92) u98 98),(R u65 Z26 65)⟩,⟨Z1190,(R (R Z5226 u15 15) u79 79),Z1190,Z1190⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z2852,Z6918,Z2852,Z2852⟩⟩,⟨⟨Z247,(R (R Z4196 u15 15) u79 79),(R (R Z7811 u64 64) u104 104),Z247⟩,⟨(R Z1410 u92 92),Z5317,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2357 109),Z6242,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3031,(R (R Z7129 u98 98) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5497,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2553 113),(R (R (R Z6504 u28 28) u92 92) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3234 u64 64),(R (R Z7342 u64 64) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,Z4604,Z999,Z999⟩,⟨(R u109 Z1905 109),Z5700,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3455,(R (R (R Z7580 u28 28) u92 92) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R Z7719 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z1219,(R (R Z5246 u15 15) u79 79),Z1219,Z1219⟩,⟨Z2241,(R Z6054 u88 88),Z2241,Z2241⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6981 u64 64) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4218 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1491 93),Z5373,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z6366,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3050,(R (R Z7177 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨Z883,Z4384,Z883,Z883⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3295,(R Z7372 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z4687,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5780,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2768,(R Z6778 u64 64),Z2768,Z2768⟩,⟨Z3522,(R Z7605 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R Z7743 u98 98) u104 104),(R u1 Z101 1)⟩,⟨Z1327,(R (R Z5266 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u106 Z2279 106),Z6090,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z2972 u42 42),(R Z7008 u64 64),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4247 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),Z5407,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),Z6414,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3089,(R (R Z7244 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z930,Z4454,Z930,Z930⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨Z2652,(R Z6570 u104 104),Z2652,Z2652⟩,⟨Z3314,(R Z7508 u88 88),Z3314,Z3314⟩⟩,⟨⟨Z1108,Z4728,Z1108,Z1108⟩,⟨(R u103 Z2029 103),Z5856,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2784,(R (R Z6833 u28 28) u92 92),Z2784,Z2784⟩,⟨Z3589,(R (R Z7643 u88 88) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3876,(R (R Z7775 u64 64) u104 104),(R u12 Z156 12)⟩,⟨Z1360,(R (R Z5299 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2992 106),(R (R Z7084 u28 28) u92 92),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z558,Z4294,Z558,Z558⟩,⟨(R u29 Z1568 29),Z5449,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R Z6458 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3158,Z7315,Z3158,Z3158⟩⟩,⟨⟨Z970,Z4530,Z970,Z970⟩,⟨Z1838,Z5623,Z1838,Z1838⟩,⟨Z2672,(R Z6606 u104 104),Z2672,Z2672⟩,⟨Z3351,(R Z7529 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2165 106),Z5958,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2823 103),(R Z6857 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3637,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7699 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z1197 u88 88),(R (R Z5232 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2217,Z6018,Z2217,Z2217⟩,⟨(R Z2861 u64 64),(R Z6949 u98 98),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4202 u15 15) u79 79),Z7833,(R u72 Z276 72)⟩,⟨(R u29 Z1470 29),Z5323,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z6258,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,(R (R Z7136 u64 64) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4354,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5503,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R (R Z6514 u28 28) u92 92),Z2575,Z2575⟩,⟨Z3243,(R (R Z7348 u28 28) u92 92),Z3243,Z3243⟩⟩,⟨⟨Z1008,Z4612,Z1008,Z1008⟩,⟨(R u109 Z1917 109),Z5708,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2736,(R Z6672 u64 64),Z2736,Z2736⟩,⟨Z3489,(R (R Z7585 u28 28) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R (R Z7725 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5252 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u12 Z2252 12),(R Z6062 u98 98),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2934 113),(R (R Z6987 u28 28) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4232 u15 15) u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1495 93),Z5379,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6380,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3055,(R (R Z7216 u28 28) u92 92),Z3055,Z3055⟩⟩,⟨⟨Z906,Z4406,Z906,Z906⟩,⟨(R u103 Z1797 103),Z5548,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2614 113),(R Z6546 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3299,(R Z7387 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1065,Z4696,Z1065,Z1065⟩,⟨(R (R Z1976 u98 98) u104 104),Z5787,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2772,(R Z6810 u104 104),Z2772,Z2772⟩,⟨Z3536,(R (R Z7611 u64 64) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R Z7748 u98 98),(R u65 Z115 65)⟩,⟨(R Z1333 u28 28),(R (R Z5272 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2293 u76 76),Z6114,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2978 106),(R (R Z7015 u64 64) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z459,(R (R Z4252 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1527 93),Z5416,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3100 u92 92),(R Z7251 u98 98),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z934,Z4474,Z934,Z934⟩,⟨Z1826,Z5599,Z1826,Z1826⟩,⟨Z2660,Z6578,Z2660,Z2660⟩,⟨Z3318,(R (R (R Z7512 u28 28) u92 92) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z1118,(R (R Z5194 u15 15) u79 79),Z1118,Z1118⟩,⟨Z2047,Z5860,Z2047,Z2047⟩,⟨Z2791,(R Z6839 u98 98),Z2791,Z2791⟩,⟨Z3596,(R (R Z7647 u88 88) u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3880,Z7782,(R u72 Z174 72)⟩,⟨(R Z1383 u28 28),(R (R Z5303 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),Z6162,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3004,(R Z7099 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R Z562 u76 76),Z4308,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z6470 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,Z7327,Z3183,Z3183⟩⟩,⟨⟨Z980,Z4546,Z980,Z980⟩,⟨Z1852,Z5645,Z1852,Z1852⟩,⟨Z2676,(R Z6614 u104 104),Z2676,Z2676⟩,⟨Z3373,(R Z7538 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1149,(R (R Z5212 u15 15) u79 79),Z1149,Z1149⟩,⟨(R u106 Z2178 106),(R Z5982 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2830 103),Z6864,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3644,(R (R Z7672 u64 64) u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R (R Z7681 u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z1160,(R (R Z5219 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5992 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2840,(R Z6873 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7799 u104 104),(R u1 Z195 1)⟩,⟨Z1402,(R (R Z5308 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u45 Z2331 45),(R (R Z6191 u28 28) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3012,(R (R Z7117 u64 64) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z580 12),Z4318,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5472,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6488 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3206,(R Z7334 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z988,Z4576,Z988,Z988⟩,⟨(R (R Z1866 u98 98) u104 104),Z5654,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2681,Z6636,Z2681,Z2681⟩,⟨Z3432,Z7553,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R (R Z7709 u28 28) u92 92) u104 104),(R u1 Z36 1)⟩,⟨Z1205,(R (R Z5237 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2230,Z6034,Z2230,Z2230⟩,⟨Z2868,(R (R Z6960 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z292,(R (R Z4210 u15 15) u79 79),Z292,Z292⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z6350,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3043,(R Z7146 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4364,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u42 42),Z5516,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2587 49),(R (R Z6524 u28 28) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3260,(R Z7353 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z1019,Z4676,Z1019,Z1019⟩,⟨Z1940,Z5741,Z1940,Z1940⟩,⟨Z2752,(R Z6721 u98 98),Z2752,Z2752⟩,⟨Z3500,(R Z7590 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3801,(R Z7734 u98 98),Z88⟩,⟨(R u93 Z1287 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2263 u42 42),Z6076,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2950,(R Z6995 u98 98),Z2950,Z2950⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4238 u15 15) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,Z5386,Z1500,Z1500⟩,⟨(R u80 Z2477 80),(R Z6398 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7233 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R u103 Z1809 103),Z5575,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2633,(R Z6556 u98 98),Z2633,Z2633⟩,⟨Z3305,Z7492,Z3305,Z3305⟩⟩,⟨⟨(R u93 Z1083 93),Z4712,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),Z5808,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2777,(R (R Z6821 u88 88) u104 104),Z2777,Z2777⟩,⟨Z3559,(R (R (R Z7636 u28 28) u88 88) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7755 u98 98),(R u65 Z126 65)⟩,⟨Z1353,(R (R Z5279 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6126 u28 28) u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2985,Z7055,Z2985,Z2985⟩⟩,⟨⟨(R u106 Z505 106),Z4270,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7271 u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z957,Z4498,Z957,Z957⟩,⟨Z1831,Z5613,Z1831,Z1831⟩,⟨Z2665,Z6588,Z2665,Z2665⟩,⟨Z3327,(R (R Z7517 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z1128,(R (R Z5199 u15 15) u79 79),Z1128,Z1128⟩,⟨Z2083,Z5867,Z2083,Z2083⟩,⟨(R u103 Z2816 103),(R Z6846 u98 98),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3617,(R Z7655 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R (R (R (R Z7689 u28 28) u92 92) u98 98) u104 104),(R u65 Z23 65)⟩,⟨Z1170,(R (R Z5223 u15 15) u79 79),Z1170,Z1170⟩,⟨Z2198,(R Z6000 u104 104),Z2198,Z2198⟩,⟨Z2846,Z6894,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4192 u15 15) u79 79),(R Z7806 u104 104),(R u65 Z232 65)⟩,⟨(R Z1407 u92 92),(R (R Z5312 u15 15) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6202 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3028,(R (R Z7126 u28 28) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4326,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5494,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6498 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R Z7338 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z993,Z4598,Z993,Z993⟩,⟨(R (R Z1870 u98 98) u104 104),Z5693,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z6654,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3451,(R Z7576 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R (R Z7714 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z1212,(R (R Z5243 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2238,Z6048,Z2238,Z2238⟩,⟨(R Z2888 u88 88),(R Z6973 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4215 u15 15) u79 79),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1488 93),Z5359,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z6360 u28 28) u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3047,Z7153,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1737 u42 42),Z5522,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2591 49),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3292,Z7364,Z3292,Z3292⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4682,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1948,Z5775,Z1948,Z1948⟩,⟨Z2762,(R (R Z6753 u28 28) u92 92),Z2762,Z2762⟩,⟨Z3510,(R Z7597 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R (R Z7740 u64 64) u98 98),(R u1 Z92 1)⟩,⟨Z1304,(R (R Z5263 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2273,Z6084,Z2273,Z2273⟩,⟨(R Z2967 u42 42),Z7002,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4243 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1504 29),Z5404,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),(R (R Z6408 u28 28) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3083,(R (R (R Z7240 u28 28) u92 92) u104 104),Z3083,Z3083⟩⟩,⟨⟨Z926,Z4436,Z926,Z926⟩,⟨Z1819,Z5581,Z1819,Z1819⟩,⟨Z2648,(R (R Z6566 u64 64) u98 98),Z2648,Z2648⟩,⟨Z3311,(R Z7503 u88 88),Z3311,Z3311⟩⟩,⟨⟨Z1096,Z4720,Z1096,Z1096⟩,⟨(R (R u103 Z2026 103) u104 104),Z5812,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2781,(R (R Z6830 u28 28) u92 92),Z2781,Z2781⟩,⟨Z3572,(R (R (R Z7640 u28 28) u88 88) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z7769 u104 104),(R u65 Z130 65)⟩,⟨(R Z1357 u92 92),(R (R Z5283 u15 15) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2989 106),Z7064,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z516 12),Z4278,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),Z5441,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7309 u28 28) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z967,Z4510,Z967,Z967⟩,⟨Z1835,Z5620,Z1835,Z1835⟩,⟨Z2669,(R Z6600 u64 64),Z2669,Z2669⟩,⟨Z3335,(R Z7522 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5205 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5907 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z6850,Z2820,Z2820⟩,⟨Z3632,(R (R Z7661 u88 88) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R (R (R (R Z7696 u28 28) u64 64) u92 92) u98 98),(R u65 Z27 65)⟩,⟨Z1193,(R (R Z5229 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2211,Z6010,Z2211,Z2211⟩,⟨Z2853,Z6946,Z2853,Z2853⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4198 u15 15) u79 79),(R (R Z7814 u64 64) u104 104),(R u14 Z256 14)⟩,⟨(R Z1411 u92 92),Z5318,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z6250 u28 28) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3032,(R Z7130 u98 98),Z3032,Z3032⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4346,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨(R u113 Z2555 113),(R (R Z6508 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3235 u64 64),(R (R Z7344 u28 28) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1001,Z4606,Z1001,Z1001⟩,⟨(R u109 Z1906 109),Z5701,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6664,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3456,(R (R Z7581 u28 28) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R (R (R Z7722 u28 28) u64 64) u92 92),(R u1 Z45 1)⟩,⟨(R Z1222 u8 8),(R (R Z5247 u15 15) u79 79),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2242,(R Z6056 u88 88),Z2242,Z2242⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z6982 u28 28) u92 92) u98 98),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4219 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1492 93),Z5376,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6368,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3051,(R Z7203 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z894,Z4386,Z894,Z894⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3296,(R (R Z7376 u64 64) u104 104),Z3296,Z3296⟩⟩,⟨⟨Z1042,Z4690,Z1042,Z1042⟩,⟨(R (R Z1972 u98 98) u104 104),Z5783,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2769,(R (R Z6795 u28 28) u92 92),Z2769,Z2769⟩,⟨Z3527,(R Z7606 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R (R Z7744 u98 98) u104 104),(R u1 Z102 1)⟩,⟨(R Z1328 u28 28),(R (R Z5267 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2280 106),Z6092,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2973,(R Z7009 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4248 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5408,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2499 49),(R Z6418 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3092,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z931,Z4455,Z931,Z931⟩,⟨Z1823,Z5593,Z1823,Z1823⟩,⟨Z2653,(R Z6572 u104 104),Z2653,Z2653⟩,⟨Z3315,(R Z7509 u88 88),Z3315,Z3315⟩⟩,⟨⟨Z1111,Z4730,Z1111,Z1111⟩,⟨Z2041,Z5857,Z2041,Z2041⟩,⟨Z2785,(R (R Z6834 u28 28) u92 92),Z2785,Z2785⟩,⟨Z3591,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3877,Z7776,(R u12 Z161 12)⟩,⟨Z1375,(R (R Z5300 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2994,(R Z7085 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4296,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5455,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2520 113),(R Z6460 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3175,(R Z7320 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z971,Z4536,Z971,Z971⟩,⟨Z1839,Z5642,Z1839,Z1839⟩,⟨Z2673,(R Z6608 u104 104),Z2673,Z2673⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩,⟨⟨Z1146,(R (R Z5209 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u106 Z2166 106),Z5974,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2827 103),(R Z6861 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3639,(R Z7667 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R (R (R Z7704 u28 28) u64 64) u92 92),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),(R (R Z5233 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2220,(R Z6026 u64 64),Z2220,Z2220⟩,⟨(R Z2862 u64 64),Z6950,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4203 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1473 29),Z5328,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6262 u104 104),Z2382,Z2382⟩,⟨Z3037,(R Z7137 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4356,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6516 u28 28) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3245,(R (R Z7349 u28 28) u92 92),Z3245,Z3245⟩⟩,⟨⟨(R Z1010 u28 28),Z4614,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z2737,Z6674,Z2737,Z2737⟩,⟨Z3491,(R (R Z7586 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R (R (R Z7726 u28 28) u64 64) u92 92),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R (R Z5253 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2259,(R Z6064 u98 98),Z2259,Z2259⟩,⟨(R u113 Z2939 113),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4233 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1496 93),Z5380,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),Z6382,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3060,(R Z7217 u98 98),Z3060,Z3060⟩⟩,⟨⟨Z907,Z4408,Z907,Z907⟩,⟨(R u103 Z1798 103),Z5549,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),(R Z6548 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3301,(R Z7397 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u93 Z1070 93),Z4700,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),Z5788,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2773,Z6811,Z2773,Z2773⟩,⟨Z3540,(R Z7629 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R Z7749 u98 98),(R u65 Z116 65)⟩,⟨Z1341,(R (R Z5273 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u45 Z2297 45),Z6118,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z7017,Z2979,Z2979⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4254,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1528 93),Z5417,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3101 u92 92),(R Z7257 u104 104),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z936,Z4478,Z936,Z936⟩,⟨Z1827,Z5602,Z1827,Z1827⟩,⟨Z2661,Z6580,Z2661,Z2661⟩,⟨Z3319,(R (R Z7513 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z1119,(R (R Z5195 u15 15) u79 79),Z1119,Z1119⟩,⟨(R (R Z2052 u8 8) u39 39),Z5862,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2796,(R (R Z6840 u98 98) u104 104),Z2796,Z2796⟩,⟨Z3613,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3881,(R Z7786 u64 64),(R u72 Z179 72)⟩,⟨(R Z1384 u28 28),(R (R Z5304 u15 15) u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2324 109),(R Z6168 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3005,(R Z7106 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4310,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),Z5467,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6472 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3195,Z7328,Z3195,Z3195⟩⟩,⟨⟨Z983,Z4550,Z983,Z983⟩,⟨Z1853,Z5648,Z1853,Z1853⟩,⟨Z2677,(R Z6618 u104 104),Z2677,Z2677⟩,⟨Z3375,Z7546,Z3375,Z3375⟩⟩,⟨⟨Z1151,(R (R Z5213 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z5984 u88 88),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2831,Z6865,Z2831,Z2831⟩,⟨Z3645,(R Z7673 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35131 ok35131)
