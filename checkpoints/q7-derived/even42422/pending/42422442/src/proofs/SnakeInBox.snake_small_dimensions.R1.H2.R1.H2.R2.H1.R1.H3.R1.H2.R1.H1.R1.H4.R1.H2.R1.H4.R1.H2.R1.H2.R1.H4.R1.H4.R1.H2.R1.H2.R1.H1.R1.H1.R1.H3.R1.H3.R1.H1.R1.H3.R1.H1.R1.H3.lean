import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 828744800714293270) (lf 57349)) (node (lf 999903581552459926) (lf 86871619387416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 9298077846437966217268) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652176) (lf 16846028888) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1677795335) (lf 3260777) (lf 17181491270) (lf 1677795335)) (node (lf 11068532865973856059428) (lf 774704900767809564) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 10402988040) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 6789140484234552836104) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 10940022812) (lf 1153022670817132582) (lf 1204243)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 1130511268542185492) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 101164465455116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488007) (lf 954863182198366262) (lf 9003074066341757288518) (lf 100615985488007)) (node (lf 864792845495992472) (lf 1135030259721961512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332425) (lf 828752501791981604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 8560181040999756775438) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3293511) (lf 9076843001849941131286) (lf 1335435)) (node (lf 99517413499013) (lf 9297933715856727310360) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 8265105215404137693238) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3252619) (lf 134155988795496) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7527082315773431414812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 1130531058946473992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 59930564993069) (lf 1153012773199069192) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46732801155093) (lf 954849988058832926) (lf 7305793459875714990136) (lf 46732801155093)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 1130493676490096662) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 1153030365653811212) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48932092846103) (lf 918844280247222339) (lf 140753863868504) (lf 48932092846103)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130504672680280102) (lf 1810587) (lf 1810587)) (node (lf 3326231) (lf 1153003977911222292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 13960003622) (lf 10000343173)) (node (lf 127005875364007) (lf 7379562404179991855128) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 138551351017536) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 6051171642093026263048) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3441023) (lf 8560036937906308562980) (lf 112710479093899)) (node (lf 105015105872015) (lf 109961632350236) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052438445024641036) (lf 1130504670935449612) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1067481769849749676) (lf 891787498916200456) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 1099009163311087672) (lf 117110136316053)) (node (lf 135802102669463) (lf 1008901980485435432) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 11007123492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719037) (lf 6789077437138304417806) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828746454143238280) (lf 1008922871206674499) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 7305739396888977145876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 108864805060676) (lf 4764852231)) (node (lf 57727112224777) (lf 117657945423896) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 138552156323916) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 8707538817509052563464) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154239499) (lf 10939990040) (lf 1044925280483475492) (lf 3154239499)) (node (lf 1482805) (lf 1008893184392364062) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 1130512367651176462) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 1153049057083326472) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 13087653934) (lf 1153049061109858372) (lf 47832447049751)) (node (lf 31339772813353) (lf 1135012667535654952) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 2056280) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248813248) (lf 135249460641806) (lf 17248813248) (lf 17248813248))) (node (node (lf 103914386137229) (lf 702645107438092312) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 117659421818926) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 130855038312516) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 101165136543766) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 882787996242837526) (lf 548871)) (node (lf 319523) (lf 900803493189976088) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 123157382692916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 138004279394392) (lf 876647) (lf 876647))) (node (node (lf 4899151881) (lf 3285391) (lf 1949904) (lf 4899151881)) (node (lf 11611234469) (lf 10469310492) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 747682759421771784) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 8707601867903835865096) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 89620801191966) (lf 1071965574105972774) (lf 12013707411)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1130531059751780372) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 127552744914956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 135253889826904) (lf 6715326495144419672198)) (node (lf 105565532897432) (lf 95669054717996) (lf 105565532897432) (lf 105565532897432)) (node (lf 12691792317210438565960) (lf 891802896575283236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326217) (lf 1107999867072856078) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3375437) (lf 107763145932836) (lf 1089541)) (node (lf 1026915284114751620) (lf 8264925054926368129048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3187075) (lf 135255768875116) (lf 13624254603)) (node (lf 1360121175480811534) (lf 7084369465202851627036) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 630859) (lf 1098963530357309448) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 8560117987306438590472) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980840614172431630340) (lf 10603749406) (lf 9002902921859335503928) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 9298113863140357341214) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1130511268676403222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928128694) (lf 1062926485121859596) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48932092846089) (lf 13423370312) (lf 1108016365787070568) (lf 48932092846089)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130512369261789222) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 9932832788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 134151559610406) (lf 11074117765)) (node (lf 1035927981531652258) (lf 8265006119719660945432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111478853765) (lf 9298113886230101524552) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1152999579059339272) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 116561319460899) (lf 1153012775078117412) (lf 112711552835717)) (node (lf 1425580) (lf 9298077833243826683932) (lf 1425580) (lf 1425580)) (node (lf 12249124504285601103884) (lf 1044920335097200652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040935654) (lf 114358336815112) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283269) (lf 954857684640227372) (lf 8560181070686570725444) (lf 117110136283269)) (node (lf 105015642742935) (lf 918833285130780712) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 12349300792) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345131196) (lf 9076473702282449567758) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 237595) (lf 14362001443) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 7896017207143898185774) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 130854233006136) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 891794095985967124) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 129755526299716) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 138548666662936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 138552693194836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 734173611149213724) (lf 9003056033251550101540) (lf 783713206178758790)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 130852286742542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 1153055654153191432) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 864790088998453300) (lf 1044949476047650886) (lf 87421443301523)) (node (lf 31339772715033) (lf 13422362664) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951430) (lf 15838961772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 1071946880797409294) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873428) (lf 7526974227183351070744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130538759554515012) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 127553416003606) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8560181045397803286550) (lf 1204357)) (node (lf 1368227) (lf 6641602569237720039448) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 8265006136212335362102) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 138005084799064) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3482023) (lf 15570108504) (lf 110511187370119)) (node (lf 12684992677) (lf 7895981168451274506268) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614601) (lf 882790748243132424) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 819744752982736926) (lf 140748629147686) (lf 14161436819)) (node (lf 134702859460757) (lf 7822284265248361283614) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916691) (lf 1098963531162615828) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 17181016076) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900678) (lf 918841539252813888) (lf 140753059315816) (lf 7896026205551489900678)) (node (lf 499739) (lf 7822230229749414133804) (lf 499739) (lf 499739)) (node (lf 12691792317210304249880) (lf 1044925283906158628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3490065) (lf 1107963581578280974) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 127554355527716) (lf 4630585349)) (node (lf 30239724216359) (lf 7527082313574408159256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 112163071557696) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 138005220016246) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 2097390) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 100066027552796) (lf 16040452267) (lf 16040452267)) (node (lf 1053954476615417994) (lf 140747891343368) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 7305793433487435923464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 94568939094056) (lf 130855843856440) (lf 99516339626131)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1044920335768289302) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072827) (lf 9076842996352382992396) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560971784) (lf 954875284275494988) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 109962706092076) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 134150351650836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3178841) (lf 108863999754296) (lf 13221798021)) (node (lf 31338833174565) (lf 109961363914776) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 7896161338824648720460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1153002877594271752) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 774708756306296856) (lf 8560118002699601379364) (lf 918828891447050372)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 1098963530625744908) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902830) (lf 1044909887320686600) (lf 16040902830) (lf 16040902830))) (node (node (lf 7822230218758660702340) (lf 11543273516) (lf 114362363347012) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 900819985864507432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 16845930564) (lf 65426781003847) (lf 65426781003847)) (node (lf 3129462) (lf 107761669537806) (lf 3129462) (lf 3129462))) (node (node (lf 1302683) (lf 1135024766928781398) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 7527136368864564609070) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 1062930883168370708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 17181474884) (lf 10134610055)) (node (lf 11745452171) (lf 6715326497336932417564) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 698134917183275016) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 9127526408) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 819744752848519196) (lf 1153051257985663012) (lf 95668115988614)) (node (lf 93091568025198314593337380) (lf 8264916051025648255006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 9932333076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415253) (lf 8559955859918876213260) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985504407) (lf 954870335466537012) (lf 130855171981382) (lf 100615985504407)) (node (lf 35737953443865) (lf 1008918473160097832) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553853078) (lf 16846323828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 1071957875913850894) (lf 3318163) (lf 3318163))) (node (node (lf 34636696838159) (lf 9297861658262689251352) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 23623114844) (lf 1044943975603830854) (lf 23623114844) (lf 23623114844)) (node (lf 3473717) (lf 6125057705276382412822) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1044917583902081046) (lf 1204359)) (node (lf 29140078370853) (lf 7822194189957278826520) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 109963377180726) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 3195253) (lf 16509747288) (lf 109960357789828)) (node (lf 15906349229) (lf 6715398554930970476572) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 138002669043720) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 900827138461597726) (lf 9076843010646034153510) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 109961766567966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 140754333892628) (lf 1744981) (lf 1744981)) (node (lf 7986896983) (lf 8707745985290935238668) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301653) (lf 12885450816) (lf 140753058463832) (lf 31337759301653)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 138004682539044) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 9003074035555431710734) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 17181212708) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 7527091320773662916632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 55531042086981) (lf 9298113881832055013440) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 9076428662987640897544) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3539325) (lf 6789149506826970382372) (lf 5167620109)) (node (lf 16040583343) (lf 7896071240443822080028) (lf 16040583343) (lf 16040583343)) (node (lf 59928551710733) (lf 10403020812) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 8707745983091911983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 1597480) (lf 8707908139066776682552) (lf 99516339658901)) (node (lf 105015777091735) (lf 963864884028997672) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 1107970730551590934) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585662906428) (lf 1153051256375050252) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094446217) (lf 13691805772) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 9298077842039919706156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130537658029604902) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 738671708655091732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3342681) (lf 129754720993336) (lf 1543577607)) (node (lf 57728185999399) (lf 9298077831044803428376) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 8265105227498765598796) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455))) (node (node (lf 122887) (lf 900803493190197272) (lf 7305793448880598712356) (lf 122887)) (node (lf 16308936883) (lf 138548935098396) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 16845488142) (lf 130306155323589) (lf 130306155323589)) (node (lf 24696946792) (lf 140746615881736) (lf 24696946792) (lf 24696946792))) (node (node (lf 30238650343447) (lf 954858784151855150) (lf 1107993268392230980) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 12214255656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788950) (lf 1704091) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249042656) (lf 127552879132686) (lf 17249042656) (lf 17249042656))) (node (node (lf 10478164980977407000588) (lf 1135030259721961539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 7896125293534955274286) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 138001863344196) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 1153049057888632852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 129755660517446) (lf 13355901063)) (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 1130484879457419272) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959))) (node (node (lf 149534520999944) (lf 900827138327379996) (lf 828753596807315494) (lf 149534520999944)) (node (lf 101716973740197) (lf 8264925058224903012382) (lf 101716973740197) (lf 101716973740197)) (node (lf 183623408467982) (lf 1130493676355878932) (lf 183623408467982) (lf 183623408467982)) (node (lf 13724936101522781798452) (lf 8707538819708075819020) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118209782161559) (lf 13087703092) (lf 1071984267951407174) (lf 118209782161559)) (node (lf 106115288719541) (lf 14227767336) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 2097307) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 8560172033800502018062) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 7084261376612771282968) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516127) (lf 9298023803242437673012) (lf 516127) (lf 516127)) (node (lf 1153045214564942032) (lf 1130537660177088582) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211577) (lf 6789149499130388987926) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8560117995003019984918) (lf 155653)) (node (lf 999903581552459918) (lf 9297870665461944008728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 127557308735592) (lf 843877) (lf 843877))) (node (node (lf 2751537159) (lf 3309929) (lf 1704024) (lf 2751537159)) (node (lf 11068532857727317475340) (lf 918820090991149084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745161) (lf 16845438984) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 7231862342004387381256) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 10469531676) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 134702322573461) (lf 9297969747952281223198) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027423944) (lf 1130512368053829652) (lf 14027423944) (lf 14027423944)) (node (lf 139104664461525) (lf 107761535320076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532423) (lf 954870335600754742) (lf 9076897071433748742214) (lf 118208171532423)) (node (lf 105565532897460) (lf 16912449576) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287332377) (lf 1130504672546062372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 9076689875064563744782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3342663) (lf 9076897045045469675542) (lf 1597579)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 117659958689846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 140753058881640) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3277175) (lf 135255500439656) (lf 1006739467)) (node (lf 1433647) (lf 7822230220953321111580) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 1130533257969762312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315693613) (lf 7231952413996934955016) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004465157) (lf 963857187447529502) (lf 891813887195267128) (lf 29139004465157)) (node (lf 31339772796967) (lf 9298077834343338311710) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 114358605250572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 140753998102616) (lf 31337759285257)) (node (lf 1548443) (lf 9297978762848117375020) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 882796796832153638) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 101165002326036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11140792358) (lf 11074084997)) (node (lf 127005338427527) (lf 7527136356769936703512) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 7822338331533634011208) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 6124958618387998687240) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3473791) (lf 8707610890496253411364) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 7822338307344378200092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 882790748511567884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135037413930401964) (lf 8560181037701221892104) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 1108016362565845048) (lf 99516339626117)) (node (lf 100617327796375) (lf 819754091852234792) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 16845668388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653501) (lf 7305586271203111387150) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101165338640520) (lf 14227767363) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389140541) (lf 123156845821996) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 138001058037816) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 828743701202665492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 13960249412) (lf 2617434119)) (node (lf 57728185999369) (lf 9298122867041077215256) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 117661971955796) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 1153003977105915912) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154370575) (lf 10201096216) (lf 1062939679261392932) (lf 3154370575)) (node (lf 31339638579237) (lf 10603528222) (lf 31339638579237) (lf 31339638579237)) (node (lf 121509793800333) (lf 85221681332238) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 9003074032256896827400) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546408279848181778) (lf 1135002771931029550) (lf 1153051260133146692) (lf 84023517546408279848181778)) (node (lf 31339772813337) (lf 954873077803057192) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 15570108443) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 17181032462) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 121506572181645) (lf 6346382606463792283672) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 123156980039726) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 138004682801220) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 108861718052886) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 9076680872263355498518) (lf 77978150488493595035746308)) (node (lf 352291) (lf 10200875032) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9298167918430513791028) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 138004547862616) (lf 942183) (lf 942183))) (node (node (lf 4899282953) (lf 3375473) (lf 16376266868) (lf 4899282953)) (node (lf 11611234445) (lf 6641602571436743295004) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 1130494775062216712) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638249672) (lf 9002749773083725561864) (lf 15638249672) (lf 15638249672))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 1044949473900167206) (lf 14161191059)) (node (lf 134702591025317) (lf 100066161770526) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 1130533258775068692) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980628) (lf 129751768203276) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7895918115861830975622) (lf 1135007169977540662) (lf 17181573208) (lf 7895918115861830975622)) (node (lf 105565532881048) (lf 6715425585324827770924) (lf 105565532881048) (lf 105565532881048)) (node (lf 12691792317210438565912) (lf 1130512369127571492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3375377) (lf 1044913185855569934) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3391821) (lf 108862657576996) (lf 872488965)) (node (lf 1026919682161262724) (lf 95667712540696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 9298059838636526469184) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 134156391768180) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3219847) (lf 17181802604) (lf 11476787339)) (node (lf 1360121175480778766) (lf 7527091322972686172188) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 15772262603) (lf 1130537656016338952) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 8707691939896383438856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 13087522846) (lf 9076689898154307928120) (lf 86321931657363)) (node (lf 65424767508503) (lf 117658348077086) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 1130512368188047382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1112522164304265398) (lf 1107962482066653196) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428896601853558792) (lf 1135017065582231619) (lf 1153055660595642472) (lf 10330428896601853558792)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 91269867700262) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 127553281785876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 135251071254566) (lf 13221601413)) (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 117661166649416) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552966797) (lf 734172511369134104) (lf 7231952429390097743908) (lf 112711552966797)) (node (lf 12886327468) (lf 8265096193911231774748) (lf 12886327468) (lf 12886327468)) (node (lf 114912724082885) (lf 1130531059214909452) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 1044949471886901256) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 8707755023276515573828) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 954862082686615592) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 16845832248) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345000124) (lf 90169483231246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253979) (lf 14362001475) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 138004682702904) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 1071965572898013204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 15973515332) (lf 10134560903)) (node (lf 11745468587) (lf 711654505716105244) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 123159664394326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 711654507528044572) (lf 9076843009546522525732) (lf 86871016292486)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 138004682358798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16309182643) (lf 1153056753664835592) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834835) (lf 900818886352986164) (lf 1107999870830952518) (lf 100615582834835)) (node (lf 35737953542185) (lf 1135017065582231592) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 16846258284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 8560036925811680657422) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 7895909108658213191704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802136) (lf 138002669551686) (lf 193520556802136) (lf 193520556802136)) (node (lf 3375413) (lf 15973138454) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 114359276339222) (lf 1335429)) (node (lf 1400995) (lf 6715389545532692463640) (lf 1400995) (lf 1400995)) (node (lf 175926223011896) (lf 105565330604086) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 138005219033176) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3506545) (lf 15838576728) (lf 110511187370117)) (node (lf 11611185293) (lf 8264916049926136627228) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 1130511267736879112) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 7231871349203642138632) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 8707908129171172032550) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1130537656821645332) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 8707610877302113878028) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026205551422750854) (lf 954868679756505152) (lf 1062977062656868440) (lf 7896026205551422750854)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1130531060825522212) (lf 761939) (lf 761939)) (node (lf 3522833) (lf 140747018534926) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 15973253156) (lf 1409392645)) (node (lf 30239724199943) (lf 98966247473176) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663171) (lf 7896161332227578953792) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 17181925614) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3441021) (lf 135256305746036) (lf 1155085)) (node (lf 12819226791) (lf 9297978754052024352796) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 140754333794312) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 936856483759947784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 109964249595944) (lf 140751448506424) (lf 117108525670547)) (node (lf 101717107957911) (lf 810742494416699432) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 138004682424342) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056435) (lf 1153049057351761932) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 963882483530252364) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 7896125292435443646508) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1130533259983028262) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 135249863294996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3211609) (lf 13960151096) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 7896125281440327368728) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 8265096220299510841420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707914) (lf 810731500307120152) (lf 8707691955289546227748) (lf 918828892453707914)) (node (lf 3691421747) (lf 117658213859356) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 1107970729880502284) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1062924286098604040) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 1044949475913433156) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 918834384642424872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 13288128539) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552766) (lf 108861181181966) (lf 25636552766) (lf 25636552766))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 105564793733166) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 140747421188116) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 13960265798) (lf 11208351879)) (node (lf 15772016811) (lf 7084261378811794538524) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1130480481410842632) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 864780749122306076) (lf 7231952430489609371686) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 94568603549726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5033746447) (lf 10403086356) (lf 5033746447) (lf 5033746447)) (node (lf 68727329415221) (lf 9076464693983683182604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171548823) (lf 1008905279020490804) (lf 1098987168514900038) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 13690830888) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 16509747227) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 1153022669206519822) (lf 3326211) (lf 3326211))) (node (node (lf 1288046537603203086) (lf 711652306692849688) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 516151) (lf 7896071253637961613364) (lf 516151) (lf 516151)) (node (lf 23623114840) (lf 1130531063107223622) (lf 23623114840) (lf 23623114840)) (node (lf 3506485) (lf 6789140491931134230550) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1062931982679998486) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 7895981166252251250712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 7822338321638029361206) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 138004683096168) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3277173) (lf 2097240) (lf 900803497552822404)) (node (lf 15906218125) (lf 7895990175650529263644) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035209) (lf 85221278679048) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501035) (lf 8707610875103090622472) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004497941) (lf 918823944785068062) (lf 1153049059096592422) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 9298059819944828796958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 10066550806) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 891789697939456012) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 13087801408) (lf 140753326932056) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 7084369473998944649260) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1130537657895387172) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1108016359747272718) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 101166210285606) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 8265105220901695832128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1152998479547695112) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167751181) (lf 3359103) (lf 7231871364596804927524) (lf 5167751181)) (node (lf 16040452239) (lf 8265006121918684200988) (lf 16040452239) (lf 16040452239)) (node (lf 59929625468997) (lf 16845471756) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127393965) (lf 9076680864566774104072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 9003056044246666379320) (lf 117108525703317)) (node (lf 135802505339063) (lf 1008900880973791272) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 1130538756467507222) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1711436585126035516) (lf 1153056753933271052) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 828746454143238280) (lf 1135019264605519939) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 7896161321232462676012) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130538757541249062) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 8560027921910960783380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 15973417016) (lf 2617319431)) (node (lf 57727112241161) (lf 7896161310237346398232) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839069255) (lf 117661435084876) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 936831194992132104) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154370575) (lf 918823944382414872) (lf 891802892078989348) (lf 3154370575)) (node (lf 12282388627) (lf 783713199668396062) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 738675560569667598) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 8707908112678497615880) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 954870335063883822) (lf 140750642413636) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1135007169977434152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 2056400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249042624) (lf 129751902421006) (lf 17249042624) (lf 17249042624))) (node (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 112161863598126) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1044942876092203076) (lf 16980353229) (lf 16980353229)) (node (lf 3375405) (lf 1108016360149925908) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 15973531718) (lf 13356032135)) (node (lf 59926403964965) (lf 8264852999531353325596) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 698140414741495816) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 135249057988616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18253725708) (lf 918823944650850332) (lf 8560118003799113007142) (lf 18253725708)) (node (lf 101716973740181) (lf 95668115193886) (lf 101716973740181) (lf 101716973740181)) (node (lf 22414966798) (lf 747682760227078164) (lf 22414966798) (lf 22414966798)) (node (lf 13724904574675183108148) (lf 9076473701182937939980) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488019) (lf 1135006070465912884) (lf 9003056051943247773766) (lf 100615985488019)) (node (lf 101717107974297) (lf 1135023662652096552) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 2097403) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 1071964472983715854) (lf 3482023) (lf 3482023))) (node (node (lf 122606218043535) (lf 7526983234382605828120) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 109963242962996) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1130538759688732742) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277113) (lf 8560036930209727168534) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 9076626829067826954262) (lf 548869)) (node (lf 8191210140077751713934) (lf 774702701744554008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 9298113875234985246772) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 16846274768) (lf 942181) (lf 942181))) (node (node (lf 4899020807) (lf 3342697) (lf 15570960488) (lf 4899020807)) (node (lf 11068532865973856059404) (lf 954848888546983964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101460469257547055112) (lf 738675560167014408) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 128108541542600) (lf 738665111585325064) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 891803991590617126) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 7084369466302363254814) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034097868) (lf 137998642118676) (lf 15034097868) (lf 15034097868)) (node (lf 139104664461493) (lf 13959790604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 12215148598) (lf 127557308317784) (lf 118209782210711)) (node (lf 864792845495992472) (lf 7822203208151649861676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48933972287513) (lf 882795697320525860) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 114358739468302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3375433) (lf 91270471270436) (lf 1597587)) (node (lf 810742502000967812) (lf 7527055291976643887128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 140754334580840) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3342711) (lf 17181769832) (lf 9597722763)) (node (lf 34637770711055) (lf 98966515908636) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249731208) (lf 130852286693384) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501005) (lf 936849886690082824) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190509573) (lf 963857187447791646) (lf 8560181064089500958776) (lf 46731190509573)) (node (lf 34638441930791) (lf 7896161313535881281566) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 1130504671606538262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259798) (lf 1062963870664851468) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945329673) (lf 954873077803057219) (lf 1071986469256396904) (lf 48929945329673)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130511269750145062) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 107762072190996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 127554489745446) (lf 13221568645)) (node (lf 127005875298439) (lf 7822284261949826400280) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 112163608428616) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 8559928836122088685576) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 3506559) (lf 1071947981785448484) (lf 95118293049477)) (node (lf 12953444525) (lf 7896125283639350624284) (lf 12953444525) (lf 12953444525)) (node (lf 12249124504285601153036) (lf 85221547114508) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 9076689871766028861448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 936857587298123844) (lf 117108525670533)) (node (lf 135801968418983) (lf 864790088797028392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 11141341222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664527037) (lf 675618015336906766) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101165338624136) (lf 14228676692) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 9298167914032467279916) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1044936279022436408) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 8560117993903508357140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 13154058308) (lf 4764917767)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 123159530176596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 90169080578056) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 13087473688) (lf 140748494929956) (lf 96217938911371)) (node (lf 33538930286629) (lf 6641602572536254922782) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 137998239465486) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 1153051256106614792) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 1135014320159031342) (lf 1108016363371151428) (lf 84023517546404981246148614)) (node (lf 35737953558569) (lf 963880277192015912) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 15570526312) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 6715317487938654404632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1130537660042870852) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 13959872534) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 936857584211116054) (lf 1106053)) (node (lf 417827) (lf 1134990677302902808) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 138550545711156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 15973179480) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926082057) (lf 3408241) (lf 16510484598) (lf 40134926082057)) (node (lf 15906218155) (lf 6715389547731715719196) (lf 15906218155) (lf 15906218155)) (node (lf 110514274869385) (lf 828747552714588168) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638233288) (lf 9076536749378697986056) (lf 15638233288) (lf 15638233288))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 1044926379995103270) (lf 12013723795)) (node (lf 134702591025301) (lf 9297978755151535980574) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 130852286791700) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 15973056524) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551489900690) (lf 900825483422752832) (lf 1062977069367787624) (lf 7896026205551489900690)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 12691760790363645214744) (lf 90170356072484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408145) (lf 1062927584633487374) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 13959987236) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 9297942723055982067736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 7896125303430559924288) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 138005085798516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3375485) (lf 16376512628) (lf 13624270987)) (node (lf 11745452199) (lf 7822239228152575868956) (lf 11745452199) (lf 11745452199)) (node (lf 13758980235) (lf 1107970729612066824) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 9002839845076273135624) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516071190675) (lf 1134993975838007326) (lf 114361558040632) (lf 99516071190675)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 85222218203158) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805122822326) (lf 140746884317196) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10330573011789929414664) (lf 1135017070347386952) (lf 1153056760107286632) (lf 10330573011789929414664)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 137999850078246) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 129752305074196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 17181229094) (lf 11074183301)) (node (lf 1035927981061849222) (lf 9298023787849274884120) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 123158724870216) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933))) (node (node (lf 774704907278172292) (lf 702645109250031640) (lf 7305739405685070168100) (lf 774704907278172292)) (node (lf 1573038) (lf 116558702215196) (lf 1573038) (lf 1573038)) (node (lf 130306155323595) (lf 1130533258238197772) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 1062963870396416008) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822122132367603810436) (lf 963864884028997667) (lf 9002902928456405270596) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 1008905279020367912) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 13153894427) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513899808129212) (lf 91268994875406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221203) (lf 14362894422) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1130537659237564472) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 114359142121492) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 134153572876356) (lf 11208302727)) (node (lf 11611234443) (lf 6346391615862070296604) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 89620666974236) (lf 1153049058962374692) (lf 95667109314694)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 1098963530759962638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 918833285130903604) (lf 140751448621126) (lf 118207768879251)) (node (lf 35737953542169) (lf 954875276826345512) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951382) (lf 1949851) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 1071947980309053454) (lf 3285391) (lf 3285391))) (node (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 7379562419573154644020) (lf 532543) (lf 532543)) (node (lf 193520556802136) (lf 108862053744710) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391797) (lf 135249997512726) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1044949472826425366) (lf 1597573)) (node (lf 1466531) (lf 7084324427007554584600) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 9298023804341949300790) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 17181139032) (lf 1876163) (lf 1876163))) (node (node (lf 83572078723204) (lf 3539315) (lf 1949784) (lf 83572078723204)) (node (lf 15906218149) (lf 94568469331996) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 1130512367248523272) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 936839991085285384) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 864777994370547742) (lf 1071984265803923494) (lf 1220629)) (node (lf 6936804533563976614036) (lf 105563719991326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1107970730417373204) (lf 14430134419) (lf 14430134419)) (node (lf 1135041811574325428) (lf 9076545758776975998988) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1253401) (lf 954870336271843392) (lf 130857453813848) (lf 1253401)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1130533259848810532) (lf 761931) (lf 761931)) (node (lf 3522835) (lf 1071984264193310734) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 134151425392676) (lf 2483134469)) (node (lf 56628540203047) (lf 9297969744653746339864) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 5460866824533992112136) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946263563) (lf 3473789) (lf 17181868148) (lf 1946263563)) (node (lf 11745419407) (lf 7527136358968959959068) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 698139315498287116) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 882780299661443080) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 116561319460904) (lf 1044936275599753272) (lf 117110136283283)) (node (lf 135802102669491) (lf 918828887084204072) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 1098963531296833558) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056427) (lf 1071986463082381324) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 1008918473160097859) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 8265060173910305767468) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 130853025046566) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 17181081620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3277145) (lf 12348751928) (lf 1105927)) (node (lf 57727112241189) (lf 8265060162915189489688) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 116561923440716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 6051207670890045292552) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707908) (lf 819738699561877528) (lf 9002839860469435924516) (lf 918828892453707908)) (node (lf 12282405043) (lf 123155772080156) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 698139315632504846) (lf 130305886871693) (lf 130305886871693)) (node (lf 3014764) (lf 1098953083654438920) (lf 3014764) (lf 3014764))) (node (node (lf 7822230220957885309060) (lf 1135001672419401772) (lf 140751448604740) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 954863182198259752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788998) (lf 13288824902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3129406) (lf 13959806990) (lf 3129406) (lf 3129406))) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 109962840309806) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 8707908119275567382548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13288276038) (lf 13355835527)) (node (lf 15771984011) (lf 7526983236581629083676) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 698136016694919176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 129751499767816) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739465) (lf 864776894858919964) (lf 7305739406784581795878) (lf 1006739465)) (node (lf 93091568025196665124454420) (lf 9297933719155262193694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 22414966854) (lf 16845537300) (lf 22414966854) (lf 22414966854)) (node (lf 68727329300565) (lf 7305586270103599759372) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 100615582834823) (lf 12080930868) (lf 1107994367903858758) (lf 100615582834823)) (node (lf 11511056563710617518104) (lf 1135019264605519912) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332287348821) (lf 16510050422) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 7305793436785970806798) (lf 3350935) (lf 3350935))) (node (node (lf 1288063580369010710) (lf 6346391613663047041048) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 1130533262130511942) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 7305649325995941199894) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 140747555405846) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 112162400469046) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 1130537662458789992) (lf 1892547) (lf 1892547))) (node (node (lf 109961364447366) (lf 3309941) (lf 129757942218856) (lf 109961364447366)) (node (lf 130304812884133) (lf 95667980976156) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 137997836812296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742765) (lf 9002758780282980319240) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190542357) (lf 918821190502998046) (lf 9003074048749571244070) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 7822338308443889827870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 10403102742) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 8707754992490189996044) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 1135012667535679552) (lf 135255903092824) (lf 31337759301641)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130538757407031332) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 140753461428238) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 107763280150566) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 117660629778496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 5534662808028219293704) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3383707) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1130493675819008012) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 1153029265873731592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 810742495423397932) (lf 1153049060304551992) (lf 99516071190661)) (node (lf 101717107859607) (lf 11543085096) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 140754333909014) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020088509751603462204) (lf 1071938084704256014) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 84122707067016) (lf 1135019269370642508) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 8265096202707324796972) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 140754334040102) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 7305658332095684329492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 135252279214136) (lf 4764803079)) (node (lf 31338833158153) (lf 116558433779736) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912794631) (lf 123158993305676) (lf 6912794631) (lf 6912794631)) (node (lf 7047274567) (lf 675614716802023432) (lf 7047274567) (lf 7047274567))) (node (node (lf 253967) (lf 918817891968114712) (lf 8560181053094384680996) (lf 253967)) (node (lf 16308953267) (lf 819741997224230942) (lf 16308953267) (lf 16308953267)) (node (lf 130306960662733) (lf 828747553117241358) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852679219) (lf 1071984263790657544) (lf 7852679219) (lf 7852679219))) (node (node (lf 47832447000599) (lf 11678277678) (lf 8707908145663846449220) (lf 47832447000599)) (node (lf 1515577) (lf 1008911876090232872) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 720923) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304157438144) (lf 15973072910) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 7896161322331974303790) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1130531062973005892) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 1153055654958497812) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 134153707094086) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 1130485978969063432) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 17180983304) (lf 1908841) (lf 1908841))) (node (node (lf 18253725704) (lf 918820090991370268) (lf 8707691956389057855526) (lf 18253725704)) (node (lf 134702591025331) (lf 7527082316872943042590) (lf 134702591025331) (lf 134702591025331)) (node (lf 22414934030) (lf 1130504671472320532) (lf 22414934030) (lf 22414934030)) (node (lf 139104664576213) (lf 90169349013516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 900819985864613942) (lf 9076843028238220197958) (lf 118208171532435)) (node (lf 106115288719513) (lf 14362001448) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348761) (lf 747687708499165220) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 936857583674245134) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 7895918115857467949080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 7822338320538517733428) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 140754334302278) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 7305739397988488773654) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 7305793441184017317910) (lf 155655)) (node (lf 303139) (lf 783709901133512728) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 127553751547992) (lf 827427) (lf 827427))) (node (node (lf 2751668233) (lf 3244397) (lf 15839395948) (lf 2751668233)) (node (lf 11068532865973856010252) (lf 1008892084880736284) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101532535098123517960) (lf 1130493675550572552) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638249700) (lf 8560027915313891016712) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 1134992876326379548) (lf 8560181054193896308774) (lf 10134659219)) (node (lf 103916265447573) (lf 7527091324072197799966) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034097864) (lf 1044920335634071572) (lf 15034097864) (lf 15034097864)) (node (lf 139104664330421) (lf 9395961868) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145159) (lf 12214362166) (lf 129756331606104) (lf 118209782145159)) (node (lf 101717040857240) (lf 8264925065921484406828) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287234073) (lf 1130511269615927332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 130855843512334) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 101166076067876) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 7895990173451506008088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 138550679928886) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 138004683128940) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3449251) (lf 15973843052) (lf 11476770955)) (node (lf 1360112928808026126) (lf 9297969746852769595420) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1663051) (lf 138004682309640) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 828737104132898824) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801187861) (lf 10940039198) (lf 1071965575313932344) (lf 46732801187861)) (node (lf 31339772698647) (lf 116558836432926) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 882790749182656534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259766) (lf 130855843495948) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846101) (lf 13422362691) (lf 9003074085033454960744) (lf 48932092846101)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 891803996086911014) (lf 2056415) (lf 2056415)) (node (lf 3473689) (lf 13959856148) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 15973269542) (lf 10000375941)) (node (lf 819750800901554310) (lf 7896071238244798824472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377215173) (lf 116561655005256) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1071934785766670344) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 3539327) (lf 9002758795676143108132) (lf 112710479093893)) (node (lf 12886327468) (lf 112160655638556) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939107644646129676) (lf 137998105247756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 1153030365385375752) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 891820484265033796) (lf 117110136348821)) (node (lf 135801968418967) (lf 900818886352863272) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 16845684774) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 8559964868217642598414) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 1135023662652096579) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 138550008840236) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 1130531062167699512) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 127556503011396) (lf 4765048839)) (node (lf 3154485291) (lf 9298167903037351002136) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 9298167936022699835476) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 1134990677303123992) (lf 8707908128071660404772) (lf 96217938911367)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 1044920335231418382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 140753461379080) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279848181766) (lf 864790088797028387) (lf 114362497564742) (lf 84023517546408279848181766)) (node (lf 35737953558553) (lf 1008916274136809512) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 16846225512) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 8560027918612425900046) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 7084252369413516525592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 138550143057966) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 1107993270875504708) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506479) (lf 10067050518) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 891795195497594902) (lf 1138821)) (node (lf 1351843) (lf 6420241640352802766872) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 7822284278442500816950) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 16846274648) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 2097360) (lf 79791760605869319544422404)) (node (lf 130303739125925) (lf 7527046286976412385308) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 1130504670667014152) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1153011673687425032) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 810734798842003486) (lf 1062940778773020710) (lf 14161207443)) (node (lf 103915996881045) (lf 7527136360068471586846) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 138004682407956) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 135249326424076) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026202252887867526) (lf 918839882200670272) (lf 1108013065641574504) (lf 7896026202252887867526)) (node (lf 499755) (lf 7527082324569524437036) (lf 499755) (lf 499755)) (node (lf 12691792317210438467608) (lf 137999715860516) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3457297) (lf 130851413884942) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 11006574628) (lf 2483101701)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 135255903395958) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3391869) (lf 16510730358) (lf 13624500363)) (node (lf 11745452175) (lf 8264961085922410414108) (lf 11745452175) (lf 11745452175)) (node (lf 15772246155) (lf 1130538755527983112) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1153022668803866632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 1044949475108126776) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 9298167906335885885470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 137998776336406) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 8707908114877520871436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988168) (lf 954875276826345539) (lf 1153055660864077932) (lf 10330573028832560988168)) (node (lf 1466523) (lf 7822320301741961707564) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1044926383417786406) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 15973122068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 107764488110136) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 7822320290746845429784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 138551887888456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 9002677715489687502856) (lf 15906676901) (lf 15906676901))) (node (node (lf 918820095354028164) (lf 711652308504789016) (lf 828752497295687716) (lf 918820095354028164)) (node (lf 1573036) (lf 9298113862040845713436) (lf 1573036) (lf 1573036)) (node (lf 114912724082829) (lf 138004682342412) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935598) (lf 140751448113160) (lf 16040935598) (lf 16040935598))) (node (node (lf 7822230220957885309074) (lf 11544059948) (lf 9076689904751377694788) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 12080021544) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 13154607172) (lf 65426915254295) (lf 65426915254295)) (node (lf 9335178535360133824700) (lf 101164599672846) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286299) (lf 1135024762163740739) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 100067235512366) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 1130538758749208632) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1044949472692207636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 135253084520516) (lf 13355786375)) (node (lf 15772000427) (lf 6641539521041959993372) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 138553498501216) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 13959757832) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 774708756574732316) (lf 9003074047650059616292) (lf 95668115988618)) (node (lf 93089501971846011145191444) (lf 7895981169550786134046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 698140415546802196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 6789068428839538032652) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 954862082686738484) (lf 1044943972181147718) (lf 87421443301511)) (node (lf 31339638497305) (lf 963882476215304232) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108003719927611542) (lf 2056430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 936849887092736014) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7527136372163099492404) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802136) (lf 138001997561926) (lf 193520556802136) (lf 193520556802136)) (node (lf 3424565) (lf 17181098006) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1107999867609726998) (lf 1138823)) (node (lf 1351717) (lf 7527046284777389129752) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 7896107283534492270646) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 17181925464) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3178869) (lf 16375513176) (lf 900803497552822404)) (node (lf 12684992653) (lf 9297933718055750565916) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 114359612276744) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 747672310840082440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 900806791725080606) (lf 9003056034351061729318) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 9298023791147809767454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1130538756333289492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 936849886958518284) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 12886237248) (lf 1108013059601662040) (lf 13745439023113)) (node (lf 516123) (lf 98967589650476) (lf 516123) (lf 516123)) (node (lf 1558296054108602394) (lf 130852890828836) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3178773) (lf 1153049057485979662) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 135250937036836) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 7084369463003828371480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020136461) (lf 3506557) (lf 17181884534) (lf 3020136461)) (node (lf 16040452263) (lf 7822284264148849655836) (lf 16040452263) (lf 16040452263)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 8560172030501967134728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657349) (lf 1335336) (lf 1107986671322464312) (lf 86321931657349)) (node (lf 105015777091751) (lf 954857684640038952) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 1130537656955863062) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 9003074034455920082956) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 13690830915) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 112161729380396) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 138004682555430) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 7231862348601457147924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3293529) (lf 127555697705016) (lf 1006706695)) (node (lf 31338833174537) (lf 112160387203096) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 9298113888429124780108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 6124994647185017716744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 864774695835664408) (lf 1153022670682914852) (lf 1171471)) (node (lf 12148170899) (lf 9298167905236374257692) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 10403037198) (lf 121510062301381) (lf 121510062301381)) (node (lf 3014760) (lf 1107960283043397640) (lf 3014760) (lf 3014760))) (node (node (lf 1237015) (lf 1135014320024813612) (lf 1044942872669519940) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1008906378532012072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617969311018801217558) (lf 16845946950) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141304224555201) (lf 9530179598) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 7822338317239982850094) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 107762542116932) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 9003056024455457079316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 127556637229126) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 7822131141761518780444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 698139315229851656) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 15973023752) (lf 16577781927) (lf 16577781927))) (node (node (lf 149534520999944) (lf 900805692213452828) (lf 936849888703348774) (lf 149534520999944)) (node (lf 93091568025198314593222676) (lf 7895990176750040891422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 183623408467982) (lf 738675560972320788) (lf 183623408467982) (lf 183623408467982)) (node (lf 68727329169461) (lf 675616915825278988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879239) (lf 12080144436) (lf 140750776631366) (lf 118207768879239)) (node (lf 11511056563710483300376) (lf 1008922871206674472) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48934106603593) (lf 16846340214) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 882783598196326414) (lf 3416479) (lf 3416479))) (node (node (lf 1288063580369010702) (lf 6420178589958019465240) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516143) (lf 105565196386356) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 138004682817606) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178809) (lf 8560027923010472411158) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8707908120375079010326) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 94568200896536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 116560447045686) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 1108013062084804712) (lf 1892515) (lf 1892515))) (node (node (lf 109961364447364) (lf 3162487) (lf 15973810280) (lf 109961364447364)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 1044920334828765192) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478797) (lf 9076545756577952743432) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46730922074117) (lf 918841536971112478) (lf 140753461624870) (lf 46730922074117)) (node (lf 9002857885867424645268) (lf 7896125284738862252062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 16845553686) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 9076689873965052117004) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346057) (lf 1135014321366990912) (lf 1108019656671527000) (lf 48929945346057)) (node (lf 1548467) (lf 8264961094718503436332) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 828753601303609382) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 82473304375316) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 108862791794726) (lf 9463472261)) (node (lf 100617059360903) (lf 9297978751853001097240) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 123158187999296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 78074452492296) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3408255) (lf 747687704002871332) (lf 95118293049483)) (node (lf 131403384971431) (lf 9298023790048298139676) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 828747552983023628) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930598572) (lf 936857583271591944) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 819749701120606252) (lf 1153051259327840312) (lf 117108257235077)) (node (lf 135802102669479) (lf 1135001672419213352) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 11006148635) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224719085) (lf 82472901722126) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101165338640532) (lf 963886874261880867) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1130511270958104632) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 7231952420594004721684) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 17181376568) (lf 1543626759)) (node (lf 57728185999397) (lf 9298113859841822457880) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 9298167931624653324364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8559964864919107715080) (lf 7047274535) (lf 7047274535))) (node (node (lf 385039) (lf 954846689523949592) (lf 9002902910864219226148) (lf 385039)) (node (lf 8929043885775664726162) (lf 918821190502776862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323533) (lf 882790748645785614) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103080490516530) (lf 9076842994153359736840) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 30238650327059) (lf 11677491246) (lf 9076843027138708570180) (lf 30238650327059)) (node (lf 35737953558581) (lf 12885426216) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1269848) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304157438144) (lf 134149948997646) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 116559910174766) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1130533261996294212) (lf 16980353181) (lf 16980353181)) (node (lf 3440941) (lf 91269531746326) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3211625) (lf 135253218738246) (lf 1122313)) (node (lf 11068316684945203691532) (lf 9297870667660967264284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 9127026696) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258153) (lf 6125057697579801018376) (lf 7047258153) (lf 7047258153))) (node (node (lf 18253709320) (lf 963856087935901724) (lf 9002839861568947552294) (lf 18253709320)) (node (lf 99517816152213) (lf 7896017198347805163550) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 882790749048438804) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 91268860657676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 918841538581725238) (lf 1153049061244076102) (lf 118209782145171)) (node (lf 106115288703129) (lf 15033172008) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106505241) (lf 1130494776941264932) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 891790797451083790) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 112162266251316) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668560) (lf 13959913560) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506491) (lf 936849887629606934) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p34353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cea967c5f1259b103c264c87110e6202a100c1d10401130e261859509914b2e2e386a523d94b262ac87790f751d362ed874c82ab1cc43a5874d0dc2192c316414f829e00440aa409f841e010c329830b0455027604f800d01394b1e035809c8ed7013c228476980161dac3b452c18152133c068446d80f211b295fc5f1257b1d54923d1d910d13f7e43687a5914e1e92236c4310ace19d423640f18c8e113a040c05b00ba015c0408f53207e0ad4078867320f51db631b821a81e30154042c2110495020602c805b00ae015421880811a3a3cfc7ef82b50cf203c423692670bca100c100408384224af2040c43100b6015c02a80811eaa41049628679257e499a040c0830102021402d805700aa4b1492390470ce21db494484892079491e02a8679256a499c960834f1eb23d747b0865b25121b34244868f1ea2491c7ad52c5a58a3d3415d9046a58b0adc15a8f5ca587084433c824aa583499c33c8431257f03c40c2846ca57b0cf412652bb891e1a2a95cc5310a6a16d295bc66d04994ad6108866d04954ace3228686a5630b741dc52af8baa13b2956c2d506a54aae0278150a5530f0c20752a78f8a1fe2952c01f03154a8e454887ca54346dc56380bb15294a7e083818ea5070efc8e447fb91121fea123c211048d1db602a9043252a411421890470ce211b42b3876d0cb6412a3b6c055252a411431a85470ace412c94184b30eda1a0a94ec50d0b6933ae2459292913b193427084568f334a743414001800e00043cc47718ee22272674cceb19d216d294ec7c510fd4a6e32a805108a54a6643388168f3304a43cc858ca52f214c3e2c8ab0f8921562a3858c8edb22043b6850510aa17a42c75295891e4a4e3359288949f147c52747cd82120ee23bac7750f9902c60ea80b0a5230acc15683b8a48f12f4923528f91024a364448854a51702b407544678862119a944c43108d14a062189280a4eb0c0432986e50e251ede93a87b6a50f13dc8f9c77b0f7920e68f98838a50b1a3c36452838cb6491a940c67908d149fe33b824ca4fb04340c4527b820e062293cc4ff0bf547062e991c0a4ef0f7c0f44835906a49d645e8868a4e705140998026a4e304bc09f802683d317640f4526f8baa14f2936c43108d949ae42685f0a4d310c433c846ca4ab073c92a5267842219e412752658b9e13fc27452638a1a150a929c1cf24a5498645e8834914320543cdc8890f35221e4508886a4bf1b8438552498b9e13a23ccd2490f314976398874ca4b722ac40952598cf20932422c8bd1089495e3be886a8ef71dec41c47dd91621f72426d1e910d52126439884c8ef31de4424523f839e48fa92ac5dd24a70f540f55251902e219c3e5524f8bb613ba926c58d2497204c924c8ab10a5470e2ee91c28f5f1fbc45387aea47f177c91f52478012000431a843b248b1a0c921c813115621fa920c1d103aa03aa91fc3e303d548f644586d4a4771fbc45388b2a47319bc36448bb917622f43f552378cd21a12346c60f0e4d1a2e345860f0d1948d630d86210d9148ce30786110d9148c63d988b6a45f19bc393522d8ea248ae36b888b917622f4445488f8ef6223a908c3cb242148a68ec88aca44f0d6c912c3ad0585488e06381eaa443084c10a83b8a43f12b42da521d8e620f8435d874e8fb301a404c800f01d51eb63bd878f01f51e46403877d91621eb23b3c77d0f2109a63b387d904d1486e07382028fdb22c43f65219886610d42da52178192088415051eba3d61b6290ac1150dde14fa909c6a7050948462e5920f8d4e1cea906c2d5241709ac1ec83b8a41307242e581daa3a747a44034781879a1a9c36a888b111a1e043bb8835115e474a903c3db0272104a902c1eb03ce0f6c0a852038b961ce2900c141038947fe0e88171040147f63288454a3f71f0c8fcc8a90f9d1b4605980fa8d9f1b3c30c86d0a3ef03748ee40ef81de005c07851f5918e2036205877f8efe20323f4c77f0fd121de3b388770c1947be8f78754a3e7224446151f182ea070a8f7c8c30fcb22443f251e587fa1d6a8ebc2a911161f8e45e87e2a39b041c01351c583a2080a449c4ff238a17d444980d701ba2c640e891e4a397143429f489389fe47148ee8b19239a17d444991d7239547b636a873b23d722348f4c8b1115d475e8e291dd163207441008757189e475c5ea83f70eaa22ec46187810ef6222c3f286d70556479e12d8b68a3af475c3aa83f316d23064043817114a1475e8eb91d49127224c0e881d519022c6406e8cd700d203aa449c89301ae037458c91e5a39a080a8f1c1cb07d6103c0fb91e1900a477e45e87b6a3bb072c1fc875503ee474646287bf90e61efa449d1d118521d5c627889317aa0fdc07e875523b71e2c8ecc8bd1175224e07e87910efa224c36a91d78d4e0b145d851d59176230c3c0877b115a20e48e9c73b0b2a13ea8e8c0fd0f1e1dec40491cf87da103a8e6c3ff23971d6c3ab8c2923930fb43aa840f238f22ec45e8804a38b173c8e38bb123862b041e783c12389471e1e683bf238b313c3ab8c28a387073c06591c187be07aa8dfc3c10392103c05b880b03ba1ece3be87b2a37b072405b81dd237703ec8dcc7ad11621e328dbc0b701722eda0f4c1cf027607a2209c1cf03d11046209838d082146d60e485bf0782076a8d9c4ab09cd46c61b383e70821) (ReplayFast.packedGroup 6 0x4f6e12c93da9037166c2b447cf841210a43e7881b047a117c1908547031d50c619883b8887700dc05d843aa85f19bc392542d80d6063c0088094a85700ec96f9243271950a612c88ab284f4c04341527f812a003c07647a184220d3c93f433f8ed220720b2c7a102c90936108833f0cee0922125c211049a092c19892908d8f177436353bf84224efaa12c525284721ac41fc8b1107d4e3621386352719508602d8683110a5042a0fc7910811503e214940ea83b4b8c2da810f0a2d506e14d82cea8330ad499c526980f649a29a5c10b0b691b4e36987248a6f14dc9a5443d884e10f2a0bc6330d055056104823ca7b7082432f93daa79f1a4c9e7541387ba0ee2998c07704220d3c99853b38c964eca92cc21124b1504601681a5011d503e2a6845ea4b30cf492c540d815216d2a05c07524d95026319934ea77f19dc9df54078d2216d2442c8850f115016981808ea807040c0cd8164a7e706e49f953d18ac64f42a00c43100f2159c23553ff8baa14fa234c43100de11a295bc25700b6198c95b53fd8c7a148c37d53fb84ae0ca496e88aa8ffb22f43fe839aa7f3040c0cd851f007604a29fbc6e10e494f962a6842904ae19949f293f5864e4e9a9f9c041012d4fc640d88a910a216329f7c4310cd6124c23453ed8422496295bc8ab0db6229638f88a50fad026e0d9809a8a8b084495b45418a82166c2a253eb8ee21bea9f4c1030a3e05942c687a18f42200c42c53e78c8a4bca22ac42f08a94f969cc845ea7c717640f353e18c221b329efc64527894f762d5879d8b4a15a2303c8a90f39180e303860327b70c9c11e5313855e0ee2183c30d07150bee18382fb077122ae10493129027204c28f88ab10a616429ecc5470e514f5e0818164a7ab0ad495a53d38c3a187c0135399a7322082271c4e309a616d29e8c55d0b694f3e157828d015609da9e6c17903854f2e02e93a2a7931cfc3ad52e5868a0d2c1dc48a5900622923a2c6bd0d821d1497253c78c864f163348686902f084412647718ee2205a44fc8a9113d4dae335848b26d54c4e3319312a7871a3c36053c1a3ca0ee29dfc33f04994ef6213803108794a7e0da929ea777199c36653b98cda4ede3218686a76b4e4c35e53b38dc21cfc38553b18efa1ee29d7c27307714c0e9818812a75b00c42b853ab8412198c196823ca75319b434353a78412199411e53a58cda020a9d1c4290cc2152c22f53a191061a0a9cfd2dd27054e7614b828b07714e6e1868150a733219c3ea53978b4a139a9cac6310d051b4e31086d2a72718843854571884e18f428e843c8adf15bc2d18570a50301ec94053918a1a15b29c7c6e10ca218b29c6c51f087947f621791fca7174d3c02e88832713023c3c3c8670f0d0d6633a806f08d50d5e1ab83a706b14e1e01f9336a5c3081c97053858e160b64387538384124dea9c0c011001a06229bfc00d03154df6104825704764c14047537b8cbe018c11e4465886211929bcc7d30f3f22243cf431f80ea11a218dc31f073e0c6a9bbc5cd26eb17842fd525980f649629b9c1730bca15b29b8c13b0bb214fa9b7c4ff0e294db624a936b8c8e1a129b4c3c3077a0efc5cc5367807e025400b80d0832306447d181a520a906460d181a91f5106360c8801903194d8e9b193652062097482b536584c2098c81353639ce639a412f8e64a6c342d481c82ed1f694d7e107804904494d761f592cca6b728cc1b88bf683334d6c7d4905503323f9a9add35b1f4606847cf535b834e066c7f05359820e052a9abc6f715991c562e685fa8e1f1c54309870e8d8f007c06092048d871b1c30886c2a6ab13fc2e784f0850b171c05d92d10d560a149a9c8b50fc322443f053518eb617fa9a7c65d0d054d3632a822ca69714cc2da5349814a03329a3c6e107471944386420387460e742f18202866b0cec19a83b8849f100c202824ea68b10041a85343820e062a9a0c82b116220da99fc0df1f0d47be8f782a8910b200c442421b840e00d413e821aa67b1b84917533b820e054299cc0a501d94cde05280d0a66b1cc43ae472d8b4e0ee2394c7290c361cb2994c13326514cce2f2818ea66319dc127532f81da09b405282a08c0310bc2e685cf08ad17fe30085990bfd20061cd880f10014cb619787f59182229c3fa532b885e194422b85d90a72104a994c5d908254c9e3938725069e15aa992c3410ad507ae0e781eaa6470ff436553218bc617ea98fc0a5019d4c760ea81cf019d4c6e40e88999156226298cc0a501d54c5e17d814aa62b084c1368026a6270ca411e5311803618b2987c42900ce117a986c7c91137222444d530b85aa0ee2984c04f02994c1e10886730c594c168fc8782a60722ac3c25301a3f221f297fc81b11521e0a97ec019003e03aa97dcdcd05ce344a97cc525116621064538840a5ef1bac1dc52f58c5a1ccc37385b4a5e7199c34352f1840e494410f48af87d2102a3bbc8af0eee4bbe43585eea5db109c21d52eb9152206a5a8c32916a14ba6103821aa5cf01ac04b52e38e664b8a972c28d07714b8e37185b4a5c30b9c31b803904394b7e31a847d0d054b761b987cf11521fda96dc26b015603a296cc7070e954b5e083814c81ab12a42dd84c081a7034c00780d4a3ff100c8ff52cda59a17ba96ac1cb07ea038c0fb52a987d24aa2969c7030dfa18b2968c3cd0d56)) (q (ReplayFast.packedGroup 6 0xb4a089303271951962919464aa4f1dec42e55258f0e220ca91c65f0d055486170821caa3f197c96f551d8c421c42a8dc02d08fe52eaa8cc0490451545e20c83b8a9db123ca7654fb8caa53eaa8ac64925e553ce02694f2a86f1904a1b55138bca4712372c6e505bd52ce32a805129655446042920d102d543e0268653062608aaa86c8470aa9542e02584508acb159493655098caa014422b55078062023aa82c6210c221c42a81c41b0771540615a82c8a9ff041c1848150a9fb0c2c11554fb80a211529d0c787274153e63238495114d51260279448914f012c45354f7898a53d6417885ca9b7191ca6d54f38c9253c6184822aa9df01ec67554e985d253a2a76c079252553ae32092eca9c319aca7054e98c7e0872a73c4ab0d2d539616a8354a9c711bc34552a7a54e0dca344c6490d115386247831ea9bf01dca5a54dd860a092c307822b04520be4144929107720cdc123430585220c1411254db8916114aa6cc2890771535e1938b58a9ab00ec173821ca9a7018c1939414a9a3210442f54cf8ca608aaa61c03d08e6530c10e54a1a94221faa66c5990ad9532e3079288a993183c11454c78282472aa62c6490451530e3e2887f269d53062e6853d297f168c2fd54bd807a1904a5d82e710321dd410e43778ff60ddaa5dc51f087952e617392e1254e0ddaa5bc64125d2494421e54b58cda1924a59c817010a08ac9068228a963195411554af808a125c04c54ad8caa08a2a55c293045152a60cd833fa81e15349f840338206028c019833ea94f01ac0db8094867f10a419f940ea94b010c1124799a5c218dc3cc54a380da0252a50c7c504394fbe03793eea93f12cc281549d808a126404c549b82720f6c2ee8412a9330aec0765437807a10f410e8519286d525e32f825b047513c602d825b282113ae275859d09e1503e032940ea92b1b6c2b8871f10c620527f9c54d1fe5524e2f7876510d5524616a8314a91f19dc042548d84e618b2a45c3d1062d52262a7871ea90f1d0438754858a72115aa41c6190d7952062d1853ca8ff48cc979547d8cce4edaa3dc5dd28c151e62a68ff0a8ef0a8c164547588420b3aa2ed3a30a9651723a3c5d10e8d51ce199818ea7b7018c9ed5471861a14ea409c813101d51be338926ca8db173429e546b8c6a1a0aa34c5cf09cd519e31a823ca8cb18f421e5463873a0d6aa30c3d50825517e1ff81fca8bb207c946858ea8b7100c0fe545985ae044aa2bc06d0131515633493f6a8a717740f354518b4a17eaa27c06d271551362f181fea89314e48fe544580de119a993c06f264d50a625680b09b1736246c585b4a44f1004913541d96160d8458054098c9a114a9fdd235285d4fd620193e98bc647129f2c3210e5d4e3e2e981e6a7170adc3398084a6fb19e423553278cd611aa3a2c64b0e894c5e90c941ca5b3066c9f452b78cee4c9a911c05b26f9486e23d938aa40b073c90251bd879646f221dc4270875484e32f94288da719bc36948bd80b64fea458c06727c90a161e6828491530f3490948a7885e5122451c03f012922560348094912311dca04488986524ada301c0630c0521ee217938e90f3019c9fa487382124c5a3b6c2070ed921c639892d883b707240ed41f7839607da433c5dd2445087e103821e843b081c10e41dd839207720efc1c903bd07660e481d8887f109c21f41f9839607e20fac1cb03e907ce0e581f2846f082411b445f8852117a11dc209047508e6104823890cb101490d480f88fa5112082c80f02091f0640787c08f6b203c3da4793901e1e4a3cac8730f2920c64398870900721cc41847a990e61ea23b9c8030ee51e2640187888edf219c3b7485790ce215a410c867104120be448882e904f2244413478f91221e3a3f7c8a70fdd1d964588764905722c4415485b917a216a431c8891145002e454800a8dbf225436f460d90f61832430c8790c19165e432859690bf217c2cb485d90c2165a42dc85b0b2d1e5643185968ecb21742cb41058f2a0412005c76500151dbe3b7800a8ee71dcc00553e3839e4f8aa25c67108c94e9e03393a686b310c41ac53cb88f24f2a18fc431063d093e108824ea69b083c9a6421b8c76086a3a6c7310e994b8612f92e08ed710bc3b5489d885e2272078c42f01e1020e03b8082a383073c8e0411383a6044a376c7330dd909de10982768493084412444b1886612c20f2c1cf03c9079e0e781e683db073c0f6422d841e08b2115c20f0455089e10782268453083c1144451885e114222bc42f08ad1a5e39a86968e971cc43a547498e621d223a3c7310e8d11ae218846a85bf085416f4517886a145a112c20f044907fe0e881fe840b074410241fd83a207f23a7c7310e9d480e1e7920288a710bc229444f885e113a3d0c0770f41500633a9400a74b01dc9d253cf84264f3a9eac07327a9499e03d9266a53710bc94d521d8bb64872a24c4db08a5511e1d683a906a550ae2868568a80705a4013539b88fa50aa11ec65f0412509c11e537b820e4e6a3ffc06f24d90e6e2cb839b0ffe218a9bcc0630412500c9bc937aa71b11f49c6544580764e32a21c01f01995106037943f8ce24a22951c68f0d791f3e32e87cf25464d3aa1ec38b28770b3490582cea87301ac04a520d880248323ffc8730ffd50de1708150a86b01b49df47d790061f5aa19c4210715) (q (ReplayFast.packedGroup 6 0x7540e882b501d134760d9809499ef0a6c066429f8c9e0a7c1144a5b99ee296c9dc8d4494b7296c6a482511b1933de52d8d491aca097c6c64a5b8b5216bc52d8195037206dc67b8da704224efcb24856d277236ac9be8dd31a3a35546af8cf31a9e35d403296429b570844b2481b70372074c0ea846f01264f4c013881708620c8468e8d5519e601946a78d5f0a9a4b626d3ccf714b6369c321868b01264f4c3434cf780da33dc6d3ccfb1b1b36246a04cf7a8fa35b252dcd8914b6074c0e88d1d00d6062c0c48341067a350467b8cfa9b13010c6d14cf78d1616a42d784930ad1296e67b809d0082011452d84911ab1296e2d485af02ae15ac2d0853d1aaa357c6a78a5b19e533de67b8d589b0b350467dcd4504aa359267bd633013a025424d849100da51c467d8da30b5e168429e85a902ae15ac67b8d851b12296c6c682551c0d36266f882551b1136166c282551bb533de683825519ed368e14a957899f716bc2d0853d0b52055c2b58dab1b4e368c67d8a5b8a9a147c0cd8a5aa6074c0ca0854fd8ca653f2b1dc5392c7547ee8fd92e8acb3011c0665657807e033ab2ac2bb01dd594615a9650ac8f074c0ea9646aca70c2429f565183aa074403980f2ac9f01a4920564d8b960f3c39d564ba3c210326ebc4810906375a961c07b258522c623c88b09bdb067c2a692fe9ba7374cb25847308fa37b26e9cdd31bb611dc6eb564bac9637c2b19c64d008a125cb19564b88e2381a9ddc68f277559260e981d5085e01140135647841e010c01356459bc234346e494652c4a38aa686cd971b9253cc68656438a3e4fc2aecc04d2bb159062a3963ca8d71e1c441946aac7f193426c93c2ac7b017422f563b8626054ab1cc42f08621282a38c1d3039e16842d7814d28e2052ab1bc64d2c6558d632d8682ac671364229562f80ba0974b17563184ae58be0d4808ea7a7074c0ea93d2ac5b0ca45a1562b84361f2c3c380809923324402880451909324664880431b094f5e02c819727ad58a61f5840cac4f056c0f948718bae0f7443853f18a964fc49d154b38cf201eca5956258616089ab11c0bd03b95886326864b0a75587e2ec80ad014a16d41d281eaac3b16fcab4561ba47e011cae6418382fa060c0135619839216fc3b256178a1a14f2aecc3132bb15856217843309cd584e2dd959eac231bfc382862cac1f021c07f560d84ce037c8f7560b880617940c28200ac13186c3078710ac0f129424f866b24d958162df95e6ac07100c0b881fcac0317940b981feabff13dc425c77b109557f62f28173040147be1fb91eeabf7100c0c081fcabf316fcaf395f7a4ae17baafac5bf2bce57ce92b85f0abe303740fb87b70be557be2f980fb2bdb1e4c43a55eb8ca2512422a95e9818e07b2143c5ab0b4a15b2141c287071e0a0aaf3c3cb016e0772af2c3ff0ec1578e1f1874aabc314242bc852883f30fe40fc55a38bbe568aae6c5df2b99577e9c28314abbb04e418d55db9d12439c12d90c2a47748ec17b55d98ca608b2ae7c5df2b9d4f8e09d93e2ab6f0f6cadb52d18b761ddc96855d78d4e4752623c51d188d575609d853caba705dc0e155d18ba6481aae7c1392b9b0f8c20955cb87c648fc26f874cab93471c3a955b58ba256d2ae3c6770491571605981e4ab870ff416455c1808202628eac3f901ba4752adfc3d70eae54faadec3d724b956ee1e8837f0845566603982469167566445955b9827a009a8ead1d50ea956de09c81e4aaf3193c11447e985521fa427d5557822a55e239ec3cb2aae1bdc3da88b90e795476325951d0d8156d63ab925cab67171c39d47db8dd254b20fcd1d103f10a063fe87db05011f9e3f382a8ab6301dc12347df878a0b4c1b0821905de1f7c14355af8c9e089a3f3c7bf0fcd56b61e8953eab571734aad55a987aa108aad3c7e305515696329864f0e9d0bc610c82f08e7b1aac2e3873cab470f8c92e55a18b8e4b423f7c3e303d11f7e3f787deaacf1bdcab3559f89521312acec64b2785566e1f6923cab3321042945597847e4d123b7c76f0c1956561f68752ab270dac457559187921bdc39c484990921562ac7c3f90ea9102e1b5840aab1b193422a47f5a3a61cea197c32f0fea1d4aac5c5d32382104c02380bf0256009aab3c3c92ace1ce2ac4c6730491561e2e98412ab0b47643aa55838a22044aac0c64f045555fe91f85df05364972abec139063155ee286856aaaf31bbc18c5577895213eaabad45109d955ce0a08318aae3140c2ff556f861a1c3a91ed23d0ea955b62f191feaad719d423255698236076aab3d23b05e555963aa883909f5558e0a384128f2b1e5446255618ba65182aafc71d0ea555762d1853aaab717842fe5559a9ea12faaabc3c50b8202f409381de8fd31fa441d47a38f4606aaaaac82f0f61212642488c4aaa719d42344803900622daaa8c653044d1e8e3be87a2aa9f14fc29d954d809e5022aa5c04d044955260ab871706a9551e3248226aa8b174c92955438ba607aaaa0c07908cd54fe1fd837d084554f607d87bd8f1e1ef2a9dc40128620b0a97fc05b08f2199404792ff08bd54e60d99342aa6f1924a9ac04304514c9e2499326aa6753a417492a6aa6300f4a7492510ae1473603891ccaa5f199411d54138e221c2c16a9412aa5b042416f40818102023aa95c031035254a6a028570a71b) (ReplayFast.packedGroup 6 0x2f0ca328ad4acbf0eb41d083169c0f03940134da79b4e381ab2ec3170632596e0268228ac8b170c8f64b9f973e0d9c50e4bb58d4e2ed2b17c7ff2c5e115ab21c2d7004d1f9e96a83f50fcd58de2ee81ecac6304c4013562f8ffe0034022926d094558ae8db8ad48ecf1d9c4054f4b9e9a3d2c12a8f58ac4b104caff81eaa91b4884a4683b8ac470374584561f80925312affc04701a157ae0f58413008e4cdaaf1c791082156d67a58f5904c2095471f952f1e9956ce47f862d004603b2a08c2d90771314e06d81f695972b2c2708c52863b504418e426f87724884137862cab23037c06e8af8ab172dfc0438a64aaff08048e2807101d955f61ec82f929b155e60258456aad3007c0c755638bba423c26f81eaaabf1b9c31655578a0a423aa9cc4df0a091ffe25287ff093954be0368246aa3f03740fb54eb88821502907c5c3241d535617c82a09a6b176469a54c38176567aa5dc26f29cd52de06e91e2a95b035c8e242858786568414288b9072a52ae3bf840ea92f100c1dc5495809252aa6f3c3db1bcd52160b081f4a3d71a948f59470a8e70f640a380cb03d951c635295b2a8cf172caf35465a422172c91895e6a86f0dc420854198d4e42aaa08c3ad05414ff6150826b05994fe609c83db03d94fae1ed8412a78f0fdc91e4cc988e63322094c039025131ee3328c7a8f2f11fc3cb53bf839e587a9dac05b2c614eb623c962ea73300d4b15538d88fa4e329c4c6412985204e23e8812992311f464846c7801e1b1a688c6511a214df61fb8754998701ec661534d8c6658d2988c3db2af94ba61f0957ea5b30f1cab4408180560202964c2592a3d13c624184f084d300f4a5b403b807652ea0e6c10d28e504160e681048417082c1344d7d879635f2943c3f32abd33561e78cd49e8b01cca0c4e2f807a53aa715c0672a5d387e2e195909c1b11fc9d64e07807651922b2c6710ac937c603595389bcf1764ab14de187fe4fa2433c1cf10cd21960e888649bb70f540f44cad860632b264fc651193d375e02894ac9ba70f5cada4dc98bbe578a6e2c07b26f936d6028934c9b5f563c6d5d2470be1367e1ff95fc9b2f34c40fa871702ae15b26c8c5bb0be135f62e496229aab178c2fe4d3983d6586c0684d35882607ac05292729a630fe43a94d2d879e172c3be91e903b6555c9014d278b8604741e781da9a2b0efc2044d11889e1774af54d0d8b8a579a683d1df23b207d4195875289c317242704cff87be562a67bc5bf0bdd33166638cc50b6933be96481f499db0d9420847bd83ee1ef407e4ce782b607d2671c57d0be5337e2f78cdda48e1d4a66dc4a90b82165a66bc17108060d4266ac5cb03b9334e2a58f4499a31aec3a644e181720772268c4d109c216d2664c0310c6a486c32e8635269e00c443f887d24b64bac21e85792c7907ce94381f2998719e493685e5049f093c1004cbf8a1257fc2ab4cb5805e18dc90d41298a420bb40944cad82121b92654c05b292d329692d87c5286d327e0279484993700f4320843c99230964a334c8d80d6041c0d9818e98f7503c9cc94d298ef056c0ae8b0a98eb1a3c638c6710d912c9632593b4949f32e407a8cd6937f0034944494d84f21db211ec327047903ce03880f2924700f432092e891ff007498848a1892a58da42ac29f03464e243e54797834a293a14fc64129a90a0631a92ec841b1224b1b41c78912071a0f8d26b0e75071e26c929a8053012414f400b9ad200a4005415f88421d6a02fcd4104a63512014d3c728fa4ee40af86431b6a35f47068e2f04a6095c6d18295014637246868029044e3784b1282e108fe38ac02f964482bf296ca3e8ca4814701446d1400b9ad2296c0e981d1191a32fc10b864f1b460a540269625001a00a411382e10016028c6488c9f193631dc654863508fa52ec28f88150f364a3444d93f927fa31ec36d8cad068206240c9819510a9028e6b2825b1a89002e6b48cbf0c9e0a5411382e1191a58946d18051009a1504014800d0092085c52d85a90b5e3374b2893bf0ada002c0e380a319ce338c66a8ced19be375c0af93ac838f34c46938cef1a5a34e469a86352a36147c36d93ea8147028c07a8cc48147028c2a78e1f1bce345431a951b02bf22849fc40a3838e073c0e880a3041608344a688ff12460f2c0f882808147028c07a8cd28147015c2a081d10f2e341c6888cff196a375c32d93ad0a3a525421380a310322c940af87728f2f03d46648cd11986375c9d6805f8db6369a005c5a90b5e15b40148c91193631dc6388c7b18ea32b421393f90a3e040c051805f0a9e1e5c4df800a997f32fc52d8c80997f296c6428cbf1aaa00340398cdb01ea33dc6644d5594b6321465f81cf1aaa336c07a8cc91c06360614d84df01a533760e985a90b5e074403b87a1067a49642b48192997f09846a04c8d94b632fc6468d911b0132366468dab193d32fe52d8c891b460a5402495011902337465f80f5199132fe13180f5197d32266cf8c9f191209646464cdd99ce098c66e4cf7839e075467b4d7d9b6a094c6cb4c859afa321464f4da78ee24ff266dcce704c2336a6cfcdd31b3d36066e282611b0136461318da69afb35f46d782531b2135f612d82611af9367e6e2825b1b3d321664482551909374e13182571b5d36ae12f82631909369e64f825d1b2136360bc81be9aab)))) (q (q (ReplayFast.packedGroup 6 0x1044403877d14aa12cc35686091ada0adc9798d4519f608e252ad31d14aa00fc543971713d956d652495b5157549fe841908b0a3a418a8dcd1b901fd2b2e2e2927e94ab0f0452a85c515955946451803f2dc1571e2ef95cd061a1d3aadac11d18692be6514822307b22be43b08cd095f33e5c1118af92d6929561e08acb03b6138408e8a54ab23177c91f829b0e9d1ef61f887bcaafb088c16652db8b8a0f0493fc11d03b549f612a903a848b5844013824503025c6a7cbc2231a935acc61f4bcd82ea565a57cd6cb187d088e1628b7f04460de4514841508425c9c57c9599048e4ea403b81fd179a0a54ada4bcd844610541bc8af92b32091c03b81fd14521084b9393a907b21d2418595b495f3088c20a957c949f0474af04223858a088a51dc61d0c461b22111c22316fd15ce1ff842284475c94514873107b2088c0e883ff0ae6293c51d82d5179a0ee4b7f903b05125c1c7344a3b845e2f8c7348087147608c4b91903a949f3d1cb69806b075a228c04a822100825ac22b9d6e3044508be93f8c2484475c94514873107b215cc20c822f05aa088cb778f9726c60a2414983b92ca20cae5278c8084470b541ec83532e365b4c1118d4925b639a49ce80f51e01088eb7e822316ad08be57c822f04925624ae39599048e54bc3368077065515ce1ec842314525c9443883a707f649f493395c72b32091ca978f9700ee4d8c14a95bd0b3616642b995912ce55ca6b488b2cae4b5c941ff8b7f2e52309416a8bcd19ad5ca6afe8be304620c843948c6b0e3a412cac490aeae4f0f6438286b70e915c968fb8b2c9f2f19b47cb5723ab12416ab7bc3a708455a461fc82d506a65c6c38b81572d215aae33496f70e4d588e05c81d894535aacb118a2907fa30fab90c5a5017e02c2b8fc3cf09c15bb668388ac96830f3c9044a29ad5630fcb1184152c460ffc1fd841916825bb412495992a5e19b451456edac460fec1ff970516821064826823117c533be2848ceead1f169c102567b87f25a3cac75623acf65bb28eecb092c464772b8ec3f32b0959ee162967aae370b541a8571983363942b8bc08719015c5606f8f60ae27080403891c4ae230254451804103c95c3e456970da3b24a1ab80c5a304015bee99c81fc9f2f1a1c1ec8f968447088c9e256cd807e025ab3dd6fb2cf65aac61f83790842091cacc807703fa5b32b6bd6d71d4159ee5bf96fb2d5630fcabec4211af210848268d7b2afa40e412a8253214a39f4345849b211d51ce2ec94729f2f088c32283169ee737447128e4984c632ca5e6c2d5179a0d540fe8e3d8cee01cc0424bcd83a20b541ec817103025b4c95a936305120ee46418d4b04c6359a514d5911c910cae1958a29179a021c1b48e6886575c0419580db13fe0da482d432b9c7a59ec1958f609c9339247cb82631ee549f6612927f165a40ec1188a29010e05647348fe100d649f4b69570b80d24ce257ccaf92e0b5c045e64af9ae0a28a457c808706d205647f08e6928734e04a1c5705ae0a0fbc81d836918a627fab84c5170b695c1e1299026ae0b08c4b80570387f24a1c0b0968eae032c241fac3f518a55bfeb7e82890772320c12b8d46adfb5bf412e825720495bf673382511cc92d5e5ab825904ae39ca5abd04504c6399a5a0cb4116ae2b841f78c52adf75becb764dbd9966095c6de56fb87b25be63ac8422adef184c34347a3879e1e8c90456f585fe0ee293fc36914c93d1e0fe8f4180d249fa71ece3d1e82098c7a356d387b201acb698094ade74404750825d21915bc612f9024addf0f64a5196d384425b4ab76d6ab187d5bae035818ea5b735247a783b900e24b6ab74c011031d5b9e036948eadcb01b440b56e387fe0f6421156e1802e033a8e8c46f0d05314e62991d12b1d5b7e2908738adbb52ac45c56dbab0a2012b6cd5c724ce091c03b856eadaf3a3c12a8ee0adab03743de56d380820c52986d30d0df52abe4f68367155d5b461e18738ad9f03bcb66d5911ec55b2e532837116fd5aee99a8d7aad675aecb5956c9900a1042b59d6b3059d5b1e38b8d30ab6b5644ada56c58ec2417ab59d6ab0ec20f7466883ed15aa0f04b59840ea83f0f04a0f56c382e606fab60c14106355afe1bd8d8cad7b547c06e953cad7704e4b5395cd18dd5ae60058cb9150e02e45b85669acd21382686cc650efa3432b5bd21902a95ad62829052a83f507c27056b187b25ac2a56d4ad01f546ee05c91baad67201c3be96a2ad630a8439f831aad5f036c8f156ad87520a82b55d6a718dd5aa61e084e0ad4f0f0c8e456a58b3615aab51cad509c23172b50c06900e206f2b4fd1df2d3b0faca8f569b95e2519453d5699878652dab4bc80523be547ab4ac27107715a4e0bb84630add5a46698968fa3a207d2aa4cd312a9207d2b46c59b0b5613bab45cd791af64832b44d23119a95a1e3b380fca80705bca01568580d20262b1bc0cb2c6d5a0e0b49582ad0307140df967f80d602629b8c50d26e159e62e583cf2cf2076a703c0e71c0d59f6110813d0635530ead08803298557a60a195e8acf73d3cacc903aacf348c49015677a38a0294abf567580ee0212b39cf5714ca59c6635857918c959be3858318acdb04c40a18026acd730941b38a64acd31e4420756678636375c2a054c38b8e1aaca615665804603aab31c4ad2afd4f8630793e0acc3) (ReplayFast.packedGroup 6 0x56e68ec958e9a2b477c68a55b581ba589aa58c6e10e4d525e2e4959ea90b19ac31653af84463022679c40319e54cb637096090e4d482613394969a2b201468a4773879e4822091c3f30e3a4cb49434117822e048c3b94af1ac0605c45788cd68f47192411542ab82361e8a153c2ab072a0a9a999c6450d0e186c38652098efa47a490482eb24054c261e385c5024e076a93ec5cb024e559a8eec04102953dbeb8f923128e135261f894849a1b183c3864b5782d20b7a589c3f30ea92c268e48c3e95f3043416f47b1816e1ec4a334ae18efa076a514c051296127fe322870c8ffb09943fe42fd8022006404a4245892215aa117c0210026033a111c223045e1d3411189ff05fa56d4122822e860749f482b4245ab9a0b542ef96f907ba100439881cf077209c409893af2442586c94883032e360b541a989d72c22009c122866900d62d5cb488ae085fb08bc11182fd0e9b0de416746ad886a10bc29d42fd84460b3c3a682232b6a27fc39883dd045e0b5420082fd08461ab42ed96f90e0e1cfc51481d30b6613bc6eb9309062928a616a85db2df21c1c39883dd08020bf491093af07724a4415783532e365bb4008800d2cb21c8c0c591c50b4a13b427784450a0d1d3611195b513fe1cc41ee822f05aa100417e8b132a7e5a3c35685db2df21cfc3a681d503a616cc65c84ef145210bc6eb9691062a084411f95b88e9b27fc11782d52b6a0f74b4784010e624a44b9446ad845e088cada89ff0e620f7416a840105fa58ac65c83b905623c3217ec2fd019a07547b742fd8092011c18a422f93fe0bf4ae796d313fe0bf4ada8b09080a1ab421089ff2b6a2c2420282fd07ba573c117923f2b9a177c0e896b520a6137c181874e8d5b0f74356842285fb343417e82230e9a2be4b6597489a1b0bf411196b90e9a08bc17e822323b91d36ada8b09080a57f439482fd04465b2cba68f0e85fb1d346868af913fe088c06985db2b6a2c2420281d107ba1cc43b0874b2d8a0bf41dc8271055e03348e281fd002200349994d0d9a921d366868421044627fc06983dd0e9a137c8474d0d9a1a08bc11196b12b1639a2686d5b513fe2c2420282232bfa0dfcb598d0cae9b3094ba5c71d18d534365e18d0d15a95ace38381412d6630ba686cc252e96343445f574ba50e31aaba4c3891e015c8e2828f04ada72be4b69430387ba1cc418183b90562416ab69c7610d5a417ab5cd6cb2da547765e196b91e012c26584822313fe573c8ee8b2d2d965c8aa8cc19303793dbeb4a95189e2f3c5c75280f51edd5d1e1f68754add359acb7480d0ae8b19cc3645733801a0532b7cc3dd26221d3ab76d2d72e5959661ee80152c220c640268316aa335964a8c56b380520c6ab35c017001a0342b30c3f903e930be1ee87070bae1d3a5d5c03f28ad2dde1fc81f693ff31bc5d595b513fe088c58983d106fe1d645e183cd2cc2379c6178a651cfa021c3538b76ac8b11340a4926e985f1014617520f8baa13bc2d585429757088c5d582ce9a0f580c15a8cd6985f5c440738c2e96ef59145bb4c2f80d607f2608d72d00860c524ffcc6f13fe2c4a5cfc46f1c5d27fe1e889ff06f256d420096f893ff27fc589c223059d27fe4ff837f1613562cb994af9acd630fa55dc8032b4108be1178b7e955f186c34349ff95f22eac5578b09162627fc1b38c2e955f2eac57c875f20be2abcb358c10955f088c5cf8aaf1bce0fc41e68d07100a22b48e7920f18692abe5cf83f11a0e1eaca338aaf157530be3ae905e975756d41e883fd2df12be61118af929365d14b598bab18222c4c61783f10eba417cb7695a0ae8b56d41fe87592b752be611191f715f15a3e0e8840102e2335c15a968f25215d0e12c8ea0ae830fcc91e573f88c2128ab9ec271018250a2b9dc3e708113a4606b8e90ae731924322831aae6f0f34aeb5735aa6e0c6ab99cc25165a1ef606e87bcae631434b97c44124dd1cae33b872aae5b0c54abe8228a63301a498c572b8c9e1afa9d7c735275d5c9e28697258baa110429d572381ba54f4b7f57178c321afab83c18102f6009ab7fc3f12a3d50463999410addf19cc40b529d8baa4a72733ce731cce095473256e3801a03b2b70c00f01291ab63568dc8ada7108478856cb97865ae605b8ad4ad63228c01f8017019957a62ee83db2bd15a6e370868d0e1559ce28a85b4973f2e7c5d55631877e103a363cde707b6073c2ee949b10ce1b1cb1893eaaa3355f4a8c8314ab6b088c5f1960d178555261fc91df23b25522abec3150ca60c623c9c79301fd525e1fb80df09521fa298ec2d5292d1f9e13387e699df15e46775311862e193cb2e4f978166495274cd311074e56ea3b7c5a50ad508d6020814c846708d4119876e831301c40c44e918bca0812154c3f701be0aa273fc3ff238935162ea84e699e717940c282048f671ecc4624af9ad362cba578ce3d06a929ee5e280b715ad29567488e7f04be3a62514caf1016e29ea443c5ad0b3e14f23d8c7b10fc20a0a3e3cb571cd240ec12d90568d5b0c34ae642398ec221c2111c22314521cc457c860904721a6435d829b059a5ae49068d49071118261ec95cd061a564211ccaf906ba088c51487310e6e0f6413c82e12afa0a8c1358f9707120c8490685a11ad21d3c18687070e0a0c2c67982a11a8218ec01c821f0f861f1c8fc88872b6a)) (q (ReplayFast.packedGroup 6 0x10fa8cdc0192e65458e8cd851d22c560461e897dd0845603e3548b3eb01b14ec2d185fcb017508c2f658098eae1d2a8e5c5cd239553561ec83ad29a958862e585eb109a480aa03d6210d7a1cd4a0353b196824ec40fa5807a5b24ec4673562b85a658aaab9c2d506f655cac02c5f130071b54447886eb00319ac23254e78d5e539abffc6b50e061d3a459ce1f0dee22cabfec3c703b55fee03992b4844f0894113800d0c1e205aac8c3e12b21588e2e496229d330dfc74c55d58bb2575265ac26119694eb601793acaff30f542b95683825e5a0abfbc5cd1aa9587632293a88f9f0f1cb0e456580f21592030c0670f9d00ce030803283e316f40f852bda57a17babfaca1f0afa2f02bf9c31728920c52bf8c3cd0e715fbe9438b04afdb194422b57eb80ee4d0a235c07908d55fa600b800d0199434686885f0afcf19e431655798bbe573418997de89cb1394abc57e58f4215a2bf1c26104a6442a13ac2750d2d5f861e192ce863b0c742284eb5a2ae3ad2be6c3c1259d3ad675a97cd1da15f7e1ee874e99bb33742f857dd874e0e7418b57db87da4b3abecc01f00220342bebc5df0e9d5f561f692beafa702ac1dc42d780220b5c09a972c835f02240d757d18902454298ec1d126395f3eb368412af970f040ee5157af96455c23a916eaf9b11cc76057cb88f612048a34bd78b7616e45eb57c9abf229ca8e7c3c3239d5f1e0bc971aa7274a6c227876b0ca20c6a69cc5df247e029469c46c58c964e4c36257c58c8a192418b57c38c8e1152ae3c3dd2b8d5f062de85b918715efe38e8c3caf7b0f041df8a94af775eec522857d18655eee2c18575148d5ee62df85bb0b722b0a18ec05106395ede593857516552a162df85b915095ed61ee96110e9d5ece1ed814300960792bd8c5db09cd5c2616b83b105b25c22bd7c53d0a7e1c2422957ad87ce4b32bd5c0b914d95ea63279534af4f16f42df85bb15912946528857d0b0e312a181c303204d09be1ec826eaf4b1c0429f4acf8b7a16fc2dc8aceaf4730c45d68d7d15795e861e083c315b15e7e8b3918508f63b22bcecc9f062d5e6e326844eaaf31934abc579987b2577abc3cb152f0e2b8a54bc3c1077e0f0c54b57979eaa3c1407a8e6eaf2b01bc87dc043013143463db81f4a18302ec05b8a74a173010cb424e8780c608f2740c1b3040129567438ea91d0209541308a549d533a1c131825914a93a06740825b21713a1e7438ea904a2097452a4ea9a1f6094c7544e87a1a2430412b8e86af275e4cbca825504c23a5abcace8504b642fabc9d0e11da2094c886431d87b2012c027831c94bb5dfc530857514b95e0ebc18c3caf2305cc2b5578f80e201ccb8d578d8b7a16ec59156dd87b6073cb21d2212c860ee2aeec61b0c1e1c2a9c2d3852bb95b461e196dd2da15e2e5008583164d5e261f581f78be21edc0fb578786ca2c2abc2ca4b0b0630da62bc5bd0b7616e462b57838aea30da528ca610af62942b37c3190dc255f6abe966eaf0320c42f9577f8afa160c6315687ad0e1042ab4c0172ad15df600c800d02a55dee31386150e2156766e4959d2b450bce37782f2aef305d411f8356aeef4d7caa581e4aeeb0d14948577383d21c42982cca9260a13c2bb8c6530e1921560188854ae9f17640f548ffae9e23fc316418980e2062a074c0e903115dbe2ec853caedb031409b81e4ad9f0d1cb674e4f8dee049c72756e180d25b8407556e3801e5b8abb4c00f001a03aabb1c043012903a600f801901d1557e90c955f0b695d86128902c91ff23fc01180e8ae0b0facb5e56cf821a1ba416f56b38a0a3c92b48c0df2aed58deae6812b2ec2580a15ec2bd06b5562e123952f00ee06ea9b0c5d70a7548b63258712a3a71c5c916504d8bba04dcbb148a98fba22a2457c3c306be387c8e988ae824705840914f4782ee01a40e14b0987be58da3d8c2190d4e1ec23a4c22318121d2461f83bd16111d263a48f4725d233441628ad517c60f1cb484f478e920b147a3874907a641349b08be307ea2cb29b0c37d07fe5acc612504d96fe108ca9f905f07fe0d84b824f478e920b14b678b7f0e920f4c11183ff08463d1cac58e7c9e8f0e1c7a3833d294e4134020804326c240e412a9768aed7095476551f3a3e655da3a4c7492833101c16753afaaa256bc9af8db52a96483a3a4d3af0e9230fca0c8bc2aed34ccc8525767843240e2a0cc22316fe0864bb380b30176495462e4a7bab86108a3a4c2cf17862dfc111821914f60f5c81c95512b5e1d2253dcb7f0432088c81c97672b5e506453d57679e224d7c81c57659e024d7c8135763818e079abb0d61b1c0d5d7e14d82caaebb0f0c39d52f58cea4bd2b31c5a52cc50bce08a82f2aeb70d8c1795759801e007c0a857578bce16d2951d23325452f165da8c5f0d522f125dac6a5176933461f08cd0aeab0f841dc57298baa13bcb9484ecaea7194438857518c9e1af2ba7c021003603a2ba4c01f003203b2b94c4410a0d1ebe3d792d89edf0f3c7b756d3808e052ab65c6eb0a2a0b7ab5cc491012d316662c80b915a15aceb5996b5abfa1ca2b59d5fd2e9642dab51c3c1239159a630f86250d910bd600f8011019d059e37782f482c70f04b34400782ce001c0b15231a61248c470f480d8ee62032b48d6a30f565a3e8ec937cacb31a949e3562b82ba048ab13c2db06a9) (q (ReplayFast.packedGroup 6 0x32ac689872f25be34dc43e92eb281d1e5e2d6859f0a7607045bc466186320bac5a541c19ac2343c22c8ce10e661cc433084a1103e3774650805d175e194ca8788871a121c4c3cb81a50a3e0c2c0e093f11b8e388412b87a11b612ebe687881f1bba19846b08459094233842cf85ad0a76311c70e481f8cc2207c649825b1b4a5d146f1481f903e198439987311b762ebc329950f0616221c3894bafae5619845d78ca304b636ccba28e26975f35842d6859f0a76343c3308459094248e45d7986119552ebe67085b10b3e1cc428e8c490d4e1a945d79865188548e66b08d0f08b21284ba285ad0b3e14ec7168ce1188d36ee647825b1b425d146e5481f9a1e358422c8661094233842d8859f04c6324cc2f972b103e194ca879495110e31e42778c730a3e12f4621481f99261164250859f0b5a6162330d2dd0cc100060d3854b00024fc2330cd0f0cc2359a397c06b03665d8a330cd610b5a167c29d804319c21974c1a86611bca207ca078d37294e1984397481f99c2207492d803b1a2661bc397cdcd04b236e4a278e2c8cc335842d6859f0a7611642d398730cc2207c0ab854d0ad661d46b08ce10cba16b422c85a702ae15ac39983ab07620d44397866f1b7609646e54dbb9b42369469dc51d30e1207e3309873103e34ce6a382591a95348e69182591a49207e39a881f247234ca40fc043294d1986c3998351ac216b42cf853b19c2198440f851d0a4237a46948d0130d206dca7f481fb0e619842d384591ac216b42b4859f0a76010c40f983f294e34ea40fc5a708b216b42b4859f0a76610c63182590a9636ea330cd610b5a19742cf853b19c2503c40f88630cc21474c3b46619bd2369436d832d0cc161de2a685a708b216b42b48c62b0eb1cc46368c630dee14742908c0706123402c39d87330e9610e2d384590b5a15a46e798431b7d61d66b085a708b216b42b4859f0a76513c71898431bc561ce6b0943519c261cc32e98750a3a513c6f15875b0e2352ac39c7a1289e34cac38c1a1067d24ce39a8733126618b43378de296d72dac5b186f7168d61be021830903720bf40a852dd8ca64b72c36cd0f1acd2d461a9825716a161a66d298691b7d61ae8fc887d305561a60339212b0cb0a4c27757458e6a5d12a78c04d29e1618e4498758b0c3096c6dc56538b5a167c29d85a708b215a47148ddf1c16610c8544d0f8c92594cb9592f30d0e19a46708de31c1e389c71880310c724f2c40e925b0ae200ec716950f1a1d594eb29985b89361a2ab29c64908b2169c2cf85ad1926594c65586870cd214ec64e8569195e610e28e983f8a96318ab29c64925bb1ccc398950f110e1c2a670d4e319c134ae398875899c3359cc2d8ce11aae11ec6414ce1b0b6010c67087a3145234acc1f8df29a57616c6708a2900861e8c69584731acd34aec1f8ddc99c311bc04e985b25ba3384a718df299c36184035985b1a5601b46d4806919c2169c1d583b12ca608141ae8259064e0d4406e8adca5bb61840ca82e100d601b4c3184772ca636b4697832704b24b72b29d85b08de167c2d6983f308653ec04f9652b0c7538c6b35861808611bc04c585b88de616cbca9860b0b7618cc2e985b1bba169c218820f0b3e1cd42d883b70caa4bd471097e71b6211bca7d929b14523824c3498651c3961a6170950f061634246e39867834a22f2c32c2e10b5a1bbc9ff83091b8e022445e5863b0b6120c6ec98390ce2383ac30d85b192660e43388ca6b0b7616c240846f08fa5e5464e585fae56328ac2dd85d30b632842379794b0bb083c3249484b0b711fc70457e78e6a1ccc21897e6b0b332ac29d8c46869f1ccc33b834f0e5d615e39986770e4953fe02694fea77b18d424093bcaee31ccc3989770a7b31e0c97593d9261d5dc61859770a90b1cd4399843129095016a0293bc99cb00ac23d921b032a06a403080f500e23392c2ac1a91ac1614e0d481a31a096146318921ab09f0aec367584d805600b465b563b80a258eac25c05b10fa47e411d82a30d9e372ac24c8911b85611e25e92ecb08b35acb95c7350e625caa638c73518e15cae14a972aaa0f1204a8358439b8611dc6e058419aae11dc6b0583fb07e11cc23b8dd8b07f37bc23e8dd4b07b37040338da0b077183c39258398e6a1ccc107842f0caa18b2c1bc65d0cbe36a2c1ac6350c663792c19d4fb09fe5422c04c3d7301160362e6980ca1f701b487d58318ca2472ac17c14d2b76054ac16c6a503e160ae31a8473269d60a61ea81e48cc3152c330871eb04f0bfca9642c788420b1ac12ce6704c2096c812582387d64b3a3f3c0e30fcd5e261e686a703e131ee06e97889133178c1ff82008ff300c431c843c887f190421f421f807218fc10f47f784a231ea305c06b0082026a301c32706e61fdc30591f90c05182e3fc87f7113247e430558218ac655aa96ed2dd274d5bceb79825704a23a3a7eec2e705d23f72c0fc4ab09d9607619091f9274d606e0348096b0330a4c6eb561f8526587a987c665261d182e37d860b29a540ee813903b04a639a2ae4c03d043d432e86a90cb0a3a433a756c3ed2b92473a6d5cdab2b293a8e751851d1d59605e2e6853ab02b094474a58138be2491c69851af8bc255ea8b1d163235d5cceb998e891d56094474d5733ae66097412b90c2ae67434c12990fca5e30fcc66e443fa5e2) (ReplayFast.packedGroup 6 0x10d4c0b44e9886610bcb0a84e90d3202cc659d6892c99312628e851f2cf1311e217907098870cdca184c178c1e18643604b6380da4fca5a8c7072ae527261e686a70b7a1cea44bc3d51a692206ab696b48d3f01148fe46678c72198232cc68115c514d629a8fe30a9e41fa29ac54d0a963fb2298c5311f4a14747d845318a42147c836450189b2192c22785350a621cfca0385f50a0116465bf868118990c2e01e843c83831744c0440019ab607045b1972b09122d444e488970b221a7c0e08a290cce0c2ca87983919c21ccc1d2873107620004abe437790d617c2000c65905c21464000837730a6310a1bbcc79194632cc0d39395266a220420383768003098c12c8c79192a322c0008677195d2d8e5a889c9112e16446708b691a5639225a8c9c9038228a4333830b00a233842d383ab0762125c85c90fb2f2a0264a7d806b16d255ec1a88d23040a312c60c8161163127262c8869f0382014467085a71392125c623809929f601acabd8d2b189637f42a68d3c9393225c34f81c11452199c185950f05c260e432a842f19c21cd42d883b70b4e167c10789c916a26174bf392f51a1232846d898671c412d4664a8df3092a2d424e4c1c1139253ec24a8d669393225c34f81c11452199ca87983905c2338428c89c9092a34240008e210cde386a4e4c8970b220704c1c8ce116d234ac712866d1b79225e34f81c11452199c185950f3072338467e89c9191e225c0d28dc730ba19a4336849516a2373cc1e94fb0a324fc24e4c69f038228a4333830b307219640288ce1092e0274bca809929f606546e0806b0a320cfc6924897838228a4333830b0caa33841078c8f112e3704bf3848923ce368244bc6672a1e0704514830b19fa323c34f8655085e1cd439988971b9e4f2c411878909e236849838dca912f199ca8781c114520c2c67e869f3072338460b45918d3e070451486670616543cc1c8ce1306614644e4929b092e1254244859119fa323c6e081a500ba4fc444b8dce8b2314642f482e10b22312463c8c9500022d8c6574c49b0a6098c621d201141516466848ca11be6069c016805d27e2164471088590cee1e249da8db0982f19dc6d084f104b6310a4e4c5a70b3e1cbe44985fc8d3f338434f872f1126385a397c6672a1e34140e08a290616370c94d8497092a1224397469f8cce0704514869f0dde375c67089c90a091cbe64e8e091bde1cbcc29802d04c6614470549c9a8e61cc42208ac1189a5884627469f838228a4333830b2a1e1ccc1d28731076255f2333c1c10caa167c39885ad0cce53c429f98330d3e1d6470b469f8382375c333865529e2167c2d6853f306653ec24b84952a122c2426d84d91ace1224217869f0e621d64659469fb09a1cd4399869f1c5237e46898631034a486c12d8db9260e38b234fc69f084235ea34fc7310ebe34642908acd18d230dc1e791c88ccf070433394fb3066125434f87310eb2389234fc1c10cce53ec2448497306660e432a842f0e6a1ccc34f8c8f139209646459307194d272664e85a70b5a27245b1c66f194d1a7e6b081c13072199cc1994fb09121a7c13185a70b5a272433787310eb238ca4e4c56916f22df42ba8b7e8d3f1cc43ac8dd08ccf0704c1c865914520b8467085190cce125c24a84890d3e323c6e38dc31b9a3704319805d1892373c33b8da104b6612cc2448978cde372a34fc1c10cce122424a8497074a28a41d88319026a0504c1c869f0cde606444b8ca704c619dc50581a9033a38446f78dad198e34bc3198ce4912f0704c1c86771c1232846d881a904ae282a34fc1c10cce122424a849714520e941d8831902821a7c2d385ad0ad238246508df31c4206a42a58a608d3f070451486670882122424b83a507620c640a085190d3e098cc2a8a0a8d3f169c2d68569038260e432c8a2905c21cc4c2f8cab195e327464a86310db610a42a586fb18b62724636869f112d199e0e08a29074a0ec418c814119c21cc494d809d0cce2da4c318f728ccf070451483a507620c640a0809d30720b84670985d0cce372c1d883ab0cd219b41a98b630b4e16b42b48c8b195e325464e83290a96305a68ec48d2889343e6fb8e310a96383a624c6db27464c6c37d4c4783821234bca4c438f0660749ec4b638cce19a43368e311c1e372c6db88bd835222f240fc07b2715070640f81c116c637cc32486870cce37da5a8cdc107560ec4334866d1bf62d446d44b63903e2d8a5b5c73102bd2d8ec2e8d66903f070440f8dd518e2378a40fc81f16c62daa5d7c06b1a392dae0e08d57126631c46534b6383822d8c6fb8031308a18c40e08ce10e6a5d146d4983704b6016c5b58dc1242637ec33786cb0546488c0d48dee96d7070467097711bf215c46f74b6398e235ba5a5c2a3195115c62b8924325bd24ce2489794903f07046f5881f2466381240fc4310e6a1ccc107862d0ce238123cbc6a50d4e2eda34fc69f10ed07060e08d5a8e5f1cd439897508cc300dcc2341c1a5ba61b432e81c11ac2343c22c8ce10e66167c39885ad041e14ecc1a87971bca1a0c43e888125d61feca078d290cc21484680872f0942324c5b593cb2c7a0b841848de90a8e15e46df893306e6183c9f246619bca16b42cf853b19c20e941d88b630942010c3978d01294e19846df4797b0da07046b08cc90cba33843cb851d0a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x387600e88e513360db44bc485584ba215251dc01d133510ce3b0909a803b28ec00e91c308ba275c219842f01b224142ed86bb0b7e13bc2f880b310d61df495f838d03b928ee22e8a3b0a0a422269ec08701f913a61fd84e8928f0de4956491987ee4afa30ec38d0ea913a61bc94e480471b74495401d803a008c00a8095123213a4b1c861c92735b5c12982612235188e0e683b88c3b117428344319e1a40cc13e90a68047117401189d7120a16fc2f8886b0efa58144a9402388ba187430a8687002a08a431183d5004634f435f87591d3229ec21885dd128e24e48784431882606e421840239bb60f5448c8015004648fc2ef95cf01a2137cbbd874e9c3723942c189c49c2f0fdc06f95649c0b1ddc39d4dfd87e64afa4dec3eb2c6110c60ca86150862005484090a51cfa481c1168957996a40e24a3c94712ae1aa44de4deb87d2103a6f4d8030be537961c694709bc741cc841854d1fc91ab62ec86ac9bbb0f0c9664dd182b63fba6e3c5bf0782608a6ddc5bd1b7536f616a972c9b770f0cc114db9899210326dbc1271a4524e649c89790432254a6d9c5bf237936a6129902c9b4f0de421149cd91ca15f44e64d3d8c2a189c3868de70e15348e2988fa899c310bc21a976e935b0f8c0f6431987a20c624cfd4710d4a22d441784c2932310bc21a87070bae150a4bfc7610e9125c62f2979092cb10bc21a895b8bae14f2497c731039e177c90c47918f22076a18cc2d506f20c6248fc2d506f223e61fd835091930fb496646f3a13641c428f8fb4897b5bf481d41df897a148c0ef46cda48e17aa35ec5a90bf918ae06e8f5c81b303644ef432ba4820caa22ec45d09d3185430e868689bb17842b4445d9a4611743118615086210bc24e84ff09ba1af42748991133e1a946b486cc89d313fc1f6862b137a12a4acd956512b6035c06f93e9080a259226ec623085e10c424e861d0d921cc48588d6d09d1117647c8615004a0054313845d0bfe1bcc46485e307fe5fe42fe84230ba2173426e83d307a260bc38989df0c2a00541168947085e458c878913f1fba25c2464c02308ba0074379957101d610c421784a10c46187430a88c91ba61b046c482c5010a24ac49c80dd1e952326379862b125e256c1fc923c8de711742ff85cf09fe17f437985e31191117622e8431085e1d5c48f8893093a26b248fc45d086210bc4bf87570c46185435e891f09d207446b4862b12b734f44de491f8bee17d420c87570c46185435e8431003a0054313842f0046247c6f088992932348c2508095036605cc4408ce10e16369c687895a928f1a9435389469b4f10c421796531be926b631589ac923f188c30a86bd0c3a1b247138023003a03ac21984351a7a247c06e8ce89a7b1a9449789a989520fe44d1c0dd2ac923e622e8431085e23e44bfc49d135123e630a8431002a189c21780230842106c47c84a109fe369c03f94a706fe0df40dc88991a7a1ca467087110382268c209897e934734f403f80230ba625feb2b8905134602e448f87bd12fd268e31186150d7a10c479c895b1e423cec2a58f2c91f3117400a86f31192178c2fe85d10ba6173c26e89ad263e23e44d186a501723ce2379c45d1bc21bca6d3c431003a005421780950941369629a8fe69a7b10c421a8d258bc215aa691c45d1351260e1ff951289bb188c30a84dd130534662f18d098ba617f2670c42f086a51b2663c4052bf9311e2cc841293a3154c77b445d802a0074237809908b926e68ab8479090611fc8a449b388e211dc75b443f807a10fa4cac42f086a4d824adc9b30d4a274222ec95b132a11c423c842f08ee117475b49b188fa3b0a4cac95b085e10c4237861d0c2a2654758847d0d0a3b0a4cac95b085e10c4237861d0c2a120c23f86852291260e2e886bc92b710c4217894ba0ca41d423a8e70926b0fc486840d981b22412315c62b1233188c30e86c92111232600e96648de73d8c06e89188c57036431586230c3a1bcc3648d6e8de7188c30e86c909d242c2366d0ab1ad613a2315c1cf120913a621984350bea17dc2da40d981b211bc218801d002a10bc22e84e920c2419c23d80991cd513a606c845d09d211c4239909089d30364218845d20ee11f483a445d88de187430a8684822f0decbe340d981b2045c4eb44258a36216a08bc9a909d2045c31584250d9a312422e46cda10617dc84d4425884a1b3236ec0dd16ed1b364d484e9022e11767b789b0884b00540eb8023135213a4067862b1892109405c89b8884b10cc21a8cc51e4617d47964117998e045a105c4050401045e4eb80d98b9617c436689b90c561094219842f10d221ac43788750fc649843be91e919c21e3c4478b4119aa480cb2681150166199c37786991022206490784ef1192167c2d094650d3602d406c86f30dba25c449a811701be0a9c07e825b0dad045e4a583cf0392256c10582c5241a20044ca83e71305036631e8da710ee045c06c845d09f91b3631586cd10d61df48f48cd5097a5932366c5cb0be118ae3158d0913ae172caf98cd48c5702dc6238d090e6e18ac311861d0c2a189c217876312a60b14ad989610d9a037c7bd4d099a12311c21785f50bee35446a792189a1310bc83144e989fe13a2672c3ed081913a62e784e899c31df48f48b410a46480a663c42f086a1734663853d0dde0454b3c4cc7885e) (ReplayFast.packedGroup 6 0x591a0c1c0150305277e00a927093af0054b0849cd802a49ca4c4c015262925e600a92d282ab00540aa462d802a18b2013c015004d259632f805b0c6e09740178965282a25e404783632942548a4bcc6372741259632f863704ba509a459d2890c3212c23fbc7590e911c4e02694b48cc34c0ca8d45018a0239b42388e6a8a0311fc23c906086ab16f4702430b8b8622ca11ec04508a1026e185899500021ccc1d287310762275c280809b047a2dac4ca80010e660e942d383ab076216b418b8bfb05d64a0495b856918961c4c1aa86608e2701dc305938b12f1198660c871d06c2373a1a7d48f06aa091a04dc23d250208f4330809b0b5a16c400085a70b3e362c1a785010e261c5c4e64713847a026c2d680010b4e1ccc95b8d9c869f00042a3854b0a9a36741a78d2081372654185850100020e941d8809b28920c545a38015132a08f428087330e6a0844185809b0ca218b4a2485ad0b4e19dc2b486610e261fdc2a58b648fef37041738d028e27277c6e7409b932a2dac31b823d0cc20c2c2808713186a0bac32e934f009e21f444192eb0f0e503c6a582e9275a34dc655807701351c4e00083b1074a265418b850117f51986185850116d6265400083a50762363c6e1863704be1fdc6f7934f10fe1f149708d0528920c5c64c8b468617140411e8b6b132a19846ec92810002363c6e1825f0c6e1ccc3988def27124d3c1708c9910fe496c3e2830b1c5e248c28c87130c961aa470546618a0208f45b589950fee28ec31b86611b7e375412f865d269e21fc43e88830f8a4bac3c392e1281e4eb46808d290c16324a330cd4b0c6e1ccc2d385ad04be54c43308965199237e44c4803d0c6e1ccc398925b0f8a0c2c7178923043a146417087130c961aa46fa49658c6e1cc464a8cab27124d3c170887f24b6259418546618cc2355a4c4c87f2c6a4adc6fd466184be52f4a9886370cba4e249a782e110fe21f492d92eb0616503c28c8989175619824c4c9891a3d198639987311a2632dc38986610c96342a4c4c1070366010465247f7a50208f2280cb6b047a1404ba28e0e8a0311dc94097451bed08f65b589951af600041da83b7074a0ec4699823d0fee262461d8c7d1732323c6438c9d195611f4649865128921404453831518f2328c63982a11665323e00083b50b620edc1d285a70b3e0ec42d684830902363c7088dd90ca2512428088a7062a341470582a1198a2cce173827d166531f66e18483191d30ee64584831b592e6600083b1074a1bbc18b8d3307562e646438c9d05d211dc61d8c9528020d4463e832716852e6600083b1074a1bbc18b8d33090611ec6c78def005e3264a748b990f8650048fc93db1a5d1fde5b589951a662da21d1c35f2e750dd6aa9856a847b2dac4ca8d7b047a352c1ba860b0746358465387f719e93246399859f0e6216b4386870f0ca214f24c8c70f268e14f21bacd611a8e0e8c6538d4b06ea347a3fbc731034e1fdca5c43758e62068419393db0fa61fec1ba87f7880e1d6a1d1c001074a0ec46c18d8f1afe09641d183152892182c6c38d210c6a11f474343a3800235fc32f8d8304b2363c39987310fee34843058cf927360e8a3fbc0010e661cc4193806319220e8e1d18d86847b2dac4ca80010b62169c2cf85ad13221fdc6c18d8f1afe096465782eb0c163484031823d08ee362c6388d98995f00046c18d7f04b2363c6578d2103420c9c9cf4caf8002366c6c783b1074a0c5c2cf85ad0c1614fc67c852118051fde4ca83b10fee182c1758b6b194e00041d28317169d1fde4ca8b6b0fee31c46b08dcb194e351c68f865f03420c9ca6987d30ff60dcc1748e2c8fef26543fb8b6a994f097c12a8da08fef61046ab8d4b1ac2351c3fb8d1e9933370c1748e10986b37e41748dc097330ec41d583531b8636b461a8e12971f2e6435386a5171d2e6660086a9173130ee6578001190e323c1d583b119160d4c61ac2512c592dae3458d66947700046a142eb800228ec6c18d9b05d633e251dd2fb05d20bb467e49df800236741738d1693af512432883150e1927362b48c4a938b196c9cd499b8002096c1308d7e932b2dac6bd4991800218dc3198d9a931332642418e0092f300046cc8261194d259628c870e92c30104a2b49538a1a14ea0ecc11d03b124be95491e125a924ae10c8282920b282c5a7836d16bd117627297530e9d10bebdd842e886b00449bf442f986a30ec2bc8a48802b11744eb8015085e10d449585bf0b722714aea8904925711744eb97d51475239643486ada3b25d1a313c55320e9102e1de840a8c2b100c0b8837b29c9051e420882c804716e400ec5eb10d247643a84015802a11744eb4015802a241400e80230d5a386a011c01d0046386c0a38ce0804728ec00e86150c4e27343868e1d125e179401189791256477c1de88052c5103661f595f0803b00744cd8015120a23940e7840d13be1cc406c89c50b7217bc434887523b21dfc4b283bd077e25e44a991b1131248349be896092cb10344ef80d9138a16e4464440d87da16f46ee40d9802a24141f689911c3a25e41de840d004b5e04405401583ae38c406c8025002a25944ca8707029538ce3b08cd0899316fc2f784c91c4938c64728e31023a2712718ca3b1c3616fcafb91b49323051c4c84e29877a0db42064e2787864d72712c3c119c9)) (q (ReplayFast.packedGroup 6 0x249e0008cbc84670824119491b8e625ada485d5692dd10c76bcd831c91f70f6c64948f3875e5c22478c00129b923be1ae8ea891db0b7437648e987c6487435d80cb1612543c9fe48e187c6558cad1483b8b7a2e0a3f4c5110a7913ee1f4859509f61fa441d838f2955224e6dc85ee8e9b0b6c0b5934488131cc4baa422f817232ca10ad6a7132d084e8e182ca8247189430f932280430b4c091401b8462447a009c0131b520f8c00d8e310041004e009873104260854493874d03a210141dc83bb045e4724479422f8026084c39889270e9a101410a81d107720f8420483bb045e16fc478891b0b7e23841f392ce8e9b250448588e9128a224c476874d23c5224e059822f0426083c44988fb07c23644150886f0d32223c36a48ed92820efc47783bb00361cc430f86170422083c6688e3124421a1c6c288ec928b242c4a0970511d1242e4a0822f0b7e0f04485891babe60772485c941045e084c10780b3017202dc6e3890b1235250600989969217242c1f08e48926316fc1e097da924f006c00986250c3e1b2c3b090b0845f006c4e940fb8b7e46fa009c0131b520ff407d4021a47e189430b822f25d2558c360401381f61cc41628013004203341eb83fd2442187c30b8211041e350465c89310d0e33ea07dc0fb124e0f5c39886250c3e48843658d6c845f568c117493f8b7e5f32478c8f32bea2502470c8f1016e24fa218c3c709c1006e4a5801b1b5210c44a2840111c21044356c6ad100925164a58431003636a44a2840311c20f94b6d8410928b006c6d4892787ca249c629895c8863006c1f185d1128a1d3c34c84311b51252e4a58757132d252e4cb801b1b520ff497482c8928b185c31495d12ee5224e4a28dd88a0346ecb5440cf88020d6a00dc0cf2cd2006c01080eb0c56249a07dc1d10e62252a067c5e303a2033c2e887310426085410785fd01f60f8415083b90d3210c61f2923c81f71d5c0e880cf0e620b2c6bf840501ae48843a184310e6248841dd83ed081e20243c78da101f510c6b34820f08622502067c013004208bc0678e671d0e224c27f861f00364a2400980990a013a1e11780130042033c06686bb0ba2399c2fd85a50bea5ec2733d6690026008406784db2111392635d82a09c6310643b04e2da5aa036ca9e4e1d836e15b24c2c2ed2da123864708367130938063778e00928b02dc05c89449c37084c10a8d6d1ade0ee235ec5a10d792b8608a8ae0991709546454e138e2a1734aae4e0f9db240740cb8fd29c0f055c2ab4e058bc217e2700c115239537ee2c18ca49bf316f4b6849ad8bbe26b26fbc4970a81252e1ff83d724411406280894a9beb173caba4defb04a399c82282532061377606e80fa9b7f072c6df4dd991de02ec47d4dcb89fe17e2117c01300420334668822e9a2b3454a8f4dbf895253da197c5690ad61c5c0ab832e9b5b13fc2ff4da9839e1cc41f192209a870b9c97081a7254d24ee3b0925c881324dc49d84090422004c10a820f0042350c06680d1039e177416783fb07aa51841a89221175e5bf46a54d438422083c77e8eff04a23c0249dc4091a8632ec65c893b059d350e0098021019a0b3c0e782110026084c00d8215041e0fec1ea837d077202546a18d471906094c49b4409881224da66bc0f51cf9236e72988d1834239c23a6c0dd11d110266df84091b5a1d341be82ce919736a4820474d8176004c00d80950e9a0e2c1fd841b1196021c6418c812441232e05988cb24aa236a204c0130036335c4858dad0812025446880871906320449d9419128124ee1fd841b244110261bd837d127625041f583bd2d2e102266bc2110026006c10a820f1b9640ec66b80949b97100cb05861f042218a410a8dcb02e21c941ad4dcb83a2004c00d809511a2021c641922108360b3a6dfc0130036083c10896fd013236fc009801b041e0844b7e809904a2097c822849b208136fe81282592062126c8164dad8422004c00d820f060640ec04c849b20a524c649880b711d9232e46580b711a1368648080b7129d367638394c69b371414283849509dd366607e95ed0be1363e4d98eb09b17005c00680ce8c470ffc2f19713113237840e8873107ae374c3ab8423279e188a6c3d64b03e9360e2e187649aff10149f44d3788b613f2139c27329cd34d62028d029a67191492f4d2fabda03f2685c3d50ba6550c68584129a534714b898b649a4314540be856c9a2f15f467b4d0b913233846f047f587861fd420747778b721ddc70f4cffabc233fc6734d058aea14242f694230a511d9e3b380fe9a07178c9f48015040134063be91e91682485439c4cef82b633ba67fc8410f750a76017825300b647eca0a428f851e0a741dc4cfd812602440134cf98c6a016c12d95252a0d33860528047002933268e2839d03d5331618d8dd7241d32deaf195e6995f17442f183e30826550cb0d93e90402029400a4cab80ea119a653c68f0ce218b2652c5b90bdd07ce06e84a903e532762f0942a910b023c442934c8ce719cc15b8c430491326602584e508ae19443a74c958d2202a42584015802a473244bc015112d324e00a97ce84df00541374c8f802a5ed263ec0152c8531e600a96dc98770054b364c35802a5c1a60cc01528052eae00a96368d8f00543634b99802a381a5b5c01529192d9600a8d34968f005467f4b33802a) (q (ReplayFast.packedGroup 6 0xce02e903700660cfc73d802d1f664e94074961d1fda205484c90b302061e6c094405d867e39ec9ea8e8680670cfc73d802d1f66068c0cb905d274a3fb2016d08d005a19b4015906f0b1a39ec019848f213241fc29a805d274a59d482e808f1ada4acc8594033a13200b42a38dc50cda14d401996748b1b00b42a3849b264e42643058534805b00b4846858d1cf6126c5b1458d805641bc9d28fed01d22054946961d213242cc23f819f0a3a1632074c02b20de587484c8e0d216500b6345802d20fe123c846402d805a39ec82e866d08b200ccbfd92b52cea09247b08fed2bf606740e1856f144e038c4fe408f9aea35dc12e9037009a53143d182b305fe482a019c2b7215d00b64b0849b211900ae0158e67214500ae0158e7b1d8600ca015c08f2146180c7f6802b20fe01e4675402b805a023c85180e9206e53cc82e8d75009e180c7f68cb92096095c08390990352083c6bb84790f863d840388ce1002a3c3c056802b01024bfc3c1854723f24e9c190819303f614dc3cc94fa8c0700b404790a3213203a481b94f320ba35d4301907f1162412c38980731d0d180e016808f214603a481b94f300fe055c0e1909920ba06a4323804f091633aca7794db2892115400c904b2166146412b860305c236d48e1814a81d3023c85180e920fe122ca77904b1142392494948a19ec21f0e0478ea9214503a604790a301d2094c74c904a81d3023c85180e920964f5475840e9805a023c851909908f225940178647009e35d46bb8ded0cca3fb484694f9092a22842658f0f08aa42a429b863b043609f49cc87c3053a06548fc832101ea38ac7b082a303f603a24b2c02d011e428c323804f08a61e6624a908c811f00b4019846f011e412c3cc907f0cba259464f90b32132324c81b8261196a22440d4819f10fa41747f692eb00ee0cf4b20929e992700b44b280332132023c825879920fe19742378655132e53c4a84807720ba1464c388fec92cb4234019846f005a136c26c90991e1e42a44b2903704c24e640ca819f1c0a3fb24b2c4d709b600cc2218441011e412c03f802d009e265ca78801900ee070c902814c811f00cc237802d0cbe096c4b2808f0f0a1e0c3e292eb19f61104846848909b6136484c907f1e1e42a4a07821b1fda324c81b4cfb811e1e1c441825b006611bc0168c9f216618cca91408f80b6096c019846f005a33ec81b8637005e023c0ca908d0912426483f819f1fda041c7028c9f2166224443e806123f201c4b8a8ca89c0b041c027844109b6135c90292d699f725940e3802c92cb096c019846f20ba259481b8e0519f63c3c1498db5211a136ca848de701a5381632f803308de00b43c1878723f2220c9ed94171fda42cc0838c9f2bb2470cb1d4cfb805611bc504d3b52131265e9c590ae8f331e64019d0990066120c23b8e7b11e341fc8468997215d00ce0198b68903f136c2814033805a00cc82e81c7206e098412a8e7b16c6412a0e3c65529e100ce13182591cf6412c0229456805b399c8518fb31aea42640198e7b090600b483f81c720ba13c440f903700a253f467d90b3209618cc12d9420903f399c851802d20fe13c484c80331cf6120c7d9863704c2207ca10904a903f399c85180331cf60984016907f038e41747d99099034a120c92c81bd14121e66244908c89e3197c825881f215d071e016907f1cce428c84c80331cf6120c7d98263038e40dc4b28d4320960c8485782b724cd071e73390a3213200cc73d8263005a41fc2418fb31aea33ec825865f09e21e1c44193952152071c846402d9f6642640198e7b034a399c8518483005a1974478905d04c61e6490d90370c62028c85448f19cce428c32e8fb3213200cc73d81a5090600b46ba8e05206e0144a7e90b30c66148490d94a904b63fb4825807711e138160d28cb48067426401990371dfe41fc73390a30cba3bdc31b8fb31e024174790882111061a0c12a8e049e43399c851865d008a503ca538fec9e03097c3cc4effa13200cc81b8e6721463bdc2468b6904aa3bf6940904a9def011473390a308de11dc83f806f013100ce84c8e67214600cc23b8ef6806742640198ef7a0fe24cc8464033a11a399c851865d0caa525478780451f66125cb4290fb01323d84825806b041200cc7f64ec3892e423275bc489063d3ac67b08ea981ea3c3ca7c908c9d3319b49b6908c9d0f3d84b0f80f51e1d399e84684950d1539267248e7b04a600bc03880751fda41fc6f690989c9301a4a4e4e31891a02626ecd09908de41bc6ec907f013e3816825833fa89e42ba04fc65d04aa096481b905d0086362404f94a7215242cc7f6851d281e0cfc40e819b24b63ecc33383091e1e0a4ca524dd9892242326dcc65d30564e6c43e8fb325d62ebca078fec81d74c840754da98b8e12a42cb4d4589fe35126d0c3e32fad36561be87289b2700c4a024d85806211fca944d6d88fe54aa6a0c011001a063a68bc7cf24ae345a690c3c125990a3e000828e99f70004a5941d98b8a0762389c0010e2526ce23c89b2997b0d8cb154cb98002537a659c5cd1c092ebe0208bae995f17946904c959b5232ba4a3c3fb128d254e2e6895296a30f745a84c93836a53fa643c5db2ffd314e32095c8843f0bb410f44d589aa32524e9c6b32975265e2489440929700046ca49458002321a4a0c0011b25) (ReplayFast.packedGroup 6 0x2c23b4c7691d4e094c867476984a2095c7424713a17e097487c46df804e052c0a880bf2e9d1b1e02687a28d7f0f7c0f546a185a6559a344c26b058519ce1d392248ccf41ec2a590948ccb202c330c831003518e691587548c5b3ff4802854b2001189617686248c531b6ca444625a61a0872009c01319c1187e0098cfc8c2f004c6534603802634d22c6c0131a0515660098d288a17004c685401580260052278c013112d121e00994848877004c47d44398026323a1cdc0132abd0d260098c3a867f004c61a433780263062198c01317550c9600986c68647004c5cc43058026246a17cc01316c90b9600996488307004c0c142e38026277a163c01313ad0a9600989cc851f004c5a3427b802621ea13bc01312f10556009815484d3004c31640278026009a124c28f0451085603193aa84230144a7e420f8b320802104c3bd2fb507ee2e9937483c75f74740831a8253576c094911304a63b6a094c26104aa3a6a091d6f32202435c1298eae820b094488d4103a27a440412a90d681d338ec13e8ee481c324e4b6b90c904b643b200dc5bd0be1004e00d801313b502861f687f48037085400d83d307aa0f44480894f126e1ec44ba401b8026185c31280a1058a1afc00d80e9244203846b440e98c2e189416286bf1ad60386353894e8143006c312861f0d96386a00dc6290c2e18941ff861f07fa23fc1fd81230832028410889111212006c48640a192ba036c7ce408f9ec6335c78840859bae01342a04081a7da5f9202ec5db0e9d01661f691f50ea9015e340808b090d00ce1a48343077100c6107802704e22624a648084805b01e4936402b805a428c015906f006211f484c4031811e00c4015802d094200ca018c02d214613c4015906f00ba00b48518635284e426401690a300ba00ac837808f1cf600c42b890b300ae3d8403a80a101c23c3c04081950352067c0d2905d1fda3ecc02c830d24b2041c8258ca9282a0a8c19080ed01de4a7c00781fb0abe05449df935881c3023c73d802d21463d1499c8b4b20950286015906f00ba00b4a3590a280af426401690a300ba00ac837808f1cf600c42b890b30c6a02849de85192742023c73d805d005a428c015906f00ae4e347d980f52a0e3c3c0ca81a9033e011c82e937b1fd9028602e802d214600ac83786352489027e6238200811f00b4851802b20de0174019908d092242646dc907e80bb00cc015802d21460174825825b011d0176019802b005a428c02e903704c2023e6ec8e7a80bb265c01690a31aea35dc00b800d00da39ec131905d060a01741448673215d0176182822504520be430786112522092413b8c42806700cc73d805d1aee35d401690a304c6417412d904b04c240dc85b90af27160adcac4800d058e0cc419b830529b10176846808f005641bc01690a30c6a4d3c341805d20fd023e0198e7b005641bc01690a3006221fc92d949f0501017601690a30cbe3bf202dc73f1649016602d8059209649647f640338066017483f9099005a428c0158db920dd00ce84c8033209600b4851808f206e097c82e8b631f66017483f865d005641bc407881125d6503c7f681b7258d023e01990fb2095017677e8033806640dc01690a300ba00ac837979520fe027c84c405d806640dc02e8d89215101760199037008600ac837908d12660274b42907f01323d8402e925b0cce3c3c149966b2fd2526c112405d8fa2037c7154033806623c201dc6210d8100ce015906f007a00b4851825500fe35cc8468033261e00ec3e88e2b05460b24047894c807700f431a925b0f8a0a0464d876d09521704284843b0f26165a019c03d04aa207441187c50fae1db4b068e2a805b00b473d985b211900b6015906f006600b4825802b20de4264857803b1f660174a8a903680bb016c32082530cc100ee857909900764174016904b29e640dc9f3805d28fa42a202ec253005641bc320805b006235d46bb90b30a3a38346c28269102220640ca819f04f209f48fc87751fda3c3c10e8107008e0b840a58151059207840f182a305720ac429d82370772143c190952c807700b4825802b20de00c402e803b0faa1e1c504405d80ba40dc015906f08de11d483f866b0d1100ee016904b005641bc018803b0142206201dc03b20fe03847f68079252a4232070c05d206e00b4825825700b600ac8378327046e0a8c85793bb2152199cb0f8f0e807700b4825802b20de00c401d882301431e24504403b805a412c12b93a7064638ac151887900ba40dc987803b21524eec857403b80b600ac8378031041235cc31c87f925da14242e084a90076217c3c28779276a156201dc4a91fda083c015906f084e35cc28484390b82217c3bc855900763ecc081804d0ed2028407080151ec10176016904b04ae00ac83780311ae6190402e80e90f0a1e0c92d87c523f24bac7178c9b12460874a7485c105c60b94846810529c241fc71593a7261e099c192850909520e6a082d0b30c8a09e4015906f1c5e12cc64d92eb23f200b482586410412109c6b98f61215e4f0c854866704f61a84787966b252a41fc3328e2b261e21dc152850910021b7a081c50b020a336a074c02d209600ac837805d00622822047c7cb2532527c717405d805641bc019c47f213100b6015906f005a3ecc19f8e7b00ba40dc9ea8f6100ae00cc82e94e310a9)))) (q (q (ReplayFast.packedGroup 6 0x16f42f7455987aa0ffc2ac452b8a5612fa2adc3e30bbe32644d6804f193e115c3268da08aab0cfc646452b9aba16e4216842b2925083e1ff820f28c113e605984c110564bba261d80b0a4d12fe18c89d4828f109c216842b028d121606b8157197d0c664a78623084e10b441b84bf0392171447a883d090a130c2bb84f9109e149c29281570e3a045409386ef1132244c18c890e89872074423894f0c46130c48b889902ae13e42ad857912fa55b446c4485906e188c25f85c5039220743dc88f50f56234c4a784c307f2339c24288d91a924c244be95ad12d5121625f83f9106e188c2e281c9103a1ee467388f5107a20940eb894f084e10b42148577090a13e4427852700fe055c0b08717022a049c46681bb06fe25da25fc903097e173c295883711a6253c31184c3084e10b42859461022a1f0448b85770aaa149c467897510851f0629588fa897f14ac41b88d3129e188c261895f120e12fc4d088fd0aee174c2858555123a1f0446e44bf8a5620dc4a786230986109c2168909039612fc414882d108a210447585d30a16518448b81150aee149a475c94f0c46130c216842911ee23ac2bb8e07113112fe213842b0d4a12fa483c94f084e10ac4dd89072a8a142c059892d0982072c47a882892bf20dc4a786230a32130c213842d0856374c34c979b12be15dc4d08d4d2ab1257e4a781c10dde374c34c8623084e10b4214842b0a4a20f4421884511ea20bc2ab81cb097e055c44c891c8a5710a4215852b107a498427a452b906e14ac31185c30b82234c26185770bfe26ac47b95cb134114ae31185c30b6e253c21389dd03821bbc295811528c2240a46ad5cb0bfd234e4698903129e1d5c31181c90b8a23d440e88ad117e27749be921112be0b144a848d3929e174c2859461022a20dc31188d30b86130c213842d0856269c494857703962582469c94f0eae27722aac94f0c46109c216842928c20f5408a953f0a4e20f442288f50aaa072c38e8912919b253c31188cd11aa049c27488d2906f20dc4e548f5885a10ac42d484f885a10a44bc4623906e272c4a7862311ea270c2618ddb134e275c494884f11c5188e311890291eb188c47a894e8c4724dc311894f106e2264ab681571396261c2ad877911824a1a311c94f039220dc26189a71396238c4ed884f12522264311815713ba172c27c4c358eae33420a3c5c10982051c29348fb839623ea484c427085a10ac2e38c34906f253c48485d30bc217ec41b84b30986140a484c8370bc230ec481890913b930661969378926712ac1344837906e17842618427213641c42fe95ab0bfe135c227876b135e19447da8521216920de3ab8933085a10ac48189dd0392172ca938836926724cc60c4c47935e376c46e4c3b8ba21d5c2fe4c358d4a55624a7c94f13313066285892889f310b421484f891bf526c6f388de8e5f173c39785fa975747a43be8b411c02480a5ccc5e127212d961718027089a14f25b1c70724392d2e2cb8b478a9e34c2592c09b0b6925d6413897494131194233860f001a114a4efc45312a5248e491892c93b7272c4ebc57f11c527362b58675063d268e3bf8e248c070f7c8e080bf08260314301499f88a2113c00694ca932f109c2168e1f0dee4be24bcc81d2a1925d621384290112121249cc32112712596394802a92c35344293495d8ba21d6a261c4c3129f0fb447f494d8892585a49cc7290e3a00aa47fc755107220da27cc81d108e155a261c4c309f226644ee893903920f3c49b85e3129a240447f494d926e178c38a89c2927324cc49488f58a16240a41bc429085613d227cc999116224da261c93309fe13e42e888370eae374c34c88b109862472458c7570ba23552261c4c3039222c2261c8f5084e10a42159253016624e426148f5926635544754837926610a4215898f122a13d441b877b118625342e488f5192a0f943aa494d9056109c215881d09820724059923f11e913e62138429085613e44ce894d131d13e62168429085613e448e89bb0a1623f427a81c90b96549a27cc427085210ac4a78de109f2035c2e480b9098220a493084f6929f109c214842b125a25362e386a5097e24e69a084f4926f24cc49444f9884e10a4215850b1bc2241c06b85c70d4a13e49a084be92670fe4491c42b1345246ea7a84c0916310b421585c9017253da3e0c1cb085a10ac2bc8d831161156e21684290e3a156a2cbc1cb085a10ac2cb87c103e922c642388b09223171c35287f4921b173c6e54909879e109c05c899e91ff10b421585c310b622b447f49018b9e49e247fd471136d23ee216842b10ba1dec214842b01ba13da478c42d0856165c3bf91ce909f22c442787c12b6922c6216842902b6155a455c5e52af506c6043836f036114be1e8930a8a5714ac2c9852e853b0cb414e44fb81be0fa427d92cf0be20e3cad3886891430c8c10248978be657b4b07488ba27a3b8412b911a90f702e4716487989964d2c95548779232165470b485f9b22215692b84309047171c2f8481d885610b43b246af8d5e09a240cce1f116e20c46fd4815b0b639c23fcc6d71116563a3e1c7c306c60d9c5fb47c394660d7c52547b198961604631479b9812319437b8c6e8f33094445547938bc60cfc100478989b25e6a3c3c763211d1e161f18d388f070efcbed47758a9e152c7fe476d84e2) (ReplayFast.packedGroup 6 0x20de92a88672652030419f8834905b57d45e04825a8ca2f0240ecc6d0b7a1f0648c8be08f2b0f24c1647938be221ac3be891915361f3c5e4475385aa341a355c2d515e11a46acc824700ee517a332d73d004d13a627497eb128d198645d8d308c4710146bf82010bb305a419145978ba6550c20980470b2d050e1ed95430ba64fac0a185972bd6242ca26459788061e4c05293e88ab35734009923e81c7038c8f992d4810b0894aa8808489ef21a46c844bf8cca473a242d67d29aa482a22ec4452c0d10b62909202885719442274005897e00142df842d085658641bb4429878205846c343198d224972002c319000a2752213c0b3022a26b21c8c3ff0bca0e444c1414786da0fac68a41338a9e453a004c5e503060812002c903028e04cc0048147026617640998825028e001409984f708ba130421384292b9a48fcb0d812b090a5804052802700ea4182242c8fb125111760a38005026613dc1f185df084e10a491f95cf090a156449489710a261174830455983960fe42cb881d02ae22fcb63856e890b5734095961b247e109c2318027018e02942ad9601090a24a227bc9c70b0615d447389cf11fe0fb41fc84f689f319a41768686898f4b8c13444c187c613e468884c11359031e06080c7004d0bb632286431b4105160f4839d2bf904ce00289dd028e00140a287ef11c6161c4d383e3084e10a4ae6923f026602cc49482ed20c2118c17c848581ba3d42176c42d0a7211046d089b70d3216ec6df414593ba272c2be84848013238c2c189c2800b051c2138145139615f42ba80050012131c4d78c471bce49dc09d898f0ab225b41f68d4d19e236d46fc82ed1a7d131e2de89cb0012176493b93e30166131c4a845d9939615d44e140098afa238a002c9cb0af615d42be85d9000a1aac33088e2800b272c2be85750af6237c8e185bd084e0fb42ac8d4d000a110431188d8800b109c6a68db51a7e10a46a983ed001200144d2894912de122c24682191d5a37e46b1888518fd188e8e184271a9a36d469f813b088233c44c2896a8bb316f44e586230af615f421385d9122e233c6ed8441122a35342ac4623885a10ac0e587950c451aae92a9453132604ec46b46618182031c19b89c31bb607a409d898d073a5c04b97462387f22d2a2ecc9250aea24822acc5bd11e105160a285bd0ab207a49b883bb0dde1ce433088b68ab305144e1855902e657f4b00839d07ca10142ec807501da02940f5859b26e61c5c3a98661118917662168429085615bc38b8753117e354c6c145598ab2481c2cc859b125216f4216842b03960fe43b288bf0f72365a2acc5d90b7a10b4215885b0ab117660e589288ab322b470f8976828b051c471858313861cdc18c8de7028a24a42f2960b0ab2261c3ae8999070a0d9c82f41458b7a10b421581cb10b621a42f841338bca143409981450bb24efc0c1802708c622aa2ecc5e50a1a17640e781ff238a33240c183ab2819099e13391ee828f12fc41b81471396240c31189dd07ce24da311c4bf133214ae47285f289f3013ca24958d1b4113de4968d9f1339130e1739054898313946d044858fde238a1f3c5e513060ffc91f95cd0723004c10041318a2a05f40989458828f240c25f852b07220f9c0a395cd084e10b408a813b09ee130c4d741478a560e441f395cd022a04ec91f80b3028e270a1f3c6ab07ce121425f8623084e10ac27c898f0bd64b44435894310560f7cae284c089f310b421583c30f81121625f83e73052376c3558623105a188c27c842d0856121441e891c890b51842cc84290856083c1ff8485238913e627c9828905b02cc213842d085210ac4d784c11052211442d85570396055c41643e78d5604e409d831907ce188c42043e793820f9c4b9483d8396524a355c319084e10b44dd89d90b761aac08a813b0986271a355c31913b216ec213842b0d5617b4435882b098202ec4aa83df03c91aae18c89d90b7613e6213842b09f1188e18c85bd0b8e26d227bc31909ee27042e089b4898f109c21586ab1576131a27bc5b90b7626ba1c8c52b072212fc31188430c4607bc27b8ddb133a0fac491462389ee12fc311892d03d241349f1839f01825a0c19b883510ee258a311c837097d13de25f884709ee177431189212936470c826896f12920f2441e899328c2494c09580c1066e20d4b068958907b16f4216842b0f83524c1cb92cc8c4712fc42384f70bba470ca4d86230b7a0f9c213842d12d2518408a84c28c4716f4216842b0c46265ca498875127a0e5c3bf963089ef24b44e3949b0b72470c4bd8955078a1f044c584f72f5a267227bd04d0b721774213842d085210aca309253022a03042938337107a517c93080d709ed1f062dc84290856580c06b87c109ed211e25f89dd1087072c215842d0b7a524a41ac405064607f21f3c5c3132d0e462958427085a0e446ed95cd022a12fc4e185b909850e4618c89d5133214ac3f78391085a10ac1cb83e707d60fa4a4985b9130224841988958872310b421585f310d221d43bf840f0722216c412c5b9138514ae29588e28f8320d42f6452b92061f040ad84bf0a5620dc4e1892902ba055c4ee8987104a516a41bc42d085616f441b4841885a10ac41bcd5d292520961f182f900ea2092416c20f1241209621490748f8312fc214842d0aae1de443685f28c47)) (q (ReplayFast.packedGroup 6 0x50c075810907ae07a428585df28c2218492987852cd61414483855b28be210c64690832c0e1ec2084c1430212379c075961b10c2239c1eb8c87045a177c92980c128c20a9499482c9064620d4afd806b00ee0e1c46e479994ba420a084c0eb0286177c92988e70182142c25994612c3604240a8822314ba420c28384df09b611bcabc8798821303ac2ef814324a651841ff81cf07ae1cc400c81070212517c98996fa8f33142c2ef92530166088c21d95c714ba015482a95ef20ca40bc06b8e2f28be57ec40880770e5247e482187990055239e43080eb0e62177c0a183ff24a6073c1eb87852c4a517c053890b00660ee4297833326ce5ddc46ec4bd16f921860a1881d8a16470c315c505058a23d2067c241019d182605b96bc8287050c3048c3c8a3713fc220849e828730f428d814311ba470c473451b8286146c07591c311f60b2a0a1cc3d02861826b518ad28287316c61e851b01d6050c16688fb0c12573c4d491c9077a2bfa304c9a913f9050e28d80eb028623ec4d48b2a8287065461e851b01d61b3c3048c950286100c1c2886120b51826077862a828706540758c950286100c304881d20b514b62968da091f7101464a48eb94ba426a473c8e72c622f02472c0d311b3240c788485b818a009a28dcc6b11b203ac28d885b2506239242dce33111a5f5228dc8d901d62ae4afa8ba90a3638cc616451b91b22ae428d80ea905b20b4569451b8b7e17c4434886b0efa20ac2df81c9017210c4b11961301aa12a45f9869910b630bc28d8c3281f70fb407d48e592622a42470c76111c1236661e80eb0ec2568c34c959a919b1414454c761211d22362df85bb1589219635b86b104d117666f085d911311cae97286e90e5520f643588750ee6268a411c7731c491b66b8f925710451216202826b07be248c04f883506460cdcb9091c4813f05a4095809e881f0f1c0ee40eb98da03ac44688cc872b173c2fa84ff164908c632895de83c701ac0c941d7808a0712075c395107a103c242823103ae173c44c85e3058a3784072833702d2219407597f716ca0b8c22685410e5e1bbc90188b5111e035c21081e3038a1a0401f86d911371a64b4640eb907a08c420783950bc6075c48084851132550416283fd1bc2039443282af0d1603aa0f1c781167103ae2f189010136173c44c833702d2378406b956d03a2355439780eb083e10841dc81e3123a0b7c90186eb116a16d43c784cb1372226a0f1c0d711e604f426581c51372010c0f186ef240622d43c7889b81f202dc5e041d7907a103c24282311bc2075c44680d30d86075c48188fb05763cd2446c40f058a08c646b8395107a103c44685e3120255b46f08be10d1656646118b7d189608c434086cf22292236242889b107a103c6f080d718b622345f0489b879e226c1fa88a891374b2c58f4485907a103c242889b15a6470c466cb2b2e6e2f0244dcad3107a103c44d8395090a174cae883d5119a0b14af548cd9bb61c3c48e82c51286037436188fb1f31226e41e840f090a2b4c1ca8ddb2ba22474387890e890b142c569440f907a0e544668c3d0786239444d88d90b960f0c0e885e3080a471410083ed01ca0cdcb6891bf0fea103c3778699100e1df4be58b41016604542a0891d178212143ad8d7a8a8311342a048d987da2362472cc3d072a20f446688e511d6178c20291c50402039449b833691cb24b446e893d2ba2239493b8925123a5b42472c8dd078623942074943963e530c577493dad3229e249bd04d15a524b662d94c315a6180c5e048cd919a30f2494c39d2ced24962e185c718a1243e077890f1ebd14b6377852c907b2494203883c923b2474603492598d612fc61e492387be5db2483c3d523fe241cb014921818e495247fd2291c3d20f647f883d1879247637b8c62907b20f463549178be221bc3c78ddc922b177492a904d28c20304095833710691ede2f887b72dfd21362de85f1109a5682489ca2909dd243e06e80df15ed2426131974285230a2414883b8920f1664af54903920602ec05c8a9092072ecc05b8ac491ff1d6442248fd827206fa47dc6a50d4e2eca47bcad112322a6a47ac6cf211123c609b80c530510e561ca8c6c91d70f0c44dc89b11cf20148ef8b2b07d6547c59548e5900a477c47282850dba2c7a472c6dd15dd226e46e840e90c30db460346fb8df6226c43048e38e664ac246fcc2302b22caa46ec3eb16550e56b53839491b3058c62d46038ba6180a119c08901f9001600282328c1b00143064861800a2182466cbe125525a3c402481d86ce308a1caca61072a207461e4825a886062a40ecad3103a0b14412481d95a6207446688d781de1b3c315c62b165523360e885e307fe378444c957f001e02acab486cf1ade14bc9ac8faf0236301a262c6a5098922a67b78bd8911b1a9496586d5071e0e348eb4885823a4ec21cac885187a207446691f7238655140598aef0d4e48f436a839511522232469c4950a7523368fb88cc919f067c7f748cd903a55140598b1f105f1a942e3959f105220bc8ec88b51bca1d5245dd53d16ed22de24e86750ffd165e1ed8596910b20742858c3c909f172c96c481d98d631b425f881d1879211e191973c908b1b3c858484398421ca4ba5802a903b207463548418e1e425a41cd69110724df240ec81d18da20f616297891781) (q (ReplayFast.packedGroup 6 0x26d4082800d00d65c6ca67476f88421d64b6c85050d76281c24b8491093650e408282932d1a1dbc9274a078a0a176c90e86bb097a1f1c14992bb1b364f7c9ee4191937617a428291c31a560c1420c84211576035c07797492dc607442f2957f015a4a7457b814d0be6252443491d90322281a4dac49b2ec6041240ad055208626d412b8814932f176c90e86bb091e12549ef969327ba15bc277816d132d2bfeb04868692b714344ad4af79416160c5bc49bb860a26ec0778d9f1e82582cacc8421138239bc82990830352282a568c19d202526ee18289bb15a12ade2cc93969377108482989bb2112513c55b49bbaf2e39bc14989ba95a30c1455dc983134f269c53591c315752b162cd85990ad52aee2dd91f715bd2ae6251849f0c8e4bca55bc9cb2a2a2a6e820976120a5281e9be8a068d1b184c3464a6b8b7e47dc5354a918bd2141c47a497592ea00aa53cc72306ad29be2898726944f14344ee89db012d27f613680b093bb0114020853c93b701ac037957a93b316f42df8ad890cb175c432874f0d2e09da4ebc72104d1273e28989ce93ab4a04aa98356939f1c8447649ab932214fa484c1c5193e12823b4d02d0ed23a9412990f68ed30974c0a471393561da43894303860624244d589cf04a23a4c28e8e9c939f3a2c28e8e829213097412b90c7217e147485d4303a1960c0c3b482531d450c0e87f90f90a3a43ca082c303020a0964b784105a062094482241038206041412c825f2191222e44589091d5e096c88049cda05a273412f825122152736897825521ed041608290ec9397421482982592081271e0c88e4b1cd2069c73849c5a0aa39c412b90429387183ca4148dd8b5e23724e0d0531cde095c82049bb84ba40b24d3cdaf134d26deadc88688a47348c84b852320c926d6848825920851f360e987cc935f16f42dd8a5893571da474b49a792322b6a4d2c06b2e2123762d696cb07711afe13686be851300041e982892a2d10b61e483c7157d1096169811b2eb50e1e0908583070e17b2189c48308fa3aca182c787060a10944388313119910963c3842511ba2334668909b159e17c4435877d23d230dc55e8c41085a2d024d0c5e92aad261e6fd92571a4d25f62eb8d9c92e314148414915893a011425148a987b2485a3c3c5e90ec1061e0c3817f12590c762278651063910fe286856900f24e42212c425060a22a45b183138966143428c830505c209e42f487630f0e5c9c2209071087e5cbc18990389153109418285e90ec221c44b14425919a23742f4876119a22b3cbea43198bb610e2182c8a9122a0c6418288dd084a16fc1e385f110d61df4bfe81dd022a5cc44c5491586320c1421285bf0be221ac3be89a0884b23741828abc86330c145fb40d58b7e072405c84a92c46109406a43059152237418283190b7e371c48a89710be221ac3be96a9236a0454b988b2092e316fc6e385f110d61df49848b26922b371c580431986320ef4a5b8a7c863317a45378c7b0b7a16ec5538e3315410c16b5185e503a223742f489150a1a261c39883e10bae16d44be897126e619d43b08319060925f6b05897c930f14342f4875d130e4dcc38b8dab0b7a2b6248ac8dd134a269c2f48761130e245466897b926e617c438b886923b256524d3cacf0be221ac8f48acd1c3e2b624d2c8dd1549268e2dc8acc93434c2461b487b90f62cc24cec5bd0b7e2afa4ccc5bf0b722ada4cbc0c91259264e43b8bd2915317a428388a8922b0f842cd85130e96245492e498f82e617944e693728f0f17a42838786931b16fc2dd8ac6931730c405c8abc930f582c1c287c320bd261602294089303074cb39497d870a1f0cb62492d925a030c013497b81ea3c1a4bcc07124f525de1ef841292eb420c8318fa7138a4212358c6b12a0a36824b5c0ad09611f0e4b587c3182525ce4b491a092d71f0c4b5496f830e05fc013496d88c612824b5ca3d06da2faa4b4cbf718821bdc61b49638ec6555a4b0c2df0c36205a4afc59b29992566307866908ae128235cc2d506b51ace35c86b304d1255613d84a0925b24b40134913ab02244a4a8c3ed1c51253e3d18a2909412426484888a929334bc2f9494380025bd2450c405114124f651494cf0a7524de2f995ed01fd24b64c49428924b02fc43043a3877a0e8a430c17710c1216e05f885a922b1adc388490f82ee15ac03781bc92170b6c204490780de5ae2481c87715f523de25886210c321c9a473c3a92e2626220bec5e5080a4714100817d064523768e188cd8bd22332446c5b90b762c7243dcb270dee2c02430c16d004d210e0b6812b037d20b6013861f2ba51afe05f80b10b3a1afa3c9c143058a04243c987c101d633445698b2b18b621ec5f0479382860b140a183ff0bd21f040758cd10212223447b88430f2656ec46e85f08f2704242f487c101d6334444688f70f2621c42f4888d10c217c448c886b144e2f743be81d88f8303ac0a1875718d604244168143058a03ac0a18757021231ac56985bf0f811e4e56985bf0f26246451348dd90d61df42188c0690c3316444688f70172210e48c8bd890232354a8e44d582ea565cbbc82dd0e4a145cb0484d51b411ec6b1280a700770ee4656952d1b42184c01d4109821247dc59544d589aa5d5a2adc019001a05421c3cfdf036104260a1886102120e1c48a82c8870f) (ReplayFast.packedGroup 6 0x24ce27592af089624ca6a6d0f10842434a6a2c3131d91350e1cf94629a7f0e7c0894d39802200340c94d359a6a34e412f8251222534e68738259218534d689c90d304aa43f212bcd3504ae09641318e9a84af444c12b8eda86270c4c66f40f380e24a940794d35a2723aac12d90fc9a5f3ea47cf819f1c9534a6765979f08ee3afa691c04f08a533e603c818a98d733e46354d15869e0d42688c1c3061a06f2455c729296219d44554d0b80ee070a683c2db025e560a503c5e5140d341660b93b69a070de416a97c50d0e4ea433489469a032b2c3d9c7b3162533f6394974d005533ee383972699f315fc626493b87ba24ea678c27304820b1a15fc3b9057e0d6a024c3e30bbe56940244cebac124fda327c02705c6193a578c40315e1339e39f9310944b04b409e802693ef177c90387ef2b4654746e449e381be03744fb48038e3a28f2110c221004d13161e184c5100651c24dbc6991ba51f9e2e6853e8d830f3c68046b786ca28f2347c3a104e2589205ec5c90d5202f46be95552b3d038e53289b701c61ada125c6cf1eb9038e12582c51162038c52b424b94ae1cc42e883d70eae374c60b81c10c961b0434786930496034c4f1424baa8a142c12580e3144a27ec3f38a1681c728040718a2a8497073c1fe84232cd657ac12582c28d6f1adc6738a4a93c7278c78849e586be2792673d283143d1ade35b8a57107228aa35bc6b70c061d3e8fb8a008d6f295c3a786b71afd1d3e50083f91496058c4f746b781ae292c28089ee8c8b0f8435b86450e9d337e8a9918508fe3b2a66bc38b18da0e22530ca6114cf24e451e490b84d610044854a599d6a26e46c74a4993ce29140938a2e93f31294335849e936f299452b89b714d227e43618a492a8a02cc4174a498d4a034c78589e3817602e44f149f994ae0b1453486a5278e28aa4dbccd7136e299c5268a5923ee280c4fc9283144127e63018839145926de66b96a71492290c35291f713f226dc30193c7144526de4db8a1499af335c66f8a5899af5a9c66b8a4299c3055c5cc4cdf949a27c41f6816299af3dbc4f34bfd8b8e2c7a312c63f0c492b0e35389c915434d4c49545938b262a840908ac28b27046c08e8bfc82bb15f41f9871d02ba164c66f4ca5994a335a424c5d70e0e5be20aed28702ba212266dc3d11b4d335e18288e518b526b62828d58818b003c00680c5135933261bc94908aa30c140848550871b0e342704cbf858a03ba65cc27118d932a63e68150994f15f4219c5e9086532962be89718bd225c2472c3050bd22394084857d12e1212638e8848896f12dc29348e591ca15f42dd85eb193721a493091d9072e21aa472c3050aa31f043c988e4872f12a43a8875509ea15441cb8764992b5efc6094c7fa50e2c2a182cc7f060a061c9418bb69293021c4a44c7f93960c1461849cb98fe17a44e583e71935272e1828187139531fe1828a91a3ee2c824e5cbb72bea2b1a4dbd4c314990c1664a85bb060a1e0c0c389ca860b26dc2dd8c7f060a2a4405d86a90be221ac415961295230f9c0c38d9110d247649308a9116262e6a548ca9119e50c160c385e901a60c1405d9722860b061c18289b7080a2a546c8886f0f1e179405c94ac99371d64aab4c95ac1626da649c3c33059323e39f908a991b0fb4b1849b79b2221ac41585bb191a061c4db8af2991b02ec354959e98ff17a43ac89a098db10049854c6386ce2c2a62ccc0d2b422e5a482c90506de4d6a56ecb1315b9312e571821915e52a4606b9576930326040134919817602e454a430595220c1448c8c4b109a2f9a625c919030e2e22623ca1f0b062efa619c0bb2f5530b658c858714011a5634a84b0980f1a943548af497471a943548ba2929b04d40a48026860b253418281870b760f9c2f88c0718432a74afa8b88980f5a3c434494d8b7617c443491d91232563c57d49198b76246234ac6950771193e2eb894c88530fc421444c58b8e1312124c64f049110961e3842492870c3c4a148fd86fe23f22a0c13f0a812fce2ba8ca48a5f0fec29749398a8e24e25eec4411a8910b61de842c8f27061c3c94bd180d2228a197c3f3065d2f262dc8d0489770fac6c340238aea008a0efc4bb03bd2ece12f8d429753097ca99457188fa15c25bbc25f29712d2e0588026967316fc1e08892963f1a94bae4b1d8112252255dc58315990c161828a9190ee2f6a182c30514f316ecbea4a6f90d61df4bd1430594de2f44182960d174929be5e9830524122eb2503c18303fd1b36366937c93972edc6c888750efe287c8d88ba084eb12bc13a49bb830e0b2a4d6c34913590126116804d009226b22a1c7070a8526d62408cf8934f10844e5499787f6369a422c04508ad0a76331829c830f0c14162818710892556537856e9197037c06e8afa8f3b232c737476f87f6238a123c1b7036a014c4304187860a0b140c34191848229e20c3c305030e367c54889bb0bd21d644d38d9f01de14144cb921d084206440e181bf09220244a87856f291e04120c8c50502f205dc0b696d9125a024c503418793762a4418285e9084210640c8818701de3d042f297132c16091c5038758830f141420c842113061dbc367875913a626d496181870f3a01b4a47856e8f3b48742b7867727be25520c3d2c30d76061c99880c9088a5a343ce924e936b141490e8a070936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc332414d829a090c2ee81cf05c233141fe83d1084635eca3082fb056242c2121cabb213505361708cc5018a17a43ac84210bb6053406b82b505765da41398895137212f457b85f310d61df45028f972bdd05362f487590bb6108469582e1198a03140a681cf2e7a495421d80b30486260c4d983ca84870ff41e882b7055a090c18c43cb879601fc49b44399b4e1f1a1e5c5f3138a21a443791d90f1e377456e414d8bd21d642ed84211a560b8466280c5157626cc4d883cb029a0adca51827313724d8c9dc866d087126e66d182290c1e10e20a6c3fd07a2271417e814d2e5a0eb4161947f246608a408249b38bb60b54b7c87050dfe26cc15b8cf093670b541fe83d1128e1c8c6af8b6a936300349c083cb13624fb440b86dd8cee15ba1e5c5f310d2477c1e586dc936327140218a9b30b6041218cd41104e60c624c1c0c512f747dcbc546dd8dba27ca1e5c5f324ae29ac1e5494d8b7e16ec4f449499d6a29644dc89b3136123ae2f48507211d151603b854491175f14b2e4543a026154c8b3414984721d72098c939156503160628543018a052443881311116426c2be8db91c765f52445c0c510e20b846628131058a063c84d48159116531409145438262151c6c2443385aa0f44948891e831f15f46e24149818a04c42a388ea818b17a469581310a8e0b846628405031e039407382af02920f6c1a48c79263a35041078763018a0b3a0a4c18f05c2331415a81490bd2141465280d70ec210841628433134e2a6ca9b89c0864b177c98b8da0831f0524098854705c233142f487610eb20f4421082c528be14143cc8de710920b5c06982d52dd65e5a0a4c5e90ec217a469581310a8e0b84662840503a20f444a4818f01ca039c1578421058a31f410083250b4616643ac8815029211342a1481581ae0b846628a5d210617cc40a886b0efa2812219c43313c125262f48d2b0262151c1708cc5080a07440c780e501ce0abc1e88c7d0a5e350227dd1590aa640220c7c42128be0b8466282c509f617a40c782d510921d620c7c1310a8e0b8466282c507a213ec16b818f1bce5fa42f48e7f0b4616943ac97290e0e1a646df8de889f713ec09885470f3113eea2f81310a8e29742f482e1198a34ac28382c503a213ec29782b1212913ee7ab942d09f60c9492a807909b61284a3f909489f750b473895691a8203344bd41318aa2381c2f484fb02621d64847413189f604c41e889cb0f260b8466285e91c92035c07280e70a0e260c55d894d129237124c1d7311c96399a4a6cabb0be621ac3be8a0b129a2a24b028d27167d0f2e1e58a88929b2decbc48b3689f707442f282e1198a04c43c98db31306039407384fb07a2272c55d908289f71cc44a684fa9ccf04d4013431986321ad41344db39b6639264c181309b6717a42838cfb02620f444e587931576426c1e889cb05c2331455d85f310d61df406b8a050842205615a88149577311cafa8a85957627ba4aac9550ad528165428a89079610ce6d98a0487970f2c08e8b7887972a240ed83cb167905f61389428826305f41708cc502860c1409881871b8a17a40c387610472426cbc29283188d05f61708cc5028617a4182813102fa061c219876321363924725c50d2c8939262c18abb188e5194634443385c233142f483050262061c11c8433157657d46234131880a04c4af483232e7a002271dc5bd0b7e27c26e2cdc514d138be2f885bd14d1265e1e889969c4f05745854e1b942a5e245264e058bd21d847024e0781d61f04702c87111d5331643b8cc49c0332945294dfb8b7a16e46344df98b7a16fc53f4a778b7e16e453b4b298b7a16e45944a47994a291a4ddc9bb028517b62c085ec9a5b0dec0bc872306ae19e42b74cc589de2f868fb8afa869f0d3c48f4a4f8b7a389a355c71d004513be2778877149e2f2c5e983ff1b3e0dfc3558d62949f21dc5e58df910ee38045158dfb17c233148e1879317c20f442f9886b107e2a740ae85bf179e0b541bc8d2d17ce48745b186ef149e2f7a5f0c57d17c133166fd8cc50be621ac3be8e05153933166628d629c0b58145c44e01994a28aa662ccc5064937ee1e88391030e30826fcc87709de2f4a686c61b1a1931668f48c5917fd37b647886bf066e517a553c6eb05bd2a2e55397891515379699d855b2df53766b71981a8aab15546e5d70b28bd371e4358bf291373354b2680b31135371650f946513dd36feb928a509b7315f45254da7a98a12f261ecc3d0af630a26cec5752bf1366e3838c2f052a5b026cbc5751599363e38e8ab09b0f24e46134d859bce23aa4e5c391139533161ff83792f1e57ea1c8c5dd28c20e440f5473ba3d21df41e78cd516821cec05981150d32331251bd287146d35f604480fe9aef15d46014c019802239451a4d6397c224e45e74ce3af12283a292cd7d143513ee2ed8707185e1434268926289df13ec5e584fb1aee36143c98ce32b9e2a742df85f110d61df441f96a92f962f6c05985db243a1aec377870717be15d42848525086e13bc253961899c728ac6528ce3243a21ac37787070efa2f7c96d8bc91ac62a726c2d283171135de27d84bf17cd24ee2ed86bb1275268e2df89a29aeb154c8404d738e3a33726b6c83117e5358e08a8b089a4316fc6904b658baa2d926aece1f0dee049c91d4d5984b63d926a9c16b2c4d) (ReplayFast.packedGroup 6 0x50c6ce8b8c899f1f041eb953e87bb0efc2dc83dd097757cc98443dd87da16e406c91bf172d0efe1648cc7077e0f740a143bf8b72331c25d83bf099e2af40b8960309e61c5c01144f386fa0ad41ab44cf952a17bc43a877f19190e8e94391c707450f766cf8ad2856304f404981c481b30b8406c8cc484630f3c3be91e92dbe076a0fbc4f30aad044eafa8a7c81b3052406c8231022605044388c2f0e0e5ea4a3a831a8227052411895cf02920364118873107ba0ac408989a303ee16da25dcd9715a5044e06c807f02262bcc53e80b72372581221cc78f01fd0dde2f9886b0efa579c53e42b185aa0dec25d42318462379c0a4823102820ac41bb83f106fe599c37784392bea2b6221cc5bd24d65fc21f8d78918810dde1588377175a133c4ec85b686ef08c41588113029237e45738a6d15ea0dfc21c837684630ac406c8113029217a42a883db027215141f886dd0cca0dfc1fe9207293660a447e8c110462108c2cd8599270e00fc3798081075a0b6439682c32e7248bc28289a712e91996be086648dbb0524598949b109a2c821f8c14901b215442a2811315e62f1c5d085bd0f6d07de0fb95f507e22ac22dbc7b71741133e0a480d90bd2133c6958d7a8aa315445678dae8aa3044c5988af314fa58143da88b9139110e63be91e919aa10e409686ef0e75151609c83db05aa0dec60844cf86fe0f4416a84bb8f32304221cd2032fe229b2158c2b11bce10e46fd8c7a8873101c08982b10292526c21c42b1952e52dc1584429ad3e2012158c11314fa03ec579412d9866430457540d988520524096837f06f60364158897d0976304c1f895cf133207da25dc14901b20ac44be95cf134631ec214c14901b20ac44be95cf025a0dfc1ae811314ee1542158c149025a0dec1bf835d022610a409c9207293606f42db815708720ac449a8c12856312ec1e182b088732c845988b15050a2bca214c149025a0dec1bf835d085210e40a081bd02ae133c4ce85450f6e57d455445458f6e2e6a267ca97097510e62148149025a0dec1bf8acf0cca2b3c63d4429829204b41bf835d0226151206cc149025a0dec1bf835d0226050c06c95cf0872151426785751b2e5e0c2148c1e8a8b29f42df855088730524ae7837f02860dec1ae8439099f51d443844398872133c4cc85ef10d2477c6a48c12899f0fac26784111672202c6b68aac887329dc2f788750efe10442a240d9829204b41bf837b06ba044c21c80d91bce27642a88c7b0ccb1edc609455194fa2c5465b8af28a8b5f2457344cf9a92477cb6441f781ba07da06cc0eb01b215d4bdb97831b7631a206cc4cf0a8a0364be04545899e17bc434887523be1dfc6a486651825133e59485ef10ea1dfc3328b14887320ec5718c7b16bd04b608981490bd2070c0e2812d027a154426787590e620f743cc86dd02ee10e440b860f0cda596c9b144cf8aa205240e28139027a48040e1909b1cfa417c40a84cf04c615122a8c1130292071409c8550899f10040bc8cdb099d154653585510be108c66eb823106351e6616a8bcd0ea628923b1d25f2cb91b760c986dd00ee369a2a2c54521491d4e0ea8cb88ccb1994208472dae5a08a49c246f3ab6e526cbec966b03251b769b187c700ee064c40b801129911996bc38365149e309a2a8c86b0efa0f2e59e96051511044e1e584050292044cae783db293656dc0f48139240e16648e293372f6657f462b85e90eba426c37997830f062efa089c4050292154416a81710c2a0dec5e69345048257f48ff96030b46039451281bb022620d402193f70635179e8e282710e5915461e58405029257f41df81428a4b16e45f985092849133e0a197831b2e15d421dc3ed0b7e46fc5df43cb82920dfc3a98149080a56ec2f483cb2b9e1d621e5c1491b3e1014add87c1077f24e45588243abea2e820a4c2e1198a05242f48243077e0b14b5d89ad2419090e0a4818705c233142f482432d760efc9068d79029217a43b18b6314ba357a1dfc149018a299c3c9424382920b841628cc4818b32940a483d905c2331413580c50bd20efc3ac82c507961e4c0c396bb048635e463643cb8bd20b8466280c5029232941df8759058a0f6413587932d7635e46368e26877f0b1449d432587f24af218cc3f92be10ac61df8bc6829303140a482b1194a26bc2f8886b10ea47a43bf83250632386c4de8a21163e285a18cc149056232944d780c5063217c443591e910d2477c1928d4907960b541708cc508020de4aa443cb9472284cad08a3e864b27ec50195a113e90c66652830514a6286c4268a62856305241828e0507ba1cc40a48305018a0b8466282b105aa0de44248a5d1abe14bc2198271086a5bb4068923e856315446528a66831f0c14700852513d505369f686dd2dc905260a68de7029221c4158818f01d623acb93973106220c3453d82ce8563052484d4189a5fa0622121c18d1ba2299a0a4c14d0bd205243ac82430842212416a82b10f8215f453342438bd21d640a68149018a108442482d505621f040c68242856317a43ac80c519f6141c04e868b20a64214737826304e747dc571414d859e053452e909b04e60de416a80c5029a17a42f38a5d07a20b846628d2b0eb2339c6af8433086a5bb41929255099e1e62139c14d14ba426c0a687c1018a063452e82439fce31dc533423f856a)) (q (ReplayFast.packedGroup 6 0x2c544118b3090170ef4ac9402380462d923ccc37b0f3114962ba85248463172c11845ed8b7217b23e3c305148d1ede1e38d5c8f0f0f4468146a18b861a823c1c547192917aec2b85ea8ebb0f544e5473baefe59c2148c00105211cae312894c87230f541c8470d83a6242a372c9af01c503160ca80c482230444553465989662392312c1951949135e26b8878870f16e41c3462187c221922f5c3ad0e5516de33a8958807300e431245818f0e3342097c4412ffa103c08a80b30b6e53ac325812e897717c4435827f8efa47a42c04113877e16fc06c8ae515de2ba41e385f109765cc2008c27f0022044c57983bf8b7e36ba13fc113077e09fc6ed8a948b6f53acb97850f0e19160644d86c0822747dc08944bb95c221aa089c3bf04fe376c08943998c3e47c4013427f84fe2efc355801104fe2bca1bbd789180909fe8fb85b72f1209fc06c83770b0230341df85b90be221ac3ee839918c22e0c35480bb12550e662dc85f110de1e3c92a80b31bb90dde00883bf0b020ddc06c8b0104fe1c3c1ea977715c61b945618f970d850dde310827f84fe160491f80b30b72245a13fc0d900220ddc2c086590b7209fc2f580112f6e17a406c83bf0092312c25d427f878a48fc05995cd022a21ac3ee87ed15c6312c0b3c92b04fe1a641cc81671b41196691f80b30b72245c58045818b7236bc089c011022512ee81685052b9a04ac91f961b0182031c26f882d2d2636841be932c86ef036425d83770b722fec627926b1c3d0dde25d83bf06ee0364024923f016616e45fd85f110de1a2c5b4878f043203fc818903908424d9225dc377097616e42c085eb10d647a41df83d501b219643bb97770d162e0c10c8681206119664e48c0c89771aac1bb80d9009216040088b0100221a2c32c8c4b21c10dde06c83770b0212ec5fd437780221aac2dc83768e5b5e2458d46f3aa9652940e246e58dca2cc225dc5b909762b02372cc4b164e1a9c37b90ee8dbb31fc59543e987d22442366c5172ead1aae2dc8dae877f47dc0088b1500224a0c57983bf0ccb0ef4a5b464f87da224a310c0111661179e2df84ba8b6f0044593455182d6341a121c8bf0f7221ac12185ee885303642db430b885226f2011c1d500450b7e2df85bb14e9090e5a39660845b196458c414582a6074c9a5412fad1a49ba01dc17116ad008e2ea85b5095a2d92008c023048600442f380230486050c2f2817327220514008803b2f4e1c5c2f88dab14dd00ee011824302861544008c2430046036409783ff1b3e03ac3e082c90076517c10080e701ca168c1718b652e5e06f40089684807717541eb874b0dfa15cca9f83ff03a205a40da803b05be003c185822d2389179e6ed8d9f01a61f0446c45518bca05cc9c8850d0ad6074439885d727a215446798d07131e01d4056864e8aa317940b9939103a214342b585d70e624f4433a87270c4212c40569600825f090c0a1960b0046090c0a185e502e64e4428688ab27fe04fc09788a10595151642a85f08a530e8c5584243804617a412185290fde376c4b145298486034c2f485050a5246dc7824529848617a428280d3152a2b1c35480bb1e4a305c9428f268487008c1218ddb099e0b2a21dc3bd2391090e011824308760b22121c5291272090a294c5291272008c2f4854502e247fc68385a30ec223acb97813f106a0b2a2a2ca8d25062aa2294c3ff1272008c2f485292cc61514b0196e326925ca434c93c715391516546960d153114a649c8023156210ee0b891ff2c06341c2d180e701ca2d92185c2af19220ee2116c16902de168c5b241dba02e46242a6916a807710140e88169066e0c8c37285e6804700ec01185452c1a2f7a01dc02303b6133c01d8bbf2986315201dc02303b6036463484cf0075008e0ed802309de08b418581091b3e17a43ae80d90e1e10ec2dc855118810c2e27785750b721ddc3668be6845b076c11687852c020424b0180230aea16e42f5886923b24a1c3668bce804708b40ed8cc702120c2c29486650aea16e42f5877710d247649438c4100461c5c613817109e6580a332c5750b721ddc2a8c783178d14a62ba85b901b217ac62c886a8617076c11680d9007508b60ed819501b217a42ee904d099e14a418585e51b3e58040b995fd2c165d241ce81eb018e01a403a875d12aa15bc3078669045a429473e895721010c2e29481db099e13bc2ee81090aea14242a89461022a0c2c5f385750b721b322a8c5510aea16e41f692bc8a53076c26785290212367c2a881db0a520424afe83e52c02413491f80c1066e573409580c7099e13bc1de80751e8e15bc1ae871723ea5652294d5cd022a14242ba85b90bd621ac437883f111e14a43778da10d321b522a8cbd32c1a2eb2267d04d099e05a44238336899f101441a82010256027c2d18d3e807710140e887312b9a177c19883e32c4a09c401d443b8dee42d21eed5f517590efe06c8b9683b7076c6cf83dd077e10ec2a841db899e0f741df85510b7e0364afa85f117762e44434886b078e47643be928703b62e7408a817106fa580c0dd80d700fe36622a8d5f5174d151643b8b84899f0f741df843a87bb2b341dfc5b9077e0f7425d84ef0cca15142a881712c0613cc38b8023099e03aa332c0d91b3e16deafa8b8c8aa303642a895f51725154606c85752bf21aac5c5454581b2) (q (ReplayFast.packedGroup 6 0x2efa0d5c2a505e6039409c86250afa04243ae8793032a47dc6168b3115e61104b989727022a1bbc571836f010e0bdc3f587f10fe647643c7888f0f521d44b0786d503561c5c059869902ae0a1c92742f385e617cc43491d901ca0af61c3875d23ee0af21c3c13901ca042465e85f310da1e9431285dd28c204540d88b5885e7015415281390c4a039441a85f310d256e459880550272189407285f310d256e441a82f2865f20d457942f395c617cc43687a50272225c21381b0854b0a9407281390afa04243ae819512f50a9607283d500aa0ff409c86250bba03140ca82a528c2219c0a8933b28be08042d3888c857b2c4c58542a5863204e4593838715c5039eb9882f32e4d039607281390e6e039c2be87930549039e0728737027216f431285ef10da1e9407382a587e22eb2073cb09022a06c45af40e5827203940738243182a05741b182d3021214348fb8b13162e37f446185e50b2a1dec27a8459065d039e07280e702120a9460a97c11bf90a9609c81950c4a031421d85e50bba073c2f48761070a1f0c6e495a3226658243259505099a131a073c0e5027232f460a8c0f0b7226743778da10d326012072c1390c4a015415e86ab0212090c8fb8b1719e6035c07380e5054a5cc4615858716391aae6538138857b04e4062862500aa1aac372810902aa30e41c38b6082ab33cc0c283e3080217740e785e90ec23724ad195052c121ad40aa871105ba0af447146e5827203142f4857d0dca1e563af884c8dcb04e42f487611b921bbc4ce8c368d57090cbe08daf162d10ee09c843b160a2c442dc8dfc887710ec0ac967a88771aac6074243827223843124139848604e4372843b02922122372c2430f2a1b9449b483587aa20da372c13904861e5470d83d50dca17740a485e90eb2245c51088ab2ece28323cad1c30dcb090c09c81490dca17c443591e90f2a082441a4795848604e40a48a330f2a245c4854795848604e402a82c50f2920d66008bfd14611b461f69631143d090e121840711c2090c20388cc848721dc121813914961d74530424380aa100412183e30bbe1cc4368887728c24954b0d80c1067e20d40fe888d855e1f3243bc1390e9d21568fb89568da32384121c13902920c140848243146212162dd8c9b1b21090e121830502722982121c30502720f8c2ef87310292073c02a85e90802090c24280490da2141491f868f0f0a59ac1dc945f039a00cc54d8a0a8da304e45254243860a042409c84851402295c50f85bb0d5202ec50582430fba24aa242c13900aa0b145254239858a23a209cd1f712e61b4402a8011090a0ba411c81392f1a0fb466e85f10e3a21ac5868b0723d22ff209cc8550da20154008823904d60f7c4ba81cf027108e643b88550da20fb42038055002212142f488fd0b76223411c8afc91fb0154008848505d2337438e8b0a90ef215439886d100aa004424281cf241a29e457e485588761b4209cc13906f652440008c6c907724e458546dd961e5fbc9238d908da3004402a8485058a2c52310d1d90db9155641d8c3089df0b1402ac55510ee01543c98c2080ab240c277887700aa21542aac0550c4a240c27782e10aaa06544d383d52652177492980c70eba21dc6b195fb01ae04242be80b32bdd15564dd80550afa21dc48184ef0be621d43bf895117a5015602a89b305d31e4c008405590ee28ac02a89930a8e1554174801107a621dc2f487592a7e358a174c90300220f4c367854710ee13bc17085e91ac647fc0b8953f06fa580c57885a52dc60eb416e86210c1e08ac17486bb2e52372c0e142e98a0a4c7c829902d05420ba46474555932626c402ac90313260f542a3887709de0b842f486cf0da2422428285070bba269c8e1925510ce11bc22094610a324ca450788fd009203042aa80c72a7241ac8198e7700aa429c31d82191b251b4648188770bd200446ed89731bda2f5c4d080d70be221bc3c787590da248fa4c9c9b9132621dc48184ef153a26f62df82089373240c43b84ef137225cc21d8a22937317a428288f4936721dc51549b180221e4c4818d9f09de0b844d8817106fa580cba496e302a606fa4d8c9390e5200ac6c78959183d26be4f8930914bd1d766cf875c935b21ac00d49a787fe17741ea925528c2219c6f2499d82422f224ccc42120b5263e3ac953e92b3256498449839ae629c2481d1f7120523862f488e084430f641bd87530f320b54a488bcd044125d63128975090a30046498a3092eb2bf46498b02927f24fc53f427f90d6110413f47958c4a290c3ca8a4c92e7470c00843dd957a345c3c983dc8a8b263455e85451861258e5258abd186e0044984879312b31df46e34957802227d2218c9e70862290a182c305030e00424a6c011142a57e44f34147828e29f249bc01101b228d4bc48a10926b57d45e3491780225e2450f4911858a0042485c01114d123f60088ce3145917ae2f5867291cb5e4c2a78e551fee096c7f845ed8bda57b46be48d99b1e2b4a455d35f2a9607b2450c2192ec9226e7c48f850a963df2449c06b0315079e9af954b03cd130e81784c31f510bde1e2821906de0bda43cc4672a8201d40fe4865866e07fa2a4c5490ec9215668b8a9c909b1c3c4b94849897e28d2423c62513dd179e61c85e717f120ee3ca8c40901b0f1c435880d10e9208e0b981bc902b) (ReplayFast.packedGroup 6 0x9400d80c50b7e03ec072879301d606c42ea812e81cb16fc2a3857d14ba294453485d504fe38ba062c01d030a1e4c54a978915b1006e0628009004a006c07285bf01ce03ec2ea81130f2603ac097c50d126a1b044d641138afa36e4717883d14d103ee312885f14ad039e008818701ca006c00480e70b7e00240128931187a17c492b812e81cf24c42aa40e58272002400e89d90411006e01280e500365e1452e80fb030e311a00dc02501ca002400882e9030e15d4bc18c6907da203400d40e5803a2a146cb82e8801304c4072805507fa00940a380e70b7e05543c981b10f2606bc28681ab0bb616fc3988055022607442f285b5095612b42f8886b0efa5ff408a895b0a7e113413b80090646060c65786752af5044e2df81131b5e30b2089c793022606aa0aac57d10064bc451e40e7803a2a140c2879302aa2b4c54a83c513de161c5608ab105a60d8cb8e87eb01cd06162be89ee828f04c407283d70e6200940a38793031e06ac2ed81af0362321c28681850b7e07b4af987ce83db57d442a41b1803a2aea0d7d5f52fe906ae31283052bea286a0c7c147026203941eb8731004a007454285d702aa321c569850d031e06160e881850bca16d49c884ab0e46275a0c7c01d02bb47dc53e41558c4a0c144f5414782620394012801d00aa15f44f795f5058a287a098c0c501cb0394098814705d200744de85288263039409881478f860552098c01105d2061c08fc78312c9039608f80e5004a24c46dc81432c1636e43c997850f8e17a43b088eb022711bcafa8112823f03944988011003a16042a240e581ca0ba43c981432c16007454a811f028e27ba08fc01d07ba279a072c025003a15f40c789ee804b00940d8813101ca16fc2f7886b0efa1f3c0f685bf0bde21ac3be87cf10d2476400e811f0ee613244a68a370f25047e5268a3f06be1322072c11f004a06c40fe81ab0b7a17bc435877d01ca0f248f487390dde03acb93886d0f4a21bc3c7805502ba0ff4098801d156227bc15e8ac106c606bc0ab8e91046507f601281b1035616f42f7886923b200740fe41ab803a2b620aec131003a10b40d585bd0bde21d43bf8abd003a057467241ab803a27c40d58abe8263015400882c505d204c467b886923b24a1c43582050ee61324609420585d204c467b886923b24a1c613413185d2007410282e9003a04c2102c5bd0bde21a48ec81fda50e2ac20d8c1fd040a08e414085bd023e07f410285ef10d647a400e89ef079213bc54a86250e721bbc43687a50efa4ebc1e58087043206c4732902d022a37dc04e42bd803a0c6453e4281803a009456c4205818a07f610281fd048616fc2f7886b0efa1f3c525420583fa090c0fe811f004a16fc67b886b0efa5ff408a840f016621d43bf91e900aa154400e842d080217a4140835524061a642a286ef241e0c942268815064605c410285a52e510a060128c4083fb009400e8139081a2b620aac5e9070a5b12012c1fd004a055411cc5bf0bde21ac3be87cf03db57e42778a1e82ab00940fe84ef02aa07b41eb801d0be621a443591d90efa1fb454a83c50eaa0e4c6f4869900ba0f2c377836f05e105560fe815483db0074423402583fa00740f680250b7e17bc43588750efa1dfc3e786d1129900960fe813907da00744f780251c5107b60fe801d0b02189439581ed0bde21ac3be8931086107b600e86250e5607b44f341fd80aa00440fe82c50022160411c824387da348211cc01d0a8907f602a8011058a063e0088581031e00744c68208831f0ba400e84851569047e00e811f159e01542f7886b10ea1df43bf818f0f9e5ff498481fd135e1dcca338e2514320b1452441fd803a047c56785ef10d61df40c79309078e03140fe83ed0c9e20341b58b7a83fb007408f8acf0bde21ac3be818f0f9e258a0c7c01d159a047c00e877715b105761b689e4823f047c0ae879305d216fc2f7886b0efa1f3c98495f91431047e08f83bd031d07b61f683bd2599063e00e89a31191047e08f815d1a2e256452295f909de28620aec11f003a053c00e8acd02aa04847d44155803a27ba09cc01d1579047e02a89711222160400840e58c4a00741748793031d03164888054803b04e407280c5003a047c2be879325062e5a08fc52b003b0af40728139018a00742be811e803b0af40728139018a007408fc79302121d745c6978904862fe200ec01d057a039409c80c50c4a01540ae86ab106a49540598897168500760728139018a007408f857d0b061e4c9418b90823f14ac00ec2bd01ca04e4062801d0afa160c084875d17e1007609c80c5057a015420286250bba065400e83d528c2495443380b3267607f406b95ee803b04e406285e90f2a04e406280e5057a01542f9886923b2189400e815516262fa200ec139018a039402a862504722e341f18bf10b72259c2f9886f111e17740ca865902120074c0286d70e361c6434c869d0d4618346d092990dde2f242928115023e0a040f680b30bd90af60728139018a0a1e8fb8b00835700944a840e581ca04e4356895081cb039409c862503561cdc2de881907920a1c2be858702121e4c3ae82bd05e617c443591e90e721bbcb93872d15d10bcebc48aec857b06ac152c5bd1b5d0a1e0d585bd01ca17bc43491d9057a06ac02a813901ca0b1440c83190272189402a9789065e)))) (q (q (ReplayFast.packedGroup 6 0x23140b087bf2cc1016608f83bd00ae55b40988ae306d60162098c665023f015c167956d162a470c4d48c3080af002402b8c0881f3387c3538aa0818b1bdc2e180f880af0024098811f002201cc1fe8057099e177492a94610166045407d80c70fee0f142a380c51a6222fc3ee87ed025e08640b3405780121d24695875900ae5732098c011058a01ca08fc073023e1cdc1ea898e825f00245bf411f80120044010811f06622cb208fc0732b9a04ac91f837d0bbe0f54a9f80111a56376c2a381cf03de047c26a8920823f01cc6ed801107aa0b14a9f81ef247e573409585df1a56151c0e7868f2c4a1dbc05486cc81f700245e140c780122cb2008c011018e57445e580c72ba2004407d960d172d03eeae891c310722ffa07cd70f0e71031e0088055013f0024111405580123022008c09f018e004402a80f902762f7a04fc0c700220154ab6809f1c3e22b4b868bce818f015400880c701f5044e1ce95ea81f7142c16540f98ba6178c9c789290825031e02a809f0022142cab685e30e6e0b848e1828f24ee248c00b816f10ca01d406380f90746307a07cc8af10723072063c5470e521c3c4b487832046460c2a6919e813f0154008956d018e027c073c3a3184d027e02a850b013d031e02a80110a16310404fc21300aa142c16595cd025648fc3f785d30e62151c2f182e1039e1ac405f84b10b6a145c371959080e700244bf401180aa0b842a380110591015e91f83e30bbe073c3d8401180121d24af287f707c6027cb0d923f0ec202fc42d8ded066e01cc67e87ef002101560638afb00aa2c9c93b960d15e5015602a805707da039670f95851159031e02b80550792151c07292772d5e358c5c482851d5a2f6c38b80c681cb24bc5ef8e1f2d3e22b2063d3e303d204ec2a880c702ea06f40368d4281b700245f140c580125d3202bc0c515f6031402b80db01ca01541e495d71711039602a91c32a8a02cc4178bda81b72f4c062c3f501b6376c02a80c5164d036e1fa8b1481b31a9c3528ba4818b23fc9be405780aa002439b87f680ab2f8402a805726fa231c3bf880b15c5015e1de96ae80ab031402b80d900aa2f9c062805701b2015459880d9018a015c02a91c301b6099c5e340d980ae00245f1800923862cb400480db04ce2f0a02bc0c500ae03645f380c500ae036441c8c6081b31d5c97489f680af00240628ddb00ae317c5978be518ce17040e583f901b61424ac787f9247a22fc46187650f1e1f9425c80f9054e096c5c040578012376c5f18009165a002462e81cb2b9a045406c85090b82563c9e388bf0d3220fc02b876481b3002463240d5801230fa062cb1507ea2f4a02bc4b50a5901563ab88d4804b00243a44021801231ba00ec3610041006e16a83d32a7e0df4a4881bf038a0a240ba8b3280230df41ab8ceb2b21002601283ed001216f4bf04009801224c40124009804a00240a482e9003a004494388c5118e20c43bf8d9119da2b6400480d900aa0b1400e85e912762a0a008c025001203640a4805504d6061c008840500360b1400e85e9156624ec53c8aaa804b002406c814900aa0b1413581870022101400d811f05d1006e1ec931d02e20dec30a98572e350046004814905d2004441d82a50036002406c8055058a00742f48011004a015c49d8b0d162e0fcc49f4057802224c4004814905d2036402a82c50db900961df801a8023015400480d904d6052416283d90bd200443af8d791af631b200dc00902920ba406c8055058a00742f4801b14fe29cc008893b07da0b7c4c1401b801203640a48055058a00742f482e92e06006c49d875f2d162aca00dc01d00120524174970300362aac2dd8d8f3025006e004814901b2007402a840105aa0dec008954909ee2b22008c7310e1a0882004c01b004a00440049465172d006e27780110b7a1cdc06280090bd21d7c02b80d5079e039cafa80fb0f26006c2f7835510d61a643be91e916823354901811501661bbc907844111d5015e06a80110db20f3c17485bd018a002449881f10be22fbc34c886b10de1df48f4882716823354901811501661bbca75920f17da10dc2bd8057168903560088009003a12fc54f4011804a002400895f5172d004627780250012039400880e72bea03ec3c985810afa28d2008c025001203542df85f110d2004443540e5804a002407295f901ce03ec2c080d481f724c45c640e78c4a24c451740e5804a002467b886910d6004406ac93117f1004693091d905d200442df80090b0224c41cb8bee818b002402a80c50e6e039c07d80e501aa0ddc1628b9081f7039c062800901f613bc00895f91722261c50840fb818a039c2de85ef10d647a49018737126225a2073c0c50e6e002400e805515462a2c3c98575081a0b1454f40c58012009406280e52bea2e446bb879281cb00242c1857505d21e4cafa8a1081ab24c45f840c5804a015406280d5058a16fc2f7886b0efa21a48ec80092bf22e4430e8aca81ab009406282430c4a00242f48bf91c6610a2062c0c5004a0024afa8931142213bc51740c580aa004416280250b7e031406a83c11191035600885e91c66179a062c5bf0bde090c435882b0efa21a40048bf101aa2fba012c009003a2a9200dc57b0afa015400d802512620b1452040258baa16fc22084ba8037151c02a85e912620b1421740098012) (ReplayFast.packedGroup 6 0x68e05b88ba830710842fe41818762000418a40cb8842068a00ac01507220f9c285881d060a1b0c17b40a58612079a00ac01506d501262108024802b142c024945f01ae0ffc10080cb238600542cc9253016602940c187ad11850296024945f002a142c06b826701b50056024945f07fe08042cc9253014a083c0238323055e0052065c0490a160ffc10083d528be1664af580cb24a50126084801107aa0604b8883d507fe06040e781eb1cfe169c2cc925328c2011c19f80a7006605ec42d89210a1614140248c17250a0b0c99f80da809305ec0c089210a16042400881eb07aa39fc2cc925310b6169ca308047067e029c98e81cf00660ffc1dc81cd0a0a038c1a4830500923684995960700121c4c34580bf04110d260c0817b1242142c17bc505210d07ae084801102f6060449080e30a16156427881eb3052216c9c382f68347416473a81a31f590bde4e3837906c507ae0c084f10ab20424008817b1242038c28583d5002607ac2cf836305ee0d221b5c50b06490d8e39d8319108100561ff83d5039e0d8c73f8201021a00541dc859f28c10d8e1ff83d50b32169c3e694608197032c31542f781564c7204ac49b0a05019624c804508a901860208061213e5a1424d908880c3018483d806509224222032c0412d0901861b1905b00d2010406b806104b22ebc04a9685208e4b147f5819508de38f4032909505ee00aa030c65d21120dac8198637212a11dc030436b86c6416c0348041175e5a14a8794af1fd6425423790ad1a7641aa030c0610d050d8e02081b91129018631b80690082197443e92eb212a503c7f581b3020e528c030904686bf069c179421f8a42087c94b82e886ab11f4926880e86a342442a690768663142c0f6432f82b62212004c00918d5038e00480e2864b002467e431980121e6a189c00917690c160048bc485ef0024a2e42f38012204a178c00914390bbe0048ad685db002462e42e98012162a16fc0090b1d0b4600485888597002463342bd80122e52152c00917e90a3e0048c0a850f00244f642818012299213fc009177909de0048b4c849b002459d424380122d7211fc009170108e60048a9284670024543422380122dc2104c00916cd07d61fc8bab117e1ee469881f50e2e3382102c1410e0e14fa0fec1fd040a082412a90030a9a4492110c25f04b2431a109d11721d2094489d4209a1ea15347fc4205a26a095487c41fda19e3fcc86641f19cfa233c84d41ef814a595a0f6c5d3240e04ea0f4d1672a82404a0f2c5e1120106c6399873504d106be0d78a8101762a0a0d7c0b701722cd20d5c0ad0a6d063e284857708b6155a0c3c00915a906162e993ea830700249be8b8682cf116c2bb907482c3550423394452efa06f20aac5350c4e00aa089c0110212580408995fc8277006416740e789b6542a05fcd4506265f4466f407d8012313200cc11f058a047c47891c3002204246cf80bf0ba64dd41478503002204240bb8019002e5a4c2318091105a03bc03e40bf828e002405f813b023e00440848ddb0d6213e42c880e7265a5642073c7230d96427a05fc13b023e23c48e180110212376c073868d08ae02fc0a3c0090fed02feae6923f09f204ac05f885b0c3e25b2073c8f107be0df4a9f8843105a039c3ac413b823e23c400881091b3e04ec09581550012047c0b08ddb0e1e1e6c00881092d26051a0b0c0090022042491f95cd0256216cb4985910d161b3c84f4155804e03bc35f41478012164434590a08277248c1ef841303ca24944af407d849a01f208fc073023e174c00881090bc204e63ad85fc823f00440848073051e0f7c2e98923238607a48e093750bc232643588731002e004408481cf0a0612c4b498463012216dc25082ed0735039e05f923e80af0024612401180220076ae8809e8023004402b801d023e142c09c8b012386039c60683f9172e1a9c91e41398022015c08f80e70a16007409c8b01171e30345cb83cd23a9047e00e8011023e133c09d814716020526b4c8c0c828f047c00884cf003a2c04098813a823f007409c811f003a015c00888fb050d04ee00e8bf68273007402b80110c060a1a08fc6c3171e1d6c85540f996062b94a618afc81cb178c31140c583660d4202cc3b92a5a258491a8672803b015c00880590a16376cab0811501ce047c00e80c501ca507458586a1164d039602c8ddb0022015c08f850b01ce0074ab08115018a551405983f90272039407c8c1f0d4e1f7a062c3c916b203145bc4139858a004200ecb3117060074613411f80b2376c008805701ce5514059850b0ba60b140f3811f02722b8c59380f915e504e61e483f92bae03960728bbe823f0f54a9f837d00220b14ab0812b026e04541fe8ddb0a16151c5988b83178e086408f8139124208fc5e69779075a0b74392942f0cd20b0c03488ee82732f1caa283d50ba6073c630868f0d865894354876f129602a481685170bea16d208fcb83058a2f1c10c83c506fa047c4908bcd2ef20b4438b866105dd047e5e38c610d861aa46a640e79bb61d5c6e981c1058a204202cc05700b2039c39b875b023e34648fb8138823f039c39b875b00b2015c6099287117e23148f487bf1c3e30dcbfb8d491629039e02c8057023e039c00888fb026204e61d18b0a826348fc0599704823f016402b80111882304c47d9287162a)) (q (ReplayFast.packedGroup 6 0xd861b080be834306840d48ad0817f02fc252807c83433b240d08e5a87d3174404f438f8b5614544fe802686e3000494d94fb09964a721b6c45b00f90d8e043812e8507027c1c1427f84fe0a0c35b8a4a84ff09fc505408d811a01f218ac4a306290d3e1d686ec862b0c5403e433180f251ba004c00905010c664a4807c8553494c09d42a7a8ee0082152c68d246d0a1605c949684f70bd4b69427784be0e4a121c7532eb1080e948922683f30b3430182ce80fb07e4614807d2d462b0203ec1f918520fb403e91f70eaa4a0c8e48b1911862ec41c787e50c060aa45ea41f980fa07e462788b11632080c4d48c44840701f40fc8c4f11622c641fc875719a22ec4b5e80b3016e551456041f980fa47dc58c85e3002a2b047b7872f188907de74f854f1cad077e0cb80e283bb16942fe4187830e0dc41b782a4830f090c1b6827682e353ecbf9411faba2047a0b3c453306211420a4d1fd0ca209ec95c84ab08a5018603082c501de0496201824a80c3009421082c5024a05c4b0186cf038601840df4125858a00942108021025e1a441fb86cf208e416c12c863882330b541fd834e816b0f4466440a18b9220fc08e85790a1212dc3b240698ba64e3c20996cd00d2080a002c005016a47dc43d400592d200140a4887a800b25a46068c03000a04640928bff23862e5c35380a0824b0c64002811912d230340928b970c060fa45e5412592d20a1460641199466103455240a18b86028205ac005146600545528c0d079e300c56587ab23b202d448e960b16262faa05ac005016a303400281192d4e25a208cca3318060054552814f023a3ed205aca33180615e43ad80b510f60054552814f023a3ea205acc0d1466300c2bc815b03961424ac781f9117e23046c1877903ed001618c85e3180630340028405198e24741988509154a02d45ff890117f621e40b340b5879e07242e180b9095236a4a7b891b0f6a077a002c3190bc6300c6068bcb000a37846cf889901ae24740ab80b517fe24040c38bfa816b001400a8aa503920c646068d9f123a378406b8c030a1230342e184a910ba1decabb4005800a04ec5524005981a25a41e183192ada2fac1f78c030dea1bc42e1836325521fd408c8125100a201c34d87e30efa077405a80df000a0a9a206cc0312d24b6c3be8807286e0e6a201c0dd018d0fd605783b887e31ebc21243e7854600820bdc403263a08040bd88e687c731dc40143dd974630721cdc39b17050f369ab8ad88797184cc1d43c59a1a4fda1dfc1b116d50e8e02a828106de04ba1cec11d18050e6e5bc86f7169d07e60fc958e872f1aa463043938726603c5ba43938d4e1a9459a43918722277a090c11b02422b321c8c953009e472a1c3cbb718c251945634377903617f21b5c65d0cbe44221aac51f06a90da635a86ae86c70f043c88dea86c31a1c4fc868a86933ffc752819f22590cfe19f8e451ed6094c7b3433f867e390c12a8e40867f09846ac4323a05a5f8cbb58e94862b34a4bcf848308f245a2189d3e125e50a6614c83b8860b425473b819f1fd50bc67f590950342416a177c59b297d09fe13f8b5e85db1dd489542cb8a96153481042bda1fe0954109428f873a5ab2143c5d10c890a0e1b88369182509fe1b8836716b1098e628871d1835066e0d48fe6832f34bc0cd8197034a3f9a0cdce710336394a126d36b00f2581a02ed58d08a247f402e423f8b3a514211cc95f26e9089e01995b08447143428a81508433178461d4217892211a20ddc5ff12ba17ea0c7c56111ee16d20c3c18f109634da07dc5cd0bf9036e16280fb083e036c5e38b97030e1a045d886f303761c3c5df86f721aa095487f82b7228106ee5e38ddb152a02ec2f18f6f12022eda0c3cbc7172e0f248f58bb7030e1bbc37b8bbf0a82176405d4187978e061c54a80bb240655b4456971d1741061eaa295611bb6004443380c102561c3c075882d0d1644ea06dc0db172d03ee1628b9720be036e1b08ba12ada02ee8fb8af280af5b9468588168043051c06d8187025e015c0dd8281058a00840248025083e1cc405d867d0432580c0b891d309e502ee05d80fb2062096410b8219a3ee031a10bd603056a0aec86241bb80ae0a04012802100921cc420f80bb058a06ea02bc021058a012404f81bb00ae0d8402a41bba04e03ee07d821900a9061e06d8049058a027c0c3812f01f6015405b836f1141061e8fb80c7002a061a065c111077102ee3cc949080430124162809f004a107cbbb80212b5e554405d94a52a96551c10b80cb0d4e0c4c11c82bd275e09fc3db86f71c9e049c1318fd6819703ecad7955101765294aa5954726be1aa4065828f060a0bbc9d780b70596049c7788eef04c638d2065c05d05d902ee12686a90d4e088c02e823e80430094162809f26be56bc20f954b294a032c0dd9547044e5544010823f00ba02ec11142279cea4164131909c837756bc6b494a52a96551c000824d05e2095c0dd822704670ab401940218e6e5ddca5295472b5e085c1418257004208ca141d5af1ad25ddca52954b0002089c156803328ca06ec14340bb89661aa405d96b2804302dc14187e1116a4844010430986de0c1e7d18e6905fa477217bc9e31f0d099e73a8f0b01ea3d6a107c60f2e2d082659886a5164107ae0dc830683cf2a3c3538ac8839b301c57586a71645) (q (ReplayFast.packedGroup 6 0x34ccb9c826f2e69133e04f817906f6131c0e14425899e17dc277908485ef0dec16a83d1123e59bc0e1813d28ad07a62cc859b03d10a062e9809e83d34c942b441a3a0e6418c239908482f70a0400488990e9d002614080e3001205ec61a80ea82f7109c07588b1034503ceb71817a801307a407180090502109407986cf09fe0bda0f4c281001207a4071842589fe173c99041e9858a1094140400986da00240f444fd8b9e3552004c74f001222c46f080d714d21e0450f84fd0ef6230c9be82c5145507a61b6954102ae15040f485071bc2613c8b8454183120db4aa0815703d23dfc28389e3058a10920d1ca0113de287c06e81a28a7b1b84ba9453584d610049068ca8849703bc4f1824a8a63132c29b41a79a2638440d38dcc8a5b120c1b68ec083b7076c2a1854f0a964032295c52b0a5a153c2a98f7e8a5b334c7a1452b9f063e442a68f488a533b8423e8ebc8a4b11f473545238d160c62285c50b1eee3dfc2398f8a8a17142c7ba847d1f01142e23884771ef113ee76c8ee108ee3b1a27cc47908763e0227bc049007e5a02008c011021112ee842848120c5012e02584db263d04ee04f813a819b09c413580cc88df11bc23b847122bd11be8cb847322b1117e4a1815283af133402781d6883b1c745ac44178fae21620b2c16505bd10362f0929c81db03bc076807111310f2e10a832d11490f26006845486b30f2c3b142ed8c5a0bb48918553226d0bb62a682ec85e739a482a819f1fc10b9621a97e910490b4e2e980112ab60422132c195013a022471b423b87a20dfc53d40678d9e0a8c033865d04761f54410845f0a8e4fea0dcc485186d01561e9953e809301240938055037206542ff849b05e50156210805484132c2c1049740840315bc2488238839717fc07d84970b4651b20dbc5cd0eae0f5c20685fe8293124424694c0824f0154024868b04020d6425b821906fe06e40db8265024e1c3c00290a0824f06dc10c837f03720994387956111320df409383c9029229f45668ab126ae072c1fc8e1f05a646ac17288ad082e10743fe88dc824f049c56c42658b9a472c28689911731049e63481271f55052610c837f06fa06dc0dc809b02921c3c1328c1f024e1bdc7eb4265878e07241bf837d07e60b4c172859b2ab6105c20e88dd04ca20044638b1285cb06dc2f0846f0ad505262f085cd0292276c28682e50a790d660db804900aa080410c85e106fe06e4ab0837d06ba2d3c5448b5917060b4c1ac927d2aa64e445bc43598bc255ec93e8b78840301540db94451b2a0d640aa820086b301546ca94450d1606dc165804900aa06dc44c837d00fe2cac3de8c22840312dc5be40d58e52055202ac049036e080402a944d01aa5a1202ac20109ee47dc02481b70372026c1168d651f56424427c81491656015425d8359005513e61168b270a42147c850869f20cd12fe4af955a881714c429142f38bfe429484d8fb5092e0bcc83842018126012410080e50599080625f80490bc206dc0dc820123ee13dc0f28091037612442b585150c3e16ac205854701260d740ca807f09f2262427d80b3162a1d9c20844fb8a8e079426a80b101ae5a1c53980b9161d13e609680d309a912fe27b91f7040201240db81b9028612fc0aa8491091a0bbc015835d037616642f1853d0ffe13e41bd960914fa2c9c6db8b0089f332542088621100912fe25f84f883a707540e9861e89f306dc0a193fb20f63fac2a6909489ef01240db868b0926126c1778d250286055427ac3cb278913ce167921d0eb513c6a2284cd899a41dc848847120cd13be831847d210513567768f071e120d5478144cfa13641c423e90a4899b133423b847d20c1133683a847320c91326aad84c78b36257caa98d24897f12442468493116d12ee848854f1fd103de05c80dd01ee1e2c3c691df0efa0e361c6951e897317842ff85fd09225a92205c5e1295e1234177856a86eb153c77a43518bc20bbc1ba823883bb16740ee41498bc20524abd428389f6451a100c1ed009103560db80490bc6080420296e3289901561a88fe8809301241be80d5025e0dec02a807f07da102c402880923be1e3c07e80d72c065a74063404980920a0a237d5531c390b7e23782de887b11bc21e447f88de4bb2168c46f05a1117e237845e80fb11fc03e44b78d0201f2240c48100f911f623e807c8117022c03e44838afe01f223dc47b00f911e623c807c88ef11dc03e447588ea01f2239c47300f911c6238807c8877120c03e43af875e17aa165c2cb087504661bc8118896b005403944ad84d61a3a154d3f9055108162eb820483030e940c040658c8e0192252c3e92fbd0afe20082be88bb003422e426f836209ba251d445300202fa1a4c2ef2e5d05262e685e1173214348e586750a7a4a240068148834306841a444858b0a01f222dc7c1028656f407544518a1a10fc9c8816d00450b2e16590190aa6465a0aac1551b4910ee808916f0a9e45f2218c6950b6910be250831509fe327a06fc0dd01be2b6a1bbc5e106ed10b63618393085306bc78543978f2e0e5a044c08900f9109e00a80e32386109650f8a0107f203743c0923d136e29a2209c60126e901ee33c807b0bc249b2207c06b2dd64fd40c5440da4ba17f4b19948087ef07144e380e283bf06f40ef435b8b5e16ac9e8855f06b50fbe13f920d1209) (ReplayFast.packedGroup 6 0x36c1cb8d3481bb0044023818311ba031e0d98244804f178421084190aee017407388dd014e218401381c300de616c26640c180ea4a2a010c0c1002a00841538cbf0a0a100c7aa4021802a495405980c1004238b406340c181ba109c16984210181060e38792c1039e58943618503014e060a060c0dd084e01fc00885d326ea0b4c0a385f52a8a5584023811d1bb6574401283d5039e070c43080c1014e1b0c3878047258201fc2818419030723742da83b1000207fc2b4848f08c2122432b81b081bb174cab09545002a073c0ca8087011203740c185470bc207942fe84210832066c4bc927b002e01dcb35819d273a0b140c78cad01be00ac7a78f5f11123d320ffc68d0b6e06c439386e7025d060e06e8729004a03ac043841d005503760ff80890ba65514ab08025002a073c10980dd0bc2060a109c4211b590376075808715c6056c11082170026084c06e8cd884433f9c6b08212842f021c0cf8d1b17062b8c5b995b50b8e07cc25485490f71084e1fd819506664d0c9ce966a83ff022404381952ac2551400a819b002606741098f57210613fc0ff93432cd60b1406f4213aac255140098089032a00540d48f4f20a613fc0ff93432cd60b1446541ffaa8a5584023896f0152047a0ced8551a95047e2f095452ac2011c2e981cf0b6a047c111419b80fe0bcc0ce819a828f00441be93cc828b26a45b94125828e009609280252b4648fc0a284df0bfd07a636780ef0393232c7ae4145824a48fc0a285df0e620f540e787852c4a567405381c907f656a4a9d82c883930494ae6923f028a177c1ea9625014e1d2c39881cf195a570c1dc417fa4da05520a2d2e9024b04943ab80210546005407741258eae0f9c3ab80150249030692a947b10ce0304083933b004e05dc008413b8c9a211208cc5151a49006609d814502fe1d6c02e817907f6070c6c681c90122024c08c8d1505b60b2400c815282ff0df43ad41458eb204ee02e8179004a0b341be84b90385018609d82210425017602e850700c101760f4809b00c201740bc85e10bee07fc02489d51b1a55ec692804102fe16ac0a282a901ce1a2c26641ff80c2140c0f4817903860df402e84f283d301840f495ab0a0d07a6030817903fe141c169955b097e06f40e181e9099e1c8cbbe928883ff01840bc84c90a0d076621d807d22c101ce2948ed880c3423c0ec80610d160c52030c17906a2018403941d982f2076402489d483b305e494081d906ae0df411c876083b3026c0bc87230ac615749448017001a1a2c05f81d9038606f41be81ff09a2138c6fa876083ff1dac229831d0a6d07666ff8e030876325a02ec21700ba56fc0e481fe80bb076402e875a83ff085c04d817903fe1c3a02ec21703da17840ec81790ba21cfc3a085fb0a060b1c17a805d057a0bdcb0484691a490176022805c85ef145415e968d007e054c27b42f582f206f4688868b28925df4b04928906310b1e10b85e10ba217ec281809b02f215442868b992af61bf438180230e46554c1348685121e12ac29c854125390af610b809b02f207fe68881ff2d7d085e03980210a0e0a8c47a41d9804a56ac10b837b03b21c3a10bd3cd02f213220bfc17f2ab605e41bd89d502fe4dd42b787211a5a140c10b82f70eb5085e1b484a483ff05e42f0837b13aa15ac2d5856f099234b418893b30f320dec36796e72e36247c1d4875b0d2e0b1a0ecc5d12ab507269bb85e102f20df48d79391038619d410b409780d6025a08ed5d10031027e039809f00c30184153409f813e01cc01283a3023a0084039411d85461b3c4cc40a18af2171408e85090392056c1fc95b5300e33bc67f87b90f761c643be883f0f4a1de40ec8527035a155c050863d006e11d423f87710df1061e1fc832e82770af486a40b585aa0de41e8979d016904be1fa8430823f073c1e883fb05aa14bc9ce80a72c49044e08991c305e9044e00a812f0276047c2e98112827704bc00a813a825f04bc0c3809e83f30224734412f825e061e00a81f8825f005425a80e3030e0d8c1c0812f010e39a45e888a300d607fc2f2832486c7038c00a8187096a161c2c483631cd116265e895fb1145161e00a838a896b12d48e082f5802a0b3a0c5cd8b05ea062a04bc5cd012e289c6a0458587d6058a2c1d65f0a5d1606194802a8aff2c2c613969918250f2e33186db079515f62be91511d6611e48a2457d8afa01f423a91668afb3afc2388ec88af74f44ab545778bee2c922bacd230a6e1566307831d002e4a222aad7bd2391154e8cd8079032d1516aa081bc8a8755aca259541244d15066af8d4f00fa06e2292cff71cbe094c7fd44efaa820c62263c73f2a9d12ee2f093ed010234921fac3f50b6910de1fb876b017d0fa6394802b1bde0d9620e8b7c869b0d94558431d8c22112c25841e7952a1aa40f34281897639ba132ce7108ee39b211ad18b22aa01f4767417f8502027c2e784cf01c617340bf831d2a164a84132417f813e173c26780e302fe022404e81b99ce61494738417f813e06e42fb817f046a41c20dcc3e9013e06e4203935083730d3421b809f0b9e133c07185cd0372419411e80891ce10d3604f85cd0b9e0de49c9834c886f027c21b834d8d16109211ad09b00fa39f20bfc4cf013e173414083e905aa16842cc859b098e4fbc0bf856903d208d41a687230e42))))) (q (q (q (ReplayFast.packedGroup 6 0x378404f4397afee027a1bcd375013d0da6adf809e86c7374c04f4361aa86027a1acd545013d0d5ead5809e86a355c404f432fa6a2027a192d56d013d0c76a26809e86334e3c04f430da6ee027a182d36f013d0bee300809e85ef4d5404f42f5a642027a178d265013d0bae2f0809e85b7173404f42c78bc6027a15ec757013d0a9e27f809e84f717fc04f42778bfa027a12ec5fb013d09162fc809e845b17dc04f42218bea027a10bc5d3013d084e2e8809e83ff173c04f41e7a0e611c483141ad88ee42120c8c09f0b9a24f20c0c4dd013d057e307845482731c746134059a51e4742017c09f0b4e167c2fe85b1076e16b42bb802f00b2027c39885a70b3e04e202dcdc31b82152c6e7402f813e169c2cf85fd0e62057c04f85a7076e16c42d6859f0bfa15dc398839500b6501c01780010e6606440e29201027e06040d281a793fe234a0c0c09f0002169c1d580e527d25c4c9978180834b4d8c0cec14515c5064604f87310b620edc2d685a70b3e17f42bb8491092e221c29d81b3028215ac3e08159878a055202dc09f005e169c1db85b10b5a167c2fe8577072a1cc43ad805b0922126c04981590322069406982c50d9e06720d2c73100020ed42d885a70b3e16b40d282a1058a4a8c0ce41a58e621b0c95089271982333413b8cca832303bc162819082b3027c1d580e52bfa22043678d0f0f81016e04f87310b3e169c2fe875b038a016c02381590d9e35ba0acc731058a4a842168c73124e0974660405b813e07140e181070e62169c2cf85fd0eb6000439a87330762054c18b805b2bba1c2c36497c502b201e49368d9f000216c42d3859f0b5a0644162932f033b232c674419181a64a8465d4159838a070c083811f1212013c18b815281b338246f9854b1c4100be04f85a7076e16c42d6859f0bfa15dc06c802f092226540ac41818d9e034c9508cce82b3027c0c080410b4e167c2fe83ab0b5a2ebca51856b2e3603543e0402f813e16c41db85ad0b4e167c2fe839501c6036404f819119ea0b842d383b70b6216b42cf85fd0aee35846418a3b033a067c1868d1f1ae200bc13082531ace4e946a3402f947618fc017821d0f961f1494c887f1c1a354424a84891ace22446ab40d9813e16c41db85ad0b4e167c2fe839501c600041da873102b2064467a827b029e501c1508c831476067465d8d6b123209f45dc8555084203620c8cd61034a320a0acc09f0b620edc2d685a70b3e17f41ca80e30aee1ccc3988491092e05644438191035a48b439881e705d600140d341e7813e169c2cf94330bf906b604f85a7076e16c42d6859f0bfa0e5400083b52ca20a820c8c7310d8635ac5c781e7023633d20acc09f01c6169c2cf85fd00020ed41db83ab0e6216b413d814f23ba0104a03801f020e0464150858d0f82056409681cd1999063e1e6800482b3056c68f41519c1e0544b8c8e6282a306940cf8fa0828f41547f0854d20a104ae037946e824b027c1ef9586823f128418c40f9a602474206ec1fd04be09447fd40db928a322c65040d18a36027a053c9c3276d029651486c7017d019e04480fe804b1ecc42740218042009409295452ac202cc08a8027084e016403380eb090602940ad81ad08721e9a052c059024a009c0338427004a03ac2418021002a0274345822d1da1019e02c8125004e008400a80a5013a1a2c033809d084e00847298159014e470c2818e6e814f02740108c832ac2551402385d3004a029c36180d11cea02a408f83dc814f027434585e10bf6136c0dc40a580b20494ab0860b2a8a17842e980210d1617ec40f81b880cf08b47394059824a009c21385d300420f5402c82c500ce17842fe86cf08420bc44d28e7680cf009407581252a8a016414582c5004e109cab0804700420f5400a81cf00ce108420a8d090b4e0bec9ce87cd0dbe054405283330319029668485a70bfe005407786cf2ac20f540e7830500de125cc068cad066a0186465852a80b3049401384272a8a55840108025002a01840758059014a056c16480a701b64d9cab09545008e0f5410980dc81b7011c729810726864cec67c851b2cd5029e1ea80151bce13a416a837906b102960928059004a01840758027084e5584aa2804700420f5400a82c9014a037406d8de7014d036e06d8ae281bb528cb888895175e0d5cacb93fb075d036e06e80db09fe08fc07c40db8d86036a07cc44117ba02fc321836081bb2c9c387887b0af23b5206dc1cd01f20dbc75540a5824a174c0e7801507aa0094aa29561004e01641648047084202945718dad1a121b0c99b9367095a07342d3953b188648cc9798128814f13a416a835880cf1b3c07782f1020e103c73b405985920ff409295612a8a011c2e983d5039e019cad48dad1a124cdcbec966b095a169c17d805880cf01840138015031a00940758125084e00841ea84210e52019cb88806f02a901860928027084e5584aa280470ba600841ea801526ea17840f292c10bfa59ac2108061023e49ecb8880679ca623441794061a6ce320a013c1252ac2551402385d3004a0f540e7811d05a657446ed801126ea04ac20c84210bc24b0401381e5105a4cdc05380dd028e05e4100849b092e124412285ad02f21c3c4e786c308421064164935f0322195c1df97750ce6036c0308393223a469c033918081b70b2436184210736) (ReplayFast.packedGroup 6 0x1332003c03500d601bc048805d0a821332001c0350092065400180930082001c0188fc11f7e3f0c9f7847d1f8900c62a38031209e0d5482a40318d16415a003c049000601040df809300ba010c01a8547032a001c9f6856727de00c401e80c701f2041414f87c9251a424428f82e881f30b9c1aa825f25c21f243fd904306e600aa063c03d20ce41945d98581207900f67d58fa908fa3e92018c0311f6e3eec23e8fb8806340a48188355205d001ec2d80490126075a001c0990922126c0019077032a151c02480350366001c430817902da0bac04c81d30062451c7e382df10a61f1497090d9007a096488180812dca54bc15a85ab0c1e52543b6403d8a8e451c16f8851113e375417580c70ad2453c32d80590c0a18bc01e86310e3e54d4115914b065226241ec830100520924881822705820e3a063c7a12206197c02c86311b46452a018c1950a8e012401a81b3000e05e404c907506aa0b7c42b888325923ef4b778fca800f4484891912506aa3f02001c0350132126c248806d009206540df80072a1e031c018800320a100c604c84910a0a16b42cd809f0ade01240df81d3029a0d2c01892e508be078415440c7807a452431e917a807b18d4319914c8007151c81f803d229245bc808917b00c60c9c28e82df02ca214c001925b087900f632f825900b2403c07c93da800f026424d8491006a01242a38195000e08dc01e90bd21b6437486684171fe900f604c80070922012401e80c720a108de248809f0c3e14142d684b90ade01240df82eb08d2126c0e9806d029a5b9c13892e5043a195c3a186c3058a1d6a10ec311290d031e30782eb08d212440ca825f018e0dac192819c818f0bac234824f082500f604c8491093641da003c491013e187c28285130b5a15bc17580350936074c0368049000e031c8a4916f224a4044320803d043a441c0a696e70cee0d2c1278271282645ec28e87f9164d08761288063064e087411b82a30d9e45e210ec7d10f8a0874a7482e10e2245ea063c4910ade00d40248195018e0c841b59121224643d401e82550cbe15c4894933d224d0dae28285130ade151c917825f0c6e0dac02c917086431244282851305d611a401a806d00920c8419284130c6e44848918ffd21ea00f412a865f270615c43e891290f8a548438840c78922027c30f85050a2616b42b782eb08d200d40e9806d00920534b7386770696093c13894130826448489191290a3a031c593441384be0672003c491013e187c28285130b5a15bc1758469006a126c0e9806d0092151c0ca90d921b643748668ff5082e0b7c85e8851029a5b9c1a58607064209c4a09800721be1474063c9a918a901b617582db061a14344ed89dd09fe031c04c403585d600d418689db295d00d602280350caa0ebc20940358a9240ac01a85490092414201ac0650a9241dc01a806505d6152402280490a8e065431b825f00da5a046c681bf092e0b7c17788570102220c2a8865f23a101b612f8549036614141778497295e01740368fe329ae40fa01ac0650a9201140ca916f0aaa3f240d98505201e0bbc24b94af01ce47f40368f1b22e600d488245558a92011402481152d02125c8b34551a20e3ef485e92e1252e0b7a02cc05905bd105e9ed841705bd1526022806f1c610fae1f596d481ef2c9c62a80f7159915062b7866905d62552293c5271629058e53e8163162914ae897847d2259046608c847708fa4512294c49f0a450e360ff81d5243d0a1614288291066477c3da838c8a4f30c407b8abc84735a8c563422f8a1a13fa09dc379042607fc0538379061a04ec293827b0d3202fc0d9823927660de40ff8213061a07ec93f8acd18aa08bc6344035806a0c9c5d4413b8a56192c09d852900920de40ff8213061a1504bcc86c486e70ca41b945419b1214a2295c13b0a5201246c4831a82770de40ff8213014e0de4109830d0e1e14a40248d8d03fe04ec1778425012612ecac0810508162de2294c1bd02e614a41868379113a5da418684e589ca5e5a294c37903fe084c05380be8a4f013c44e451b84f612b42478ac488e311c41e68675296114568bc84791db911ce17592b8823345448b384732309027e08c809e850f0a1c04f411d823a027a284c747013d025e04b809e897712ec04f4425884a027a25cc4b9013d05260a4809e8397072c04f41b7836e027a169c2d3013d141e8d7809e8403080404f44bf897e027a282cd25013d13fea36809e881b103404f44fd89fa027a076c0ed013d13ce61a809e80f701ec04f43498692027a217c42f013d07960f2809e881f103c04f44e9a492027a26fd469013d13763f3809e83bb077404f44d18d7a027a267c90d013d0dde1bb809e82cf059c04f41fb83f6027a1c8c391013d01a6034809e899322c404f42398472027a10cc219013d12d62cb809e8827104c04f42ef85de027a11fc23f013d03ee07d809e837706ec04f44adaab6027a250c715013d06160c2809e83eb07d404f40e581ca027a0f6c1ed013d11fe47d809e872b0e5404f44759876027a238cb99013d11a6480809e887337d404f44319966027a216ce13013d109e6aa809e883b327404f44038b1a027a1f3cdad013d0f766bf809e879b254c04f43c59102027a1dbd1cb013d0ed6ab0809e8763226404f41c18382027a1d7d833013d0eaec06809e8747)) (q (ReplayFast.packedGroup 6 0x391c7b88f8f1f3622f47b6406980d20104305981b063902de1898919016e2b22189c919177100be1d2802e86232c84b488afa84af1a2c12b4287850e2bfc90e430f8d9e0aec1ee430198ee237a17fcab1016e2e82174c2eb2c5d0b46168924b08790b9e17382e913a23c6a174c54b06e90b9e77d8f2b0a9a3c7a100c2db02825e920f3c46f0402453c23e917c83c3079c0f04261af26098421d852485bf07140229680835b41cc0d6908285832adc12e42a991960cfa152cf151c723cc477993051e550a7e15e827a83f707ec00842898a1e1b8426e42839aea3fba132c1651ce5098672e8e5908fa397a12bc0bf054e01f209ac2db026a1fa2127ccbf058a0c4c0e44119a6664acc1bf8118844b12f410ec0df1eb908465cf925118a5059e16786890599057e15a83dc807339d401c907908f2424a01cc0390d1639d4240909c8073059c01c822502be4a0410e824f04c204a412b94fb0422071c1db944b23490986940911303fe35a48c9918d099608dc85482612a82116c2a7901e84c3198c6b4854705d616d42af901f065a08543e9879f10c64f5c3148fd52892469a127c21d02ce00e41128d6930024a4c00697c3081a132c186421d80721a2c8ae4167807208946b4906914120bac10e8167001e003494488b30c1e113c95c8390844b38646ef8647090d057e01c8eb91db6191c335815f137e114a0afc647194635a4c009293001a115420684cb1d9900e66b4867d02be3ae46518ed31d9a00e477194491c9a093c0ff84cb046e4a048548e9b044a151c17583710b6a04a42af8c191cc1093e328842b08a6003c0068a09116611ca01ccecd194635a401c90a90493608411b86752ad60874944800d02cd08de0ff84cb0af500e67698ecd194619f46b486db007207fc26592811d3608942a382eb06e216d4094855f07963982112c45b2a82153c7304039994619f46b4929b1d12267c28c9281025200e47268a0905d608720afc15f20d108762ba876a82bf10ec8c3815f141232ac26d8f8d01ea3ca20afc43b230e382c6b482eb06e2438c130815f05b614342da84cb0ab2114c007800d1165057e4cf9281221e039c79482eb0a8e382c6b481ff099616d49e8855f2152406c19682150fa61e7c9eb80f51fa23e34027815f063d084e23384650c1e0f22092c03f263e04949c3420188de45d20f3c1e71d8a11dc76f41e788f210ec8be41d987161ae41c441d78eb630bc1c541bba3163b3c23c916c837314548ca407d837201f4240843b20c901ce03981d9233212048ad413b8d1604ec0dd8503013a02fa0d1c041120d04ee0dd8503034604ec25141bb8376108428181d683c33b5c8cb847b22e9075ebcd82db065e0bbc26341bbaa9a26141fb4173886a4b9a03ec07d037104ce14181330a96153480541338266401a03ed09100fa419a0b2c265087611ec83a414d813a15f2093c1e7210502660358d390131046690095dc813f000c22c82eb03fe11a4003850d13ba141c20e809b00c501b607b849700da027c02482c5018e367c1758469040205343469535022f04140ce409f8092074c049800308b205e46c68027013e14140a985ad086503de06380930006116417582ef0ad605e407b40f987fa08b4161928b083e00bc2da40f785d60974177849d05f61a342b440c780061164175849b05de15ac2b481792d550196465850a800f1a2c003800308b21332003c127008a001c22a805d0d19018e17588610ac20e32003c04523fa53ec032805d0006116403f856f036605cc18d800700c63eac85085212121018e23b84c316021ef45f5403d81de232c79e8f711ed22ddc7ca4035861a0d5c286850309960e52018c02703d9001e59387bd183d000e2a38195009200d4003800305de00c433e803d00c6017404c95c108fa12ec02181190a5606fc7e6902d0ace03e2031c04920a619f424e82eb04ba084c2cf823f0276137c13d81fb00da01fc2a3819521060d547d381b304023f9420b9041198603dc93f870f043a018a01ec007000600d48314031806a00c401e906680c701240df814d0f325b9a01ec00700060bbc175803d27de018c2b4403da7de0bac003800304ba084c177803500da01242b4856b224243643d08d330366440c8a6831b04a20e6a018c007000600d4018803d092641ca031c649278900f601e809305d6097410985a10b3e08fc09d84df04f607ec036804900fe018cb6181bf10c2031c0808653299e49d4a9a91e52415040620580f6818f08fc07782c9052627f2031c03d018e127423082eb04ba168413d81b30402018c16687270d1a1ba4144953480c706cc01e82ef018e12ec04981fb00da01242a38195022e054c0808fe9208a415c8488063064e059208bc2eb04ba084c2d0859f04f6289418782ff04e24f02063c09305d60974109859f0092363400c81bb058a08941878798807b1274230809305d6097410985a10b3e04ec0fd806d009200f40bc8d8d0032080420087210376031c1a281170b060c443cc411784f61c3c32b841f077d031e200874d022e054a01ec13b093a0bac12e8213047e137c177806d009212ec01e8567231a44bc4e6910b202a0c9c5a986a516b500f617784bb05d60974024895f036644bc8c289cd2216463c7e783290a3e2d52018c007000600d4175825d00ba00c49f7842480630bbc1758569054a) (q (ReplayFast.packedGroup 6 0x5d40e2868b00a6046402b944711da1e1c363841f01d60fec6a98325014e018c02e82c5197e0a84023815305b6069c1904057883e4ad49d482ad058a191c24f802f054e00cc069832a80a7009c016837d0d16001c00883fb00aa54fc1f3839f01a60d4c9ea808e805b003c00380110d1600b423482a701a20f9c163849f08ba108420f8647038a070c9d481070326054c0e18071038a0a7c0038011004e2ae408c831f058a19cc445402d804e1a2c0038011005a09ec24a805900a6093c11d8d0506c604641d5808f2ed24bf402b81532d41015e00380112ed24bf40a9951880a7001c0088059058e13241d883a307fe0e5c0b783270232029c9ea95bb00da0b14072954700a606d402b90a902460e4a036c2c92dc60f4c3d1932e80b3034c6c582c5049e4ce41d1402d800e1f04007802728fe199c0154027800e13d2007c0270cd6001c007802d0385015e1b281392e660c0c3528262803308cc95a400f8d16123c003824d0d16122c247829f023210b411f866b276e137c1bf8007065a5df49364007800e1a2c0038219001e0b6c00d830d0a1a123c24a81a703021b841e6400f800e05046cf801906fe003c3d1842108361054268851b0276093c02c96cf2d2a0b22007c00700320dfc00780572a8e108402cc1e505a609ec28d80d3092a091a02bc0071b3e093a00cc007018e079410c8d9f038a029c02b866d00b20134bb480630032017202cc00700ae19b410c81e5014e031c6cf8059298a01b202cc00700ae19a433680c7038a070c0b68d9f023a0b1465f831b02a5015e00380c7038a070c0b681791b3e1a1c02b861300b2020408e82c5197e054c17087270625020600386870c92031c0e1817900ae08640f280a71b3e01b602e8063ae66067202cc0070d0e192406381c302f2015c10c81e5014e04640e28d9f056204dc023976900b20174b99839b035e3cda02ec4bd07250166343864900330b143678224800f009c0318219000e017400c817900d9001e0318219000e000c22c82eb05b6006c286942b0a0e06cc4d5400780c6001c04080490006027c6cf8547032a03dc0f780d305260b14b6c810501be3d5c7a88f590c6a197402c40f780c6001c04980910102000c22c809f00fe08646cf80f7058a03bc1c781810a0a5a6c0d9810081ef018c04f8547032a0b2403692a103661352003c00700c5020604f823d092e03da031c06306fe0204514837d0432108425683570b3612ec09e8def073504f6031837f010228a4210821906ae1c3c0ca827b1cf2428484b9035087632d4244907c8103018c1be8219032a047c9f68081037a11c4ab7813d209239e483689b5214104f6031811f06fa0dfc040847104320e6c04081bd00c60df408f93ed06fe37bc21084152a96134425f87db0521020610c80631b3e0df409e8157010104f603181ff084212b2031c14105d607140e1817700c6006c1e88a25027e07fc0f2838d095a157c09e811f074e05c209fc1c302f2055c10c8d9f010359ec1044063827e018c0e18179038a08646cf82eb0102085c1ac83d503f60b4c08e81370832060a040c10705d6054c027804d023e157c0408a55033904fe03181c302f207146cf813f0a1a0bac0ce8081032212f2031c1c302ee0714083814105d624840f28147027e018a0a3c153009e01f209ec1c302f205dc0e281411b3e0bac09e8a2503aa05240f2838d028e157c138811f12861154307881714aa09ca0a4c1c5038605dc09e81791b3e052408f950908ae183c0ce8817097905260a081c3038a05dc5128149043205e46cf82eb0abe159c23081b72a1212240ce88170ed106de0ea83d105c202fc11685b507ea030425782d9195a609c13486570d860b14a8883128293140c21b414785d607941c686cf01de232c2af8f8f09f2391a0a0c59f005e0de209dc27b06ee53b425f41358746232c7ca401d8e3a307200dc01d028204ec0a3832d040a0dfc90082b1039602440a481b7040252bc6fb849b044204d411787010e120c9c30f826f058a006c367958b0e5219ec13482750d320bbc6c781390b960f3c8f642ef8d9e0b5e7ed91a9228646741af916484df0dfc1e88dbd03c603941644201827608141bf82b124020f440a08147065a0b6c17a8379040236f416b81e2840304ec102837f240202440a082ef09fe527416d853f0e1208041bc82f50292074c0e58147065a0b1400d86cf2b161ca40f1867b08320434137420585e60812196c1df009206fa179c2db095a25f43ad4205828604ec0a08147003a0814394802b0f06363c17981c506ba0f0420888070efa138411c42f3827605040e580490eb6366c1674205827605045a8837b0eb6072c900413b82760bcc0a0832d00920b7a09dc2f3027630bc10284d905dd0cb60a081c506fe06f4196809b0d1604ec179844d065e08841a2806380c611421a2d54102cb0594739909108f241da196c68b02820b6c256832d00921514183432d85b612b43459201288a0c1e84d90a508ee4202179c14109fe0bbc179985b05e6050411784f085e7050411781bd0d1613ba09dc50305b60d4409d8c2f02820cbc177837f2f5e13fc0229200828f0a9c1a4411583360bcc1948195033204548298491028e141c3e080eb021221c4183432985e6065404e4327828611d407543219196226a18fd77d06370b84189c6cf1196) (ReplayFast.packedGroup 6 0xa9c04981d3012200bc0038011009200b40f783b9007603bcb2a92fd05460b1415a80f90d861bac28b801b010a009a01dc007064a0ec40b48337015a16d408886eb0036145a00cc00f000e00bc345850303fe511400c86130096074416383b107460ffc27e802d083e0ee401d801b11e6132c266404b8d16140c00c8007001e51143ec804b00ca003c3ec804b0896136c328878929f6001c007801100920b24a5782df07a60a84b2f977c809748cc003800f288a1a2c0088049099a011422594fb0ca252bc16f94572efa19cca454019800e003c34594450092006402583250fb2013412084cd295e2f34bbc866f0ce5013602688cb1ea611dc7ac404d8d9e232c7c7404b8032001c007868b0a06511407584cd005e003c0228455114e132c00d804b03a20152025c00f008a515c00394450d161f6402582c501321ca402982e68097003c0229457000e511436787290cf50066003800f0d16511407580190096013402288a72cfe0b9a02ac1ff058e0e8c1ff84fd0b6a00b420f80ca809b003c00384f08097003c00394450d160124394872507f6133416e804508aa515c06282888033140c007800701d6013400c87d9064a1ca200cc68b0a0602cc007800701d6013400c94450092133402284cb28ae012c9fd82c907fa0b0a025c00707520e841d984230e4a1b9c1ca4019800e003ca22868b00920f4c02589d3099a09a402284cb09b21b9c00c82a1051e0ecc1ca8422809b02cc003800f288a1a2c024804d07a60b1436789d304d2133402284550996136416f850f00320a84a24834e809b001c00794450d16013426680450996515c029c00f008a02cc003800f002201240aa893900d60bfc1fd8d53288e2d2a026c00f2c9e00b43ec832507620b1c00781b30d16001ca2281ff005e004413b8419083e0ee417f871d03ce011422a84cb00364ae429f850f15f1012e00382c50da5009e00b8023820a0e4a00bcd35035e3cbc78e8f191e2661ac715400f801e005c03e80070046005c210827b0a0636541be837f001e13645148363004e512468681bd08d6020c0f080e106c9009e00b8023084209ec28181ff000e136422d837f1452009c13b85a31b2a0df4007853f036a055493483e8804f001c0118017084236541be837f0022003c0b081e106ca022c27d4023802e001c008800f038a070c0839541062a047c28184cb09b6512402781ff0032008c0a983d102e2604411088f28047003c00380170386550418a802f023e071401182c707fe014a011c00f000e005c0e19541023e071429983150a0600bc083804b0442009c011404b802e003c00381c32a82047c18a85030996136c0e2804f0032136401c8363020e009c0c9804b00aa540452a8b830d4e2cf2013c017001e001c0e19541023e0c5428184cb09b60714027801902ea009a025c92d05c605f4164401983fe53ec00d8912802f001c008800f00320c5408f802f054e012c2108419083e08841168909038a070c0278107002e054c029894f0099014e02781d1074606ac201404d801e006408f804b0842071400380110386041c0278315054e107c110822d1212005c0a9853308320af4017804d02ea0e640ea8537025e501c054928b015e0d0c13382a100b901360c98077041229540a24017800e006ca848457062e02d430888f312d612c41d180170325012e0078019062a0a9c08f804b00360dfcadd950912125f72025c4d1001e006418a82a7023e001c008804d058e0c9426483b107460ffc1cb8169064e012c016950900a6013cb7182a3058a057c361872925420a941b28139003a1a940944053801e006418a82a7005e047c003801108ae054c30981c515f2540a026c1dd001e006418a82a7023e001c008804d06fa0da402a953f038a070c36180d31b6a0e84027816b073202c407782b500ba2954214404d800e1ca4268800f00320c54153802f023e001c0088a29009a07140de841b082a34e402997ed00ae0d8c37e8af907721a4c3a24057823e0c541538a2900a6343404183e880a70704075802b1b0e23647b7801c809b003c003842f038203ac0aa81070326009e03b83e88033001c008800f003209ec1f38489004e0dfc1be804d065a49a4029926d001a5df41d594fd07d1014e30794f107d1013620a841b06fa0dfc13d802f09a2001c934800f00f249b430d860f15f20ee401683a31a7208ac1f4402d81560abc076402780320f9c00392690022003c0e281c3020e01e42368027032613241ff83970ae656ec0a983d3009a29545b98b4f17062a2459e873d16f1009e1fd8353073e54fa00cc00724d200440078421038a070c083807908da00640ff82a705ea02fc22e81930882251c0a94019800e10840e1807924da186430d846d06620714083841f083249a40078019017e00bc110822d004e064c0e883a312d616d428b801b05c654b4be940278c1e003c0ca8325128e0d4c0138673119604d47b68e47136a3dea013d7690456069200cc0070842070c03c926d0c1e07140078489009e0bec22b82f5003602940d2400f801e166c2d182770842070c00381c5020e107c2d785ad0d16009c234851700361b1c016832502ea006425e819c804f184c557400f801e009c016837d038a1a2c3c3800700220fec6a98053054e034422e815280a700b41be800f004e0da40e180070022)))) (q (q (ReplayFast.packedGroup 6 0x42f2036c06d01ba0944886854d220d01b687090dd0a9a3fda02dc06d00060a9c24e844300a2074c0488915000e027c0a18049059a0b3c15682b3056a24b403c902d0cee01fc12f82ed00b601ba03fc007013e050c16580d900df043414c843880db000c028805700920b7c2664051862a0a9c0458264800707fc02882a7000601bc03f800705ea020c3388679059e01b4276828f0182059a036c051054e01fc00382cf0d7601b2041c07f000e0144042844300de0a9c03c82ce80ff014404284430882152403782a700fe01e4167835908d20bac936855302f501fe028806f010602142a4867900fd02663ad84ce812b4834166408580a201bc042409383fe0de2042c2a7047e0bc2041c66b09164edc17b407f800637ba037c06f00fe0b3a037c007010601bc45140838106000c02883e708d201ec2108a5481070144335868709160a9c321808280ff01fc02882a70536020e55b84688103036c4cd894104a636c203fc5490006014424581ff054e0324061844309a601fc9348dee80ff0bacb9f84630362260203cc1ff04d21accc0f406d800e0cba032c0a3087100a60ff82c08007014400182a703fe19ac245864904d212ac8d9802909d1000e028845900ca01bc24680432ec6000c936860f00a608a2032c051054e02fc2218445292a368c21c4053852a0a4c17b405180a25e54345800100f90146000868b00a2116402992811bdd014e001809c80a34a04a22956b2a82014c028814280a732ac1d1800702f65114940833f2a820984465854306010146130979300a6153c23e843b1d7500069b5854925020004338944b287e0194006805100da321403c923308a901e6175844b126614340d884e280db1954a7d949512650146a1f800d28960bac2a4928100a20ebc1b88c8929fa071c1db405189b631c4a1f807928960bac2a4928103fe321452a823700fe01c49fe83d91a860e0a000c549250207fc03684d900025e4c028956b2a82116c029843b03ee09544728e8c80a34a042a48c8514aa136c26c84cb03fe0bac03f828f00e2059c9fe839f1d6e183c1d2840d0b6a11541ad8a55009e0144bb48823070101fe1678071884209da028c8a907b209ac9fe96e307460aa2000c06d099600041d7865500a208a44e982690cea01c4175840d087e4f4a038c4d90a9207fc22d8071000e05ec0468483096e3b42038ccab2502059c1f284b70c7101b603680710caa01dea4a843880e34a042a48dee80db152494080a306450196326861680c70a6ca3a4037806e001c071808716e500de01b800700ca0b1c0318e7c80cb2b1c00380e300ca2dd45a48adf0b9648c41fc980716da07d45b74065800e038c0438ac717fe31841b782ab109e48c40ab87ab18aa0ec48ef8b212b6a0b140fa92d517b100de5638bff000e038c08d8b73057a001c0718087006e0c22031c0e305fa03ec8ee85931f6900de01b82cf059a06541c583d904d61d6c6bd8d7919ad00de210806300ba065401080652ca20bf404e849709223c4484d90a520e200dc33f8c61158e4a8462482c518aa0b447a08357081e00f2032c0871cf9018e210808700ba616c73e405d884209ea02cc54f0795015e0d9803280a75e4c292854f1dbe446412990ea806700cc03f800703da014c1f696d500ab5a8c53e4053800e01368fb8b14809705540a14033858e082c019401f8066007c163820a803f09ec00f807f054e001c169852707da0fac0b18b20803f001c00f8143288a00f684d90810a9a3fba01dc283005500ce00382cc803f000c25684591589005e41d8b2a801f1a2c1404007800e003c00b827b0f82106414f801100fe007c163832507620e8c17a83c5094206cc06b81ff024a00ac07e8f052106236409c878d017208c4131401f802e007ca3f9088804f47dc598401f801e005c00381e9058a09ec3e08049004e513c919812b27f654d40aa810502ae007a013c0172111007eb3d8ae2803307fc12e4017801e012400b82bd06d20d8c1eb84c91b12108c1fe80ef14f654bc27980950d9e041410e4017800e003c008804900fe03ac00c8093054e125c248849b003e0eec1e983d10592529415180e5002e07341fc96d4802f005c05b91d50259005e06986c31e0e3c742a680170a963be43d090a8803f007c00780190936124424b800701d654fc01381b301a9009e00780490ae629ec162953f000e03ac07787290095008e1cf96f6803f0064153800f03a600bc0248419083e0884116803b007a04bc1d6801f0c3e1f3408681be803f0884017800f0032074c20c841f054e08b401d803d025e0eb42488093000e03ac008801f004606cc0a9852f01a9008e110802f001e00640e98419083e0a9c116803b007a04bc1d680270746126c2488497000e03ac02481bf03c600cc2978347033a012c16286c3294a008c69a404b8d9e232c7a98f8f0a960b5a01ec00f03a60124003803d0c3e145c02592f6807b042c08781be8077107c20c800f0032074c017803d0a2200ec30f83b9009709b413882c8807b006c116800f0032124424b800701d613fc29d81b302b100ee1d6801b004e0e8c20f800f0032126c24882a703a6001c075802f002201242d585110222187c05880d3058a0a4c01d81b3022e4b94030403b8d9e0e8c0078049080e065401e4027845a088420f8419001e006424d8491092e) (ReplayFast.packedGroup 6 0x3400085a90b4e0e2c1c4818507b60d8401d82a7007e5d7a01dc00d07160f6c1b0806304f50036032800105d6050c2d28599001a0a9c273803b0eb65734ae38da10ab614f4b04817e80770f9c006c0e305d6050c023804b044207c4006803b0e524fec19d805880970e2cae3832e808f000416385a70b3203bc97e9769240a4cdc02383888003017c13d81d70b46166402f827b009600041758143058e4f2429d84dd091a37c46f1405f809600042cc85a30442125c0e581eb0a75012e04e800180ca012c110800100960884032806c809701bc025806505d60b1c18a80bf00f6017c2208449088e077c015853900e6350c03880ef00ea502c06782f910e501c601582eb02860b1c03888cb1eae153c79f407386ba0bac1c28057192a379c1f6941f11b101c603d85a90b4e168c6a1922711da0afc30b88731b420cba02fc31500f60bac0a182c71956017c241802b1eae232c2a183e32025017e18a82eb195601ec02f854314c101be025806505d601bc18a80bf2ad6110407190831fca067c737406f85d616642d1801b2ad619d424493f70a75006e175822100ca006c036c2a700d707c4071404b80ca0bac2cc85a300d64aec02594550cd24db429d404b85d6012a035c2eb09ea0bac0a180650b32168c0ed866b26d64acc29d406585d60b1c0c68339066616a42d3943c80c30bac16385a309fe271c24b817280bf0b1c125405b80a20ec44b283e31ca6021c1b24059a86a059a02bc01d18b5014e17e88928073035c1ee401f8a26000a006c00d092209ea000c01900010036000801f013a000600081bb046a00348c5919108763b3a006d80105d610c412281ff01e1000604d8fef0d1601cc0008e151db2466423d9177001a468c28184cb09b2136c94080391e5a444412d82150fa21f1410d80f521ca3e4c1d7840d1955003676c847b22ee385402940018d16000400684fb087611e48bf400d801a01cc029c09b04910036658843b1c45000602b868b00e63fbc02d854f00a60bac2b7856d2722144c1d7878901ce00e400091fd001a4a04a1f8ee7087643b4799911b0c7609f414e400180b6153c039800100b1016e775843b2359016602c843b1dd23a3c72880e9043d01668d590ed1e663f6413e821e80031dac000928100b210ec88d83cb2355016677480591d41015e345807301363fbc0ca81512892013c02b8483090a067c0058ee109f632c477482eb06e2092410686331d1e3bac2b6939100721424103865b0db631a4111869b05c21bea02bc0891db1014e0a18051800e05ea024c01b042651140394047842e073c1ef853512ed00fe02382430a6a57fa014c1cf09b60d8418c83db0a62135a00dc14306da420200cc0490139002e0a181c101d5000e00c8003001500663458019011612dc739400383fe00fc15382f50036014401f801900060a9c2948445005203440bd805300ba0682029c17b031a1e1c99d805d138d01460f2803f8d1600a600c8003023e07fc01f82eb00520b146eb807126c500fe00c8003023e0c5426c82a7003607fc0bd845b011a14b2014c01900060c5415384b70d9e06e2005c01b00520e241c582a703fe0b34167803f00a200640ff85b300161a6464084ed0526017a028c2cd059e09ac20082d5287610242d380438eb60912014c019000603441538029059a0b3c01f80430886014c644805080a70b3420082cf0d0e19a49568287065d014652a8081241a28a2021c029059a0b3c01f8019054e014c3b4403f854e006400182b70482274c13484430a5100a600d827f059a0b3c0148019056e00fca3f8a54807f006415382bb05263c5a014c01b04fe0a9c898401983fe006c019801905fa00fc7a08379081e0c7200cc01b003200fc001802905fa224c04e8033093a110413d87c100a2010c841405182f60b32021c579164e056c7f24029803600a4019806d0006006c01f801900662f4413d8043278a0bf43e0889300c1010e00d8029006607fc32182c080330bac00d8033003100fe00d803303fe0de401f801b006607fc17a403f80365b8400d809d00660144014803f008613ac27482cf0d76169404c404383fe506c160403f803600a4021809d00660b141fe823f05e2137c01f96b10c86296ca3e94a307aa56a433983bf057a083a028c01b05fa224c021809d0066000c24e8915294601441628dd700b61f0408140518006010c00d82fd112600cc04e849d122a528c221814300b6362403b4043803600cc02e82cf003600cc0ff82f500365b8402180330125010e00d82fd112600cc02e800300860ae4a27942f03b1010e019805d028609e404e84b313a6010c014805307120e2c816840105c208440b394350265010e019805d013a127448a8443294609a40b3867b08021ca2019c2a7013900a624c809c8037000c014801b054e00cc24e852900a654da019c01b054e00a403298190051006e01480331452006ca7d4033800600a4345811f0086012402b9680805301ac0198051005212643454029800e0b3c014829b00db08fc274406b800600cc03585290c8e4ea43ce406b80660146153868a8067000c0288033062a136c08f403380a2001c0ff803f0092015c019806b09ee0a9c0e9846905ea169c98c82cd059e0a5c496810d2522041202dc1fd00de01b2028c00300a2012402d810480df097c12c90bf28f2)) (q (ReplayFast.packedGroup 6 0xb3410583dd002607bc66b89c6801b0c3c0ca80c9001e030c84482a709b64254241801902863764503400b87c21cc400580b9001a0b34007c19503a20f7415783ef19ae414c153803303f1003611c898a80170c3c786400980060b3a003c0050006001c23f8009001a331c005400d94965a8c4f7400b80020f7423480e519561a2c266804502c900261ee80d7080a038c1928cc7078a00ac64a88d90a02015a003c0030599001600580038002001c00a83b10992002400e8003001a003c00882a7060a1c3c00b80052115005e0908fa68023132400480032c1603ac1ff802e801f00049ac814f0082013c1828019001d003600083a307a200b498e84690135000e00484c90762005400381d10022000c00640118002007418280970112005c07584831ce10036003814f0e1e00340908fb1031e0f1c0088acb24621eacb8e8c26802331a40128c1e801b1c3c003814f154a30345f580050b960032001c4c9001200741d183ff002a074400883d1000600b4a08401195122e0c5ac8b79079e3402004c0010746035c1d8800703a2038c00481ff2c16004451e83f32aca129c2da801f1415002e00d800b004630c2013c01b009a0084014802702ba519405d40298036013416281e8803b002c54880110036002c6188015070e007460e83a301ae2dcc58991db1a79007600083d30746005416280f3006d006e005801b2d4e318200dc01d2386006cb538bc706162cc200dc01d2386006c25a93692391006e00e803100365a9c534401b803a101c005801b00521ab48d840298002085c60e82a70085006e000801d0062101c005809b0112006c2bf80691cde00640148c1c803700c42038367236220243c7806701660d8418c83db070a006a017c48310f20db483a402383fe1d6c213401daf424722005c0010016085c010875b04ed002e005801d2cb23dbc54e401d8952385c5f3400b8016007405e8bc7058a31042c2850100722cc200ecf6f001712cc2548ad90d4a00741628abd2d3213140058a7c803b1b0c06992a11e15006e0448e690c160ca200cc523257601f200bc001012e00d412b4009800e0022008c02f1ab500367d883f10739002e259898b15120f0c5fe88b90efe50dc0718325069a5cec558400185d6003400080170212014400382c700164bf4bb48189112a052c0cb400b80020bac00687c104f6006c16281090b32116c6c080190016192c2d280112c7e51f463a93c305e21332008c01b00020bac00680eb07ae1f0400883fb0846166422d800b000e0b1c2d485a72a760eb415686930e8a080c01984350075006e175800d058e235a00cc017000200441fd82eb0b32003422d800b0c9603ac1eb87c10b52169c3708711084601741a08335051a00f4164401780220bac00687c1132e0002008c2eb0b32003422d8699021203ac00082c712ca2364595828507f2015c30484f317810036175800100a20b1c006802300322594394801102aa3f9c00b8459090607cc153801c8033008c006822105d600040288007058e265c00c92fd2ed222540cb8021029500660118019001a006c01ec0010442265c00382c5007a00cc04e82fd26ce072c1ac91dc807b000411082eb03e20142011c019004600341108001000e0bac16385a3086a06340c4833d0672265c0298191003600ec91992f30aca05946f780d1033900ee00082c3004200ea00cc023001a0884000800705d60b1c2d485a7003210d40c6818906660ce44cb933b00a60ed420d83b9003600ee066808e80370b1c36781c88033008c006822105d6000402880070042006c4cb814f032e0064248800d044200f200dc93905d6000402882c712ca236400b801b183d008e006822105d6000402880070042008c01d8199029e265c394805b0346055201dc00100420bac0288007058e10d496b8053138d008e11082eb0002014400382c7004610d40c68061132e4d62011c2210002008c1758051000e16642d1819b022a236c4ee94a3120e055447c87288037061c050400d85d6003401593fb21110036006854f21050046000800705d60b1c1f18964801b000400382eb058e00340c68fe4801b000400382eb058e16a42d383fb001a3f940c480111c7e5e5c01082e507a60b149ce828b0526037c1138333097900460008007007d003600082eb00a2021c025400180025a8c163804c8003000416391f705d6004453e4001a3ee0b1c58a800d00020b1c94191c915e60f0c9748b30800300341638b1514020004110832f247e5d1c05988c32106414c3c781a901fd0036163805516290006006832f003600ec000838b0712011c02486ff0e0a0164001804a80b30ba4338908880930cbc2d485a7094a012430d804b0006025460b404b858e09ca024c32f094a0bac3ff940b1a3a1392023c66b276e4acc252401b801a006c29483150c8e4bcc844401b858e0bac02982c705d6050c0aa8729286a4fec19d96e102cd003617581430442003401e801b007f0b1c17580528037006c006c03b054e0884163800d05d6124403581890316023a01dc00105d600ecc009445042601f201dc03b04421a2c183403b85d6000416381430076049c0d697c30c8e10d491b815480770bac023400d8002003401d803e808f084c251403f85d600043ad868b009100ee17584c100760884251814c807709ecae58350801b) (q (ReplayFast.packedGroup 2 0xc4002801b247e02cc00397051401001e002800300361cc40e7800707da1d5494191c91186231c57983bd0ef61dfc8e18b01062210449068c62800f0014098801a800b000c010804c8007044c0018007000a2af41f68755118e1dfca1b8a88800b00140048003000e000439883e100160034145819503a2) (ReplayFast.packedGroup 0 0x1000600148fb8b1508ea009a002c005000647dc02a40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34353 : (runProg 6 (evenMask 217) (s34353,get4 s34353 0) p34353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7346 u108 108),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),(R (R Z4934 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z5623,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6604 u40 40) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z146 8),Z3797,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u8 Z146 8)⟩,⟨(R Z1117 u24 24),(R Z5073 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,(R (R Z5970 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u56 Z2647 56),Z6795,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z406,(R (R Z4178 u60 60) u124 124),(R Z7587 u64 64),Z406⟩,⟨Z1342,(R (R Z5244 u60 60) u124 124),Z1342,Z1342⟩,⟨(R (R Z2077 u103 103) u120 120),Z6196,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2982,(R (R Z6935 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z555,Z4487,Z7788,Z555⟩,⟨(R Z1460 u84 84),(R Z5410 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨Z3341,Z7139,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7386,(R u65 Z29 65)⟩,⟨Z926,Z4964,Z926,Z926⟩,⟨(R u88 Z1650 88),Z5693,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3854,(R (R Z7476 u16 16) u80 80),Z194⟩,⟨Z1146,Z5118,Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z6008,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2744,(R Z6817 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z475,Z4227,Z7688,Z475⟩,⟨Z1360,(R (R Z5282 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2152,Z6240,Z2152,Z2152⟩,⟨Z3041,(R Z7008 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z575,Z4555,(R (R Z7831 u64 64) u108 108),Z575⟩,⟨(R u93 Z1486 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3430,(R Z7187 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u65 Z63 65)⟩,⟨Z980,Z5002,Z980,Z980⟩,⟨Z1749,(R (R Z5750 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6734,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3883,Z7495,Z282⟩,⟨Z1191,(R (R Z5154 u60 60) u124 124),Z1191,Z1191⟩,⟨(R Z1946 u40 40),Z6060,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2783 u120 120),(R Z6849 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z501,Z4326,(R Z7727 u55 55),Z501⟩,⟨Z1396,(R Z5335 u84 84),Z1396,Z1396⟩,⟨(R Z2186 u108 108),(R (R Z6294 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3197,Z7057,Z3197,Z3197⟩⟩,⟨⟨(R Z615 u108 108),Z4655,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z7239,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R (R Z7444 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1005,(R (R Z5044 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1799,(R (R Z5814 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z6774,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4110 u60 60) u124 124),(R Z7546 u108 108),(R u39 Z316 39)⟩,⟨Z1307,(R Z5203 u84 84),Z1307,Z1307⟩,⟨Z1967,Z6136,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z6873 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R (R Z4412 u60 60) u124 124),(R Z7758 u64 64),Z531⟩,⟨Z1415,(R Z5371 u84 84),Z1415,Z1415⟩,⟨Z2231,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2231,Z2231⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7080 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z714,(R Z4905 u84 84),Z714,Z714⟩,⟨(R u93 Z1535 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6554 u55 55),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3531,(R (R Z7296 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R Z7355 u108 108),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4942 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5644 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2495 49),(R Z6632 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3823,(R (R (R (R Z7464 u16 16) u40 40) u55 55) u80 80),(R u8 Z159 8)⟩,⟨(R u88 Z1122 88),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R (R Z2678 u84 84) u124 124),Z6801,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u84 84),(R Z7601 u55 55),(R u65 Z440 65)⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R (R Z6940 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z559,(R (R Z4504 u60 60) u124 124),(R (R Z7801 u40 40) u108 108),Z559⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5428 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2263 u60 60),Z6366,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3359,(R Z7150 u40 40),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R (R Z7401 u16 16) u80 80),Z35⟩,⟨(R Z932 u84 84),Z4974,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5714 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R (R Z7481 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5127,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6018,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),Z6833,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z483,(R (R Z4243 u60 60) u124 124),Z7702,Z483⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨Z2159,Z6256,Z2159,Z2159⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7017 u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z585,(R (R Z4580 u60 60) u124 124),(R Z7838 u55 55),Z585⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6416,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R (R Z7420 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z984 u84 84),Z5007,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1753,Z5772,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R Z6747 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3946,(R Z7500 u64 64),Z292⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z5163,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1950 u40 40),Z6078,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6856 u40 40) u108 108),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z505,Z4343,Z7735,Z505⟩,⟨Z1403,(R Z5343 u84 84),Z1403,Z1403⟩,⟨Z2191,(R (R Z6306 u16 16) u80 80),Z2191,Z2191⟩,⟨Z3206,Z7066,Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4681 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5515,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R Z6518 u55 55),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3493,(R Z7258 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R Z7448 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1065,(R (R Z5054 u60 60) u124 124),Z1065,Z1065⟩,⟨(R Z1814 u103 103),(R (R Z5850 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4122,Z7554,(R Z347 u72 72)⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨Z1972,(R Z6154 u55 55),Z1972,Z1972⟩,⟨(R u113 Z2934 113),(R Z6882 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4427,(R Z7770 u40 40),Z539⟩,⟨Z1421,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1421,Z1421⟩,⟨(R Z2236 u108 108),(R (R Z6330 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R Z7091 u55 55),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u80 80),Z4912,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6564,Z2435,Z2435⟩,⟨Z3543,(R (R Z7301 u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7364,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4953,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5658,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6644 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3830,(R (R (R Z7468 u16 16) u80 80) u108 108),Z176⟩,⟨(R u88 Z1132 88),Z5096,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1851,Z5990,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z6807,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4206,(R (R Z7617 u64 64) u108 108),(R u65 Z452 65)⟩,⟨Z1352,Z5261,Z1352,Z1352⟩,⟨(R u109 Z2116 109),Z6222,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z563,Z4520,(R (R Z7807 u40 40) u64 64),Z563⟩,⟨(R u29 Z1471 29),Z5436,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2268 u60 60),Z6378,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3397,(R Z7156 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R (R Z7405 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z941,Z4982,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5722 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6696 u55 55),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3875,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),Z244⟩,⟨(R u88 Z1178 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1920 u103 103),(R Z6026 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6839,Z2769,Z2769⟩⟩,⟨⟨Z491,(R Z4254 u84 84),(R (R Z7708 u40 40) u55 55),Z491⟩,⟨Z1388,(R (R Z5310 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2170,Z6270,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7025,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4596,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R (R Z7199 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R (R Z7435 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z991,(R (R Z5018 u60 60) u124 124),Z991,Z991⟩,⟨Z1760,Z5796,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z6763 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4062,Z7516,(R Z296 u72 72)⟩,⟨Z1254,Z5178,Z1254,Z1254⟩,⟨Z1956,Z6090,Z1956,Z1956⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6863 u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z509,(R (R Z4359 u60 60) u124 124),(R (R Z7741 u40 40) u108 108),Z509⟩,⟨Z1407,(R Z5353 u84 84),Z1407,Z1407⟩,⟨Z2203,(R (R Z6312 u16 16) u80 80),Z2203,Z2203⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4688,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5533,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z6532 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3500,(R Z7273 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5061,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4142,(R Z7560 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1329,Z5217,Z1329,Z1329⟩,⟨Z1976,(R (R Z6173 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2952,Z6911,Z2952,Z2952⟩⟩,⟨⟨Z544,Z4444,(R (R Z7778 u55 55) u108 108),Z544⟩,⟨Z1430,(R Z5385 u84 84),Z1430,Z1430⟩,⟨(R Z2240 u108 108),(R (R Z6340 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3326,(R Z7124 u55 55),Z3326,Z3326⟩⟩,⟨⟨Z741,Z4919,Z741,Z741⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6578,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3568,Z7307,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7377 u108 108),(R u65 Z25 65)⟩,⟨Z894,Z4959,Z894,Z894⟩,⟨(R u88 Z1641 88),(R (R Z5669 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3843,(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1136 88),Z5103,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,(R Z6000 u40 40),Z1860,Z1860⟩,⟨Z2734,Z6812,Z2734,Z2734⟩⟩,⟨⟨Z466,Z4216,Z7621,Z466⟩,⟨Z1356,(R (R Z5274 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2136,(R Z6232 u64 64),Z2136,Z2136⟩,⟨(R u63 Z3011 63),Z6996,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z568,(R (R Z4543 u60 60) u124 124),(R (R Z7822 u64 64) u108 108),Z568⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6388 u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,Z7164,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z958,Z4993,Z958,Z958⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3879,Z7490,(R u8 Z262 8)⟩,⟨(R u88 Z1183 88),Z5142,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1934,(R (R Z6042 u16 16) u80 80),Z1934,Z1934⟩,⟨Z2779,Z6843,Z2779,Z2779⟩⟩,⟨⟨Z497,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7718,Z497⟩,⟨Z1392,(R Z5321 u84 84),Z1392,Z1392⟩,⟨Z2182,Z6286,Z2182,Z2182⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7030 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4612 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1499 93),Z5479,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6440,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R Z7208 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3732,(R (R Z7439 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z998,Z5027,Z998,Z998⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨Z2575,Z6769,Z2575,Z2575⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4083,Z7522,(R u39 (R u8 Z307 8) 39)⟩,⟨(R u93 Z1287 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,(R (R Z6112 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z6868 u64 64) u108 108),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z518,Z4395,(R Z7752 u108 108),Z518⟩,⟨Z1411,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1411,Z1411⟩,⟨(R Z2212 u47 47),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7076 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4703,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5553,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R Z6544 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3517,(R Z7282 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R (R Z7456 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1095,Z5067,Z1095,Z1095⟩,⟨Z1827,Z5964,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4152,(R Z7581 u108 108),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨(R (R (R u39 Z2000 39) u40 40) u55 55),Z6180,(R (R (R u39 Z2000 39) u40 40) u55 55),(R (R (R u39 Z2000 39) u40 40) u55 55)⟩,⟨(R Z2968 u60 60),Z6927,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z548,(R (R Z4460 u60 60) u124 124),(R Z7783 u55 55),Z548⟩,⟨Z1440,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1440,Z1440⟩,⟨Z2246,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2246,Z2246⟩,⟨Z3333,Z7131,Z3333,Z3333⟩⟩,⟨⟨(R Z750 u47 47),Z4926,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5606,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2482 u108 108),Z6592,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3582,Z7321,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7347,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4935,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R Z6606 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z147 8),Z3799,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),(R u8 Z147 8)⟩,⟨(R Z1118 u24 24),(R Z5079 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1838,(R (R Z5972 u16 16) u80 80),Z1838,Z1838⟩,⟨(R Z2652 u60 60),Z6796,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4179 u60 60) u124 124),Z7588,(R u1 Z408 1)⟩,⟨Z1343,Z5245,Z1343,Z1343⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6200,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2989,(R (R Z6936 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z556,Z4488,Z7794,Z556⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5415 u60 60) u84 84) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2255,Z6360,Z2255,Z2255⟩,⟨Z3351,Z7143,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7395,(R u65 Z30 65)⟩,⟨Z927,Z4968,Z927,Z927⟩,⟨(R Z1655 u80 80),(R (R Z5695 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R Z6670 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R (R Z7477 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1148,Z5120,Z1148,Z1148⟩,⟨(R Z1869 u108 108),Z6012,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2747 56),Z6829,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z476,Z4229,(R Z7698 u108 108),Z476⟩,⟨Z1362,Z5283,Z1362,Z1362⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨Z3045,(R (R Z7009 u40 40) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z579,Z4556,(R (R Z7832 u64 64) u108 108),Z579⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6410,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R (R Z7191 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨Z981,Z5003,Z981,Z981⟩,⟨Z1750,Z5754,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6735,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3884,Z7496,Z283⟩,⟨Z1200,Z5158,Z1200,Z1200⟩,⟨(R Z1947 u40 40),Z6062,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2784 u120 120),Z6850,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z502,Z4327,(R Z7728 u55 55),Z502⟩,⟨Z1400,(R Z5340 u84 84),Z1400,Z1400⟩,⟨Z2187,(R (R Z6296 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3199,Z7059,Z3199,Z3199⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4663 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z6508 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,(R Z7241 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u1 Z102 1)⟩,⟨Z1009,Z5045,Z1009,Z1009⟩,⟨Z1800,(R (R Z5840 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R Z6778 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4111 u60 60) u124 124),(R Z7547 u108 108),(R u39 Z320 39)⟩,⟨Z1309,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1309,Z1309⟩,⟨Z1968,(R Z6142 u108 108),Z1968,Z1968⟩,⟨(R u113 Z2927 113),Z6875,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z535,Z4415,(R Z7762 u64 64),Z535⟩,⟨Z1416,(R Z5375 u84 84),Z1416,Z1416⟩,⟨Z2232,(R (R Z6325 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z715,Z4906,Z715,Z715⟩,⟨(R u93 Z1536 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R Z6556 u55 55),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R (R Z7298 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7360,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5645,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6636 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3826,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u8 Z160 8)⟩,⟨(R u88 Z1124 88),Z5089,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6803,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R Z7606 u40 40),(R u65 Z441 65)⟩,⟨Z1348,(R (R Z5255 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u45 Z2090 45),Z6216,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2993 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z560,Z4507,(R (R (R Z7802 u40 40) u64 64) u108 108),Z560⟩,⟨(R (R Z1465 u84 84) u124 124),Z5431,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2265 u60 60),Z6368,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3392,(R Z7152 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z7402 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),(R (R Z4976 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5715,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6690 u55 55),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5129,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u109 Z1905 109),Z6020,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6834,Z2754,Z2754⟩⟩,⟨⟨Z486,(R (R Z4244 u60 60) u124 124),Z7703,Z486⟩,⟨Z1370,(R (R Z5300 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2160,Z6260,Z2160,Z2160⟩,⟨(R Z3049 u124 124),(R Z7020 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4583,(R Z7841 u64 64),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z6422 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R Z7196 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R (R Z7421 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z985 u84 84),(R (R Z5009 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,(R (R Z5776 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z293,Z4050,Z7512,Z293⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5173,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6857 u40 40),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z506,Z4344,Z7736,Z506⟩,⟨Z1404,(R Z5345 u84 84),Z1404,Z1404⟩,⟨Z2197,(R (R Z6308 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3207,(R (R Z7068 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4683 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R Z6520 u55 55),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3495,(R Z7261 u55 55),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R (R Z7449 u16 16) u55 55) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R Z5057 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,(R (R Z5854 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4123,Z7555,(R (R Z348 u72 72) u103 103)⟩,⟨Z1323,Z5213,Z1323,Z1323⟩,⟨Z1973,(R Z6156 u55 55),Z1973,Z1973⟩,⟨(R u113 Z2939 113),(R Z6883 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z541,Z4431,(R Z7774 u40 40),Z541⟩,⟨Z1424,(R Z5380 u84 84),Z1424,Z1424⟩,⟨(R Z2237 u108 108),(R (R Z6332 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩,⟨⟨(R Z721 u80 80),Z4915,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6572 u40 40),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3563,(R (R (R Z7303 u16 16) u55 55) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7370 u40 40) u108 108),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5660 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6648 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3831,(R (R (R Z7469 u16 16) u80 80) u108 108),Z182⟩,⟨(R u88 Z1133 88),Z5097,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,Z5992,Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z6808,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z4207,Z7618,Z455⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6224,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z6966,Z2997,Z2997⟩⟩,⟨⟨Z564,Z4527,(R Z7818 u108 108),Z564⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6380,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3399,(R (R Z7157 u64 64) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R (R (R Z7407 u16 16) u55 55) u80 80),(R u1 Z40 1)⟩,⟨Z953,(R (R Z4988 u60 60) u124 124),Z953,Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6700 u55 55) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3876,(R (R Z7486 u16 16) u80 80),Z247⟩,⟨(R u88 Z1179 88),Z5136,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1924,(R Z6028 u64 64),Z1924,Z1924⟩,⟨Z2770,(R Z6840 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z492,(R Z4276 u84 84),(R (R Z7711 u40 40) u64 64),Z492⟩,⟨Z1389,(R Z5314 u84 84),Z1389,Z1389⟩,⟨Z2171,(R Z6280 u55 55),Z2171,Z2171⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7026 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4600,Z593,Z593⟩,⟨(R u93 Z1496 93),Z5475,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R (R Z7200 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3726,(R (R (R Z7436 u16 16) u40 40) u80 80),Z87⟩,⟨Z992,Z5023,Z992,Z992⟩,⟨Z1761,Z5797,Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4071,Z7517,(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6864 u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z510,(R (R Z4360 u60 60) u124 124),(R Z7742 u40 40),Z510⟩,⟨Z1408,(R Z5354 u84 84),Z1408,Z1408⟩,⟨Z2209,(R (R Z6313 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4698 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3503,(R (R Z7277 u64 64) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z5062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5956,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4146,Z7578,(R Z352 u103 103)⟩,⟨Z1330,(R (R Z5219 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u39 Z1990 39),(R (R Z6174 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2953,Z6915,Z2953,Z2953⟩⟩,⟨⟨Z545,Z4451,(R Z7779 u108 108),Z545⟩,⟨(R Z1437 u60 60),(R (R (R Z5387 u60 60) u84 84) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2241,(R (R Z6341 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3327,(R Z7127 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4921 u84 84),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5602,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6580,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3569,Z7309,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7378 u108 108),(R u65 Z26 65)⟩,⟨Z906,Z4960,Z906,Z906⟩,⟨(R u88 Z1643 88),Z5673,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2512 113),(R Z6660 u55 55),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3847,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z191 u84 84)⟩,⟨(R u88 Z1137 88),Z5109,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1863,(R Z6002 u108 108),Z1863,Z1863⟩,⟨(R u56 Z2736 56),Z6813,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z471,Z4218,(R Z7622 u64 64),Z471⟩,⟨Z1357,Z5275,Z1357,Z1357⟩,⟨Z2145,(R (R Z6233 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u63 Z3016 63),(R Z7002 u108 108),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z569,(R (R Z4544 u60 60) u124 124),(R (R Z7826 u64 64) u108 108),Z569⟩,⟨(R (R u29 Z1483 29) u61 61),Z5443,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6392,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7168 u55 55),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R (R Z7412 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z959,Z4997,Z959,Z959⟩,⟨Z1735,Z5738,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z6730 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3880,Z7491,(R u8 Z263 8)⟩,⟨(R u88 Z1184 88),Z5143,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1941,(R (R Z6044 u16 16) u80 80),Z1941,Z1941⟩,⟨Z2780,Z6846,Z2780,Z2780⟩⟩,⟨⟨Z498,Z4318,Z7720,Z498⟩,⟨Z1393,(R Z5322 u84 84),Z1393,Z1393⟩,⟨(R Z2183 u108 108),Z6288,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7036 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4615,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5488,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6444,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7209,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R (R Z7440 u16 16) u55 55) u80 80),(R u1 Z91 1)⟩,⟨Z999,Z5036,Z999,Z999⟩,⟨(R u39 Z1770 39),(R (R Z5804 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),(R Z6771 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4086,(R Z7532 u108 108),(R u8 Z308 8)⟩,⟨(R u93 Z1292 93),(R Z5194 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R u49 Z2895 49),Z6869,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,Z4396,(R (R Z7753 u64 64) u108 108),Z519⟩,⟨Z1412,(R Z5361 u84 84),Z1412,Z1412⟩,⟨(R Z2215 u47 47),(R (R (R Z6320 u16 16) u40 40) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7077 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4722 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6546,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3527,(R Z7288 u55 55),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R (R (R Z7457 u16 16) u55 55) u80 80),(R u65 Z130 65)⟩,⟨Z1102,Z5068,Z1102,Z1102⟩,⟨Z1828,Z5966,Z1828,Z1828⟩,⟨Z2626,(R (R Z6791 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4154,Z7582,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1336,(R (R Z5232 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),Z6182,(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,⟨(R Z2970 u60 60),Z6930,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z550,Z4463,Z7784,Z550⟩,⟨Z1442,(R Z5401 u84 84),Z1442,Z1442⟩,⟨Z2247,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2247,Z2247⟩,⟨Z3335,(R Z7133 u55 55),Z3335,Z3335⟩⟩,⟨⟨Z768,Z4928,Z768,Z768⟩,⟨(R u93 Z1580 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6596,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3585,Z7326,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7351,(R u1 Z7 1)⟩,⟨Z776,(R Z4937 u84 84),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5636,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R Z6616 u40 40) u55 55),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z148 8),Z3800,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u8 Z148 8)⟩,⟨(R Z1119 u24 24),(R Z5081 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1840 u40 40),Z5974,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6799 u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z429,(R (R Z4180 u60 60) u124 124),(R Z7598 u108 108),Z429⟩,⟨Z1344,Z5247,Z1344,Z1344⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6208 u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2990,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z557,(R (R Z4502 u60 60) u124 124),(R (R Z7797 u40 40) u108 108),Z557⟩,⟨(R Z1462 u124 124),Z5424,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2257,Z6362,Z2257,Z2257⟩,⟨Z3352,(R (R Z7145 u40 40) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R (R Z7398 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z930 u84 84),Z4970,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,(R (R Z5699 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z6672 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1165,(R (R Z5124 u60 60) u124 124),Z1165,Z1165⟩,⟨(R Z1870 u108 108),(R Z6014 u55 55),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2748 56),(R Z6831 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z477,Z4231,Z7699,Z477⟩,⟨Z1365,Z5292,Z1365,Z1365⟩,⟨Z2157,Z6252,Z2157,Z2157⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7011 u40 40),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z580,Z4563,(R Z7833 u55 55),Z580⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R Z7192 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R (R Z7417 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z982,Z5005,Z982,Z982⟩,⟨Z1751,(R (R Z5758 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6742,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z3885,(R Z7497 u55 55),Z290⟩,⟨(R u88 Z1229 88),Z5159,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1948 u40 40),(R Z6074 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2785,Z6854,Z2785,Z2785⟩⟩,⟨⟨Z503,Z4334,(R Z7733 u40 40),Z503⟩,⟨Z1401,(R Z5341 u84 84),Z1401,Z1401⟩,⟨(R Z2188 u108 108),(R (R Z6298 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3202,(R Z7061 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4664 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5501,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,Z7242,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5048 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1812 u103 103),(R (R Z5844 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,(R (R Z4112 u60 60) u124 124),(R (R Z7551 u64 64) u108 108),Z340⟩,⟨Z1318,Z5209,Z1318,Z1318⟩,⟨Z1969,(R Z6144 u108 108),Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R Z6877 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,Z4416,(R Z7764 u55 55),Z536⟩,⟨Z1418,(R Z5376 u84 84),Z1418,Z1418⟩,⟨Z2233,(R (R Z6326 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩,⟨⟨(R Z718 u80 80),Z4909,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6560,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7362 u40 40),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4950 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5650 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6638 u55 55) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z161,Z3827,(R (R (R Z7466 u16 16) u40 40) u80 80),Z161⟩,⟨(R u88 Z1125 88),Z5090,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6804,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R Z7612 u108 108),(R u65 Z446 65)⟩,⟨Z1349,Z5256,Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R Z6218 u55 55),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),(R (R (R Z6942 u16 16) u55 55) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z561,Z4515,(R Z7803 u40 40),Z561⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2266 u60 60),(R Z6374 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3393,(R Z7153 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z934,Z4977,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6692 u55 55),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R (R (R Z7483 u16 16) u55 55) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),Z5131,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1906 109),Z6022,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,Z6836,Z2759,Z2759⟩⟩,⟨⟨Z488,Z4247,(R (R Z7705 u40 40) u108 108),Z488⟩,⟨Z1380,(R (R Z5304 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2161,(R Z6266 u108 108),Z2161,Z2161⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7021 u64 64) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4584,(R Z7842 u64 64),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z6424 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R (R Z7197 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z5010,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,(R (R Z5780 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6759,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4051,Z7513,(R Z294 u72 72)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R Z5175 u60 60) u124 124),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1953,Z6084,Z1953,Z1953⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6858 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z507,Z4345,Z7738,Z507⟩,⟨Z1405,(R Z5347 u84 84),Z1405,Z1405⟩,⟨Z2198,(R (R Z6309 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3208,(R (R Z7069 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4684 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z5527,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z6524,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R (R Z7265 u40 40) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7450 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5058,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R (R Z5860 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4126 u84 84),(R Z7556 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨Z1974,Z6158,Z1974,Z1974⟩,⟨Z2942,(R (R Z6902 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z542,Z4435,(R (R Z7775 u40 40) u64 64),Z542⟩,⟨Z1425,(R Z5383 u84 84),Z1425,Z1425⟩,⟨(R Z2238 u108 108),(R (R (R Z6334 u16 16) u55 55) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3324,(R Z7103 u55 55),Z3324,Z3324⟩⟩,⟨⟨Z722,Z4916,Z722,Z722⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5598,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6574 u108 108),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3564,(R (R Z7305 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7371 u40 40),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4955,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1637 88),Z5661,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2509 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3841,(R (R (R (R Z7470 u16 16) u55 55) u80 80) u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1134 88),(R (R Z5099 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,Z5996,Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R Z6810 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z4211,(R Z7619 u55 55),Z459⟩,⟨Z1354,(R (R Z5265 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6226,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2998 u124 124),Z6969,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z565,Z4528,(R (R Z7819 u55 55) u108 108),Z565⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6384,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3410,(R Z7159 u55 55),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7408 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z954,Z4989,Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5733,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6714,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3877,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u8 Z249 8)⟩,⟨(R u88 Z1180 88),Z5139,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1930,Z6034,Z1930,Z1930⟩,⟨Z2777,(R Z6841 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z495,(R Z4288 u84 84),(R Z7712 u108 108),Z495⟩,⟨Z1390,(R Z5318 u84 84),Z1390,Z1390⟩,⟨Z2179,Z6282,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7027 u55 55),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4603,Z594,Z594⟩,⟨(R u93 Z1497 93),Z5476,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z6434 u55 55),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R (R (R Z7437 u16 16) u80 80) u108 108),Z88⟩,⟨Z993,Z5024,Z993,Z993⟩,⟨Z1762,(R (R Z5799 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6765,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4075,Z7519,(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z6102,Z1960,Z1960⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R Z6866 u108 108),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z511,Z4363,(R (R Z7747 u40 40) u64 64),Z511⟩,⟨Z1409,(R Z5356 u84 84),Z1409,Z1409⟩,⟨(R Z2210 u47 47),(R (R Z6314 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4699 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3505,Z7278,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),Z5064,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4147,Z7579,(R u8 Z354 8)⟩,⟨Z1332,Z5220,Z1332,Z1332⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R Z6176 u16 16) u80 80),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,⟨Z2963,Z6923,Z2963,Z2963⟩⟩,⟨⟨Z546,(R (R Z4458 u60 60) u124 124),(R Z7780 u108 108),Z546⟩,⟨(R Z1438 u60 60),(R Z5388 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2243,(R (R Z6342 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3328,Z7128,Z3328,Z3328⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4922,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6584,Z2469,Z2469⟩,⟨Z3575,Z7311,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z7382 u64 64) u108 108),(R u65 Z27 65)⟩,⟨Z907,Z4961,Z907,Z907⟩,⟨Z1645,(R (R Z5677 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2513 113),Z6664,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3848,(R (R Z7474 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1139,(R (R Z5112 u60 60) u124 124),Z1139,Z1139⟩,⟨(R Z1865 u108 108),(R Z6004 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2738 56),Z6815,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z472,Z4219,Z7624,Z472⟩,⟨Z1358,Z5278,Z1358,Z1358⟩,⟨Z2150,(R (R Z6234 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u63 Z3018 63),Z7004,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z573,Z4547,(R (R Z7828 u55 55) u108 108),Z573⟩,⟨(R u93 Z1484 93),Z5447,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6396,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,(R (R Z7169 u55 55) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R (R Z7413 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z960,(R (R Z4999 u60 60) u124 124),Z960,Z960⟩,⟨Z1736,(R (R Z5740 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6732,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3881,Z7492,Z267⟩,⟨Z1186,(R (R Z5145 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1943,Z6048,Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R Z6847 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,Z4319,(R Z7722 u64 64),Z499⟩,⟨Z1394,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1394,Z1394⟩,⟨(R Z2184 u108 108),(R Z6292 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3183 u61 61),(R Z7049 u55 55),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4616,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5489,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z6448 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,Z7218,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R Z7442 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1003,(R (R Z5039 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u39 Z1784 39),(R (R Z5808 u60 60) u124 124),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2578 49),(R Z6772 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4087,Z7533,(R u39 (R u8 Z309 8) 39)⟩,⟨(R u93 Z1293 93),(R Z5196 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1964,Z6126,Z1964,Z1964⟩,⟨(R u49 Z2902 49),(R Z6870 u55 55),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z522,(R (R Z4410 u60 60) u124 124),Z7754,Z522⟩,⟨Z1413,(R Z5368 u84 84),Z1413,Z1413⟩,⟨Z2229,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2229,Z2229⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7078 u16 16) u55 55) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4723 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z5566,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6548,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3528,(R Z7291 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3793,(R (R Z7458 u16 16) u80 80),Z139⟩,⟨Z1114,(R (R Z5070 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1832,Z5968,Z1832,Z1832⟩,⟨Z2628,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4155,Z7583,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1337,Z5238,Z1337,Z1337⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),Z6192,(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,⟨Z2978,(R (R Z6932 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z551,Z4475,Z7785,Z551⟩,⟨Z1445,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1445,Z1445⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨Z3337,(R Z7137 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),Z4931,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z5618,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6600 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3589,Z7344,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,Z7353,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4938 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5640 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z6630 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3813,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u8 Z158 8)⟩,⟨(R Z1121 u24 24),(R Z5083 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1844 u40 40),Z5976,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6800,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4183,Z7599,(R u65 Z434 65)⟩,⟨Z1345,Z5249,Z1345,Z1345⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6210,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2991,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z558,(R (R Z4503 u60 60) u124 124),(R (R Z7798 u40 40) u108 108),Z558⟩,⟨(R (R Z1463 u84 84) u124 124),Z5426,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2260,Z6364,Z2260,Z2260⟩,⟨Z3357,(R (R Z7148 u40 40) u55 55),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7400 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z931 u84 84),Z4973,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5705 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6676 u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R (R (R Z7479 u16 16) u55 55) u80 80),(R u65 Z226 65)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5125,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z1871,(R Z6016 u55 55),Z1871,Z1871⟩,⟨(R u56 Z2749 56),(R Z6832 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z478,(R (R Z4242 u60 60) u124 124),(R Z7701 u55 55),Z478⟩,⟨Z1368,(R (R Z5295 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2158,Z6254,Z2158,Z2158⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7012 u40 40) u55 55),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z581,(R (R Z4579 u60 60) u124 124),Z7834,Z581⟩,⟨(R u93 Z1489 93),Z5457,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3436,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R (R Z7419 u16 16) u55 55) u80 80),(R u65 Z66 65)⟩,⟨(R Z983 u84 84),Z5006,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1752,(R (R Z5771 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R Z6744 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z3886,Z7498,Z291⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z5162 u60 60) u124 124),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1949,(R Z6076 u108 108),Z1949,Z1949⟩,⟨(R Z2786 u120 120),(R Z6855 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z504,Z4336,(R Z7734 u108 108),Z504⟩,⟨Z1402,(R Z5342 u84 84),Z1402,Z1402⟩,⟨Z2189,(R (R Z6300 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3205,Z7062,Z3205,Z3205⟩⟩,⟨⟨Z618,Z4667,Z618,Z618⟩,⟨(R u29 Z1506 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z6512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R Z7447 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z5049,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z5845,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z4115,Z7552,Z343⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R Z6880 u55 55) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z537,Z4425,(R (R Z7769 u40 40) u108 108),Z537⟩,⟨Z1419,(R Z5377 u84 84),Z1419,Z1419⟩,⟨Z2235,(R (R Z6328 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),Z4910,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6562,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3542,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7363 u108 108),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4952,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5656,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6640 u55 55) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3829,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z165⟩,⟨Z1128,Z5093,Z1128,Z1128⟩,⟨Z1850,Z5988,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z6805 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4203,(R Z7613 u108 108),(R u65 Z447 65)⟩,⟨Z1350,Z5259,Z1350,Z1350⟩,⟨(R u109 Z2115 109),(R Z6220 u55 55),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),(R (R Z6944 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z562,Z4519,(R Z7806 u40 40),Z562⟩,⟨(R u29 Z1470 29),Z5434,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2267 u60 60),(R Z6376 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3395,(R (R Z7154 u55 55) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z38 1)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6694 u55 55),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R (R (R Z7484 u16 16) u55 55) u80 80),(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),Z5133,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1917 109),Z6024,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R Z6838 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z489,Z4248,(R Z7706 u40 40),Z489⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨Z2162,(R Z6268 u108 108),Z2162,Z2162⟩,⟨(R Z3051 u127 127),Z7022,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4595,(R Z7847 u64 64),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),Z5466,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R (R Z7198 u16 16) u55 55) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R (R Z7434 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z988,Z5014,Z988,Z988⟩,⟨Z1759,(R (R Z5786 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6761,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4055,(R Z7515 u108 108),(R Z295 u72 72)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5176,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1954,(R Z6088 u55 55),Z1954,Z1954⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6862 u40 40) u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z508,(R (R Z4358 u60 60) u124 124),Z7739,Z508⟩,⟨Z1406,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1406,Z1406⟩,⟨Z2199,(R (R Z6310 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3209,(R (R Z7071 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4687,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6528,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R Z7266 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7451 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5060,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R Z5866 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4130,Z7558,(R (R Z350 u72 72) u103 103)⟩,⟨Z1328,Z5216,Z1328,Z1328⟩,⟨Z1975,Z6170,Z1975,Z1975⟩,⟨Z2946,Z6906,Z2946,Z2946⟩⟩,⟨⟨Z543,Z4443,(R Z7776 u108 108),Z543⟩,⟨Z1427,(R Z5384 u84 84),Z1427,Z1427⟩,⟨(R Z2239 u108 108),(R (R (R Z6336 u16 16) u55 55) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,(R Z7120 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z724,(R (R Z4918 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1564 29),Z5599,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6576 u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3566,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7375 u40 40),(R u65 Z24 65)⟩,⟨Z883,Z4957,Z883,Z883⟩,⟨Z1639,Z5666,Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3842,(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),Z5100,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,(R Z5998 u40 40),Z1857,Z1857⟩,⟨Z2731,(R Z6811 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z465,Z4215,Z7620,Z465⟩,⟨Z1355,Z5266,Z1355,Z1355⟩,⟨Z2133,Z6228,Z2133,Z2133⟩,⟨Z2999,(R Z6984 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z567,(R (R Z4542 u60 60) u124 124),(R Z7821 u108 108),Z567⟩,⟨(R u29 Z1475 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6386 u55 55),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3412,(R Z7162 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R (R Z7409 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z957,Z4991,Z957,Z957⟩,⟨Z1712,(R (R Z5735 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3878,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u8 Z261 8)⟩,⟨(R u88 Z1181 88),Z5141,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨Z2778,Z6842,Z2778,Z2778⟩⟩,⟨⟨Z496,(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z7716 u108 108),Z496⟩,⟨Z1391,(R Z5320 u84 84),Z1391,Z1391⟩,⟨Z2180,Z6284,Z2180,Z2180⟩,⟨Z3158,Z7028,Z3158,Z3158⟩⟩,⟨⟨Z599,(R (R Z4611 u60 60) u124 124),Z599,Z599⟩,⟨(R u93 Z1498 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z6436 u55 55),Z2329,Z2329⟩,⟨Z3460,Z7205,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3730,(R (R Z7438 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z997,(R (R Z5026 u60 60) u124 124),Z997,Z997⟩,⟨Z1763,Z5800,Z1763,Z1763⟩,⟨Z2574,Z6766,Z2574,Z2574⟩⟩,⟨⟨Z300,Z4079,(R Z7521 u64 64),Z300⟩,⟨(R u93 Z1286 93),Z5185,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,(R (R Z6110 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R Z6867 u108 108),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z512,Z4364,(R Z7748 u108 108),Z512⟩,⟨Z1410,(R Z5358 u84 84),Z1410,Z1410⟩,⟨(R Z2211 u47 47),(R (R Z6316 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3306,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z671,(R (R Z4700 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1530 93),Z5552,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),(R Z6542 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3506,Z7280,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R (R Z7455 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1091,Z5066,Z1091,Z1091⟩,⟨Z1826,Z5962,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R (R (R Z6789 u16 16) u55 55) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4151,(R Z7580 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1333,Z5229,Z1333,Z1333⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z6178,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨Z2965,(R Z6925 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z547,(R (R Z4459 u60 60) u124 124),(R (R Z7781 u64 64) u108 108),Z547⟩,⟨(R Z1439 u60 60),(R Z5398 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2244,(R (R Z6344 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3331,(R Z7130 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4923,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5605 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,(R Z6588 u55 55),Z2475,Z2475⟩,⟨Z3581,Z7314,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7383,(R u65 Z28 65)⟩,⟨Z908,(R (R Z4963 u60 60) u124 124),Z908,Z908⟩,⟨(R u88 Z1647 88),(R (R Z5690 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2514 113),Z6666,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3850,(R (R (R Z7475 u16 16) u55 55) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z6006,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2742,Z6816,Z2742,Z2742⟩⟩,⟨⟨Z474,Z4220,(R (R Z7629 u55 55) u64 64),Z474⟩,⟨Z1359,Z5279,Z1359,Z1359⟩,⟨Z2151,(R (R Z6236 u16 16) u80 80),Z2151,Z2151⟩,⟨(R Z3023 u60 60),Z7007,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z574,Z4548,(R Z7830 u108 108),Z574⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R (R Z7173 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R (R Z7414 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z979,Z5000,Z979,Z979⟩,⟨Z1737,(R (R Z5744 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z281,Z3882,(R Z7494 u108 108),Z281⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨(R Z1945 u40 40),Z6058,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2782 u120 120),(R Z6848 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z500,Z4322,(R Z7726 u64 64),Z500⟩,⟨Z1395,(R Z5325 u84 84),Z1395,Z1395⟩,⟨(R Z2185 u108 108),(R (R Z6293 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3195,(R (R Z7053 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4649,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6496,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7238,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1004,Z5040,Z1004,Z1004⟩,⟨Z1789,Z5809,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6773,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4095,Z7536,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1304,(R Z5199 u84 84),Z1304,Z1304⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R Z2916 u61 61),Z6872,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z524,(R (R Z4411 u60 60) u124 124),Z7757,Z524⟩,⟨Z1414,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1414,Z1414⟩,⟨Z2230,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2230,Z2230⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7079 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z696,(R (R Z4724 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1534 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6552,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3530,(R (R Z7294 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R (R Z7459 u16 16) u80 80),Z141⟩,⟨(R Z1116 u24 24),Z5071,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,(R (R Z5969 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u56 Z2641 56),Z6793,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4165,Z7585,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2067,Z6194,Z2067,Z2067⟩,⟨Z2979,(R (R Z6933 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z554,Z4480,(R Z7786 u64 64),Z554⟩,⟨Z1451,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1451,Z1451⟩,⟨Z2251,Z6352,Z2251,Z2251⟩,⟨Z3339,(R Z7138 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6602 u40 40) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3595,(R Z7345 u40 40),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34353 ok34353)
