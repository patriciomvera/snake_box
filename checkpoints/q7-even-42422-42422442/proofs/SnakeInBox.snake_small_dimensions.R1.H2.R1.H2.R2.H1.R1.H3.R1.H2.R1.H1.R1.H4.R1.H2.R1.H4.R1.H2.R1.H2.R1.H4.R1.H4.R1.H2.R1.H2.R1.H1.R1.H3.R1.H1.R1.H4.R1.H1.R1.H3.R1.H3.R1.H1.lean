import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s24601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900885470511148) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 783713199668396062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 9002758786880050085908) (lf 128106595147973) (lf 128106595147973)) (lf 13798700558169410289718)) (node (node (lf 900803497552822404) (lf 83565568262160) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12886327468) (lf 1144013269854748712) (lf 12886327468) (lf 12886327468)) (node (lf 1761367) (lf 127554489745446) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 99516071190675) (lf 1144019866924613648) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 7379517380278345973806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958095056) (lf 3490139)) (node (node (lf 84122774184073) (lf 6346391615862070296604) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 139652204838996) (lf 8523341871) (lf 8523341871)) (lf 7315742763) (lf 117653516083216))) (node (node (node (lf 1335443) (lf 963877534721294388) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 114360215797796) (lf 1925323) (lf 1925323)) (lf 16577896681)) (node (node (lf 95118293049483) (lf 10469212176) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 1144030862041055272) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 130855843250256) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326245)) (node (node (lf 7822122132367603810436) (lf 6420178589958019465240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 8265096203806836424750) (lf 12416639157) (lf 12416639157)) (lf 1925283) (lf 3178857)) (node (node (lf 120958896808076) (lf 10469310492) (lf 120958896808076) (lf 120958896808076)) (node (lf 175926223028280) (lf 107761266884616) (lf 175926223028280) (lf 175926223028280)) (lf 8523735143) (lf 878296495806578716))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 8265006123018195828766) (lf 11611234469) (lf 11611234469)) (node (lf 1062970472298741900) (lf 114361557975096) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1720444884563509310)) (node (node (lf 783713206178758790) (lf 100059182333968) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 7896017206044386557996) (lf 103916265447573) (lf 103916265447573)) (lf 761941) (lf 3424565)) (node (node (lf 87421443301523) (lf 7822194189957278826520) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 123157382692916) (lf 1548467) (lf 1548467)) (lf 15906676901) (lf 3449251)) (node (node (lf 352291) (lf 7822203199355556839452) (lf 352291) (lf 352291)) (node (lf 14295834821) (lf 114358336749576) (lf 14295834821) (lf 14295834821)) (lf 202317522337872) (lf 783715955963707422))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842320922066958) (lf 819749693805658152) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 1933420) (lf 14430134419) (lf 14430134419)) (lf 3326211)) (node (node (lf 14161191059) (lf 900815587817930768) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 117659287601196) (lf 65424633258023) (lf 65424633258023)) (lf 15101321431) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 8264961083723387158552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499741) (lf 9371900852629469298742) (lf 499741) (lf 499741)) (lf 15638257831) (lf 3539327)) (node (node (lf 1026919682161262724) (lf 7822284264148849655836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 108861181181966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13724904574675183108148) (lf 548904)))) (node (node (node (node (lf 1106053) (lf 13087653934) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1144001175226744862) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9003056024455457079316) (lf 128106595147913) (lf 128106595147913)) (lf 17114783975)) (node (node (lf 2885787659) (lf 864774695634010128) (lf 2885787659) (lf 2885787659)) (node (lf 1573036) (lf 1144014369366392872) (lf 1573036) (lf 1573036)) (node (lf 12617996332616565440534) (lf 108863999754296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3440925)) (node (node (lf 117110136283283) (lf 14362001424) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 8264961095818015064110) (lf 31339772813337) (lf 31339772813337)) (lf 106994141370981130044981282) (lf 3408225)) (node (node (lf 84122707067016) (lf 7084261378811794538524) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575583) (lf 8265105231896812109908) (lf 12953575583) (lf 12953575583)) (lf 16040943787) (lf 734173610880778264))) (node (node (node (lf 1409392645) (lf 1144013269854871604) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 9371729702649489375262) (lf 11611234443) (lf 11611234443)) (node (lf 13624713357) (lf 134151425392676) (lf 13624713357) (lf 13624713357)) (lf 16577798329)) (node (node (lf 10537246853) (lf 774706000279355408) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 6641611587432091074604) (lf 64325255864341) (lf 64325255864341)) (lf 1558297154291384394) (lf 3162411)) (node (node (lf 7822230220957885309060) (lf 86871619387416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 9371954891426951331886) (lf 106115288703129) (lf 106115288703129)) (lf 7852597349) (lf 3375473)) (node (node (lf 1288081174635470870) (lf 6641602571436743295004) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581241) (lf 127552476479496) (lf 1581241) (lf 1581241)) (lf 140203773485231) (lf 864780749122306076))) (node (node (node (lf 1543577607) (lf 954868679756505152) (lf 1543577607) (lf 1543577607)) (node (lf 11611185293) (lf 9371846796239801221150) (lf 11611185293) (lf 11611185293)) (node (lf 5436416017) (lf 130854232637496) (lf 5436416017) (lf 5436416017)) (lf 17114718431)) (node (node (lf 95668115988614) (lf 139646432772112) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 100067101294636) (lf 134702322458773) (lf 134702322458773)) (lf 1843421) (lf 3277113)) (node (node (lf 100615985504407) (lf 95667712540696) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 9371909858729212428340) (lf 1466539) (lf 1466539)) (lf 9003074085041038983332) (lf 3391869)) (node (node (lf 1400995) (lf 6715425576528734748700) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 8707908112678497615880) (lf 15369674949) (lf 15369674949)) (lf 16577896691) (lf 10603749406))) (node (node (node (lf 22541129293831) (lf 17046683715) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452175) (lf 1144008871808172072) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879364) (lf 130857722298476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3482023)) (node (node (lf 945853788350218387) (lf 819754091852234768) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 8265096202707324796972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14967038111) (lf 3457353)) (node (node (lf 7896026205551489900678) (lf 8265006119719660945432) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 109964048269376) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 107212852920336)) (node (node (lf 25841275035655) (lf 8265042150715703230492) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259987013) (lf 130851414065166) (lf 57729259987013) (lf 57729259987013)) (lf 16443547829) (lf 123151745089571)))) (node (node (node (node (lf 1597573) (lf 1144021519413788718) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 7084324430306089467934) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 108861718052886) (lf 128107132035209) (lf 128107132035209)) (lf 16577781943)) (node (node (lf 11476787339) (lf 1143997876691730448) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 1144019866924613672) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 108864805060676) (lf 118211661586583) (lf 118211661586583)) (lf 3359007)) (node (node (lf 99516071190661) (lf 5829873772398985314328) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542185) (lf 7822284274044454305838) (lf 35737953542185) (lf 35737953542185)) (lf 1876163) (lf 3514795)) (node (node (lf 101165338624136) (lf 7895918118056491204636) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819226783) (lf 81372987424776) (lf 12819226783) (lf 12819226783)) (lf 893029) (lf 864774695835664408))) (node (node (node (lf 9463472261) (lf 954863187500105782) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 7084369466302363254814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611409) (lf 114360350015526) (lf 15906611409) (lf 15906611409)) (lf 1908921)) (node (node (lf 1171471) (lf 864777994168942608) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 7895990184446622285868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1827027) (lf 3391789)) (node (node (lf 47830836387863) (lf 900803493189976088) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 9371765743541136310324) (lf 516157) (lf 516157)) (lf 7852564517) (lf 3539313)) (node (node (lf 104464276177038) (lf 7822194192156302082076) (lf 104464276177038) (lf 104464276177038)) (node (lf 680003) (lf 90169080578056) (lf 680003) (lf 680003)) (lf 131407344877742) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (node (lf 15906218125) (lf 139648580960286) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 127556503011396) (lf 1728595) (lf 1728595)) (lf 2089153)) (node (node (lf 44531361882121) (lf 864785690750451728) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 9371765739143089799212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810589) (lf 3350935)) (node (node (lf 118209782161559) (lf 7084360455804573614104) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 3506557)) (node (node (lf 88255274414891845003001860) (lf 8264952078723155656732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1146892) (lf 1630279) (lf 1630279)) (lf 16309182643) (lf 1008913529518686238))) (node (node (node (lf 40134926016521) (lf 1008922875703066708) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226767) (lf 954858784151683112) (lf 12819226767) (lf 12819226767)) (node (lf 121510330671253) (lf 8560036937906308562980) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 29139004497941) (lf 954862082686615568) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418967) (lf 9371954890327439704108) (lf 135801968418967) (lf 135801968418967)) (lf 1585320401457348688) (lf 3391829)) (node (node (lf 31337759301653) (lf 116558433779736) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592311) (lf 139650862661696) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 98966985670672)) (node (node (lf 56628540203047) (lf 123155772080156) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 101165002326036) (lf 57729259986953) (lf 57729259986953)) (lf 69826975260759) (lf 139648916504616)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 7895981169550786134046) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747592) (lf 108861718052886) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140204310323415)) (node (node (lf 15944059559947) (lf 783712100156669968) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308953267) (lf 14362001448) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 127556637229126) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522847)) (node (node (lf 117108525670533) (lf 7084252369413516525592) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511025036863824265240) (lf 116559910174766) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1892547) (lf 3228003)) (node (node (lf 1279072875734867980) (lf 783712100156768284) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1441187619047702584) (lf 82472499068936) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 130307833233580) (lf 954852741401444376))) (node (node (node (lf 10000375941) (lf 1008913531129298998) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 9371765731446508404766) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 990906280788394124) (lf 130853024677926) (lf 990906280788394124) (lf 990906280788394124)) (lf 208914457788476)) (node (node (lf 25840603750407) (lf 1008893184392282128) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (lf 1810525) (lf 3408175)) (node (node (lf 47830836371463) (lf 6641602569237720039448) (lf 47830836371463) (lf 47830836371463)) (node (lf 516139) (lf 109963242962996) (lf 516139) (lf 516139)) (lf 15638241477) (lf 3211639)) (node (node (lf 999903581552427150) (lf 6641611578635998052380) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1728707) (lf 8707691939896383438856) (lf 1728707) (lf 1728707)) (lf 7449976913) (lf 1008895937198424092))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 8265105202209998159902) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 127557308317776) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 1225023080250834952) (lf 1144008871808172048) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772698647) (lf 9371810775139363586092) (lf 31339772698647) (lf 31339772698647)) (lf 6510338079) (lf 3473729)) (node (node (lf 100615985488007) (lf 9371756720948718764056) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (lf 7986798631) (lf 3408255)) (node (node (lf 125906229436549) (lf 7896026204447548293148) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 90169483231246) (lf 127008023044231) (lf 127008023044231)) (lf 7852679221) (lf 98960543219752))) (node (node (node (lf 110511187370117) (lf 1144031966183538774) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 819754091852234792) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364884) (lf 127554355527716) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3490065)) (node (node (lf 46731190509573) (lf 954863182198259728) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 7896017207143898185774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556818512) (lf 3490135)) (node (node (lf 1261021641035644936) (lf 8265096191712208519192) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228309039) (lf 123158724870216) (lf 4228309039) (lf 4228309039)) (lf 15638241481) (lf 548880)) (node (node (lf 100617059360903) (lf 8265105201110486532124) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 127553281785876) (lf 57729796874249) (lf 57729796874249)) (lf 69826975031351) (lf 819749701120606252))))) (node (node (node (node (node (lf 548871) (lf 1144008874291871788) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 864777994169024542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 101165002326036) (lf 110514274869385) (lf 110514274869385)) (lf 17114783987)) (node (node (lf 109961364447366) (lf 774702701744422928) (lf 109961364447366) (lf 109961364447366)) (node (lf 1425580) (lf 864791188308672552) (lf 1425580) (lf 1425580)) (node (lf 65426781003799) (lf 130853024677926) (lf 65426781003799) (lf 65426781003799)) (lf 3424537)) (node (node (lf 117108257235091) (lf 13422362640) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (lf 827459) (lf 3539291)) (node (node (lf 101715094462601) (lf 6420178592157042720796) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341855) (lf 123159664394326) (lf 8523341855) (lf 8523341855)) (lf 16040960235) (lf 123158389325840))) (node (node (node (lf 1597587) (lf 1008905283517022260) (lf 1597587) (lf 1597587)) (node (lf 7181033515) (lf 7822203200455068467230) (lf 7181033515) (lf 7181033515)) (node (lf 1663115) (lf 1343524) (lf 1663115) (lf 1663115)) (lf 16577896633)) (node (node (lf 10537246859) (lf 954848888546885648) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 1008923970718318632) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 135253889826896) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 7822230220957885309074) (lf 6641539518842936737816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 9371900848231422787630) (lf 106115288719513) (lf 106115288719513)) (lf 1990851) (lf 3211625)) (node (node (lf 990895282651824268) (lf 954848888546983964) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 175926223011896) (lf 108860778528776) (lf 175926223011896) (lf 175926223011896)) (lf 7449927727) (lf 810737553593761820))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 9371810767442782191646) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 1507384) (lf 1712209) (lf 1712209)) (lf 1720444884026638398)) (node (node (lf 86871016292486) (lf 327696) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (lf 6241820701) (lf 3359031)) (node (node (lf 100615582834835) (lf 8264916047727113371672) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 139650057355316) (lf 1548459) (lf 1548459)) (lf 16443547845) (lf 3187075)) (node (node (lf 417827) (lf 7895990175650529263644) (lf 417827) (lf 417827)) (node (lf 15369576645) (lf 127552476479496) (lf 15369576645) (lf 15369576645)) (lf 202317388120144) (lf 810737553727979550))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 11543085096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 1949806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3350935)) (node (node (lf 12013723795) (lf 11677319184) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 123156845821996) (lf 65424633159703) (lf 65424633159703)) (lf 17114603743) (lf 3293509)) (node (node (lf 7895918115861830975622) (lf 9371765728147973521432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 8265105215404137693238) (lf 12953559221) (lf 12953559221)) (lf 16577847527) (lf 98966985793588)) (node (node (lf 8412526040113556504708) (lf 8265006121918684200988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 114358739402766) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662549) (lf 116559171977256)))) (node (node (node (node (lf 1138821) (lf 963865988708352046) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 6420241643651337650206) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 91269531746326) (lf 128107132035269) (lf 128107132035269)) (lf 17114783959)) (node (node (lf 5033287691) (lf 10200743952) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 12885426216) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 134152767569976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473693)) (node (node (lf 86321931657349) (lf 15033171984) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 9371765740242601426990) (lf 35737953558569) (lf 35737953558569)) (lf 1892581) (lf 3440993)) (node (node (lf 101165338640532) (lf 7379409283991684235292) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 9371954912317672259668) (lf 12819292335) (lf 12819292335)) (lf 1071986469458493610) (lf 774708756306296856))) (node (node (node (lf 2483134469) (lf 864791188510081078) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 14832771269) (lf 101166210285606) (lf 14832771269) (lf 14832771269)) (lf 2007273)) (node (node (lf 11610988677) (lf 783713199668314128) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 6715398563727063498796) (lf 64324987297813) (lf 64324987297813)) (lf 1827037) (lf 3244331)) (node (node (lf 1237015) (lf 8264852997332330070040) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 100067638165556) (lf 12953526453) (lf 12953526453)) (lf 7047258181) (lf 3408241)) (node (node (lf 1288081174635470862) (lf 6715389547731715719196) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 129751499767816) (lf 565315) (lf 565315)) (lf 140203773452463) (lf 864776894858919964))) (node (node (node (lf 2617319431) (lf 963875879145463872) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 116558836432926) (lf 15906218149) (lf 15906218149)) (node (lf 6510223377) (lf 135252279214136) (lf 6510223377) (lf 6510223377)) (lf 17114718399)) (node (node (lf 9346855575561) (lf 783720896249823248) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 7822239236948668891180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101304989) (lf 3359035)) (node (node (lf 118208171548823) (lf 7895990173451506008088) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466222563498) (lf 9371954894725486215220) (lf 104466222563498) (lf 104466222563498)) (lf 1892455) (lf 3416479)) (node (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 78074720927756) (lf 14295801989) (lf 14295801989)) (lf 16443662515) (lf 13087522846))) (node (node (node (lf 40133315338247) (lf 17047249022) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819226791) (lf 810743593928343592) (lf 12819226791) (lf 12819226791)) (node (lf 12544200348022960848916) (lf 135255768875116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3514795)) (node (node (lf 1220629) (lf 864790088797028368) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 9371900847131911159852) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 17114587295) (lf 3244363)) (node (node (lf 7896026205551422750854) (lf 9371810764144247308312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 116561118134336) (lf 12685058205) (lf 12685058205)) (lf 16577781927) (lf 107212987154448)) (node (node (lf 30239321546759) (lf 9371846795140289593372) (lf 30239321546759) (lf 30239321546759)) (node (lf 40136939708425) (lf 135249460641806) (lf 40136939708425) (lf 40136939708425)) (lf 16443416757) (lf 123156241842216)))) (node (node (node (node (lf 1138823) (lf 819754099167117364) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 7379472335485979164702) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249747652) (lf 1228822) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577650871)) (node (node (lf 13624270987) (lf 711654505045000208) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 13422362664) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 114362363281476) (lf 135804116164759) (lf 135804116164759)) (lf 3408159)) (node (node (lf 117108257235077) (lf 702645107438092312) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 8265006131814288850990) (lf 35737953542169) (lf 35737953542169)) (lf 1876131) (lf 3539297)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9002677715489687502856) (lf 17114325167) (lf 17114325167)) (lf 892973) (lf 10200834072))) (node (node (node (lf 10000343173) (lf 963870386754863158) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 15906611397) (lf 1359910) (lf 15906611397) (lf 15906611397)) (lf 135256306679992)) (node (node (lf 17043571204107) (lf 900806791724777488) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593222676) (lf 8264925065921484406828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1827019) (lf 3440941)) (node (node (lf 47832447000599) (lf 10200875032) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (lf 6778560549) (lf 3178869)) (node (node (lf 122056462221454) (lf 7895981168451274506268) (lf 122056462221454) (lf 122056462221454)) (node (lf 1614019) (lf 8707601867903835865096) (lf 1614019) (lf 1614019)) (lf 139654017663150) (lf 954852741669879836))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7896161313535881281566) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1622086) (lf 5839167571) (lf 5839167571)) (lf 1843393)) (node (node (lf 1224988445433233416) (lf 11543085072) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1826911) (lf 3375425)) (node (node (lf 100615985488019) (lf 98966247473176) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 109963377180726) (lf 4362575901) (lf 4362575901)) (lf 7047274535) (lf 3539325)) (node (node (lf 88255274414894044026257412) (lf 7084369465202851627036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 108861046964236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1108019665060905138) (lf 1144003926154002462))) (node (node (node (lf 40134926082057) (lf 1008922877850550356) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583343) (lf 963865983540641832) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206549) (lf 8707610890496253411364) (lf 134705007206549) (lf 134705007206549)) (lf 3244303)) (node (node (lf 46731190542357) (lf 1144013269854748688) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 7379508373079091216430) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457348688) (lf 3424597)) (node (node (lf 31337759301641) (lf 117657945423896) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 9371900858127027437632) (lf 4362592303) (lf 4362592303)) (lf 7047028777) (lf 100066497314832)) (node (node (lf 56628003266567) (lf 139648446742556) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874309) (lf 107762072190996) (lf 57729796874309) (lf 57729796874309)) (lf 69826975260727) (lf 139651063988264)))) (node (node (node (node (lf 1204363) (lf 12080144436) (lf 1204363) (lf 1204363)) (node (lf 10920724715757726105608) (lf 8264916051025648255006) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1044949476249731208) (lf 91270471270436) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204310192311)) (node (node (lf 15944059559941) (lf 810733698323546128) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308920467) (lf 15033172008) (lf 16308920467) (lf 16308920467)) (node (lf 999917328870719638) (lf 134153707094086) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 117110136348821) (lf 85772107743256) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511056563710483300376) (lf 117659421818926) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1892515) (lf 3260771)) (node (node (lf 103364630315148) (lf 810733698323644444) (lf 103364630315148) (lf 103364630315148)) (node (lf 1441187619047702584) (lf 90169080578056) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1957999) (lf 1144003925751349272))) (node (node (node (lf 11074117765) (lf 1144014371850010678) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 7379562407478526738462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963874826322060) (lf 135251071254566) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1711431637323710524)) (node (node (lf 9961448974183116652550) (lf 1144001175226662928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 7379508371979579588652) (lf 134702322573477) (lf 134702322573477)) (lf 6510321749) (lf 3457327)) (node (node (lf 47832447049751) (lf 6715389545532692463640) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 8265042163909842763828) (lf 417835) (lf 417835)) (lf 15638241445) (lf 3252619)) (node (node (lf 1335331) (lf 6715398554930970476572) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9076626821371245559816) (lf 1613893) (lf 1613893)) (lf 7449944145) (lf 1008913529384468508))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 9371909846634584522782) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309199059) (lf 130855843250256) (lf 16309199059) (lf 16309199059)) (lf 3227907)) (node (node (lf 1543675923) (lf 810743593928343568) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 109962706092076) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 3506497)) (node (node (lf 118208171532423) (lf 7084369463003828371480) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 139650191573046) (lf 499765) (lf 499765)) (lf 16040927463) (lf 3441023)) (node (node (lf 810742502000967812) (lf 8264961085922410414108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575462789314) (lf 91268994875406) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7852564565) (lf 107214597963816))) (node (node (node (lf 83572078723204) (lf 1144037463741677664) (lf 83572078723204) (lf 83572078723204)) (node (lf 131403384938639) (lf 864790088797028392) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 8707691956389057855526) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522833)) (node (node (lf 46732801187861) (lf 1144014369366392848) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 8264952088618760306734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556802128) (lf 3359067)) (node (node (lf 1261038683667218452) (lf 9371900836136794882072) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228309023) (lf 139651399532616) (lf 4228309023) (lf 4228309023)) (lf 128108541542600) (lf 1597456)) (node (node (lf 127005875364007) (lf 9371909845535072895004) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754491495030974873608) (lf 129752305074196) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 65427854778423) (lf 11543273516))))) (node (node (node (node (node (lf 286739) (lf 810743601377476654) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 10603528222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 9002839851673342902292) (lf 128107132035271) (lf 128107132035271)) (lf 16577880279)) (node (node (lf 109961364447364) (lf 810731499300257808) (lf 109961364447364) (lf 109961364447364)) (node (lf 12886327468) (lf 12214255656) (lf 12886327468) (lf 12886327468)) (node (lf 65426780905495) (lf 8707908129171172032550) (lf 65426780905495) (lf 65426780905495)) (lf 3375389)) (node (node (lf 99516339626131) (lf 1008916274136809488) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 7822239238048180518958) (lf 35737953558581) (lf 35737953558581)) (lf 843843) (lf 3318163)) (node (node (lf 101715094446217) (lf 6641539521041959993372) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 139652339056726) (lf 12953575607) (lf 12953575607)) (lf 15906726059) (lf 139648916504592))) (node (node (node (lf 7158066364012550996100) (lf 1008913530995081268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7895990176750040891422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027415749) (lf 127554355527716) (lf 14027415749) (lf 14027415749)) (lf 2023657)) (node (node (lf 11610988683) (lf 1144000075715018768) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 1144031961552699432) (lf 31339638464533) (lf 31339638464533)) (lf 761939) (lf 3326247)) (node (node (lf 7822230218758660702340) (lf 6715326495137909162008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 8265105211006091182126) (lf 12953526455) (lf 12953526455)) (lf 1990819) (lf 3309929)) (node (node (lf 1302559) (lf 1008892084880736284) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 114358336749576) (lf 1581247) (lf 1581247)) (lf 8523735087) (lf 878300893853155356))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 109961766567966) (lf 15906218155) (lf 15906218155)) (node (lf 6510223433) (lf 127555697705016) (lf 6510223433) (lf 6510223433)) (lf 14093884494345342271550)) (node (node (lf 95667109314694) (lf 116553870016528) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 9371756731943835041836) (lf 134702591025301) (lf 134702591025301)) (lf 761885) (lf 3424567)) (node (node (lf 118207768879251) (lf 9371720692151699734552) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 8265096207105371308084) (lf 1564851) (lf 1564851)) (lf 16443547813) (lf 3219847)) (node (node (lf 1351843) (lf 8264925057125391384604) (lf 1351843) (lf 1351843)) (node (lf 13490495621) (lf 129751499767816) (lf 13490495621) (lf 13490495621)) (lf 7986913395) (lf 819741997224189982))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 963864884028997672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 1998964) (lf 1744981) (lf 1744981)) (lf 3416479)) (node (node (lf 14161207443) (lf 954858784151683088) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 139649520484396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101321375) (lf 3342661)) (node (node (lf 7896026205551489900690) (lf 105563317338136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559213) (lf 9371909859828724056118) (lf 12953559213) (lf 12953559213)) (lf 16040911047) (lf 116559171977283)) (node (node (lf 1368103) (lf 9371810766343270563868) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1163278) (lf 1646665) (lf 1646665)) (lf 16443662517) (lf 116561319460904)))) (node (node (node (node (lf 1204357) (lf 1008913530592428078) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 6641602572536254922782) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 101165136543766) (lf 114912455598217) (lf 114912455598217)) (lf 17114783927)) (node (node (lf 9597722763) (lf 954846689523597328) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 954868679756480552) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248573974) (lf 135252279214136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3490077)) (node (node (lf 99516339658901) (lf 17046683664) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 7379562416274619760686) (lf 35737953558553) (lf 35737953558553)) (lf 1925349) (lf 3473761)) (node (node (lf 828746454143238280) (lf 86871887822876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 76974940848136) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 810737553325326360))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 15906513093) (lf 107763280150566) (lf 15906513093) (lf 15906513093)) (lf 2007225)) (node (node (lf 11611119757) (lf 810734797835190288) (lf 11611119757) (lf 11611119757)) (node (lf 93089501971846011145191444) (lf 95669054717996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1810643) (lf 3309867)) (node (node (lf 17044108140563) (lf 9371657641756916432920) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416622745) (lf 7822239241346715402292) (lf 12416622745) (lf 12416622745)) (lf 7047258149) (lf 3457393)) (node (node (lf 10551960982613777367054) (lf 7084324429206577840156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 130851011411976) (lf 581699) (lf 581699)) (lf 139654017663206) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 1144019866924638272) (lf 4764803079) (lf 4764803079)) (node (lf 12684992653) (lf 117658348077086) (lf 12684992653) (lf 12684992653)) (node (lf 15101206729) (lf 108864805060676) (lf 15101206729) (lf 15101206729)) (lf 1148553160883421374)) (node (node (lf 44531361898509) (lf 810742494416699408) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 7896026213243641315372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810645) (lf 3391803)) (node (node (lf 100615582834823) (lf 8264925054926368129048) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (lf 7449944167) (lf 3441021)) (node (node (lf 1351717) (lf 7379508363183486566428) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 7231790286609372577804) (lf 15369543813) (lf 15369543813)) (lf 16577880275) (lf 954852741804097566))) (node (node (node (lf 22541666230281) (lf 963886879429279828) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745419407) (lf 819750793317302312) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 135255903092846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3547567)) (node (node (lf 29139004465171) (lf 900818886352863248) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 8265105209906579554348) (lf 105015777091735) (lf 105015777091735)) (lf 1144037465621446814) (lf 3293515)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 117660629778496) (lf 12684992669) (lf 12684992669)) (lf 15503777959) (lf 94562496643088)) (node (node (lf 56628540153895) (lf 116558702215196) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874311) (lf 114358739402766) (lf 57729796874311) (lf 57729796874311)) (lf 1103514964915290292) (lf 123151745310760)))) (node (node (node (node (lf 1204359) (lf 819754092724666420) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 94568603549726) (lf 57728185999397) (lf 57728185999397)) (node (lf 936859236700815496) (lf 101165136543766) (lf 936859236700815496) (lf 936859236700815496)) (lf 140204310421719)) (node (node (lf 909820592747806859) (lf 85764591550480) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308936883) (lf 1008916274136809512) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 127556503011396) (lf 135804653068487) (lf 135804653068487)) (lf 3473695)) (node (node (lf 117110136316053) (lf 6346382606463792283672) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638497305) (lf 9371810776238875213870) (lf 31339638497305) (lf 31339638497305)) (lf 1925351) (lf 3162467)) (node (node (lf 1279055281468375052) (lf 9371657643955939688476) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 17114325151) (lf 82472499068936) (lf 17114325151) (lf 17114325151)) (lf 15906726061) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 963877534855512118) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 7896026205547059920926) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906414733) (lf 127554489745446) (lf 15906414733) (lf 15906414733)) (lf 208914994790460)) (node (node (lf 17043571204103) (lf 10603446288) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973740197) (lf 9371729710346070769708) (lf 101716973740197) (lf 101716973740197)) (lf 1728715) (lf 3457325)) (node (node (lf 30238650327059) (lf 1008889885857480728) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 8265006135112823734324) (lf 499755) (lf 499755)) (lf 15906709733) (lf 3277173)) (node (node (lf 122058542669974) (lf 8264916049926136627228) (lf 122058542669974) (lf 122058542669974)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (lf 139654017630382) (lf 954870333855924252))) (node (node (node (lf 11208302727) (lf 1008916280780783688) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 8265096195010743402526) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839151123) (lf 127556637229126) (lf 5839151123) (lf 5839151123)) (lf 17047486656)) (node (node (lf 1225023080250851340) (lf 954857684640038928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 7822284272944942678060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 3408193)) (node (node (lf 118208171532435) (lf 7896017195049270280216) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 116560447045686) (lf 532541) (lf 532541)) (lf 7986864231) (lf 3359103)) (node (node (lf 99517413499013) (lf 100066027552796) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 114358605185036) (lf 127008023060679) (lf 127008023060679)) (lf 2007157) (lf 107213926793256))) (node (node (node (lf 79791760605869319544422404) (lf 1144030864524427348) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452239) (lf 1008901980485435432) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 101166076067876) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408145)) (node (node (lf 46732801155093) (lf 864791188308672528) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (lf 193520556818524) (lf 3359063)) (node (node (lf 31337759285257) (lf 123155503644696) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 116561655005256) (lf 4362592287) (lf 4362592287)) (lf 13282128667113555558440) (lf 100060054863888)) (node (node (lf 88859811120685952419553314) (lf 8265096193911231774748) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 114359142055956) (lf 44535120437257) (lf 44535120437257)) (lf 69826975162455) (lf 783720896249823267)))) (node (node (node (node (lf 1335435) (lf 954862087988478004) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378424328) (lf 9371720695450234617886) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663051) (lf 101166076067876) (lf 1663051) (lf 1663051)) (lf 9372058511608756486326)) (node (node (lf 24740957921293) (lf 819740897712504848) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 17046683688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 127557308317776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260709)) (node (node (lf 117110136283269) (lf 8264843990133075312664) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 123156980039726) (lf 106115288719541) (lf 106115288719541)) (lf 1990891) (lf 3309923)) (node (node (lf 120956816359564) (lf 819740897712603164) (lf 120956816359564) (lf 120956816359564)) (node (lf 1441187619047702584) (lf 91268592222216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8523735147) (lf 878288799225069596))) (node (node (node (lf 13221601413) (lf 1144014369366499382) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 105563719991326) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472298791052) (lf 107764488110136) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 2089087)) (node (node (lf 96217938911371) (lf 95660598951952) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 98967589650476) (lf 134702322573461) (lf 134702322573461)) (lf 794717) (lf 3506479)) (node (node (lf 47832446984199) (lf 7084324427007554584600) (lf 47832446984199) (lf 47832446984199)) (node (lf 1414164371881738282) (lf 116560312827956) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16443613413) (lf 3277175)) (node (node (lf 303139) (lf 7084333436405832597532) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 107761266884616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315726417) (lf 1144021518205829148))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 9371954882630858309662) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916691) (lf 134154378182736) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 10134659219) (lf 819750793317302288) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 9371846803936382615596) (lf 65424767508503) (lf 65424767508503)) (lf 6376054815) (lf 3522881)) (node (node (lf 118209782210711) (lf 7379517368183718068248) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 7896161326730020814902) (lf 4094009373) (lf 4094009373)) (lf 16577798375) (lf 3473791)) (node (node (lf 1026919682631049378) (lf 9371765730346996776988) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963880284776317062) (lf 101164599672846) (lf 963880284776317062) (lf 963880284776317062)) (lf 7852564533) (lf 105564055535656))) (node (node (node (lf 900803497552822404) (lf 702645106632753168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 12080021544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 107763280150566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 12885426192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 9371756733043346669614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321425) (lf 3391835)) (node (node (lf 1261038683667218440) (lf 9371909843336049639448) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (lf 1925227) (lf 116553870237712)) (node (node (lf 819750800901554310) (lf 9371954881531346681884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532530700077006856) (lf 134150351650836) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 13798732086116386390102) (lf 954857689941966892))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11677491246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1008893184392364062) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 108861583835156) (lf 114912455614601) (lf 114912455614601)) (lf 16577880247)) (node (node (lf 1006739467) (lf 819738698689216528) (lf 1006739467) (lf 1006739467)) (node (lf 1573038) (lf 1008906378532012072) (lf 1573038) (lf 1573038)) (node (lf 12618104422856248672326) (lf 107764488110136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3391773)) (node (node (lf 117108525670547) (lf 14227767312) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 7896026214343152943150) (lf 31339772813353) (lf 31339772813353)) (lf 942147) (lf 3375457)) (node (node (lf 828746454143238280) (lf 6715326497336932417564) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 139653010145376) (lf 12953575599) (lf 12953575599)) (lf 16040943819) (lf 734172511369134104))) (node (node (node (lf 2483101701) (lf 1144013272338382900) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 8264925058224903012382) (lf 11745468587) (lf 11745468587)) (node (lf 15906463941) (lf 129753378816036) (lf 15906463941) (lf 15906463941)) (lf 2023609)) (node (node (lf 95118293049477) (lf 86864103194640) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 1144037459110920232) (lf 64325255864357) (lf 64325255864357)) (lf 778323) (lf 3457321)) (node (node (lf 7822230220957683957892) (lf 7084261376612771282968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 9371909855430677545006) (lf 12416639129) (lf 12416639129)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 1288063580368977934) (lf 6420241642551826022428) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581245) (lf 1114120) (lf 1581245) (lf 1581245)) (lf 69826438324271) (lf 878301993364799516))) (node (node (node (lf 1006706695) (lf 954868685058244672) (lf 1006706695) (lf 1006706695)) (node (lf 12684992677) (lf 7896107270340352737310) (lf 12684992677) (lf 12684992677)) (node (lf 53331750363153) (lf 129754720993336) (lf 53331750363153) (lf 53331750363153)) (lf 17114783983)) (node (node (lf 95668115988618) (lf 123151745089552) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915996881045) (lf 7084369473998944649260) (lf 103915996881045) (lf 103915996881045)) (lf 15101305045) (lf 3211577)) (node (node (lf 87421443301511) (lf 6641611576436974796824) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 8265105214304626065460) (lf 1564843) (lf 1564843)) (lf 15369543845) (lf 3375485)) (node (node (lf 1368227) (lf 9371729701549977747484) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 135249057988616) (lf 117111478853765) (lf 117111478853765)) (lf 7718199347) (lf 819744752982736926))) (node (node (node (lf 13745036271623) (lf 17046986878) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452199) (lf 1008900880973791272) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 2015350) (lf 64327135043605) (lf 64327135043605)) (lf 3449251)) (node (node (lf 14161436819) (lf 1144009971319816208) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 7896161321232462676012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114587351) (lf 3293511)) (node (node (lf 7896026202252887867526) (lf 7822284261949826400280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559197) (lf 9371954895824997842998) (lf 12953559197) (lf 12953559197)) (lf 16040911015) (lf 83567380201488)) (node (node (lf 30239724216359) (lf 109961632350236) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 127552879132686) (lf 44535120453701) (lf 44535120453701)) (lf 16443547861) (lf 117660831105064)))) (node (node (node (node (lf 1335429) (lf 1144009971319816227) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 6715389548831227346974) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 107762206408726) (lf 128106595131529) (lf 128106595131529)) (lf 16577781975)) (node (node (lf 11476770955) (lf 1008889885857349648) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1008911876090232872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 8707908139066776682552) (lf 135804116164807) (lf 135804116164807)) (lf 3522845)) (node (node (lf 117108525703317) (lf 1144030862041055248) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772715033) (lf 105564793733166) (lf 31339772715033) (lf 31339772715033)) (lf 1990885) (lf 3490145)) (node (node (lf 101165338640520) (lf 7822131141761518780444) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325175) (lf 78074452492296) (lf 17114325175) (lf 17114325175)) (lf 893035) (lf 819744752580083736))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 9371756724247253647390) (lf 15772016811) (lf 15772016811)) (node (lf 14027366541) (lf 108862791794726) (lf 14027366541) (lf 14027366541)) (lf 16443580601)) (node (node (lf 774704907278172292) (lf 819741997224149008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 7822203208151649861676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810635) (lf 3375405)) (node (node (lf 30238650343447) (lf 774702701744554008) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526425) (lf 8264961099116549947444) (lf 12953526425) (lf 12953526425)) (lf 7852630117) (lf 3482023)) (node (node (lf 122606218043535) (lf 94568469331996) (lf 122606218043535) (lf 122606218043535)) (node (lf 614467) (lf 6789140484234552836104) (lf 614467) (lf 614467)) (lf 1144045712696983726) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 1144021520621748288) (lf 1543626759) (lf 1543626759)) (node (lf 15906349229) (lf 123155906297886) (lf 15906349229) (lf 15906349229)) (node (lf 15034097864) (lf 1605700) (lf 15034097864) (lf 15034097864)) (lf 2089185)) (node (node (lf 44531361898505) (lf 819749693805658128) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 8264961094718503436332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832803997) (lf 3506491)) (node (node (lf 118207768879239) (lf 6715425574329711493144) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575925) (lf 7822284278442500816950) (lf 4362575925) (lf 4362575925)) (lf 7986815079) (lf 3473789)) (node (node (lf 29140078370853) (lf 98966515908636) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 101164465455116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577880243) (lf 963859941058854942))) (node (node (node (lf 40133852274697) (lf 963886881576763476) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 11677319208) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 91270471270436) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 46731190509587) (lf 12080021520) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 9371909854331165917228) (lf 100617327796375) (lf 100617327796375)) (lf 1843297) (lf 3277139)) (node (node (lf 13745439023113) (lf 8265042148516679974936) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044384964764) (lf 123158187999296) (lf 864795044384964764) (lf 864795044384964764)) (lf 9076870068535266164902) (lf 107213926793232)) (node (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 91269397528596) (lf 44535120453641) (lf 44535120453641)) (lf 2023543) (lf 123158389325864)))) (node (node (node (node (lf 1335431) (lf 864790095440904244) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 7822194193255813709854) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 8781478923887937257494) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204310421687)) (node (node (lf 1155085) (lf 774704900767711248) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 14227767336) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 114362497499206) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 99516339626117) (lf 6641530511643681980440) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953443865) (lf 109962840309806) (lf 35737953443865) (lf 35737953443865)) (lf 1990887) (lf 3195235)) (node (node (lf 1279072875734867988) (lf 774704900767809564) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1581121) (lf 6124994647185017716744) (lf 1581121) (lf 1581121)) (lf 15906676909) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 1008906383028650038) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 8264961087021922041886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472298791108) (lf 129753513033766) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 208914994659388)) (node (node (lf 25840603766799) (lf 954849988058529808) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740181) (lf 6715425585324827770924) (lf 101716973740181) (lf 101716973740181)) (lf 122060556353738) (lf 3359023)) (node (node (lf 47830836371475) (lf 6420241640352802766872) (lf 47830836371475) (lf 47830836371475)) (node (lf 516147) (lf 9371810779537410097204) (lf 516147) (lf 516147)) (lf 16443580645) (lf 3162487)) (node (node (lf 122058542669966) (lf 9371720694350722990108) (lf 122058542669966) (lf 122058542669966)) (node (lf 1663171) (lf 8707610875103090622472) (lf 1663171) (lf 1663171)) (lf 7449976937) (lf 963877533110681628))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 9371900839435329765406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102158438002440724053245970) (lf 1704016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3162371)) (node (node (lf 1225023080250851336) (lf 1008900880973791248) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (lf 8523620447) (lf 3440961)) (node (node (lf 118209782145171) (lf 8264952076524132401176) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (lf 7986798663) (lf 3383707)) (node (node (lf 125906229502117) (lf 7822239228152575868956) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 82472901722126) (lf 118210990497927) (lf 118210990497927)) (lf 7852679253) (lf 98966985670696))) (node (node (node (lf 110511187370119) (lf 1144031964036055126) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 1144009971319816232) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 8707691955289546227748) (lf 990909030104334484) (lf 990909030104334484)) (lf 3457297)) (node (node (lf 29139004465157) (lf 12214255632) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 7822230230848925761582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457348688) (lf 3424599)) (node (node (lf 10330428896601853558792) (lf 139648178307096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 117661166649416) (lf 8523358271) (lf 8523358271)) (lf 15638257865) (lf 286736)) (node (node (lf 88859811120682653817520134) (lf 9371900838335818137628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1212436) (lf 57729259970569) (lf 57729259970569)) (lf 69826975162423) (lf 878300894926897196)))) (node (node (node (node (lf 1597579) (lf 963869287243235380) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 6715398556030482104350) (lf 1400875) (lf 1400875)) (node (lf 1486246156182241290) (lf 108862657576996) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 2023669)) (node (node (lf 9887652990688889487364) (lf 864776894657298448) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 1008922871206674472) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 129756331606096) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309861)) (node (node (lf 6641530511650192507012) (lf 9371648634557661675544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 139649654702126) (lf 101717107974297) (lf 101717107974297)) (lf 1925315) (lf 3342691)) (node (node (lf 120958896808084) (lf 864776894657396764) (lf 120958896808084) (lf 120958896808084)) (node (lf 175926223028284) (lf 101164197019656) (lf 175926223028284) (lf 175926223028284)) (lf 7449960495) (lf 107212853018652))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 7822284265248361283614) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970471896088716) (lf 108863999754296) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1720444884563640382)) (node (node (lf 96217938911367) (lf 98959536488464) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 7822230229749414133804) (lf 103916265447589) (lf 103916265447589)) (lf 6510321693) (lf 3277107)) (node (node (lf 84023517546404981246148614) (lf 94568200896536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 117659824472116) (lf 1564861) (lf 1564861)) (lf 15906676933) (lf 3342711)) (node (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 108860778528776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 202317522370640) (lf 878296495940796446))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 810742494416699432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 1900648) (lf 16309215443) (lf 16309215443)) (lf 3293443)) (node (node (lf 12013707411) (lf 864786790262095888) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 116559775957036) (lf 30239992635415) (lf 30239992635415)) (lf 8523603999) (lf 3547567)) (node (node (lf 118209782145159) (lf 100065759117336) (lf 118209782145159) (lf 118209782145159)) (node (lf 499757) (lf 8265096208204882935862) (lf 499757) (lf 499757)) (lf 15638257863) (lf 3506559)) (node (node (lf 1026915284114751620) (lf 105563585773596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 107761669537806) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7852433461) (lf 1335336))) (node (node (node (lf 109960357789828) (lf 711652306021711888) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953444525) (lf 1008905279020367912) (lf 12953444525) (lf 12953444525)) (node (lf 1098999269653250196) (lf 108862791794726) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326231)) (node (node (lf 86321931657363) (lf 954868679756480528) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305041) (lf 3440987)) (node (node (lf 1261038683667202056) (lf 9371954879332323426328) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228243487) (lf 123159530176596) (lf 4228243487) (lf 4228243487)) (lf 7449976939) (lf 117658683621392)) (node (node (lf 1035927981531652258) (lf 774706000279437342) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614661) (lf 9002749779680795328532) (lf 114912455614661) (lf 114912455614661)) (lf 13798732086116386390070) (lf 963864889196724268))))))
set_option maxRecDepth 524288 in
private def p24601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7a168c2d506820b426c6c4c71b1713842804d0d80c634326c4c14b09d212726c3c10f099e11e26bcc44d1af1361628485fd0e2e1d1439c4169988605d45fb416582d200540b24d839b06361461282131889361610b82191839360e5d48b9f042a2e6a6c0c1c50076076a6bfc37509b204a26becbf7188605c46094d7b81ba047a6bcc4c70a0135de00d80a319b535d622684c9088135ce3a786b58e5e1ad22a8c5510ae9078e2a381e288df11bc25b4d71811a02ba6b7c33f1adb13940db4d6b87160bda650c0dd02c5327e6508c9d0b6e327a665cccb04c535a606e81249acf023406240e581ca12da6b2c1071ac90ba6174875b0d8b1d043624d65899e067a6b1c4e50a01116e22d85d29ac302340614d5f839208a40124d5d85b607da6adc0170a4d0f4e1d683d28c9709cc32585ae8e6b1c9c39a4d5985220d2a6abc6490b6535562da87209aa7005400d80c29aa3112c46146f38e821bca6a7c037079d1a7e0de869f03a51d261b9839a8ccb1d243328d478e1213d26a0c353073934f61aa8634877b0eac1de4bcd805600bc5e64d3380a601f261bc2a50a5a00b40e84c2f81ba0482616c1b5072a0e442d94c11829613a40dc46a3871a1a8a094c12909e92f8626683c108712f7e1bd812f035125761b98d4092630d5425e84d50d0713dc094c39f02471c3c38886da810b048c006812881070214004808280d30184034454d89ee0f8e32181fd996a1c1a0d7c70b01931d043414069876a125c2b483e280cf0e4c32640478a7615ea001c04900960134023806700d2000c5f08c11185e011413681c703fa03240a4893280d7071c10040038092012c0238045076a000c5eb8c0b04da15b406483e3040a13a41c681b480070ed4068804b008e01140d7800317c630c42a6856d1a9e0812001c1af00d201ac0258047008a15340018c390aca34cc69183ff1859000e022856d1a9a08146a882f517ce2fac2a78d2307fe000c5ef454d8a9a2f6c13a8c388a9b09bc1368be8835f03440258047008a06bc5f18c3104da0f760e3856d040106be034806700d6012c0238045035e15341ee8d4d1aa22f9a2a6cd3d18690f760e3856d04da2f9c20289311a8d06be1da81af00d2019c035804b008e011461b854d17b634cc0648c2d07fe0f740ae814b12b91536022856d0a9a3546102856d076a353e064815d07c530de034806b0096011c61b826d0ada01142a6c54d1a4524c649882028a9b0ffc2a68bde9a9b071c2b082009a97133421e4d498bd618ca6a3c3b5080a157c1f04d4585220be26a1c041024935061aa839e8d8f1a6c363493182a224c2364c7270d9106be024804b008e011416b8d41035e2f5c605826d0409350616b804b009a011c0228be1185e09b4698c1c703f906be068806900d6012c0238045076a35046188bdb1a62032406281af012634cc61683ff07ba124421584b69a633504025804501a230c40238bdb1a7a30d4034806b04ea30e461bcd331a6210b42db8c369a67011469e8c35076a350c1f185691a65350e0228d3d186a125c699cd331875350616b8045038e343269fc459096d1a6e3a2869a9a7b101469dc55f1a451a8606f834a8cc7198c3504d3984d634de133834a9a6b024c0614d2f876a0f72691c3b507bd1a661da8d2e8cdb1a6427b866d0e251a4669186909a67153c0014d3197be09b46164d2f8ada0f7a696c56b040534ae07181609a5303740b04d27889a1402692c36d0745348e3ab87069a43046408380249a3f040c08980248747133c1d14d1d899a11da68dc5691a330ed41f14d178df213da68ac3b50ada0f8a102c1c70ada0812689c4c9089a10e2688c45908f915362a680028cfb1c9c33e4d0f899210e2686c56d04051bd63ab86f4995f1a1c38446b18e961ac237cccc10e111bde38886f88ccf199c37b46e389a21b861b381a08d3f1b8c382869e8a57134465740038006000429583bd0aea1b843a287229a171434684c5830b311d563aa85be9a0f1b043a0874c9a0b145c28e85ac8a1b142c28685ac9a071a343a8472b8e92164c332872b0b851d563aa87570e511cb608e83cb08fd19a6334872c99d30d746744d01860233fe1a4827c99fb02a40d04cfb8392072c1a54cf9884612da67bc05100fe002c0614cd986e23362354c6d50d0f1d2c343467999be0e6a335c66b0cf1196632c86a9044933d605f81b681cb03940da4cf3876e0ee425b4cf188a6122a677c0ab03aa095a661ccc30b8533b607585d508f133ae2c9823c99d31314673c5930c7133961488ce3844e0da41a54ce1898a065a66fccc10da933761b5810d033d336e0d0819d06d6049266cc28d05d1335e262863699ab04540c846a3829206d22a1c543079d16d63a186a28b6716cc28a85b499a72fa4063c0c700260322668c761199f0e6c36ec66d0db91c5632c87150a11332e6658642999b05340c74ccb8eba1aee39786ba8d6f1d5c35b4cc981ba0092663c45908f133162df863919871cac660c74b0e9132fe02880c2997b0dd41cf81ab19771b4c65cc7570d2132de3af86978e221a5a65ac7570ea932ce1cf8cb18eaa1d5c3694caf815a0db40d0468d8cd61a32656c09d033232ae06a86758d0e1d2c33a43a3821e067a1d0c3a306620e82654c4bf06a6065a653c4d906ea06a227dc421086d13e627d84a309f1329618683710741) (q (ReplayFast.packedGroup 6 0x3a461c184df0c853a3e086819a9cc315040ef45cd81d639822d7c5170b5d118e07085cd08c51ace1ab828d060e073c15686b3047d3a362a081dc8d7b1a5c35e423d844208f2359c6c10d653a2e313849e9d13138c3264e878de611b2742c1f91ad53a0e32f86fa9d030ddc3204e7f86b6177c31b4e7d8dee122a1cdc311073539ee2d286429cf30a441674e77896610f273ac5ef02560bf2739c39b1ce3337c31c4e6f88f212d421e4e6d822a11e2157c35b055e18da735c4e30a0139a622e80e89ccf15040f04e6586c213142c686389cc7116424d4e618baa0b3a72fccf50879397607582d09cb7045416747558b4a1d52161c2c31cb300fc0f047558eaa190a6eec5631bb9395e27286a29cab15a41ed4e5381e2065a157cd07055d394608d819e9c9f17e43204e4d8a1a1c0a340c56103fd05de34081768def1bdc3af4e4b8ad20f7a340c6870d01392601f81da9c8f04ac2f782fa9c8b14ec0ee4e4389960682720c0611a5d38fe0c08ca09c7b14ec712c03503bd1b1e71282a70d8d332602c8cc89c77037c14e4e3980ba36da38ec05b0e3938de2a985749c6b1b2c357823c9b57145c6d54e338076077a718c54503b938be1d2834a9b3714e46cd47258a8e1c92714c03f1c5138b627481b68b97172c14e4e2b807e151416481e08b131624118472580860f3a17fc2ff0e4938a629d82c303c138961538e249c4f018469d4e1d8abe3872712c53103a10ef629983bc9c4710842c54e218abe15ea70fc29105f51b1e36383189c3b101416a4e1b84820d2a70cc6570ce2027a6facdf50e45385e148838b05f53856255849c9c27142c0ef4e11828a03a2707c53b03bd383625885009c17014c03d4e098bd611ea703c18100f53816101806b03c233940ef4e038a8e0782700c037081a01fa6ffc54703bd37f612481de9bf7014c0c1807a9bf300d40ed4df780aa01ea6fac69b03a137ce02b840900fd36a602b8da89be300dc207807e9bdf0434220c36b09a2067a21dc43b095e110238ec27b0e3916161c682fa811f16140474ded89ea1afc3844deb85220b2a6f4c29908b5379e11785269bcb1624047c08f0461378e02b807a9bc309641414ddf871e0d2a6eecd050c39376e3438ca89bb31b3c3424dd78aca34626eac3951ba713ac0db4673899210da05dc673017537364948dcd12bd37461b3819e9b9f0e240d84dcd871a06c26e5c29301d1372602a807e9b8f0a5c0744dc589a20672339c6730cb534062668cfd88ee12d421c4cf58966140238fc0550e3d33ae19382fc99b313940d94cad80ae34ba3abc4eb03711d2e21180948e870e2c68047418a6a15ea39eccb903511cee029807e8e5f156c2bd864f0a191cb66608ce88e4f132c0ce471f84de1c762b3806a8cfb19f4003471b897e13d22a8c3f10aa11c661ae8cac8e230d7c675470f806201ea382c05100f51c0e2ad857a8e03133439641d389a233f20dec1bd03a507460de81d0877f0eac1df46ff860a33620fac1bf03e91b7e1c88cf48d1f1b7c347467b8dbe19ea366c7110d991b46388870e8cc31b4433046ad8e0a1ab232fc7050cbd1b9e38286e68dd31cbc37446a78e5e1a9a33bc72f0ced1b063a086c08d7f1d2c35f46ab8e961aaa367c7570d9d1b0e3ab86c288af1c9c22b428f8e4e0a3a37ec7270e79107e39d841e8cbb1cec32e46578e86195a284c71f0a111bee38e85088ddf1c6c28446ed8e321422254c70309511bae37f84a88d9f1bec25446cd8e0212a235fc6fd0951115e3778456883f1bac20f46ad8dda107a19ec6cf06791aae366833c851f1afc14742258d5a089232ec6ab0449001e32e80068cb7196c00346578cae001a32fc65f000d198633080069b8715941ed4dc18996358a16ac3b505a9078e0e281e2979b00b45e64c37842a30da118c1c9046107fe0e381fe83c307140f041dd838a07720efc1c503bd0a760e5829c88c70ee423141db838a076a66bc36119ad34b602f8d2c87c315a41f0420580c608126dfc349068e0be26dec459093136ee0a080249b73015c68c4db78aca348a672c38b19c91a9636886a49b6b108c21e4db389ce019a6aacd550ae936c603d800b018934b60e382f51a5935de2688d768de31d2c3784daf8d520e6268ac25105111d160318d1488e3038425b446f88e211ba0fbc1bf03ed125602e8d18891f125424747178d4a1424368871e8cff01746b043e1876a018424b83e08a9b133423c43df876a015c1ef413f89ae1532002c5550afe180439c873f0e8a1b4438b867f0a12001409f46cb8eae1b2c19e4dad815a04826d5c51d0b6136a61da855f08120f7a686c1c71a19369e30982fc81030604040447f806601ea23dc47b095a11fa6d2c613093d0f3e1d983ce9b47133c0ce4da1896a12cc24c4d9f84d20d2a6cec2c1056e0d2a12ac2550b3135760df8d5c891f123c25b46038c06149a6cdc4010af51cde3a187369abb15646ae4d998b0616c26cbc6870d253656117834a8407071c1014d93872a13ac0da47258e4a15d2121c24d04860d2a6a7c4b3086d16be28e85ae89430ed42018d4e893f127c25884a08d33018c34c466f88b212722a1c3b30a8515462a8804d0e4a01d417fc7050cdd0bf617e834505fd30de0de8c368ce71cec3394d91801a00240b04d8f8012058a100c5250a2e09b402d820087b70ed41ed42d580ba) (ReplayFast.packedGroup 6 0x3f7e05b837f1eb93f762188b6e9fb72f7474a8c2a9fb3079c6154fd79a06335a7eac0b7146d3f4e0638f7b17b93f467478fcf836e02347bb4fcd89d61a8a7e5c34b036e3f260488f769f8f041408b80249f8b1aa41cf4fc399760e7a7e0cf9913e93efe1b98375144d3ef62118f769f7707946a2443188620a1a6d6c0391b593ee602f806a9f6b165c7a04fb1818609f21a1c34906860b327d5c0bd004903960da80e502cd2d8e4b08b63026228da7b2c5d50bd63d927d3c4c10c71174e14a85d29ecb18d431b859309822ba2218cb8716823d9421882889edf0b34167803f03bd10c67d383691f5610c42c6835519ca3e347b7839e8863165c2ca8db3072613ac7b58cfb0c4a182430183b319e610c46dc4fab9f560d547d882271eb20e4c7d48fb50aee18246728f8d073e1b5466086331f6f17542f5863719ae13044fa4fb590ca0e4c7d14fb1844e3d641b483931ed633ec7d84fb39a5a09f26d9c60b1b653ec643286029f5f0a4c0124fa7872616ac2d48faf0b2e3e9a7d7cfab072616a42d58fa69f5b20e418587ee9f57075c2bc85e91e813ea6113836909a202b467182570572068a7d3c8651f453e962f486329f470da46718cfb052a149a7d0c8650a4d3e7e26683c11e9611d216fc25d05be069a7cec35f098a3d0c68186389f1f0d547c6839d0da61b5465c8cc10c72128c2628f8f13b53e6e2ea82d29f33045479f4e5189a20dac72881d3033e1b7c6bb8f97820a0092335c66b0db53e56210842304613e4e116827c9f233164610820b1861379e67d8de706953e3e48e8bdf13253e361ba8371146d3e2e01d8e0e9f0b0dcc7c24f65970e3d945a04f8980ba105a7c3c6a907412f665ec8be7042e082c5c78f7317b53e161b88b089f070a541a54f81816e06aa7bfcf3905a53df61a58cfb0456149a7bdcb1d016e293a7bccee517bd3dde0da81b700b2031215ac369056a386a7bac01b02cd3d967b28b6e9b73106c6dc84129ee701546984f718cee1a9c06c821d012e073412b4f659eca16341aa830307423dbe36a8cc10c6a18e42ea84c509822dfc7a289f09edb0ad41a54f659eca0a227b5c4eb072a1932673c4c119cd3d9e08d81a29ecb0d5418183a10daa1a1c14383690726089c7b389f1098a066404b8f649ed316ac2934f67844e0da40568f6599c60ad412b4f638456388a7b0c0eb0baa3cfa7afc3710cf13d7626e81aa9eb70dd40d54f598b52388a7abcf3d13f93d561c6834a9ea704ac0be4dfd807637f27a8c36b1ca13d3e09d8f4d89ba06a27a5c4b5086d3d261b4811b015a068a7a3c11508f53d1608d8f3e9e8713147544f418786152279fc3c108f53cf667484c51a063aa279dc317074107ee2938f3303f60be279cc34904ad3cde15c82569e6b095c11382869e67181c30885268b0b0a442c24f3186d6067a3aac3810ea939ce1aa8e729aef002c6bb4edd8bd63b7273dc3811cf50f4e26a8cf0809b01341e9461b871e186a797c4591d49394e1ac8e5288af0ec422b428f83860a3a112c1c1044919660e086588cbb070432e441f875e107a356c3af0d593c8626f8f209c9f0df47274f0386c23c0a1dec02f077939fe2608e7e9c7f014c71f4e51899e3942796c3891ad93cae1b383a29bff010c6ff41e38086078a793c383197232d47934f2987123ae2793c4df1e4206a42f7812b09393c9608c81a29dbb0a4408d8edc9e471b744ae4f21870619022e6c361098a1a1c66081970b9a335a78fc4c101e60d840cb4e4f89b6393a78ec35107313c6e2618ea89e33137c65c8cb503520b743204f1789ae13d278ac38d0522052418f8f138c1a0bea788c4d50e350b8665a863f05c21b2a787c30b074103f6043802901f93c3626e813103513c2e27a8f0983fa1902783c4ab096239b62f58e6c9e0b05241c682f69e0713140cc475789a20682301c6090c0510ce1ca8756884f109c21984b69e0315942d64eff89de195277ec3c10835356e00c8d5a9df73bec44280f311353bee07d80f510f9345e68b86389df30c84196816484a700ec1294ef78a2a166277ac0431cc1094e2a0825303bd3bce311849c9de300d47304eef88121262710c5351c413bb62228b169cc3092c73043d387d60f4a775c03100fd3ba626f81aa9dcf13141b086389dcb32ec1ce43dd80c60f7233ec5350e0503f633e80fc9dc7182c24c4ee18066062a76fc5831db5366e2af8d9a9dbb0c841674edb8a6a166276cc0411af53b5e26c83349dab0dd41ce4e73897a39ca769c4e90c26057424e4ed186e20b941ce8ecf8d8a1b5a766c587096d3b2e25f8e529c1304747044ec982aa056c0124ec788b211da762c3b3076e10da761c06d01b13b061c684e902ba06d275fc4bf1d513af61c6814903613aee274814b03653ae6274814b03693ade1c6815903613ad625f8ea91d6732bc27a4eb1897e3aa465784f69d5f13e406a867b8cf61c4a756c0a903453aae25a84b309390cd60d5823f8d2213d211dc23f066a08ea754c35d013a0662236c45308d9341e08682d08567341c1594ea78ae218ca19dc53d0b3214742f642b186760ac2749c10f1b453a3e1b58e8e8c37186c74941ad825602c40d64ea5821e11da751c14f031d3a862658cdc9d3f32c43204e9d8d6e097274dc56b03fd3a6607f846101d13a5e145834a9d2b016c6984e879d0e1d32749c15105f5))) (q (ReplayFast.packedGroup 6 0x34c402f831b0aa207fc2b08f731fa63dec5c7821917cd15467ff8a871fb62f5c16e8bea863725bc175c31b05d510c60288d6685d73f2c3288fcb05d61a542a88431138b28dc584443188622534513806d101b0c3c0978c0d173e1fa66c88e0a88632c941bc8c2b061e24ac218897e8aa319442a8469585d61a547e540d39e0619d406946958ca2154434a818b01d604343f48b091652289c4e2838309be0d846708685197232d478c81a91e420b8c61547e986d228dc5928c2b18160b7461d862517ba30d234ac5510fd204ac0a2814f18662c944068b091652289c1c184df03521a5434b86a70ebe3c842f782db19ba312c0c88b9f0572082460e4c4b80ca060462582d1183a18ac1058c449897073415d8ea704392c960f38a368fd31fa45848b251652289c60dc4dd0706393c09d8f148fd30da43f48a3703ce30ac60582dd1876189461a818b17bb08548168c1a946f28dc5b387ed86fe10c23f4c3690fd22f740808e3f02d601643f68e1b0d892f761b48b9b9c360b2a3f4c29302d6014c02c87e90fdb30ac7ea8bdc8fd3064415c86c58d8a084c1068c1a8d8b2e741038b9a8b5f16bc107820d175116be61a82191739154653a8a87140e2a9c1bc843085d70c6c175448d98c2318c2db8c5e86370da414882f90c3e386c16642eb9f960bac5ac8b1d03ce19442d98c390b4a2e1a175d0091f963ca4543848d0aa229d41bc8f29154605b40338369053e194418d8aa70d9217e472784db0eb21d6c3438cc10d8a37bc4d28361098a3fec66b8ce11f6e18e414580eb1fc2163c2c8818b06f21fb43f4812b028e0bac03f81f11f321bbc2eb8a9e891b3f2c8048f29091a15463288aa3150e29d455385a50bf2312462585af0ac512365438a7506f23ca4551816d0ca22a9c2d285f91c9e136c3ac875b0eba1a1c66086670d7619a46f789a506c21314781902f0c72032c068809b0b2209942e082d90aa21232804d031129a29d4584806d061e40245cf417786c205dc6705031a01240c4819896100da2e9a819c1e7186540c67e59009126a2a1c3288aa70b4a14ac4d290310b663122818c361154e16941bc902f02ea33843428cb50c7e0b6c619502f8b4a16cc5d6502d848240ae15c834aa013409c8048053052601ec0b3800b205313a47bb5027836236c60288db0a0130da4029900900f5409610a8c1aa0471a34781501586d237dc804c1d520293fee32085cd0eb13fbe148860d05f13f2e0338b6e9f53014c0b34cdd86d20d2c7f781111abd32de2758fca952b0154101496f9a623a5402f81b08aeb0f942ba44318b4a3e0465b8e9080cf0e5c03342b787264022033ccdd08620a1c033865506d20e4c67182b71fe510c63048287086233947c744318c12019c14f843101060a1c1d086d90dae19a4064896f1ff62a524b7c93512fe25bc1c98fa90ae611242c685c2a043136c73d4a9586d22a547f9806f01d605fa80fc12b19e14076309815d05f53d9e2678f66a037137c5ef42059d360814698805f093d405e036806f1529019e66e80669f3703ac7cd500f81d6403a737c4cd1cdd405601982ca9f1f3e3c18b830d150d3e3e4b0830b12693dc6036807112dd019e5c3806706420a1c1c98fe70c12019c18183a10daa1a1c36c822706d20a7c80d84311f1e163480a891d13d22694224806f0ae63dc280ac393044e0da47818097056a095a033cb87050e339414383931fce182414f901b1f1a405c36a843100ce24744f4901500de020c5cf406799821a1c0334ffb80da2e7a033c353053e10c47fd8066a0370e4c27586df036a06dc0b3901984ea36ca06ec29301ba0b2a80bc3a1073e0d4c80ac91d061a276a809c3550c6d40462f78f20a01f025c0ca500d8296062a805c5eb022a0b422b1c5630c393ce61b48f39059540262d585a91f450b7e05b82dea00f0734166500581d604540cb8195098602745744bd9812e095a2cfc2230b3e098a340cbd90d022f6a801c34704ad400626181988c130cb43044fd583ce3f527ffca75016e281a7d9c05100b20622304c60905113ebe50d8f3d13253eb679e89da9f433c8478accb70351391e7908e47035139de25684b5087d374e0e58fae8c13182466ec63d0ca9182632a83690c1204347f948379a063c0a304c2870c1233941b883931f1a20dc41c8fb304ea374a304c28707260da41aa839f0da61b5465c86090522186c78a85cd13f2264c26e81a90c1a215609582fa8c130d541cf86d519821a1c36c829f08620a1c113836900ce03ac08a8ce113ea27a44ed89a5098215cc2248071061618e42c68f7080cf0d547db83691fda0b3c16881cb052a092412580670b5616a47d0406786d20d547db82cf03963fb41138f5900ce1824301857b10aa3eb43f785731889019e033844f095639da25cc4b919b908ae115834a9ffb0da40eb85e905990b7e65c86b705be1b2a7c0c4df1f010b86170825e8cd719ac06b4ffb81d633826ddc1471b753fe6028807e9fef2acc79e89c49feb164c11082389fe702b40cd4ff19f8a33827f7c36906960b2c0ea8d5e9fdb075c2f482d09cd30504734473b83221cec0c54feb88b2361a6a5c0971a953fa61bf81aa9fcf0a4c6714fe5898a0d847eb81969fc715e47d24fb3872a338c149822709d63dac30f8fe11f563ecc0dc4fab817e3eaa7f0c1d502220b42756c1171d59) (q (ReplayFast.packedGroup 6 0x1ec7aa8033059d1ca6328872906c6023c11b839112ea20045ac8a9b00da0c3c5cf89e98d2a02fc02981b090033374400858d1f3a27c2400c72919ba019c5f58fcb1f820c3c2c98c468e53023c11b83911d7233746f7806717d627a471a8e4f196a1ca2304cf73006a0b2a11bc6bb0ca218241b18237063a023c1c5829100ce2d447a88d951fb620047a48d39146e0be430986250c3e0b3c1668e3f194237fc6058061164a105c5038f711789302e553806d178b164c5e24801811e0a441c58067143620045784b5186c608dc18e808f07160a440338faf13d2200669b8b248c130d8c11b831d0522019c11e86510c1108f6086823d1d1d18261b18237063a023c1c5829100ce3ebc4f48e4718161a1440082ce846f08dc35d42eb8d523c7211bc32b0c122d4411b863d053e3f74175808318762e7a304c60916a3194411b480d873a32ec80d4237846e1aee033828885d73e3c5a88969061e2a3a11bca4f16b2019c7fd83630d7608dc553897f025e0c3c0368593181a2e7c6238ef105d508de1bd80671ff6023c1b183870d760d7c7ab8f5109be20342cd8fbb025606a43498cc11eca1b8c2688097033e08dc694821f00b2017c13e4fbb9ff62a6c4ba812f061e3032406c35f1d221d643af859319821a5c31c901b1f751aee567894314ce1aec4064ffb9bde3d5e0338f569c6b27e479e8aec900320044da87299c6a1ca2400c06706c240123dcc8011e7a1ee27fbc05700fd3e4e7c980249feb34e47824fdb8a7a1502605c5d5011e0e2c148806713d2302c72389b50e8e335a7ebc22d01461d2a7eac371073139762ea8e5c9fa719dc7614fcb9e7a26927e0cf3d12393eee26089789f6f14ec29b82d09eaf2b8c79e89f093d33d5c57847298d0a1ca47a189a513d2164c7d6c5730892170a71ac35f0d0a1d1c7a18fb70b2638d431c4fa7826604bc52c41a381d6068a7d0c4591f330f0468e4f9782b23a1229ec53d0b31045e08b81d905a13e5666886429e930d7c495897f12f2391c2c98f489ef735cc31a4f73859615140ef4f6780a23582322c5f90c893d5614885e90bca07ea605c35f052217547db8c0b0e8e391c4fe4ead88b23a5e26683c108e938d62608fc09c6732d47484d7782b2054c0124d4d899a331a047c08f00ce0a0269fc4cd1a7d31a61ca8fce989700240624c3b9ee2405c49a49c5801601ea2c4c0910b111af63878031002602ba35dc94300da299a047c32b011d0b86268836b1d590b7e23084b685bb0b740bc426386a20e7a047c067011e0a120d3cf5106d613446f781d31aee098a047c65118960dac03381a70caa0e2458e8cdd0b662e1c110835f0702164c2d286e318d2025c71a808f1d2d098e7cb8f3084bf0e3480e425d89a233ca08dc5eb099e046a11ec5451c660b2a0d3cc4b06d6019c32a8c3b163a1af41af823d05220e1476e825d14ba2e2c2c984c10c721d1c3a78cb90d6a069c7fa85d5200d097611e835f04421af412e8a550b261694260825f0e8e18e211ecc4b138a088435e836b06be098c52e82df0b261abc3a3823d0c72025c2608f671715098e1af82210b2616941708d4d0e8e098c31c86bb09461d7473d4f498e8e3e9a12ec0b704b9391e26f8383197232d47234545859615141674f19871a0be201dc36b022e0b4401d819a9d3b01840b3463b85223d5211bc6b1046e1aaa12fc6bd196a1adc170863f04be27142f78fba8237046c66341a786be02dc11081ab034e128c0958593146e18ec0f28e9d0e8d30ee61d8ab28a830b342a08f6e9e2b3e541a54ea7806604826a6c5930d5e1ca46a642e187021adc1704c4b989627c20f8c377073d07be0f881ef1d05312e7538c4b19b908de1459007046d312e110809d18953a9e0338ff69d37337c1cf4e1b99be335a6fdc389036d364626684369ab71a2406481789a9b1c4406685be85bf32e416f8f8116cd33760338ae298973d0c34586b50e2130ee57887ed143509765928f8103ca0972605cfd71e852fae7d68ace8e0b1a3c38240d3813a034a35ec37f0702297212ec6bd04b92f9e34586b5047516be2d78b9f185608446224bdd8cee036233ac67501b12e762618b9c97b70d4c80046098c122dba5ebc4c306a62e7607981969737082c6154b29829a3a12592c4df07060a4417c8a370bde04ac7d040c18966028404a406780ce03045b74b1386c233822e9c45f0c0a17942e94a758cba196a060c3a5018129061c184df1e2a3a42060c06716de09fc0604a3785220bda4b7c09720451c163a9863a8d7306d402c81b68d2b01ec387803303351a063a38cb51c9d154625881b48637359c0d842eb81ba0ad6029816083ff00c403e40c183fe0304033832b06422a3c58981e51a623a5402f81b1148202dc15a8680818307fc19082eb03fe019c1958b1316a2079c196896900da2e7418d8a41018202dc5ed431ba04e37ec029800b001a40a40b340c180a20304005870485eb133c7a442eb83fe019c1958a8e83ff0bac0ff82f505220da47fe831b05f615ac303806b0456356a18dc29106d2017c6a68551202a0c6a2a8c29106d20c6c1b4818117350c6e70d8d8285eb0a4453a82f51ffe281c1bf81e506d20d2c10f825d0d72173429589a485eb0a447608aa306362a9c27581b5036e0bd438e8f6a86370da426d8e7b0a561d642e689a483ff0bac0f28e9b1d2a) (ReplayFast.packedGroup 6 0x317c62b83ed18a51c0e20785390e0542be2dd8c62a15b0d8433c8ee6a157100c65650a986423522703c0531c0d429e5f68124a14b113439250a386ce066a15cc2b91c7542862d2813ea137112c05b909aa13f0dd426c8682a13b0d7c2c98d16a137136425e9040a133136468b50978da21c6a84ac0f31626424e6578f108a6313941c481b4877f14cc1df402d805a14c40de408180a600cc0405091884210f2847c05100f93e2e3098160985709246ff46c584923e2a104c6c5183a30ac1048b9ea11b33047734ff186aa3fc274fc37709b63a7c822508b81d611ea844c4d909ee07f47904c77896a12bc23a4c7389c2398a5d9cc7317662ee41038bb698e731dc109820d18e531de63b820918f53c2626b8f088d3f133423a43bf8d3e0efa5a8c01516a1421e097837b047d42162638cc68df3131427886f919ad420e005800900f23e9a6cbcb131b2e06a2840ce531b2e3c3283fc28d1f2541f61818632a0f70e442758dd5036a05047d5507986aa164c7388262a0ef157c1ed5075897e2282743ce7f0bbe3a1a834c359032d07761c08f0a83b7076c0ee80090a16080a7f7c6dd07413d661908fee9d4b133c7524f458bd63d12734c1031cd108be1178f589dbb0dac76e4ecb86b23b2a68bc4bd1a2d39ce1a9906895230dc473943e389ae0f8c27a4a8395222a0c60d8a02a0e70ddc1b9837116150fce5de83f3178541c61af8636a0df0d740cc506d82a236920ecc1d90a9141ae26b84d91411402e196900aa0d336bc0cc4c79820231e2833c4d709b2135452d503f816e40fa832c4d709b222ea831c4d91a8d41861ba8f0ca0bf017c6504d4186ea35027f4c0b71fd11a4634884f6a0bb391c3a3505b896a12bc23c4f099e1213da82cc345067e0b3282bc4d706ee1a0a82ac4f920a7048c1d0505181c20482827c00d052604247b9504d80de05f2825c3f7192541260558f6d0875411e1a98198a08b0d540f84c7988c231e27e3c5370a760b327bfc539079d3df61bb8e9a9edb010c7bf4f0b89ae3c2a708c36b1ba60b3c16681c51f8d377e268843699030d5476a4c7985263842637c375073d2e6e5cd8c1c87c33dac1ca83e103692f2e1b48f7c971f05140c54b8d992e32741f88bc08c2f0e3c30b8fca81972e3c06580cd019e2e325dac057006a01fa348c69103512e3e5f18bcb01a22e3a11fc4d9047e06a215fc2bf1ed92ec61488dde842f31e45d8820b042e2ed25d8cbb1042231ba63ccc79178608246404f7f86d200f40208f7e946f016402d8a3699bf337c1d0504380b201440c64e9b86aa3a6c8094e73861a39ca820c4f70d2206aa81fc37f1dad0cd626c83750669230618b830d118140f636884f8a07719ac1d04f7580263dd25f5c0150012049a2f1c5e317d53e9e68f8190829b05340fc82fc9b033604724819a96c73e9c5b14f2f899e3cba81cc05902c53f4e053810b03350bc61788fd29727177c07d8b92938b01444e280c29897002c6254fa997da3ea281bc03500f540d61038c20a067072c010801702c60c02818c417089d3f4e07185cf8b9e0a72345cfd30d151c5e268810b0e2d40be6688e4ea05b0d541828e7f19be1d2272dc5eb1cb50ba609d82e8a053053c028818ea04f00c40c34ff386da3fca811ce7f16fd3dc67b8829c9e4b133c1b680a71e4934ae02f8d2a8c8b0df43224f8187023e024fac0f113e93f661838fd8a03b13a433750179c623a346c081e31c9208da80acf0504da3af238bc0a9033907d60df871703e940261aa8638a00f181422f84989f7b12cc7de4635998218d4150c6b10d560a8411c500586263e1c7294fa79f4e25d2767c28d06e23f5476782e6a003153425a8fdc9c07024c7ee4ce19c0633827eec4cd087e3f7421e4fff803600540624ffb8c1619ba7fac06503111936306864c9fbb0f042274fdb8ba2118414e480d870620327e5c29905f13e561bb8f949da30a341828ed08a43146c29085ac9f83177c26080f5055d191626d86449ecb338466b80eb1ec927d607a89f49a07367c6818e7e9f770c4c6d78e529f5f3ba46674f9d970e169458e4f9382660ba27c7c29705f53da665c8cb50d763a440588f689ee3341413e4f698b3609f27b2c5d5198d3ba61b08ee88b1309d4142427984f21622174c37d0bf20ba47274f5781da03dc3304f4f8a76078222dc2990bc6116a19cc2671b7d099601a81e084c3099419c82609e93184c0a88da707ba127a78ec5b90c713ba63438cc119c20aa466b45e78bce178c5e24e3581d6331a701c2ab19ad367e1ac84c301f6065a69bc033023d33761bd8f4e988b050414e4be7813a2f9c7a14c3b8d0e065a606c0431c050ab634486c10559302e02880c497db003400a807a97d7179c2934705898a0d843828f0297372e6c6224bd587720ecc23a4bc58b523da25a8c00902412c965f680cb97aa032c5e049e9985e3dca400c2cf007e0b323dcc01f002202ba394c4df070606a235dc3831dd100ee35d832b007518461c889e8846f133421f84b508f9023e2248b78807700ec35d406786d608f201dc08f046e0e441b18729052200ec6cf8dd48077019c0478363046e0e4439482911b2a3e5c3dc8d39146e0be40a9861f0c223dbc01d85ad0a22144c7d58f928f730d8c047823707221ca41488ff519ba019c6ca8fdb1f2e1ee47e58fc100da164c79e8bab0f76)))) (q (q (ReplayFast.packedGroup 6 0x2a523eac171129e248c09d89548f7b2e142d28b1a8f770c4c42247b992ba32ec7c047a188961a0a11dc1cf04751dbe0068d8e8b9317247e546178022185c5e2476b863e385a1cdc34f073515c62b8907c8e37112c82a451f8bde0f4a28cc6db0a231b441da443986ee135c25e887a877316941f14123897e3c5c0918230876f03cc5fb43b5889613e21d9cddb0e1109761a78313073909561aa8d7e802309543b584ef00221952118c3530e350046429852b002100661c2801883fb0c746a2416189ae39ea011c3812141004621c80110ca62194011876b0f79008e329886500221e843dc84431e25007e1ae8b9c80330c7470f4011803e0e1c3dc865307720ed4432876b04ba13441b384430a22008c00c8011033e049419581df00f607f43ea8d830c5618943dd816083fb00641dc8011003e0ed4011836709a2067c092832b00f614440ef83b70766147c2cc843f012e097432988650ed61ee4221851909d208c4101816703fa2ecc6e7876f0ef702c475742318c760ce430f8342803f0ee41da825d09a20d9c28f80230032004400f8231018a067c092877b09d2373c31d81668ef7007c00c80c50ef62f92276c3831e190ed62678bd500320ee4008807b0f72194c1da83b3206105861da80230032058424f84ec83fb21e43f987e70fb61f9472784bb03f91f563ea906b213921e626b84d510f11d5626b87548f733d1c12e87b89e8f147c28883b7076612ac2cc84369e27135c84e4ec589e21c24404ccc121651f2e33286388ef71f2c40480b70ef538161be813e9b0f0dd41314d0786e60e7a667c38307c51ee628f851107661ee42cc843a97530dd41a9839e8ed7214c3b584eb04b921ee1aa8128908b418465d8ed4907312f4843476b90721dac422483988961dea3dfc4bf06a6427a3b5c76b0f3b12f41aa909e8ed71dac225879d1072427429587be8f3b10e43ce487386e224c2422c651108921be098823e90b7048c1ce483989b21f2a412ccaf1d952086266847c8fef0dfc84047bb8a32144400c80110522351470282cc8f6f0e340a48e1e866f17ac7a342af855e1d4c19b8cce8f4b0d8c3d247b5872a3ae23d8c291071e3c4a3d3c3eb175119e61ad86791cfd1aa635481968f4b0a4418e82ce8f070a4418e838505ed1da665784f88e0b0e041f14523889613da1dcc705108a0ee412ac25510c90ee632884bd0f060d6c1dc852309ae10e43b484f70e12330473f86370f6a175485d476988961da2291c4390f790ee628880110f060a7c0f0832f0a460ecc1dc8ea50bda1e7e6328c43054e308a3c1c7830872147c28883b7076642e43cf84430f623b146ef479f88721ec46f7852b213a1fda382c70506aa09541db83b30f3e209425e843910b61e9441084d509ea1c2466086390b1a164c3fb84d1015a10fa3cfc7bb06aa10e43db879f06223f541ce8ed50f4e0ddc3ce8fcd0f7920d63848cc11cfd1eee1aa87050f6e1eec25e885b07660ee475287d10fce1f9426a87ef8cca39fa3e8c31107411eee12a88250fde0c447ea839d1daa20e41bb87d11f9a21ea3dbc70504aa0ecc1dc86d51982214c3db88251d4a39fc43947b790a61b6c36886d519821c1442d83b9097a404c2ea8d8709ea13544378e7f10411c1642d843904aa20d43dd87b7097a135438286db0da213d2382c83508721e7c1aa870506163f5241ac32d1ee620d42ea80111a0e14440ef810d1fe53dce14f878384aa1e0a41ac85b06aa12f480987510ea61b4436e87051faa0c2c3f3881189aa13d2382c32d106a41141aa839708721c143de8fcd18de1e72382c2910a32144400c801106d604347b982cb1c0a33947ac870510213d661c78f58906b216c21c82550a22004441c87a7106a12f408684d509ea1c2466090130baa341c7f981de90b7216c1cb82550ca942c60958ca683fb07f42784c15890a3052762c52b0b3138b6270849899e7138424d4c6d871238b2635c3911d7121ae255819e90c3139c25b43bf805e0efa42dc4e710b51dbe2c9876e8d2313641bd869090a710e43d842558872095426587b084ab33cc21c88531d8a315c28f85190a220ed41d985011ac6104c2d684e10c4a42f412a8c6d10d621842dc85a518d63a7c404859904fe211212ac3b50766105428f85110f6221842428c63182616e471f8c61033a09540cf4bd58c562f52429c85319e60ed485b90b0a17f13fc25b44398766313c21c90b7217a0fa462f50bd876a314a85bc3e50a3214442bd509b8382070c355484f86fe426a382c95d109d10e638288650872214a771c391036936461b18291063a173242dc3b507723b8a382c705098a42f46c883b30e121a1c66090b716263c0c66b8ee701d6025c2ea858d046e216a85ec4f72173134c85c50bb899a2f5285cc3b50772135426b88611dc621aa679c4fd09fe33ca21cc44d08711c1638288528d131a24379846a8e370ddc1ce4439899210e2382c4430e3610e426487831a061c1443947838f0600ec412471b88860ecc85c871b0e121a1c6608f031dce025c2c6843aa173134c1dc83b52172126422183b30c4a104a85cc4d510c142de3438cc11626119c66b50b58baa03ac7f24ec589c633ca6c8c3b3189d10e61db83b31d8a10e42c68837812e20dc7734705876e0ecc1dc84cd08ea364421c85d50b1a025c38250b386be164c25e8638a163) (q (ReplayFast.packedGroup 6 0x14942f68021001e049c00b87ad038e071441188710bbe03ec5ff8c010fd60c441058c050c62302200bc7ad003a005c1cb834d038a193c3b982d306e23abc180883a803b007400b87ad0c5a193c1cb834d06420722160c5d50f0d07262628303039207143c282c110761e8c1b888030c9639cc1b4858d17b10b0618183770efe08c43e0836905821b548428cc119d21ff23c2c4c50f1e1e6c1b8877f06d21e123d1ccdf19d1007600b87ad072e0d3419687a31d720cfc00e47a3838e005c1cb834d065a390c3d68397069a193c3d182d3838a1dcc16947f186ea41e23c5cf6b04ea10ca3c4c3530dba1a3c76a8b130f1203c43e140178c9e005a3c2d0790f15005e00b886685a7131483c82d30039005e3d6801706060e5c1a681c50ee71dcc2ea82d101d62c4c34386d520891dce2628f7c803b072c0e282cd216a0b2a00bc01d002d0b4e1b48802824303ac61d401d872e0d341968c42802f0e5c1a687ad0a36003c292801d002e1874190812106d20b4c4018bcf013a1e12169c397069a1eb40e2837706a613144224017872e0d3400b87ad0ee60da41cb834d0efe1e6c16988768eff0ddc3ff42d390761fc409982d302ee01b43c242d38396071407580f305a617ac43a4773872e0d3400b87ad0efe20cc1bb8353098a0e743698cb51c9e1fe43248772906720ec401878505d70dc41758f428fff0d4c0e581c5098a1f1c7cd85828eff0e5c1a680170f5a20cc3ff84c506e219243bf48458f8e39742c14017838e0c8400b82fc903b13246b1407d80fa2f02406c28d1f811f4e26c8bde8f9f12f480947c79c360e723e0c3531b5e2f5a3d1c37506e21f1a3c3c0eb2109065604e81948ee31dc43c387988ee31e8c3b8881c8f7312f483847b389b23fa23cac00f0042061408f47878f1a03ec3c3477181e21eca00bc1c7002e00840e581631e32059a1a6c34d0cf21f7a1a6c34d0a4313242728d26869b2104290864f0f2a146c007801700423abc3b884c91b16113469187c1024a1f3c0cf834d108a0e7a3b8c7b90ee11f3e0108521001e047c3e9880d108e1f3c40e480d8f462fda3e9c5211ce21e62290c5210fbe113433cc51b0a26071c0078017038a01fc2bd82168a43193c32985210fbe13246b18d6b1d5e206418886790f5a203442b45218fbe194c327884106a63b2441383111a060e8443a86d30daa131c2998cb91ada0a1c6b188770a4233743e94ec98ca621041a98377073e1b543438cc11e063b9c6b680970b1a397e2648e5e9adb1f7c34381c7038a2c4c0758d6d032218c410b4d6d801e005c226807e905b1a1c6608ee919c23072290c1c70392005c00e8521018609f41c5882c9ad7194c42047d786161f5a422c6d51982215c73f8818901b071c0e48017003a0e8c692833f050a030c6b6480b8b020892402c4c708b23bcc66347cf8f660adc43a47c189c2005c0108e631f1633223dcc16d0042005c0b181c7069e0c4c757839d0da632e465a87c10f9e21dc74886bb101a3c842cd80b1106617bc3a1877f0f72202a3e0ceaf069e0c4c1ce86d3196a05b40e387bb0fa641fc26d90210f8e3a043e085ef071640ca3b8c16d0042005c0b181c703961dc440b87c3103e209c1aa88450f72306c4028813060635aa757c37506ee1f4a180c1c703960e340ae861306013a1e26085df1ef939c63c68d030f0d1e8e07980f50f4539466298c67090a304a721c1511b4d38de1ac8fba9c23139c7fd4121801e00840e581c5059a0b2c2f581209adb148413e4bcf815e2f3a39ec6d309461cf2690c87b1ba933b62228902987b113c205843e981f112c4454bf381ae19ec27b4905807624125e6cee503511f56148831f059d1c7e26086be8e070dd47e18fe88dcb0e446b6467d86ea0d4c6594663888e13e2298c3670996390c298819e8c3313546c7401b8036005469046158c32185402545318a620044796464b86aa39c41cf464986a602747e2906e8c2f135c25d87ee8b070d4c35482308a671a1c6608f64877b11e476c8474856f0ddc14dc34f098a3eea122c68719822c4c6768636837b156c2c185ad0ab614d42c187031db6094412782450c9618c4315867d08120f94778871f0ca219241a58cfb050e012c30b8275056e0a6c2e8900718460ef425784cd012a06f21dec3e508ea12dc21181bd9bea3ea41198dd50a5602145e687d50a660ef437286630f3e06f23eacbf3181e30f415287d49beb01e403b80248023023401c801083f7145419082910a2e142c0fd4de785a237fc11b4ddb9f0e3aa26e9c05d1a5d36f62c18565009536ee1aa8c6e9b1f12ec27a4d7f8e8e1d4465c868d035603f658980fd1e0535de22984d5091133262708dbc802300446644d5f802241ea6aac011210534860088e10979700445e54d1f8022374a5eac0111f4d178e00885e2978b00446bb4bb3802236ea54ac0111ea925560088bc48bcf00442f341a78022069a4a7c0111ca121ee0088faa856f004415b487980223e8a301c0111bcd154e008860283f700440fd452780223cca17fc0111d91084e0088d1e83ef004469040758022357a025c0110a4d00960088024804f154c025852d0426009c43c81f705fe01d41848df51c6d0bfe29682fe90f3154c29682131aa91f2e25e84d70f952196229885389823a1a3f9c3051fa91f9e725849a8fcb0c3440647db8ac2) (ReplayFast.packedGroup 6 0x205626f87c885ab3aec0a5866f08b20b523ecc6dd046114866c482d58936183c16a40cf8a42033a3d5c3c71d8d1df61d583b10d13130c079868917ad1bce2fc8c668dd70cb4806425f8522097a067c0cf0f91186e148831f0c3519e61e088530baa3e7c63b858d106e2f82244c5d50c7216347cf40cf8c9e122432980cf0c9e1bcc3d788430dd60ebc1d8871f10b2210c1aa877d026219e442f477d86ea2f3418b83130ef91bae1ba86930daa06a4640817307560eb43754679889a19e23becf450fb11bce1d883af098a0d8436786bf0d0a1b4c3a3869316262e74729863717be03ac2ea86f30efa04c40b88ed510924214425477d8e5206a41ba884c8de703ac379872910521e9441e46f387560eb40b786eb989e314c2018ba68a37194442144878992349a234c7592021033e3cb80cf0a36121c3d78ea110b211a426f867e88d313041d583b1075e1bac40d86f308d1121e243885e8a3712a41ba84c50a3519fe32788688a370eac1d68c53189e10041ff8c5f18ae16f432544a98ca6210a244c4df10d1121e1d583ad18a6313c1ff8d8c81a30ec41d7851b0951033e3cb80cf09ba0ec41d683af09521bac36686dd0de6199c3a88489090e04ac09d85ef07560ec4329867f031e062c54a80eb0c6611ac2ea8cd720260344424467f86060cb4193881510560d6c76a40cf834a130406740d19af20f0432984b11d4a1eaa067c3ab075a314c62783ff0806315c5d380cf07821df2067c0d1019e2f4433f8be4952b01e41d583ad081e37cc64844698bbe11a253ac4e31a4d27f6036831502fd25be1b18d588cf713e433d8ec292ab2e2c4fe8d0316951f5e3eb898488e310942388d42929f0d8468b4853899a3f9466b80eb0ea225bc67e44a79cfe214c3a884a70da2363a482c3551ebe404a43dc2071ab921de26b84d914ad1da63b48f1e90eb241459d48718aba319a436c03f1e9d21ae113827c904f0d1467f400f801e209a40fc00f103d0046007801090cf003c6fa485b801e36f230ac00f0c29215e0078d2083f7003c0fd4531801e14c2423c00f1abd21160078d549083003c5ea45e3801e178a41dc00f17891f7e0078bb28f0f003c3c347dd801e25522f3c00f0bcd069e00781a68f1b003c3c647ad801e21ea2a9c00f0aa5149e007852685ff003c17f4213801e084a0fbc00f03ed012e007804a804b003c01247a9895606d23cac60b1ed51d8e1c08cca8cf3132c6c5452597be32ec652451b8dba4112289c37120f10e7626b81c68487164c662423587021d8a0e5c381097a1d8a0e3c44b213907161b48bb0802f1e6c165400f90762114007839d0ca9003e42288411076215c1c980170fba19e43d4851b0a2614940e58cfb04862f2c127800f1a06211c26683c1087e39dc68e90b518ed005e42b83931082211441d801719f50076225879c802f005c3d68355038a093c1268369001e00743ef8fdd038e19e418884b51f320e843ca823490af20ec14348458a562106144883b874e0e9467d4833997232d43948e751e4120c60b98ba6904f178c40f482386aa1f9240fc4cf03ee331a40cc57300e20ff2179c2f305de0d2a40bc1c5004a08b403a8e1300d502ee02780870175204e43581b49007151c16147ff80a237c217dc03700ae100c03f42998c0e0a6417d47fd896612c45f0900f1f311fe622c8ed28fd7003400481668fc70d7c66f86388e7b0dd4131873d20f11f5e73f898e8f9b424c76547c386aa3f0a3dfc6d3073d1e1e19087868f770d3c3dd47b1861241fa3d1c3271c851e6e0198e068037003400d41fd870a07f23ccc3210f6100b6155802c84cb14ec132478f8b2a3d8a150c357054107be0df81ee81cb1ae4072478d9bde253a3c4c35919c11e1e1c58a9487c313ac1f04785865a396a3bfd00b1bfe0cda3b9c85b09e91dc61c9834a8ecb0a341744649897e19223b1c44b2141153e22587be873b005c420434d83061272180c3271e91071e0e381c505f3085c169c6310411003e0078816841717742ec850880930da4165402186c20c2c1ce400f803a119400b87ad038e072c411834d001e1c1c3848713197232d43438cc10dba32a43e780eb0baa0c0440f84d500421e3483087c3071a0124413860d05f206ee18183a08093071c0e58e81046217bc18182f8804313543b181bb02da0b4c3e183750356329c027813701f9003e1a68465001e01242ea8fe50a9e1f3a007c1c7001e008408f83271c86082a024c34d00921a1465c820b06030c0422c8cc70c261f0c25590b1093901261a6846506a632a4024854f8ec6071c0dd87471972153c0b6832705a6390c3e1881f06ea13640d58ca7009e04dc6bf454f8e8e32e43a9878d1e22207c18087c30f1205c4653434d90261f5c1a640498092082a1a6c3531faa1b5436d86d1099a14cc105cf11103d01262668f64803b1eb400e88190042003c0938d030092082a169c1c703960c9c782420b897e1dc43cc8ca91c6e1a1c1ba83710e121f344188f11060221b2024cd030092082c3f14235905a1b52105c31117e20c440e28c1d06220aac66f87ce8093340c3b284bf06a6071c0dd81c5060618c419387e310620dc47ea828d215a1f1c73986d30daa1b64365852f0bb21a1c66086a7046a02242c08ca919c200a407681c91d9e3b4410d8c710092153c74141c983ce07ac53a401d8a26))) (q (q (ReplayFast.packedGroup 6 0x196e067865a800f033c0034661819e198232bc0cf0cad001606780048ddb033c37646fb819e1bea284c0cf0a111bbe06786ee8e2b033c38a465f819e197a482c0cf1b0921a6114883a90c72e1480d8b5690bf0dec097885981e6365a429c4c914e921466558f02909321245b6484d86be339a424c6530121210e05b8b1a907b104c2b48db8906f1314729409181222e0a150ccc1054234f2412d0571709024648480910a2342cc288875081232094048482f86262d22412c52b15c11e4618b8aa4873b1eb47eb4091812225ca09fc7090e263ba47f74091827e12f448487910caa13ac1ca8d930d7202444f78b6d073a0cf48028b3e867b3f9c6728166812304fc3c8865513de2db4048839d121107166728b3e812337546c9839509d612f47bb80911eea071458d8b3f06e638da09fcb830ca204fa10ec39d13dd04fe4b98909027e0874295813f1212087425e8b8509ae0cf4036844b09ee1b8c386809717b90cf60e38a64843b09fc10e89b315de112c26b833d0ed2253c3848ae70b1a1a1c6608ecb1e062c4c66b8ac1012e03ac2ea832b1bcd1a2e37181d31aca028c41d867e827f194409f4615812e3f721cecf3d15c1096e2218678827f25cc484813f04b614ac22584bd073a27ec5a4882506790e7626b84f70e121a1c01189c31d962be212dc909097a096c1ce8b8484b7112c12d421d838e135c79e89fa827f112c25e813f043a14ac12d421d8c2a42ca09fc32b06c612f44f7813f067a1c1c384870d196a1a1c66085cd0d4e3c0c5898ee70522025c075858d1e7207343458b2714e62c1c0368e05061e16dc10e468b82c22a945b2830f03ce01b410d433d897a13dc26b8b84827f0cac1b1813e84b72bbc0118ab0827f0d8425e868b09ae3ac427b8ab114ca1c2438686d1070201b42e68677027e035c145825b06791a2e5778aa51e86027434547919706242425e8a4d09b21e441ba87c986aa1e823cbc30d1ef11e463c88b6c8913122431b479197061e5c3c8827f09b224240e38ae08f2324243cb865120ce09fc3c84797921219443cb47af852217323cbc7af0f9220f429587968f9328940e58a5a8f5f419c417883d106e12f43f689c30896422427b85ef0e0e1c2465c86870e521f24729812b0f5d20be4c88a5b098a20ba41ec84f164d20de3f6894a905f08d451247c99f02406c58347af80322be23cbc4d70f22071c3f68ab08f23071c50c477d852240523b6ce951a62017c6e747379fae00920fec01920be07f2399c3910dca06d40a087ac8c7f0cb47f64615a07a1d42283c377196639ea282c2ef0a07038c1d844a986e61a0a1d8c05f02cd0ebe1b09056875b1a1c0678361098a2c4c0cc80db005238621d5c6930eb23c8439485ef02560062034c56900d1057630a863e819f1db4434815d10b20eac3be879709521ed406743ab907a210a0aec3ab0a0612a40678e1102ba20f44218ca5105d033e06783ad097e0ec41d78ded0f5e0eb21d5c505075a1ebc0678361075a12fc1d883af0d9e0eac34287070e8e03ac78184f719ae18e404b8443106d141625487fb0f2d140e3e48797019e0eb436d86d11e22217c2828507075a033c36d86d11e221db4281879108ca1b5434384bf1ca6330466b85e10e661cdc2fe860b18cd1e463e486d50d0e20f40678361109a21245ce8790909b21643e4877d0f2d1f2636984a9072a033c1d684bf07620ebc36784d51d72217a254c4a90f9120f6328883c895312a41d6484b8256384241ec76d10d120de2ea858d1cdd20ae2f58eac903f17ac3d240699a3201a402e84329037183c302804a8efb1df406743ab819e0ec41d783aa902b17543ea480786a604ec26e8bcc8ff7052c7084011871213a40088c6c8fc713a417f81b88fc3028c05480248f570e8c19f8eb883ef133c0ad82ff03ee1eaa2e0c5930fc50b8e1718498855f0d5425e82af0f9d15c6384870d0e26330433486dd202617041d085d50ae11ebe26a885e8f170d541bb84d70f0312f43d04775860a24123b1c2210ec5033e067876d875a12f426b83b1075e37b23b3c2a5188518fe17f901c802300440da451b9f9e1b8a067c7af0c7e21a428d80cf0f16218c25487810f9214ac3da8ec10eda1d9c3ba859315211e2e1d6885f0c161f843c5851912ba201a3c5c355089613e438986dd073e0dc4417815d0f151f8625487c88f53056c2b285e30846207a3bcc46102aa04146e544a989b212a2358c10f07461c5c7498341014639a43ef8025067e3ecc0d8467f87221eb40d8463f875a1354254c3b1075e12f46f643fb83ee368a1f0c3890f5237421d6c0cf10c50eae58984c51bb1033e06784a885c7375471c83e0858333043438b130582335a16ac4e10cdd03461098025079611da067c779019e1ac4068867f0c7a21443cb806f05aa0b8c417830d207602c437288070b6616940418bac85c7139406783ad1d820e3435c8d2f18a50b56067885100de1ac43e482d5102a361c3d7852b0ff50b561d583ad0db21ba41fd85730fc10346068864f10d2139435180cf06ee20bc1aa839f0da632d435b8e4f10be3ae40a58ebb05aa0e4461680b110b2201c81685a5103618fc130832d05b60b8c60b481597521f22358c44910a103463278869102a034482284c509821b543d788590d6214ac7a88e930ff6206c04b859304761f82414c0611a45) (ReplayFast.packedGroup 6 0x23bc4508d03120d0ffe2b883ff102614ac5ad89de8ae314ac1ff857116d6340c4ef457196660ffe22588130a5615c41ff88850a9e340c5258b5b9d5a42d47d04885931a13641a7877586ea1e021ffc5711026221425f83ff09ae0ddc3e443ff897e0ffc22c8ed317421dd45ad4ba188b23b4c3fd900512be1dd675685d50ee921461b88e3687ff0ffc6818b8087ff12fc3058dd51ed602c42cd834f1a0621448028cc5012e25c42c6814b1b12127c7558b071cee0ffc21e48858ae2204c29584bd069e2e8444289f2974313a43058f6b174227b422c8ead099a126454a85e707aa16c25d0c5df01ea1dd448d8b8b9f9a27522b8c52b139e12fc2a78a2b0ae213e2442c4d706ee1e822b8c4ef0caa182c7b5859b0ae1204e5b288fd16ca33b42958b65171641d426c84f70e0e32e465387130dba1c24343888510262282442c12b11360d4c6548ed501d60c0c0b8818b11092e2e2958b6511de228483a88b51a06241c22c8ed311ee0dc43f98e370db6222c36887fb09ee2e2626b890c970702dc5874b7d893a12640a78db685ff108c17f876ba03a183c3b54b7781f6160a5b6c44f18ad14860a584e90a4116de2db8c5a96cb13bc227844b18ad2d2e38487130dba204a487cb4b121d0b8e30582e296af227c6cf88ea9697229468188f28f4f2d2c5ab83e90f4d2d5e62a83f717452d2e6268c5107e22e825a4c60b0ca92d1e01b804103112cfe2b78ae085ef0bdc052802491e33bec451888d01e223c259dc4d911691dc6113877096630db40cf4b2789b2410258dc0b71631080e14e851704051e8e83686990f45097e190825e960f12b470a4af986923cda570c5970b2a012a17bc2f70049149673385249583187c31382ce92b3129c4b1830512b12ac62238b7a954b39fc4bd45498a92206a551c5770af2012a54cc45f0939129e1868313166103d607a84a6952b3b343c7476b88b2178c40d83c90d3d0bde03a874a852f0a5c17b415182a21daa3f9c34f0fe529360a78a4c8be717cc37d4347868e1ae403a4a9189d20e440db81b502aa1eb253ac1e705c929ce22c84cd1cd929962d9878e949b05140124a35828a03fc0c54a2580ea0d2a4fdc02510ce3a8a406c3091019049600a8009024927e601990a693b311341e084148c930ddc32449c388663f5c41d48638642385a336c4d90cda1eca42ec67d1e41204e1aa8ee91da91f6638487131dd21f62060c391044e0db43c687e50cfe1eb43ef80c1036d1f960a080ff102503667fa80d88f230d640cc471180a605aa150c037032106e62c68e7681ab06e432980d503720a1c3278b6d06aa242415084c50e2228943258e9b073e14bc36986d50d0e3c0c58987910132026c2bf8a25073e1b4c3c88cb9170a32d452685a10d761ca4790885d016a036c39ec5c5105d1c46264835509ca0e4472b81b71ac6121c4ec80b108860e7c36c867701ae2ddc0388a9885431c444f78ea10a561c5c5128355170a29341cf8b3f15c21b4c36a85930e7a33041508d3d02561f9410f85d5021e0e8c79f8189067e37247b4471189ca0e440db81b5017a1f7c38b89ee83731c441cb81b8904b044c0c5471197061c445b68909097a0d54225909f14991ef633f84b101fe371a388c71116da242425e835508962092388c0d516da1c441b88fcd16ad1e361b68fd28e2324241aa8519073d0b9e0f782e6867735cc388421d8fc21b8a0dcc1b916da0354484821d00762d1c13f8aed1e7a164c4fc8f2b06ce2e242ef8aa31b02073c614833b184d087606a890904fe1e343de821c8d5b1ab437d48438e523a442e28555016a036c417c65f0df51ef613f8f2b0ca237bc833844b097a13dc3848cc121662b9c73f8ac08f1b242406a827f043a134437187171ba2028c07f87df0cfd197604b80eb0baa4002300c4d9149906e60dc8b6c8a4b303421f451d8cba1bb21fdc843149907162c68fdc837319442d987bd18c5039628b851d0b623daa06ac97301ca212404880d50c9e2b844848a2504c61b4c3c886d50d0e3d0c4f78b85198232d452685930fca16742d0886309be1494790885d1a7a3b742e28b3f0c02177437e40d5812203944e188491212193c57080d5038a1b543438f4313dd0356272878d0dbe1b9405880bd03721b6433b86d51982035404b83fb0fcb164c5be84c12011035606a84431b8106e61d09045105d039642489c3037203923c8ccb5170a3a4452641b98a5606e44f741c5874241143c841b9898a40140e240e581222124327852b06aa06e42cd80e50fca27ec6528a3516ca19f474840e5909202444e1864f13b20d541cf86d50d0e0e4429589ef17ae27641aa839f0daa330466b85d50d0e2c4c07584e509922df482d80e483732124048864f13b20d540dc839f13f7218c36947e593f61f944c841b98122212432781b913b30ddc1b88b64837302444e188490a56089c1aa81b9073d0ec629785e10e6a1bba0dcc6d519821a1c1c884e513de3c0c5eb8b1319ae3b9c07585d5012e2df42c682370796153422e87ad03720ec413e48639972218c52642b98726089c7f980ad06da0ae412b850f1f06396215cc36d015a3fcc1a582b904ad1f963f289d8944b0ddc1ba8a5a8dfb1bf437749c39092033e1cb82868177033c05d420b819e082a0e4c0cf039103f606780fc83eb033c0fa494b819e3d5a0f7c0cf03dd)) (q (ReplayFast.packedGroup 6 0x55c3c38545022e0094166822d058d05c61a984bf09b20dd427a877302e208fa57cc37506a21e5a0bec06d061e05f23c1c4d9038d114622886ce8c1f0d441a788cc84ef183c13b878294cb135c5b84a2595962f5c4d549f994223cec4ff496f86ee098a45ecd8f116d21561c58d58905b0dc4131481985be0092403c097214520160f38c828767135c528417182e20eca205c40b12191fa61bd88068f8f112440c473f89c22012363c44b19d90b1e163902a8cdb0da457c460f870a25ba177c2ef1a55165e1ba88548a67005c06a41fb871607ea279c361105907260e081c887bb0d8429943d586a61f1a1e3c375179900861b88020874b08543634301897e13ca12fc37306ee239a06fc30d01bd0816095879883c3136451e4169897a41e20adc37304c5037e1a98fd480eb238c2d2890c80d712f427b404582b636da016c6270939005e016827f008a01ac01680171e52230c06384ef065e07845398b3f19da113c336873f04ca05a2022c06b005a005c79489f911862cec063832f14ca078429588e304be01142d782e300ee01e403a82f701be2e3a0b4c3a902d1011655185d3008907861808204808b243c73d8b491141005e035801708b2097c0f083dd040a184c76080451b4a126406383c709560f0423b841683c301ac0168651002e097c2d981e104830f542bb860e802f28940168365075209041ee82050c263b040228da50c66031c7dc82ef0b2e145c28583c50bda105c0ea8016848300b432885b300d612f445e8a2507521e3c29583a516da36c4636824105c610243128aa3093e3f2c3f4424180d600b41b2903704820f5c0298d7d093e21fc60788910bde42225b6c5af1546174c478808517e22fbc1068b90944b01ac12f48bd917a2324382c5a50e09173e2e78a2493f31944016460f8c1e15ba120c241205638ac75689f8835f06bc8264b65816a02cc32f4b3f9f42044c08189fb00260bda537c4ab1a9d1cfe61890351881165e1ee8205078e127a2bcce770d3d0256114809488ef00dc01984768a93014c02b8e628817294405b8b1e85c72e6c12bc257041e409212bcc25040e30d20f0cead0f1e178a0afce27093101ae016827f00d600b40af8051018e312c794807a82d33164620820f1861057e01683a5075201ac5b2852b0ca216cc0638c4b09d23ca476081b5040a1e3c0af80cb126616bc10485791546174c0f0415f9af60b8c61740cb82d22e9a035cb65005a0ea40358301040a032c03b807905ee05140c5854901be01d2065c06b060208140168c6d074a0ea432883650322165c2d78209048240ac436406b805a0ea45b283650196184c0af82571bee0f740228055006600d46d2863300d60bbc28b850b05961cfa12bc02d0ca231b41b28b650752032c0af85970b66184c1d28da71b7e3f2c029870f206e102c12b8b3f10f715dc570415f8196184c0168c6d074a0ea45b286510b66165c43d83dd008a36946c1841702ae057c02182f690f73f2c2d7878f1545206e6218ba7041a30ca065c02d18da194410280cb17da16cc15a85490496092481b8057103639dc24d84ab096610fa40dc49f0a8e1e3c40d4549805a194463685970b662d94205849f0c3e1894307860508963e44206878f15c21522205c409080e112c7c840cb840a00b463683a916ca194427785970b5e0824312824b0492032c20584051cee368424c84ab1879165e22585968e7f3e842f647398a1e145c2bd466d98822e941068c308b2f12f42cb866d14dd1a965fb8c6508ce313a2fec949016e24a22cbca09004628021ffc1f902be369a0ebcfdb069501d61b282411c5d01161ee85611f723692016c07511fa3bfc14383ff0ba636cc3ee81d70bd200b42bc8fb4805b0ffc1438db30ba61f742f481d70c160e4c7f3863d044e01d41b48233090213bc5b6844f1842165c8248f35014a09bc012804518ce317461885c50ab217f439c873f0d361a94016887b17ea36746204b6d888e2da25a4d0970ebd2a5626b8a1f9b1e32bc78f4885818e2f8c3aacb831479186e2098037083114661b48cee80eb01d477f42cf8522184c1c5832102a2387c1678801185d01d614383ff07263f9c27380750ba636cc30587dd0bd213bc28c832d1fc618cc5be844f0a7214d4256c4ad1e9514662f481d7044e0da42cb8257015609d417b818d1b5a3fb4181863107423d0436d8ced20790f1e0af815705ed0bfe44580731205097e2778ced16d9063622c849900c219ba03ac25f031a0ffc2f5845906d213bc539854d0e0204245a4865509ce384424c806100ea34a41798f5885c713a42f584590a9a133434f870108de2a5417f425f87fe063427782870caa0e4427484591baa3f9c3d682e3078e38220c6c61b09de063412f83ff0a321d5432a485586ee0dc451c47558a9e0d4c6d9826f073e3d641b88a328c37063412f854f06a60ffc28c8d07073e288c1bb8371089628a450f861b0ed224820c6c28704be0d4c25f83ff0eaa21541da87090e1a1a1c33b8bd70896063482b897690ab1e2c5c04755a03237522b8c44b0ea906361c88c79065a052c60887ad016204440c6806501ad097e1da87130dba1c1c65c83ff0a56097c40989bf131a15c465382910c260e2c190885490273c8c389425f87fe1c4c36e852b04be15c64ea8f0f13410ffe29583ff1142204c5ad852b07fe) (ReplayFast.packedGroup 6 0x1be45898f0315ee16342ea80eb012e3cfc11b8af307761f1c5354091868e01342b8894906c613bc16588e7097a0c7446580170a56024444c881108d61c243d788dc863b12f447390b306be1d1c3a88cb50d1a1b4418e8899032e20441b680eb17aa242218ec36300220c7406a8e4f11b90b2e2c2836308da14cc26a83b50e121c34385868719821ba406482cb143e1ebc5898f031dce335c07580970b1a175428484311e7e08dc2358b0107761f1c53642cb938e11ac16589ba88db11b41da87090d0e3afc55645858a560a0a2b8c651068d1426585817d14ed11b628889a688632c140be8a7087bb0f74384431d863a069a1b6c8e5152a239a1a3c04d019e2c3a0f9c1f304c1066e3c6836d0fca1a8c35c8c69068e173c0cd834b1ed636ac71d4281897e0a020b0c5d10539013602680cf0772058220ec1c713510f4e75a8abc87731944599431b9ad2049418d4161809a0a0c29984bd10221c1c65a81610896008c5a1416182c223ca1c0c4311b9d01360268651050d0d1647e8ad30503112c38c423d888a2da20f7cac7003e2d3a0dccf031dce025c0dc41e98a2224520eec4bd102204cc38387090dea33041e988a319d223520d0c4452139028647e81c715a50136067804d014207740d0890d03420e2479480d509aa0d8c25f828308b61db422581ef0b6607a45c041ef865a3c1c66a81b700ca2db20f4c4d5065a114c61981bf097e112c27b870919821a1c4a785cd1e062c4c66b871f0b1a163c2c88349052a026c04c80eb01de175c20e858b1fda012c2a581ef0a122a240f48660834308f422d876d03423ca406a84d5097e16cc2d281610ebe1b442788d51100a23da11ec1a102c21d646608ce911a5077602680cf16e2028447e81a1897e08d2050c0a11bde27cc6f78f2901aa22840b0875f0da2112c0d041a386520e2408a85eb1e0e335479f87010d7201fa0d0c4d500d502864ef810d1e6212ac1b5832d01423f441a2823c809b0ee406781a112ca06842b889df009a005c140404d81aa11ac26882e106d612f440881dd0e1217bc3788f51107e2d345b5838d0642161441d804d0146068c236404d870212f41f185a703ba17c42ea85db1cf203ac026457196e206860d08a37123615c40b08759198214ac85988828ae314ac49f85930ae128de1b184ef123e224425e844b17c628dc26a84f097c71c2466090b30c8b14ac4a241a186c606845f18f510022069c06a831d17ca01d447b8645120d2f962358b55097608d25f1c1a1039622820d0cbe306c606825f1c0d509aa27cc2958ae5038e243251bc01101210c761c4831d146e3ada44bd0b3112d06864f9801189a2374400881a097c3330425f8361143e18e42c98aea97bf330434383611e062c4c31c809701d616346f34bdd9c9e256a22bc6ef0dda115c20f8dec87732f741c084bf07712f764bb890d08960d8479e876915ca2e0429984d51e22345c37c87090e1a16342ea86870dd23c0c589809701d608dc1dd83c1153a1f1c5bd463b8bd618ea5ecd09515d505761e583c902b9153626b89f2845308a43a5445d8bd6042622e81090a991ede26b8ae48c0f0dc425f83530f41116e1b4832d071a0a443db8ffd0456149a053c60708b502860868e8f1e62029c05084ab0fbe06cc605818697ab17ac6a64bcf89aa0dc41aa84bd061a1dca2d5c4cd07b9003e2738db30c1616ac0c6800e81a3133406842b39cfe177c07d82b2979336642858d088c6b0d6c31a4bb9871e18341938bb782863e3a5c8c3750473131483c42118b1a352a0b5cf7b047103a61a080e8801b0034004816a841f08445c8820f04322eda5c8cc85041a2f22108cc8f1772084463d43f387e62f0237bc06102c50cce50d8333145919165c886f70c89047e004811e979b12140bd4bc5883e196a5c8c4db1721193658e81e7153514862908eba8667073c50342e985d20ccc1bb902e85cb0d4c5e24223871e1932033c29100cd044608081110049070e1b0828d01da176415485dd0d560b9411181ee838307040e186ca92e7136c4b941d583aa00925e5cc6712ee257e4af85f912e5245e4898311122d09161b08244978b367c1888dae976733447404bb18b662fa24b3c3050fd1254648c896701f6254242ec5a5129103f606d80fc8ee30db43b8484386aa131482286d50d0e066404c809b032e1b4c65a8cb906ee192c2c785911efa137c42e884319792eb63698dba974b04ac16a4ba3897a40225bec593216612966b9823a88d7135c1be85f908d6129478546e789ae1a14343868f196a1c243a98e911e3a13da235ce4f02662df2026c45310221c24378846b0e16032438386f503ba17bc2fa8e1f0df604ac3738d77009a05e25d0c2c7045a00923d7c3210f5d26661468998973704cc0988a30972304cc2fc8cf08c770da41c68321052239e440082cd04563ff416385270c7528260be8a0894eb13ac1ca8fc91ba926661bc8a74894f129c1d04869845a215240bc3130e350b2e16589988c7721a42c242cb871a0c841488ffd06d208ac2938e1f02a605640958d4500da05e407582cb03aa205c31d4a75861e29d20bec13302f92e3e38486871e052e0e7278b7d8bf239f25b6c0b117e52cfe65a8161137d2cee72789d490c70e0c437454589aa2e120abc37f10dd045e309838b06d60c840fd82910ba6218c1ff8d950096))))) (q (q (q (ReplayFast.packedGroup 6 0x88a0eec32105220e441b18d950f0e1e944008c2f04ee06c2013c027053e055c6c984eb0dbe0774328828883bb0e4400b833c83b317a42f2861f0cc1009e14f815709de0374144832b004d037613f8654804f0a7c0ab828906c6009c31580dd0c222fb471e8ea705a10376013862518ce18ac14f815707220a241b181d903ba06c405880bf04da069c06e41dd872209643f58f751c1e0a541a180bf00be018413e872d04123b7c2d6857d188631846298c651866155c29785c505b607d20ecc29f02ae0a242c58c6d016209b406ec81b03b1009e14f815707220a241b180270c222fb406e81b10cfe02c4136803500660b8c6be85da81bb0a247d480530f3631b481b80b104da0b8c2ed89a105020edc22588c4804f0a7c0ab83910576035401381b1016202fc13681a70b5e176c0ee844b0501009e15d829f02ae0e441448363004e03742a0834905261fac28187ad057b342c13e42bb853e055c144858b18da02c413685af03b317cc2ed40dd853e055c1c883630a7a365415e82bb0196360c499402785120d8c14f8157004e03743f58f7504820a5405f806103b10a560d386f0848313bc22786e683b307641e1841683b30a7c0ab839106c63dbc1a482950a0609f42b1863281bb0a7c0ab8a9103b20902013c28906c617a412087eb03be037474e81671886314c62f8ba71846017c1f880271865090614f81570512162c63680b104da09a413a85af1c46176c12086c7050109062e98241009507661e681d88e5b15dc726856104f91cae49d8e4f12891c7e5ee896a83bb12f440887091982135444b81dd17c217e484a88f883bb12f440887091982077485988ce8be73544140c9a10be60a0453146f986ba12fc0cb46f19a3e27a22edc5db12251b9e3638c5682bb1164266886108420572330c7dd1ed517f621187e28be723143b488948bb72204140892e8ba3112c486458b87221de417087ad1fae1f8a115c50f0a1618720abc04d012205e40ab822b0ca20cac2f9858b070a0a442e886850e0e18642ed881f1dba03ac25e8b13207e21f22c5c5f309aa162c65c84bd0e0e303c27b45f390fe072c49645db911a1fb44bd45d19972391c7ef88908b4f17f4445458b99ba1ecc443422b82f202442c58157009a02440bc85a70ca20a441958363090212f440887070e12173465a85d1045640844ca422b85220cac7fe838506c63fcc115852703f91746408870919821c148598a1c8b4f055c026809102f2194425e88110e0a1c2c51c80c9141222ea2b8d0b3142d0ff68598a0e82af05e4048804d0ae2055c1fe896482af055c1fec4bd102620420abc52b097a055c40889890e121c3484a83610d0e33043748a3f032e066431c863701d6025c2c685d5046e280c1dd83c114761114039857307f915c60bc8091009a15c42c5857109aa07ac2d3416982d225022d3c93d213a112c444458b897a055a2b8c4bd10221c243898cc10dba25748598a1082f305e406a41ed936e06844f5417982f207b2236c6e7032d05e60bc8091009a194425e837f207e3b5c2058075199d116e39590b2868f22d42888a1483db05e4048804d0ca212f40f6433b9176265479e8a1c83db005c38281ed14390886110833b216507b63828511117505e606a8091009a05e40f68373097a40fc29984bd063b41e446941ed897a14cc0f64255a16626020f6c37320f228520c9c4e70c163844415845917aa063424c8d291a7642a20bcc04d147a005c26c80a081fb111452240ef889622d2048caf5003305e402680fd068e288407784bd012214cc60d8383003103be0488a291bde136425e853311ce112c27b870708b632e466e8b0a803308fc785812b0bde0064581409188da03bc18e84d9097a07b40c988cb155e112c08a84f7103e29cc04880d4832713640c98443038e0684472867911c103be077831c8327136484e40ef8ae213645a481ed1d223c842aa838306c2064c25e87f51196112c373859d09ee2c9c84c8f031626116c2c8802901de09545b285f28ae3238c284c4d91d6911b65058a2909ae071c45543478ca203f2180c44b068d09565558f3d11b903f60268a2103d62c3a07cc7c319b902ee25f837509b21c1c3848cb90d0e329c0d58ca9208e03e407780ba809f013c07e819682f32bd40268301129219445108179097a136427a908708b62c2c12a88630a65116e384870706560d8c1c282910f5e391c4e34179897a136427a90870e16032422d85331fe604c443180eb02f2239c0368a7688b7136425e84f50e0e32e40f683831e161ca42f7812b003223741dac1c71555095625e84d9210e13d412a8aab0e5a1c22180c949009a0db4510828506d214cc098830106ea12f411f430189b2237c4de84bd076a112c18084318f5e1c221dac4d909ea1c4c36e908715fe3cec536436d8a560a121a3c13b0d2109564c18839137507b647381c7156907ae25e8254819f1d5446f40918e0e1c2465a8cc11c9e33a4555404d819e01340488af5161e238c141845b16060c7425f8f2901aa135422584f70e1233043438707196a0a0c0d1845b0eda1944727880f14ee2c8c4a78f031626335c2c8858f0136026407785d7186607b40f5882e863b37bc4df42cb8d1e1d4c8594091809a024446d844b128e15c457e84d7097a427427b8aa90e121c3429585330d0e1ba44dc9095129e) (q (ReplayFast.packedGroup 6 0x1c1c65c8cdd0e123304568844b129e335c1b0852f011500160d18171032612f400d832d04b212040a88eff06c6136427a870919821a1c3838cb9003605b466b8ee706c23c0c2e6852f01360264145813515a22b2c1c18f0b07c61aec39485d7016a001209ac4d909ea1c24383837b047e3b5c84d86cb026a2d9440541a382e2064c2a7865115a5064e3c1817082a3184c0a84171804e0d1a097cf110c3226c208ec2450e1104461488b2910d2044207cc4d90765009e144801b06521df4328801b1bde0e441b1801b1e52009c7c18329097a04bc07c89d50036068c79480d5023a1c2430c8b54825f006c25e8f2901aa13542e884f70e123304140811d99821a1c00d802706c60ca42778ee70b9a2c4c7818cd70b1a0a4c07580970baa0b446ff843b089e064443380bd0e9503e606a85f906fa3c2463384430d8e3544312861d0ad620f46ff82e2804f0e441948363069208b413481b1028e044430481908037006c14f815719ca0a7c0ab801b04fe14cc26a80fd004e14ac25e812f023a03e44ad8301111103e625e84d50f9203e4443412f924e21fc4928607122103f600d829f02ae3394013829f02ae006c13f8533002e059409784bd10221c2c38980c90dba03f451888b102fa280a097c1311825022e27a870719721c241c183e31e161aec394909b0afe15542f884830dda37b4045841e82370b740bf4117932a22ec7548a1c803f1084551401b803605c400d811b09de007c7a88441022e12f4843810505c20dac14f8157025e12f426c81931022363c5ae41938e0e1c2465c8cc121662b348308ac6825f2154116802503f23d6432a411b823604ba0b8c4bd09b2303c27b8709198242cc49f411b803e045c06a801b004e12f4431886f1022421c19887070e121bd466090b30c6e175408d8edd1591046e0988ac90ca21e94575851f03f9045e00f801b053e055c08b84bd210e2b2426c81c711ed006e0138929004e007c00d8f51097a046c08482770e121c4c66086dd216627e208dc027053e055c08b8a1521661d4c36e8a3d01fb3294519401b804e24a400f82e1004e0a7c0ab84bd01fa035440887070e121c2c37a8cc1019242cc454801b07fa05f44ff401b89aa0e1c195836b05223b746ca801b0ae103f601386510236285407e851120c903f685987510da2071c45e401b8f0e1e9442a801b03fa08b401285ef203e3a1200fc01f097a03f4013892902e224643f8891482e324fc5c88964803f03f400f81ed02e207bc4d689b306ea1f0c8304171897a009c0848171143e081456b8ad51e2217ac843870903262b1a102c4bd03f7199485941ed804e03f400f8109097a0b3450c8a1113023c4484a8bcf0e12285c50785eb03270c845ef401f81fa007c26c81ed032607bc4d689b706aa0dd43cb87c3194e08144d541efa1661d4c36e8d8713bd064e26c802702e2287c0f78ad903262b520f7ca1f21661d443468b1301d62f545b541ed803e03f40f681ef087226b20f7c4bd070641e44ef41ed89b20a7c0ab8171057a287c0758bd503de2b541c5829106424174859401f804e07b415d8193131a2854859875114961a3400f41ed804e12f414a40fd8ca203f4097c93f004e24a426c81c7111503f61b180fd025e07b40fd82cf15de26dc78884bd210e1c243d78ad0859f12f443189b3057a03ac40f9087159907ee26c84bd03f6218c5ec89b683f726cc50f8ae683db04bc0f684bd21661d443688811170907b609780fd070612f443780d4825f03f426c81ed025e26dc25e8a1f15d6133422c82451a8d04be26c829f02ae0e1c1958363025e0a4416783ab1c8e3dbc66087070baa17ac6c784bd13620d8431b412f825e2f5407584bd03f60af625e836108d904be25e812f03f7421c4d5412f89b2287c565812f0fa61a4452086930b7242320f6c5d301fa0a7c0ab838706c60af40f6829103f60b3c30141ed89b20cf42f58ead17aa07b407584bf1d661be219ec4d921661d1c3a88cb90da21f4c6c78b60857b0d7c2c987ca81fb0d8c01384bd057a03f419e8a19130210c4408433da0ce12f416640fd857a0a441958363004e0a7c0ab82bb09ae0b3c07e8f6f130217ac50f8a16859f184c148832b06c617a47e38d49059d0af601384bd057a419c1668a19141e11ac50e42cda16642740d0875108861b446c7881114a6264433c8a46857b009c25e82bb052b135c14a8981143e285c2f584cd1d5a11641228a130e12111427b429589ae03f601382950bd63ab407e909c8577009c19d4295931a287c525427b92be19020f7c4d903de363c5b5817113ae2be44d841ef8e0e1c243898cb90d0e1b743e981ef1b0e28920f7c1ef13a509de6c7881114a504761ba837b12b5042626a860081bb354c81c405f84da07e439b4027853e055c02f8ce5004e17ac1c8810901ba11743d640dd89de375406e4109899a0f2c08e8d1108fa1fac2a840af89ae151202fc0271ea20a24013829f02ae0d8c195904f04f61eb46ea829f02ae009c277832b04f604242f58363209e1eb413b83911bf619fc2598f7502ce02bc02f8fdd0a820d2415e4281a16626da084c5eb072213a408487ad0bfa34fa13dc5eb0e0109de1b1839105223e5c3d282cd10022e820fac3ef193107765e38b99090a2efa013c29f02ae13bc013829106423e5c0d381dd0caa13ac6ea8f5904f6) (ReplayFast.packedGroup 6 0x4a6483810d821a13640b88241038e0074197812902d60b84484416b90ca03ac2688dd0821b05c4034801d047e05ac25d865107660432170ca350e2e1b8c05189fa82d7177c73f85930e9a1b040b588a701d6201c5be417182e21e0c00288ef1a0622820b8c1710563194400e4171800a01a400e82b10602340c17081708563224c68188ac82d70d7c45381cf056205aa180c9851d6a135c3288a2e85e3262c52484d71d690b8626b84d906750b766438c8b08ce300a167c41d113504d627b81350e11042626b8108859b1bf42ff401d803a01a40f0c1e1014100761aa82cd003a13643ba401d803a0a0a166c01d11a504d66608abd1cfe2b7a00ec135003909de41a861882130ddc3b9401d80d2007445a827702120b342738a4b1e5e384469f83cb08462932166c3b3038d042603488b50212071a13bc00500d228ac73f87530dba09da15ecb731a062cda15dc38306fe2c5211ec4430cf208f214ec57308b50a5673f89d685271144122401d803a0a54569806903c20a4a14ac9df003b007414a854f06ea12fc18e429580d2285479e88b4803b007412142939d6a23f200ec01d114107b630681ec850701a450a42818b3638ca13bc7d11409090e034898c847f01a40028a2a845b367c5b541ed864e05341c58bb7004903a630f85e71ed502be4e688ed1d7e2aea034c1ed0ca202bc0f684eb072a03a43fd806881d33a4c0748fce842739dc68e406980d207b411f800506de364c1ca82f1196d01a60f6823f00d200141b781ed072a13ac05784ef1b2613340a3814105e203446ca834b096a08b410987df079611ec310853d1fba10dc0189030847f07b4057800509de08fc7b5836f072a2f246d5824304c610cc7ff8fcd0539098e0a48c4484870d2c78a8de51fb908fe0f68f6b015e179c110c19d108d034626684b7084603420f6c0af03da035426684e90296116424d866f0ed6108424741e3846e078c27941ed815e1ac40f64205838e26da101c44b03df12fc1d741ed9dfe07bc19181ec83df080c25f81ef015e133426a84ef11ee148c3848b8f1982091404b8ee7038b12d40e241ed829202bc27781ed02060a0a101ceff065e02bc0f7800509de07b410189d502921a8c75e8103096635c47ee858d13e612f44d783570c722cfc3a34203809a27240a4810283f7112c47741ef850613bc0578eff065e07b4081814702821f7c3d6822d07120b5c00283a70696080c7b841038cfe040c0c541ed8016002408983cb108a210422780311a01067608983cb08f504ee22c8520815f0a0c07480ae82171a8c0a48327027612ac08590270339068e10a8a7c81d31c5c0748141073a1f7a074c3910cfe06d407f87e5096203a209dc6a302921ef2057c0af034604ec057800503de07b46ea41ef81aa13540d180af1f9a07bc0fc8eb50c0e2b2a0fcc1c7136107be83a88d50a2623e20d1c1a3015e375400281ed9e520e54305879506de362413c8fcd03ad068e05781a303da035426a86190e121a1c6cf865103f107b6057865113be068e0d184bb015e035426a86190e121a1c0f68d9f06a63ad40028fcd156e0dc43d041ed81aa186438986dd03da1fcc5c580ae83db035430c87130dba02bc00289a904c60dc47e689c8834702bc00289090c321c2434381a30ca22d5a0d1c9090c321c4c36e870919821a1c05780050346367c466882d1f9a23a20d1ce7f113502be0578f2903da068c0f78b8103f62daa057c1ed034607bc0578eb515bd07ee3248ade83df068c48341ed93da068e25d81a303de07b426b81fb1b3e1a1c384861909ee035479481fd889623f20fdc1ed000a23bc26b800507a507e600288eb1d6a2ae20f6c1ed1e522dc20f6c00503da1a1c384861901a907be0d184bb03de135c0fc8d9f01f61a1c2c187090622354427b41f9800a04a43248abc83df00140f681ef0d0e1b543e88a9c83df00145a141ed9b3e23cc78d8ac48347068c02684bb0a9a1fba0d1c005139e12ec63580af0fdd064e4f28e4f13a505467278cb10fe504ee3288b6a825f03ec4324129800a23ba086c44b1d89019e1af8242800b12f4033829f000a064c0bc406780ce0a7c002804d021a1944508835500320dcc0bc84d502510436033829f000a013450e829f000a1c1400c4067803604bc25c815100ce0a7c00d812f021a0dac002801906fe05e426a903f047e13d409d87090e26330436e815b11ea20543dc415182a20a7c002801906fe05e411f812b02761e64564415180ce0a7c0028019207e236421c88d080cf0a7c00d812f021a001400c832d0ca2428c04b8067044205420c9c4d503f504be25e829f000a05e426a84f50e12202414f800500320dfc0c9812f0f3204ac11f412f83263bfc148829f00360cb4002817906c61e14097838506c60a4438387091c8e1ebc4db419382a20a7c002801902f219441bf84d5047e13d409d87131e462b1a0a8c29f000a05e400c837f02a21c145684171838e224a002c01b0efe00120a8c13b047d04d625e87f0817737bc00d4005803637bc00240278e0e32e466e8b4c800b001401388d2809f0dd41b084d909ea0cd411f87090d0e426c05d804e804f009c09a8005116904d625e84d903f5008601088a6800b064c4d7819302e2136425e84f50e121c1c00d832d0a9e068c00280d5026a0a446c8838b1c8e2b6209ac4d909ea))) (q (q (ReplayFast.packedGroup 6 0x28f400b8091207e0d7a00bc04500ce02a400b8651008a05b40508dd51b260e54033829f015a035429987951d8205541b7827903ae0d2c2e580e7099a0ef2073c313097a03d42e089b0815b01140fb80668143019c02280a1015312fc80240a1808a019c1898017014214cc1d086d51982095426c80ad020d028618987bb055d019e328804500ce375405884bd01421f34299834480cf194402280a10f9a14cc0f0404580ce02a40228c0f1baa02c425e80e903361c6407384d50a6624fa0cdc0a91115019e054806681d30ac4054c04501d202a20b4c371047d03a607484bf003a14cc26a827701ce241c14a815d84b61b1a074c15d1f9a007429984bd09aa005c450844b09ee03a40d0415d803a14cc25e834f09aa005c450844b0f4212a41b88fcd137502a632880a9014103a6074822081530d6c25e815d003a14cc26a84ef099a08f468b80a909ed057600e819b0a650286328801713bd019e00b891a808b01140338533003a05a41954067808a005c26a8067181e057425e84d509ee1c4c36e834f053e2d2c48b8ed480cf135425e834f002e019c05080ef09ee1c243898cc10dba18dc31c87f30baa16340f680e7003a09dc00b84ef131e06ec4c341ed803a09dc27788b7115e06ee0ce80c103d9028626a84bd069e0dd43d081bb002e2282033c4d5097a0d3c11180ef00ce13dc09f80a08447135425e834f06ea1e8445081bb96963c420aec91110fe039e25e844b05290286050898280cf09dc26a88b71156224c1208443088a19e445940458ca20114299801d127a22243c18926808b194451e804506b612f426a8651069223f422584f71a2e1c1c384858d197233744b2835b097a330431b85d50d0e133400b865109de00740ce80c103da019c4e940c1822e023470140a98e1216343438067848a1e4425a8614808b194400b84d5066a28f425e84ef06b623f42258885109e13dc68b844f0e1216341f286870661005e02280e7102e005c2758067099e02a406a860b08b234fc70887951d9a1ea424c40a989aa019c00b80c10a56011407384bd069e112c0e387a109520dc449b80a91275019e00b80c10a56039c0ae80d50f2a166c49f84bd0896019a0aec4d504ee071c4a040e78a56005c06084eb008a222c18980e70376035422c8d3f084605720ddc045002e03040fb888a81cf12f42e080e6815303a4277860d044637a42cd87dd079202a42c685350b7e1cc436e81bb0c6507de25e831320a6204200bc017008a14ac0fb832b01de0c4c82a41f7803a011426c80ad02d3303c3ce40ad869e0c4c3dd83c71096035200bc0ad002e011425e8107065603d418985c1142d041e25e834f09b20dd43d084bd20f2039e00e888301ea2352056c0d5008a09dc29580ad116e144450b40ad803a1eec1ba816881430dcc3d04045867613ac050860b0f2a02b469f8e11084636840fb8044815b0cec32880c116d603d44b240a186ae194406a84d506760a7c05680e901ce0282054c0e905e202a415c810710ad0ae64108f3f096a113c6ef40e789d63fcc3b88f25020e1eb44e180e70572109c34f435f8ca223f2056c65101aa135405086510676035426a80c106ae13bc7f980ad01d623f422584bd06b613dc68b87090e16163466080c91fba18dc21085d505e20f2421285531ed616c42ad85650c660c0c4b28ca3179a325a1abc0d5069319440cdc27716d503061ca84eb053e0074060819a868f349400e433b8ca214ac0f043358ca20cec19a433d8a56007219dc4bd04ee28fc81f8b10866b09dc47f4331937a2c3425f90690f220f04075809704250abe38d889284c7007449e8eb5123105762738d3f02ba31dc68e80eb0baa0aba0e1c379038503966c9814109d61ae46ea8a7518960d2c2e780e504c50cae00e892886533f8442343018bf2122a0d7c1af06010c767548d9f15d50c0626a844709e10bc663b8fdc82c7014c0b142ad86b20a7c0e68c0d21160ab214ec0f105390b9e611876717ed0b2e5268e9900490ab61569068857734bc720805d03610ace0a18dc6856319444b2429d81f625c214ac13f09ed088e275822282af055c02689228507110c33c8eec809f0dd425f823f009d090e2d28b7084830d4c25f84a8847f0d643848faf0e2508a62d28b0e838b139c22c8e11028a053c06841a18e121c4c66086dd0fe60a52088c31f022105e61ac82b282e30dd415d401186ce00420b0c09115f503f60b680fc82af0a7c0ab4135853e05e2073c0e702c1045e052822880330a7c00c410d86f20b9a034c42b08e10076034801d02e2043408b8adb0782136425f813504b613da09ac4cd0e121a1c6608134803b043400e8171097e133408b81a101aa19443db83dd09ee111c46941a1821a05c425f84ef1e221c246608687099a0d847818639048a025c0e2406980d2045c50a4171822e00740868f2b135d04d60dc8244822f068408b810d026a13640b841a1822e1e0c086801d1e56228209ac117026a142408b84d919da427209ac01d021a3cac4f389a1088a0a7208bc10d022e04d40b884d516b603520b8c25b213904d600e810d1e56090a08bc2b1003a04347958069026a0b2c0d084a309ae045a09ac2f1116504a64338ccd00490436094810d15bd04a6086812909b212ec00288d3089604d2094c283021b04a4034810d003a19440b5c877038d) (ReplayFast.packedGroup 6 0x12f400d802101fa02a407380f910c614cc3c18abc81f3008407e801b0152039c26b81c70a562832073c017145e1e0c2958ac48153006c01080fd11dd028607a8b808037006c1cb808a804f03f400b84a680370d6c01080f5097a009c045801b09ae134400c84f50f961c243858cc1019209fc31b85d50bba176405080a901aa0044056857107fa3ab41be8a451e1601bc71a811a815b135c27a8707196a32e41c186bb0e523a4479081c1016604b42aa857f08ad02a605080190042022c00d827f09ae12f427a870b0192009c26887b11ba2071c07589fd14c1028600c808b0036135c25e84f50e12330413f832506b612f431b85d500420d9c07e8d810f3d013618a8c1c804f022c00d801904fe135c25e84f50e12330485988d28037008425e801702da02a4013801b009a2124299801101f2071c00b8ad1210e2872026c4bd09aa071c00c8017004209fc408870b01922b440be8a68804f02a41ad802101ea12f400b816d003213bc00d8027109214cc008804d089603e427b8709198218dc2ea8ead089e071c00b8ead09a205b456e8325198e01bc1ff811900f9013600b816b15d5009e00b84d50a56055a010c021067a009c26b852b038e24fa022c3670d15009e19e80e680430cf44454019804e135c05080210032013402284bf1d961a1c3848d8f09ee0a0c58c4045815a022c00c801101aa013405080270f620e2428d84d30a56008402283b5008a112c050808b0032013414f816d020e0d9c6b284d10dc21f8404b877b1d6d028601080a112920476299801c82233cfc22740a182220064045838909aa013427780a1008a112c7de80ad097e13dc384868719821e4404b8e651fb9028600c811100420284026411180420cf44a440ad804226fa050c0ad025e2c62013c0a10043008401340ef9ffe312c093818a80cf052467540278032013400b802701ea006c077811d01aa04440338ecb16b61a1c384815481df006c00c804d097a005c01384d101de00446e880d501d6204438580c913fa2a720abc1c715c905563318b7a81df03bc00d4135897a005c5c488a51d663b2a08ec0170f9a27ca088c0171701041e1c484d106ce1b8c6e881d3063503be0138019009a205c054402781ce006402684bd01de0a7c00e853309aa041c01384cd00ce0cbc0ae84f70e121a1c66084f3048a30340dc4027804e006408383891f7a0074026853304ee13541ad84bd01de0a7c00b89f715420cbc22584f71a2e1c242c684f30492303421f84ab0d4604445b0402780320074083804d0a6609dc26a84bd01de0a7c00b890f114a133419781350d4612c408e8026826b232447d81118eda3f62083c019009a03bc0548373020e0dcc1ad801d0a6613543c04107803a14cc00b88a5047e3c42077c0ef068e039a077c019009a005c19e897b04ee39fc4be875300221b744b5815b0c8903a600b8b4281cf005c4bb40a9802e2dc2048c017117624b45178ecb01ea1f343438a5714b61c245ad8663149101ae660868706c23c0c66b8ee72136026429786ac8047005c25f84bb13ed0066011806b003214cc05484d70396071c50540198046112c03584d5015200640e5809112421f344c184f90e1603240e38a0b1fe603ac4fe8a00803302a426a80190046112c03584ef068e12f411a84f70122260c384894f0d0e33042c690690f22197466b40a980d6039a00cc02300d60064299801d0152072c0488a2301ea2482054c0190a66007409a806b002e295c51780f512590066011806b015200640e580e7802e2942054c02300d602a425e8235012209dc51140a9802e295c13b8a2e804701ac00b88bb20ca22ac73d875f0da2008c4568005026a186445b82f51e22224a011c01720ca01ac45588bb1cf61d6466080230a6642cc4544023802e419403588ab117639ec3af86d10eb2330430c88b7097a0d6c0118443088a1224459408b802e3bfa035c06b008a022c29987831559022e022844b015201ac04884d9097a0d6c84c8591011502ee343835920d2426c4a540ad812209dc4e040a980d6028600b8b1e80d7213c0224067802e27ca022c8e30036008625e87048037243400bc045002e001400d8067002e001429984d50142008430c8027089601aa013d07509ee110c36388a10cf2241a010c0a1008a005c00d8027000a0e4c7f3804f0a661c24010844b10e63304343801b000a0e4c7f3804f0c7a1e743e2898717461f3c654858d0b22163c075822f0c7e154c43c8c670a96171416640218e261b743838cb9015233740108892815336ec45740a18176005a013c045002e001400d802700cf0cb40ec8328804f011400b800507263f9c00d804f0ca214cc26a84bd00ce009c51e406783fa13da013c0270a65013e1b4831f10d204441488deb1652075200bc0170142005c05484bd00ce14cc26a81fb09ee1c2438687130d0e19dc36e804f015a3cec6ea80b106aa22fc38d80d702ea065c4cd40ad802e254c03380170a6607ec027893106e23f34595404f809e005c515404f8a66135400b80a9097a019c022825906ea21bc1aa87a11136013c0fd84f68153005c29580a191de144455e400f9b6616a469f8423001d019e00b83b8808b005c026804501fa019c5154045802e013402280670122055c00e853309aa0dcc25e835501de1a0a033c1eb008b194400b804d097a)) (q (ReplayFast.packedGroup 6 0x144f1417f800a27420bec005154d05ee00289a482d700144634169800a223a0aec00512e9056e0028af082af0d740ca41558706137c16087590d263c840d485ef174902e60288f88813f1384243408f800a023a044c4c506aa350473983d5215a1b4c36a85d90bba163c35b81c10d0e2c4c07680f705461b2c044809f0ce2195c32c87150172168c0f9414f800a296452e9021144d04d600289f0825f001454d411984ca18ca02ec05d1bad03e62618b76814714ac07a80d50146071407c800501ea03543da8a4e821f03e404840a381ea03540518c6b0f563b0408c40a38a5603d406a814f007b043c7f583a31d263cbc1a0803d014604d41658a4d00ae04bc311849e829f001407c8a5d145a3a1c52a40f981f204fe0029023168104d638b81891b8a028c526412f821e3a4c51a818b029e1f82096c3f3025a32741fa8c94825b0fe48254123800a0cca08ec00516f1046e526802513f6127c0c783d907bd04660028b1d16822dfc8168b5881eb37bc07a410b8bde3a7a07ac0f50ca603f2083c4c120f1040e272873281eb00145a0810301fa3cac2958651020e13443718dd1012e03ac07a81090b261aca084c00516be39fc2c984a481eb00141ad8a87153e03d45534107800a0d6c5678ae915e203d62ef84c101e9040e2c280fd06ce09fc6c086510216040c08381cf1845041e0028323070e3cac5038a9f154e137473f83830e8e32d432085ef029a2edc10e4103800a09fc57140fd8a560a2207cc0050ea61b746c38ae281eb1a0431b403b800a00ea074c0051681039e0028b7e815f001457140a9800a19445b740a1800a2d62048c005149d022e00280b71639011626e8702804f001458e4021800a242a00ec90d08922dea00dc005170d00665b8864f002f2dbc002c017008a001200bc045002e006401384d7097a0074010801b08963cf427b894f0e121c342c6868719821ba45898f0319ae03ac04b85d5046e0eec1e080af0f8e297a022c1030115009e01088ee803b006425e801709ae008400d84f50e121a1c5898027020600744788eb5157e287c49c40278032005c01081fb004e080c59940278032005c01081ef11d5006600b84d70042006c00c82cf087209fc4e54017802e00845a14023864e03d2010c0230042024401384d7008a12fc27a87070e1232d43438ecb0142040c05480ad8b560352054c0171c9e1cac75f88868143135c25f84f50e121a1c76587130dba1c1c65a801b002e02a4774812304c61c7c2994045804e135c01180210122119400d84bd06b61f2c27a87090e16330406486370baa17742ec80450a66035422c8ead099a331c1de80eb0142041c05689fd133a0df41848f0b02fe17bc037901d1489028600d891a808b008401384bd09ae13d43838cb500362cea013c0230042024400d8017004e028425f8103008a035422c8b5b099a091438484f912ee2ac409a40a18122006c00b891f13ba2294184835b01fa12f400b801b102204cc384870b035e330406489eb0c6e3d840bd402780460084048801701d212fc07c853301aa039c22c8959014213341228ddb0daa009c4a240f9802e1f34788896302d225aa074c01b06b6005c48f89e5062612f40744091812212fc08e8f110e121a1c8348cc11dd21e2466b85d505460ab461140918032007413f8091023a135400d8017097a13d43838713196a1b74727819306ee0e6c4ce4091823a135400e801b0032005c4ee84bd09ea1c1c3898cb50dba1fcc13f81928043008c04580f9097e0d64192802109ae13d4384868719821e44834809701d6040c3e58cd70b1a17540f140218046022c01080f9097e040c02280d508b21334769824520c6024207cc08b0042008c07c84d706b6040c25e84f50e1233040838109064a18dc2ea870b0192046480b831500da27f407582ab1e7e020c5d74119803614444cb4109803607a2083c01b112d040e13f801881f3006c00b88a501f203f62998511136d03e600d8017114a006426a827f04090086010808a81eb05244128102815322243f98886814312fc00b889110a223ea022c01709aa1f344488eb51289008e00d84bd0032008c26b84f50e121c4c34386dd008a3b2c8348d9f014223c47748f430462250413f8950814312f401184d709ea011401087d9097a008c26b84f50e121a1c1168045803612f4011804501f2135c00c861713c2228c13f81f8808b12f408e80a1069e042418880448143007400d80190c2e09fc4f04023802e03d4011811d00423c4409f82bc804703d400b80a900461a3c3a980a1002e2a9207ac01b002e27dc07a8277023a247a07cc34f00360424189891681d3006c00b89dd06e215343b940a9802e1f3405440e78036005c4f2890115b23ad400b8a64804714cc08e801b0046005c765831d112102a6097897a808b006c13b89a28043006413f801c803702a400d878b01d1006e08380e90232135c073801b004203f4022853301aa00440e38ab8808b041c074811901ce006c01080fd003211ac07c804508961b8c04b867b14f10466073801b004203f400c88eb0022011406a846b11d103a600d802101fa03a2083c1190872041a08cc0a9020e005c010801b01fa1c6c18b8a80820f008407e80e700320e4405484d102da03e41b38dd108961b8c0e980971ad21dec0d840f9804203f400d8b3281cf) (ReplayFast.packedGroup 6 0x13140dc819701aa393c8108b53162e395c672896d200a2ce20cbc687162603ac08e82c116ea3c7c172896d0dd62ce206dc90301b6065c4f340db948a0ddc1a9839f0daa330434386d3038232d465c84df1eb606a47908e91016a02cc2d0859d1e062c4c7738cd70136036c2c8873c83730ddc11c8ada832f0e5c07e4159861a0ddc1aa829b02b104e609585ef05aa035207dc0f31ab62e72043c087062e0c540f44087832e0c4c0dc404583ea07640f680fb040900a65c88007898a13741ba835500be0e7c7f8864b1d361b4c36a858f1972070434381a91e0604e409b80870052001c1d6865f0cb60114112841f0d561afc2e382a3051d079e65c819f8da62ea20c9c3931d11031603d808300ae104a045c6510042031413f80c701160a0c5d840c584fe03147e680e58d46355c1418c62818b09fc026812f04f21db406282830b6630e40f380a0818b0e241b280e481830304062415987aa1f047ca8159215a17142bf85f7076101462658727033e07fc0288d6e82ff064c0f4835302fd064e1a783590325022e045809083eb0a44074417590760a5c012406d862a01b40ba41d38ca204d4010803b01d2005c32a8fcd098a40140ae41cf971a073c0e98bbe83d700ec07441e1861a0c4c11641db9a060764406822e803708d400d820283af0d4c3548d06837707b418881ba83ab32e47a6892883a70fb45e141cf87f207d20e6c24f0695071e2648e0c835f317c8578c56835b323460a8c88832b0cfc80141878b7a16da0bdc3751fe105be5fb8ba702de304a0bcc22904862c520b5c4af19e905a65838d8a82cf131436982930da904861a98375078e06a41818693024206420acc3771765048e316847a8213193c08e40d38992362a02fc3751f863d72026c027007309fc010812f015e01341d4803b007207b42c98f3d02fe3cac07a816b01aa1d3c3348fad05c2098a01cc04d075200ec01c81cf183a0c1c02f8f3d0269017e069805f03c5034e79580d30212025c371405f80220e9c1c381ed047e164c37181d3012e08ec32886af0d6a078465c8cb50e9e048c1c184df0c823a4473f85ef0b3608140b48d6500bd048e1c1821f067218d423440ff9dc2063a069c0f509a203546e880ff07fe0872026c38704fe00e41d483a70ca2059c01d80d303f2048c02640d382da00e41d4806d02f22fb4041803b074e09fc1c3801102b2034c7608c6d09d209a413681d705c6189477741598cfe00cc6be40d382da1af4041806d1f5205643cd807b006e05ec17186250c56104419c847b08763b7c13e80b101a60c541488bf081a700ec0f780d302fd05e60b683a7041205e41368d391b9e31b4282416780da06940bc816d00da06940c381670076020c5f681950c4a18ac204840f093e04ac15a879b00a60ce4179847b00f609dc0058a410b363ec20cac16d034a0b8c133805508fe35f4177834a82cf00ec0d2806d01aa04c40b681670ede35ec70580ca82cf05b45ca81671af9061e0b681790d2a015402b805305c6189417e849f04b6304a0bcc16d04122e7c69c883105de2e520b5c84d03d505a613e81ad05f900e61d4827f04f20e9c6c080391c6205a46fc8e491c8a07342c9819503de405c0e381790bbe2e4c07d8219181105a62c981ae807305a413f82791d1a0e9c7248df9007205ac7468df91c9239140d7823d041e061c0ed817b84ce0bca0b5cd811bf2391474681cd02d6083c5f3817a82d736046fc8e4903b6099c1798f3d030e07620b4c27f02d2164c0ea416984f205ac13f8df91c923914746820f03b6099c1d3803905e6061c0b4427980760082118ccc31dcd05d65f88b9f02cf2fb469b41538a163bda02cca7b151a340c4cf4039875205d200dc231101a0582008c0110a62035407a815d00360e2402c80d501ea00e40a98f751eee134c095853102ce028200dc0d501ea00e40a98f7500b20e242988f7709d6006a0a9c0d501ea14c413c815302b909e601c85310141059e2fc87b11c9e1d6c3338cf101ce3d44074415381aa04cc0a98dcf071201640da84ab0dc2359c02d83810a6204bc13c806d172d016613f803901aa03d429883670c220ea402c815302ba028400d812f0f6217e4187806d01d22eec7c9822b0c3e0a2c7b741538a62008202cc03901aa03d46ea8d9300b209a41588166807314c429580af0a62054c6c9801b02a6373c1c481b50072364c298828309a602c43b180268073054c6e78389036a12ac37083e100721eb413482b082a7054c0ac821c82eb311c5d5817517f50ac61c48367056206d4071834a85630e241b384ab0d4237420fbc1f70076340c0fc42af881e00dc1e742ad8c4a319a14ac4dd02622162002c0051f7d0a4600289f4850700147ce4279800a193213bc00512a9098e002887484b700145b14255800a3e32120c0051f0908fe002892a847b00144a14237800a2aca11ac005129908c60028b08845f00144ed422d800a2cba111c00516cd08860028a54840b00144bc4203800a2c820fec00515d907ee002899283f3001451641f7800a22e20f9c00512d107be0028ac283db00144ab41eb800a2d120f4c0051669078e002896083c300144bf41d9800a24720eac00511ad072e0028a1a838f001457441bb800a24d20dcc00514fd06be0028a6683430014503419b800a2a1a0cbc005151d065600289b48327)))) (q (q (ReplayFast.packedGroup 6 0x310c0b98c12800b03f4010803b02fe001409a800f01aa005c12a839f0da61b5465c8687198204bc6cf809314962c4c66b80eb0baa044408e409392ce3cf4003408d81260234689408b8cea3c0a036c4530d1100e66f0804c8047008c328802302c20012011c655064a02f400881350ff2008c045815d0c76008406a81eb00fa20dc3428cb5009a4084036817c8047195401c8655002204d40118f3d0041008e11b815b017a1fe40fe84db0caa004409a84c51cf609e43ac81ef0d0e394c10280bd0046039205ec161017a039c0438654817b0e340a481b101ce09e407e8327029202f407740bf89b60ddc6598e80817b02fc05e826d064e052407f811e81cf004409a80e70042340c0f5418d87060a520c3c51707b505de212804108de3dfa0b0c01101f901f603e813482bf13246da414d974e313c094c18d18a504666498bc1031a325a078c62502bd03060308ca10195023e10d8c5680cf1894728405d8c62063a02dce551b8639043a140279bf238f40ec8e24800b005c0108135001e035413c808f0c1a021c193838f05ae3cf400380051baa3dac0a48067016201742cd85670532079402d802706e606ec11b8d0315c203041014027826a13141a9839f1d361b4c36a86b70d0e09845898161055206b2002c135098a0d4c1938005004e07e41cf8e9b03ae1b542ea80eb03220464279408f810e0c9c306814d1f9a2ee400782d7026a008413c80d51e7a001c0fc81e3039613340d0831104220e8442281290daa0bdc049808d0a4a13ca043c279010e04d400b802107421b543438b13033601f607881ea802b076c0f5818700de03c40bb84cd026603546638475002a0104756844f011e01bc03e41db83b607ac01041db83b6039a108c021089e023c620420f83e6222a102c65302b907fe60d800683f7109423741f792ee066e327815c830f0c2418a819a830b18c40e7417580623fe20b4c01b00621cea057c08b015d04be0fc8cdd0459048e07a80d4819b03e402082a0818b191c78040a389c234fa02cc0c50259013e1c5804e80370cbc05181830036016466c81f71ff1016600d80a303060c9c02c803702460f3c287850b0c9e0f7c745861d0199048e0518183030a1cfc656812e80b306140918059030a18b43528a4a8037060c05181ff01aa189c7288407103a06140c180a303f601643188077065a07fc06a807902d20c0c1d086d51982113400d86271ca21f5c62f8dd7030e3b9a0b4c32702d228c442986270de6290a0b4c103050d033672880d480b3033402c8cad030604be06a81098c4e394207cc10918bd01660c180a31d16015c00781850e7e0cb427080cd03f60c0c0b48e4b07be110c775834d0a16128473b858d00b203e44ef80db046103e61d086d90cd2036c2e1405980b22a5c4d08a9d01f229f2084cc5302ea313a066c1fb040a035410780cd13e6306c19389d4819b086405181fb040a083c10880d509ba060c1818d410da632e47ad844d01aa04bc2f78e5118ae102414480cd18be2f442de8108843716ec62f4219840a035410c8c1b064e2d3210cc20f040a03540c181850c4e3944201832d0c5a11ec15e421181aa0c0c108821912020c9c19688f50eca23aa10cc35306ea0c0c1cc86d31972337419388f684230c0c44f88a505d20c9c44e420f90a6028a102c0a3030607fe2708e8b005a101c0e3416989c2071c3f3816883f7028c0c181850e4e00c407a80d5013e3fdc74541f78306028c27281b50722312c66c40a3864e028a0e4c00f0ca904be3138c6681470cbc00b80a3025e0282051c0210076028a097c021072e00ec0bf813501d204bc181802100ca0a341d086d90d4e1b5466086870da60dc485682eb16263c0c3c486cb0b0203dc07680990392086a06dc57301b507d61fb80da80e301c406d41f38892036a0f0c3f501b5074e1f880da838b0fbc06d41bf87da036a0c6c3eb01b505d61f480da827f0f9c06d411f871a05d2087c55f03a502a629c82ae808b1314122401b838e3e6200ac015023d003e32781f509ce182c054801b0cde1164022810f099a003c1de85d5027e006c22c84cd03ea182c273866f021e003c1de85e71b6504fe00281f2801f194400d84e7001e0db2087c1c50035011600d84e70c16116424c818d0f2a36dc7cc8459093215940c680450bc611cc76640459d5a36da00dc10f0f2a19446ea813f03ea043c1ca8eb901523b040f087951baa1c74058860b090218f4042804518ce0e845f78bf10da606fc2ac86310c5a09d435b8bf917fa090400d85290b8a167c482413f8a561622087c0a903ea194409f852b021d04fe0bf81e306ea04fc1cf41e383f607dc11041e183c2078a09fc6d5198204fa0fac64f04f107ce09a84c51d35057e337845902bd034622c818d0cde051406841ed8c0a2a62037c06f01b5018e2b6806309c234620f4cd2f1c82063c5a8412d825a106c06d41d3880a011a0ddc37103a608b2039c07301b5021e04381bb03e5078e0f1830503d907661158fa4839f10640e780da837301846eb41998f4e036a08ec4cd098a0d843438cc1048a066477384b50421013e7f3804e81b7047432980da8213094463040db96d2042406d8b7a82730ddc12e86d3196a0c4c26f87bb1e4204e41e3419799761ca206dc355072e036c07e89e681b72a4c1bb839f0da632d436a80db023a) (q (ReplayFast.packedGroup 6 0x3b208ac01518bd038619b8115065a00da040c06f01c1014602880330102423c0a4415b9c4e38740a441438a2e20a40f641338266043e09f8631029a1a640878208827f004c041413381f200941e881018056020a047cd5d18f900de0c880370e7501f609f8c52809329bc07640278902110c024807d0202009c0478e508203005c0b5810080fb01dc0b584031a3204440dd850b0a2a09442cc40498886039408e819300f2006c03b848102d60124204840300c6346441e81110376142c28a82fd00fa16640a182f68093110c00b816b0092056c080c1111a2a06ea024c01b00ee12042218e511886189441e861f18be0f0c1e08c6500923944312818b020204ca047c40f18be01346ee90ae8093303461182a70345009e0c0801b0246013420780e507860f0408e815b0e22038c0248c0d004e023c63185b304e6338a024c017009a05f4319808f18c634142f68049051105f600b80d5009a34b4171809082b70f041e1801b00a6103c0a18133802e00dc09980e5023a005c0638d61071605fc144804f0b2a149c31985ed04021722099c2f705110226044801d81ca056c09180d5002e007462b4089841e315a00ec0e5023a066c0f9801d116a23f445084db07060d4c60d850711ee238c1448233009e23bc46183110111033e0998b9b0262261c2cb87c11495021e04388c2816f05f4026840b016e005c0678183021a11647938bac8307060c05b804d08160e0c60d8b03033a169c0918327137e2ea41a986d3017e32e441985ef1e9a1d140958e50833b13b43dd8cb915ea1b4c7a88ba9137d060e1fd890882fb2c6c5254145851221ac14340e185fe230a020c04101c2336c828413f98be06fc62b411b83ae27ca08cc9ef0bf22752054c76f1a6501fe15582a5191500965d38c5f03ea313a00acba703a6314a006c119004a2ef409f8bbe8017005c14482870aba005403f800d01aa05f4009800b0299003603f86310c560032048c289046628144d08a8b03fe2a72006c481002e0a24295823310e215842ae8e511866310c16d800d140a26840038a8a801b081c1068c23174e091c00681810faa099203fc6310c5600540738017050e013443886a30722040c63581b5033a035403f814d0302024405486a516a902a62fc8b7117020c2c16e4091953a17e4542408d86220c2c59640158c5618c42ae81b1012203542b080e503623944046807f08f204540c080150412315c0f988c280ff3dfc054804103210036029800d00fd002e113842f0ac2156c2168f7f0e4a002c00481951f61009608c81c503c23242009c02b07a2043407281930026116423b81c903b205f2009c01300560f4401281c680270094009818100560f4407c862b0d4a18940c18145023600d416881db85ce2cf2012c01b002e0394086815b084a0b7c01b8543079e076c0ec818b002600948148055001e14340f180fd17d5078e3929059068609f414341d9821a293424981d883b700dc2a180a90c65075e2d289be826b05ac0dd402b826a00ac029805700ee071e0ed80f8826b006c621801b026a00cc0c580790f4600d40b68c531a1a125c6d48c2317ee317c1528215186e1a743648c3303ae319a09ac09f00fd00ae086802b026a1524700402b80560574069402b85f6307c01582fb003630fa015c0a905f600dc0b68c9903c6301c0c081c7183206c42068e01085e150c02a8bd3193600ac63f41e3806e006c075873b081a034a0afcdff014a057a062c10d096a3aac2c380c50935076e312849e8027002c009807e83b3039467c402b80560b641d241d785b60c62046cc4f18a604fc62b4005811a00120afc15f0009072e85f8004839331cc00241c799e60012051c0a30009018e0318004813f027c0024139827200120e1cd0f000906ee339800480a3014400240d381a600120d8c1c7000905ae0b5800482ab05540024103820600120d0c8530009066e735800483330b540024193890e00120bfce5f000905f6664800482e71b94002415da14a00120adcd8b0009053e72b800482933364002413d9b82001209acd8d000904be6bc8004823f35d4002411d9ac60012088cd1300090436270800481ff131c00240f789c60012078c4e5000903be226800481db140400240e989fe0012073c4fd000903962648004817b062c00d81888177137c5c240b992e609ea057c1930009028639780048127001427080f0812338b40024087862e23f203ec0b91ac1013632780048077105c0cc403981262e9a011c62d08e900864ec8004802f194c002c00500410056606886d025900466868216800b00440ae8015026a3cf40578004802b00e4002c017007603a41cb8655000a008c05083970392004432a863d03ee048c09a80d506a60c147ea86d519821a1c36986c306e20a3466b8ee71e7a13145898f0303821aac2ec85dd0b1e03dc0768099002a04f405d865f041608942fd810c802b03dc2ee85d9051a0d4c1b886ab0dfe070c2fd851c8023004400a80050ca900560b0801102da021c32a80118ca2013412c8015007207ac09a801101aa20dc3428cb50d86053c8108023044604cc4cc817c802b00e40f581350022035402684c50fed00460e48091004605b401d801103b6116403e813501423f942ea8e9700290246048800f039201340d28259016e16cc1418cd28073194c29580388127) (ReplayFast.packedGroup 6 0x434793845f000a2a5a00acbed02c5003e078800e8013005400486310229002601386310106009400d801f004e00240c380048013020c72083db1a5e142c00483cf1266039c0fd816e804f006c6e980d5009a39041ed8517000a0524013401f8036007c06a8123002e01341ed851701ca001408e8090803f18c400f812d003600ec6e18dd3008210d4107803e8083083c64f403f964a222a01dc01f01022e9a00fccad003718c431380d300360cb4074801707a2040408680d101fa009421282df003e06245a381268037034c31383d1020218c400d802501d20f44080842f084a24cc00f810d093a0664020816e803f043424881ca803704340a18004802b006c041400f885e1d5c6e2836b03f601a2006c16d0105001600f800f000a03bc0e7800d0a72005c2bb80150512012c31886c5041100560078017000a007c07781cf15460054144878f04de16ca00ac1a1000b005c00f8005001e00d400a8625009a00ec17f888b11fa021c48688a106ee0e843e086d7120e032404980d51ea6077201dc071003e2e9a00ac01f001e005401d8071003e2f0a01dc0051116036c00f8073178500d600b80fc806314ac450401f806a0014018801f007603940768d57035d007e002801f001e18945f680d502c6394200fc10d000a007a018c031006b001401d80e5023900c600289c5000a020c01d803f006a00c4021843b10f60a22021c0e51a2a0122018c005006a020c01d827f070e05ac08881bb00621af429a81bd1bee0d9c41381530c0500fe007803f000a00ec04184130c3637dc1e182e31de2044a01fc0050076039408e8005007e00ec069403f800a2fb40b180d5001e042201dc0ef010500d62078082803f064c0414005801e001401580ef003e104c02d8aa2803f00ac0778005001e151c0218c0d1bfe0da401a81170076012c01f81cf005a01dc68f8ac11bfe30341b4801f19c609cc69c856e807f00142a38dff005600ec0778577009500ee6158004806b00ac0028dff181a0394077811d018e00d40af80c3044e09c416382bf208500d601580ef000a37fc01a800f10f6073a01ac0e5005603bc08e800500ee3d9c69a8ef5087900ae002802b181a0384392402b800a003c01a803b0a7600aa01ac035003600b439d401f802e0a1a002c01f00a6006c016803f00aa15846f880051b9215ec3a080310a6e3edc10986a503b50016029801f007e1f6c0a780551be21584016801701de01e4002828915c20bdc25682b2800b001465f403f80a6007c007803f01de0174005874080bb03bc050805d002e0a1c1448227046600b400d806719ee3fe40ba8519042618ac0448c7505ba300c643807f077d0226352814f002e02345b5406781de028400b8289005a05140b4819480bb005c144842f085a1ffc0ca8144807f05b401f8017051204d4128816b0385014e00f805315460be400b8287051209bc3c74053803e003c029800d0a7215ec2b082d280a7007c00780ef029a03bc29c802b801615ea00fc00f003e00ac0e7842f007500ae00f801701ca00c400d802d003a014c0b480ef023a3d9c1438289049a0bdc0718d3905c5007e007801f00360b8c015800f01de104c1e1801f00ee186c00b801301aa006c143828904ce09ac13682f70096308c2b58c5f042a06b407181cd02fd00ae007801f005a006c01b80f8803f085c0e78017050e09bc01d842d0919003e007802b00ba007c03382fb011215b410b4089802e003c03383c300ba03bc025828880cf003c02e80ef02d6044200fc401003e044202ec0170512017400780ef04a229bc0c9405d85f600ac007840101ca02ac052842900ba1d1410b405d821a0f5c40c404b81ca012c57090908057003c02e802a80b7039402d405d81de03942af84010a76012c02dc42109f6094c0e1402b801e0f4402e8057080600d481b802b1a32142c02d81de80bb003c077812d07860f146fe8e6102fd016e1258249023d003e02e805b001e2ed4012405d80b61a6402e8cad042d017602d800f027e04cc096405b801e41dc087800f1c4204d2007cd9b00b60174007806701ca10f46db8061018a370a033c4291b86043407281b1096d003e2128db70012370c05183cf001e143202dc2fb0d32085c033842502ba151c02181df0f1e012c2b480a3002e39046e982fb0d320a1c02d80af01ce1094237818902de2f2a033c0670112151c089cdfd02fd022617d8699042d019e17d86991dea085a02ec53f10b5003620a800c807f103c044402d83020072008c067003a063c0c4802d0306036c401801101aa317c3148d9b1ca1004600e818f064e01740088e8a805b00b401f809f003a063c19380d50c62085c6868108807f013400e81890226063c1968e290586399c286848c805b00740c78327065a06240c5810d00ba3a2c68682171c9200fc295812708c200b20c5c01d031e0cb40c480d502462fac3138e511a321d1428582c305f1060e00e818f0c620092033c04d00ce035404f806701aa00740c4818f021a005c02e802d065a00942308459168e03f40934067803a063c013c0f5002e0c0c1938a83134228143f48a84803b007400980d501de009c62b401d803a0f440158cac803b004c06a806700260354728801b0316007400980e901ce03e421284b703f6118a0bec0e501d9038607080ff065a3c1c19b8cd5081a))) (q (q (ReplayFast.packedGroup 6 0x335c773809901d6175429785c5032218cc37786ad002632b400580470e6a1afc06a84f308a61782003c01b0022013400f812b00362944000801716e20dd45d4817b0da6064c0758cb9001206440d48013000d007e02689f28037003c00b80250036246c49489650f26210a00dc001001e064c0f98009004a005c0378027003628f426283611e7a0adc1bb864b142a28ac0f8808b0b1a0da436a80970b9a020c33680ca8037003c00b84df0fda007c00d8b0f1e7a05545698b6b1a06217c5998ce51699006e0008ba906a61b4c36a8f270d0e11645ce801a804f000400781930012009400b898d13be1fb400f882306aa26fc63789d50da60e2c4198e470d320bbc6d24025800207dc00b8193009a29444f98b71003e2ea40bd86d501e616ac5c0401f803e035200ac0010029007e007806f034a04c45d380a91825003e026800e802b374c72081b2801f24340178029002a007c09e8027001e0144012815b0299007e00f8397005e0ddc01480150eee228411c88d30062222c15b88ef006623dc67282868067037c0ac86d509b602b2018c01f029e04ec07088f712120544477402f800204bc00a4029802a007c017890d116a22840aa8909183600a2017c90d002a007c0178f5100620d4445a813911dd00c6295860f115204e4466402f9116009e01e8122802b2434018852b002a2434013802f116a228426f801f120e222c261801300460482018c01f06ee241c08388d2805f00c40178009188500c600f8397010d00be04f8014804f009c00a8ec10002064c00f80091182310a013c0150002064c004888b0043052c00e4015921a007c1cb8015121222d44838021004e393c47b802f114203d444587bb05123394477402f803e0e5c0c682891116013c68188ee804f22d448487590ebe1d8434386970dba418444581231142367c4b78cdd11de234c02788f68043242403a8e910ebe1d8434b86dd20c22ea4013888a802b242400f8397002a097c03a890d09b6190c3ac875b0ec21a1c33386dd120e238c142803108a6136c1a98bd70e92222c181814f003a23dc0958300802b0054010890d00020e4415d890909b63b8c0958907005e114c0a78b8311ed00be00f83531116241c036812901f5009e09188a080430584450401f802e23f200ac0010325001e26e80ba800b03fc0b34001802e00140868001024603c44c6800501e222d400280f1147a043406a84d306a6001c1bb81f1017e1b4c36a86db0bea17c465a86430b3a001408680d501e2134c25584b1098a01ac02286cd08a6292a003c0f701e22944002c015000e001408680010246035407884d30fda2c3c4df802106a602dc65e4015800e03dc002800101e201d40118a40800f03dc07880050816043400081230b66031c003811b17d1001e002800701e203dc0b884d30816079c0d5400781ee03c420585b3018e0052002c0f7000a001c1ba8b70800f03dc0028b71000a03dc486802706a6043400080f7000a03542698ba90da61b5436c8cb90d0e19dc66e81a90256001c572809d1e36055c5c080eb003e07cc06c40078466001a013c10d0002048c07b89f3000b0434000812301aa0e0c00288fd1836009c369896f005e26bc44e804f11360e6c44a402f800a23f40cf802780020e0c07884d3004d00160028383000203c426990450da6009e65c81a9004704ac008402188a60e0c5d4835309861b4c36a8cbd213619f465c86cf0d0e02d40598e9103522f6c2ce813701362f12002c10d01aa000409189df000a2dac60d8b4d1e7a340c569804f1665001608680d518362d3405380051515007e07787fc803b00740c7401582f22fa2000c0210002005400f802301ce3bf40044023821a12ac25890ab0045007e00a80010042043425584b1003e32b4855840708ee016200fc021003e043407880c1007100560008021003e043425584b10abe36a483b84011a3211d4030862f00710006010801f021a03c40008de30ede00cc0134001800203f4010801f021a005406581e916a2346468d85770c650056078803b01fa007c08680d501ee0c0c77c8321019e304a000c03b0042007c08680f10002110408282c50dee00e402b81a6800300ec010801f021a03c4000876f1df230bc00a80ca800300040b782c50071000614f8063021a32b46d490ab080e20f46dc8c670a9618b462f8d7d18860b2412b8c230a5a15d439187210d3616d40e88001005e023a01dc021021a00ec01f81251a32375c697857701ce06ba01fc4ab16620a2201dc02100c6007c08680f1010a009c0b280dd0372005406582ed0289009e08684b302de32b4855840700ae1c3c0e1402181ce009c010801f021a035401d8e510c4e18946be861b039e01ec07e8b508077008408680d51ca2189403e40278042043406a80e70962394430f86251d2e01f2010c0e7004203c407e810d0ede007c61780e7004e06140654027821a03c400a402181e2043401080a9174e315c0e28c52804303c408684b1004238fc7cc401f821a035407b897701e225941aa803b004e007c05884950a2e001402f8a04803f007c07b8977021a03544b2837706aa00ec0138063017e0e7c2f785f90da6257c6e682810e8500ee07b897706ee03c409581d50f7d009e0858e50803f03dc4bb80f1018e16cc42e85a717d1006e525835518de1b4c65c906101aa) (ReplayFast.packedGroup 4 0x40078017032600240028013029e00740108b4d028e050406a80151c9e17e43ae8c670cee189406b80cd01620bda002c00f00ca01bc4b2814f00422d3406a80150bf20ab408a4003801e0d4c0f886d50d0e0ddc3698cb50026131458980eb0006006c05e814b01aa136c74f8e4f0be2190c2aa859d00d6001435f845316a9000e000800f06a607c436a8cc11dce335c29786871e06026404d84c50db219dc1bb86d3038232d4760838d01aa06dc26d8e9f0be202c4321855501ae167403586fb00061afc22a865e8037003c0008cc11dce163466b85d50d0e2c4c0758f4306ee006c05c893f032616ac004829d12e2254c3528fed1eda0f3a00dc00103262c4c07580090106032a008c00f000218f4003801300220d5482281930db2002433b801b123601bc06b80b1036e05cc1c685b3023627541868c488037053c0108119017e0352009c001088605f2008c01713bd001e00b801313be001c009898d003600441aa812b032e07c2009c00f0002001c00d8017004628f426283611e7a28540f88f7d03261b4c36a85d5001232d43438b1301d6064400980d51d3e408472785ef144228cc319804f04ca13cc51540238046000400784df002e1ca4520869319721a5c3438cc10da61d7c79085ef0aaa064c004859d175220fc2628f031626)) (q (ReplayFast.packedGroup 2 0x5400e814f0026005c02680ed001603e4066842f084a040c3ef828520e602541cf80b10cd5002e0168009001618ac01b87390e8205a4352857900562a82006c001004200540c88115029a03940bb80ec800b003c037800d174d000e00780010022001c00b80031e7a2b4c0c98009000a006c0418ba68037) (ReplayFast.packedGroup 1 0x6a005c00180190006007c00080070006064c1a98009000a07dc00680e50002003c03280090042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24601 : (runProg 6 (evenMask 217) (s24601,get4 s24601 0) p24601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h16 h24 h39 h44 h56 h62 h72 h80 h84 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u88 := (R (R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80) u108 108)
  have good : Claims4 f s24601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4350,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R Z5194 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1847,Z7224,Z1847,Z1847⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z191 u84 84),(R (R Z4735 u72 72) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5351 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2189,(R (R Z7612 u44 44) u108 108),Z2189,Z2189⟩,Z3433⟩,⟨⟨Z488,(R Z4858 u72 72),Z488,Z488⟩,⟨Z1412,Z5522,Z1412,Z1412⟩,(R (R Z2483 u80 80) u108 108),Z3739⟩,⟨⟨Z593,Z5058,Z593,Z593⟩,⟨(R u29 Z1568 29),(R (R Z5822 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2688 49),(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z281,(R (R (R Z4760 u39 39) u72 72) u103 103),Z281,Z281⟩,⟨Z1316,(R Z5402 u84 84),Z1316,Z1316⟩,⟨(R Z2240 u108 108),(R (R Z7799 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3496⟩,⟨⟨Z507,Z4923,Z507,Z507⟩,⟨(R u124 Z1443 124),Z5567,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2517 113),Z3793⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z5080 u39 39) u84 84) u103 103),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6783 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u56 Z2792 56),Z4132⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4522 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),Z5263,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u102 Z1976 102),(R (R Z7436 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z347 u72 72),(R (R Z4787 u72 72) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1345,Z5437,Z1345,Z1345⟩,(R u62 (R u45 Z2335 45) 62),Z3566⟩,⟨⟨Z539,Z4959,Z539,Z539⟩,⟨(R u93 Z1485 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2555 113),Z3861⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5108,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1749 102),(R (R Z6856 u44 44) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4198⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4628 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1171 u24 24),(R Z5315 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3327⟩,⟨⟨(R u65 Z441 65),(R Z4816 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5482 u39 39) u103 103),Z1375,Z1375⟩,(R u109 Z2409 109),Z3633⟩,⟨⟨Z559,Z4997,Z559,Z559⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5692,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨(R Z933 u84 84),Z5141,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,(R (R Z7073 u16 16) u80 80),Z1815,Z1815⟩,(R Z2970 u60 60),(R (R (R Z4283 u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4392 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z5207 u84 84),Z992,Z992⟩,⟨Z1854,Z7280,Z1854,Z1854⟩,(R u124 Z3030 124)⟩,⟨⟨(R u1 Z200 1),(R Z4740 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R Z5362 u84 84),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2211 u44 44),(R (R Z7698 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3454⟩,⟨⟨Z495,(R (R (R Z4877 u39 39) u72 72) u103 103),Z495,Z495⟩,⟨Z1416,Z5527,Z1416,Z1416⟩,(R u49 Z2505 49),Z3759⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5062,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z5838,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2720 113),Z4054⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4467,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z5234,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1957 102),(R (R Z7408 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u102 Z291 102),(R Z4769 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1323,Z5418,Z1323,Z1323⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3517⟩,⟨⟨Z511,(R (R Z4929 u39 39) u103 103),Z511,Z511⟩,⟨Z1451,Z5580,Z1451,Z1451⟩,(R u49 Z2524 49),Z3826⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5089,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u128 (R u88 Z1650 88) 128),(R (R Z6787 u16 16) u80 80),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,Z2828,Z4146⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4527,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1133 88),Z5276,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u56 Z2049 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u128 Z3245 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4798 u72 72) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R (R Z5446 u39 39) u103 103),Z1353,Z1353⟩,(R u109 (R u102 Z2357 102) 109),Z3585⟩,⟨⟨Z544,(R (R Z4971 u39 39) u103 103),Z544,Z544⟩,⟨(R u93 Z1493 93),Z5642,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2574,Z3874⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5115,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1755 102),Z6869,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2921 113),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨Z147,(R (R Z4647 u39 39) u103 103),Z147,Z147⟩,⟨(R u88 Z1177 88),(R Z5326 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2157 u44 44),(R (R Z7479 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3335⟩,⟨⟨(R Z455 u77 77),(R Z4826 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1383,Z5489,Z1383,Z1383⟩,(R u109 Z2421 109),Z3656⟩,⟨⟨Z563,Z5007,Z563,Z563⟩,⟨(R u93 Z1531 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),(R Z3980 u72 72)⟩,⟨⟨Z942,Z5152,Z942,Z942⟩,⟨Z1821,(R (R Z7078 u16 16) u80 80),Z1821,Z1821⟩,(R u124 Z2987 124),(R Z4293 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5211,Z999,Z999⟩,⟨Z1863,(R (R Z7298 u16 16) u80 80),Z1863,Z1863⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z232 65),(R Z4750 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z5372 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,(R (R Z7734 u44 44) u108 108),Z2230,Z2230⟩,Z3460⟩,⟨⟨Z499,Z4904,Z499,Z499⟩,⟨Z1424,Z5535,Z1424,Z1424⟩,(R u113 Z2509 113),Z3763⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5067,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u62 (R u56 Z2745 56) 62),Z4079⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4486,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,Z5247,Z1091,Z1091⟩,⟨(R u102 Z1964 102),(R (R Z7415 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z300,(R Z4773 u72 72),Z300,Z300⟩,⟨Z1332,Z5425,Z1332,Z1332⟩,(R u109 Z2318 109),Z3528⟩,⟨⟨Z519,(R Z4942 u84 84),Z519,Z519⟩,⟨(R u29 Z1468 29),Z5597,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2531 49),Z3832⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5095,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6799 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4559 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1137 88),(R (R Z5291 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2083,(R (R Z7447 u16 16) u80 80),Z2083,Z2083⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z366,(R Z4802 u72 72),Z366,Z366⟩,⟨Z1357,Z5453,Z1357,Z1357⟩,(R u109 (R u102 Z2364 102) 109),Z3613⟩,⟨⟨Z548,Z4980,Z548,Z548⟩,⟨(R u29 Z1502 29),Z5658,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2578 49),Z3878⟩,⟨⟨Z907,Z5122,Z907,Z907⟩,⟨Z1765,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1765,Z1765⟩,(R u113 Z2939 113),Z4236⟩⟩,⟨⟨⟨Z160,Z4654,Z160,Z160⟩,⟨(R u88 Z1182 88),(R Z5333 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2180,Z7495,Z2180,Z2180⟩,Z3372⟩,⟨⟨Z471,(R Z4831 u72 72),Z471,Z471⟩,⟨Z1402,Z5502,Z1402,Z1402⟩,(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨⟨Z568,(R (R Z5029 u39 39) u103 103),Z568,Z568⟩,⟨(R u29 Z1554 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2628,(R Z3998 u72 72)⟩,⟨⟨Z954,(R (R Z5167 u39 39) u103 103),Z954,Z954⟩,⟨Z1828,(R (R Z7191 u16 16) u80 80),Z1828,Z1828⟩,Z3011,(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4438 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z5216,Z1009,Z1009⟩,⟨(R Z1869 u108 108),(R (R Z7363 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3042⟩,⟨⟨Z249,(R Z4754 u72 72),Z249,Z249⟩,⟨(R u93 Z1293 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),(R (R Z7776 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3467⟩,⟨⟨Z503,Z4910,Z503,Z503⟩,⟨(R Z1437 u60 60),(R (R Z5559 u39 39) u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2513 113),Z3769⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5074 u84 84),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6772 u44 44) u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2782 u120 120) u126 126),Z4094⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4496,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),Z5257,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1972 102),(R (R Z7419 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z317,(R Z4779 u72 72),Z317,Z317⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,Z2329,Z3538⟩,⟨⟨Z530,Z4953,Z530,Z530⟩,⟨(R u29 Z1474 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2551 113),Z3852⟩,⟨⟨(R Z776 u77 77),Z5102,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6834,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2843 56),Z4170⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4623 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5298,Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3318⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4812 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1368,Z5463,Z1368,Z1368⟩,(R u45 Z2386 45),Z3617⟩,⟨⟨Z555,Z4990,Z555,Z555⟩,⟨(R u29 Z1506 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2590 49),Z3882⟩,⟨⟨Z929,Z5132,Z929,Z929⟩,⟨Z1811,(R (R Z7068 u16 16) u80 80),Z1811,Z1811⟩,(R u62 Z2953 62),(R Z4263 u84 84)⟩⟩,⟨⟨⟨Z182,Z4692,Z182,Z182⟩,⟨Z1190,(R Z5340 u84 84),Z1190,Z1190⟩,⟨(R Z2185 u108 108),(R (R Z7546 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3397⟩,⟨⟨Z477,(R Z4842 u72 72),Z477,Z477⟩,⟨Z1408,Z5515,Z1408,Z1408⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3722⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5037,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1564 29),(R (R Z5763 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u124 Z2668 124),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨Z979,Z5178,Z979,Z979⟩,⟨Z1837,(R (R Z7196 u16 16) u80 80),Z1837,Z1837⟩,Z3018,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4366,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R Z5197 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1848,(R (R Z7241 u44 44) u108 108),Z1848,Z1848⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4736 u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R Z5352 u84 84),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z2205,(R (R Z7614 u44 44) u108 108),Z2205,Z2205⟩,Z3434⟩,⟨⟨Z489,(R (R (R Z4860 u39 39) u72 72) u103 103),Z489,Z489⟩,⟨Z1413,(R (R Z5524 u39 39) u103 103),Z1413,Z1413⟩,(R u49 Z2493 49),Z3741⟩,⟨⟨Z599,Z5059,Z599,Z599⟩,⟨(R u29 Z1569 29),(R (R Z5823 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2708 113),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4450,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1057 29),Z5228,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u102 Z282 102),(R Z4761 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1317,(R Z5403 u84 84),Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R (R Z7801 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩,⟨⟨Z508,Z4924,Z508,Z508⟩,⟨Z1445,Z5571,Z1445,Z1445⟩,(R u113 Z2518 113),Z3794⟩,⟨⟨(R Z722 u77 77),(R Z5081 u84 84),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u56 Z2794 56),Z4138⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4523 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1124 88),Z5267,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2030,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z2030,Z2030⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,Z5438,Z1347,Z1347⟩,(R u45 Z2336 45),Z3572⟩,⟨⟨Z541,Z4961,Z541,Z541⟩,⟨(R u93 Z1486 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5109,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1750 102),(R (R Z6863 u44 44) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4202⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4631 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5319 u39 39) u84 84) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z2133,Z2133⟩,Z3328⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5483 u39 39) u103 103),Z1380,Z1380⟩,(R u109 Z2411 109),Z3639⟩,⟨⟨Z560,Z5001,Z560,Z560⟩,⟨(R u93 Z1527 93),Z5693,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2612 113),Z3923⟩,⟨⟨Z934,Z5143,Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z7074 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2975 124),(R Z4286 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4398,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z5208,Z993,Z993⟩,⟨Z1856,(R (R Z7294 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z3031 124)⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4743 u39 39) u72 72) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R (R Z7715 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3455⟩,⟨⟨Z496,(R (R (R Z4878 u39 39) u72 72) u103 103),Z496,Z496⟩,⟨Z1418,Z5531,Z1418,Z1418⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5063,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z5846,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2731 u125 125),Z4062⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4471,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1961 102),(R (R Z7412 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u102 Z292 102),(R Z4770 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1327,Z5419,Z1327,Z1327⟩,(R u109 Z2313 109),Z3521⟩,⟨⟨Z512,Z4932,Z512,Z512⟩,⟨(R u124 Z1452 124),(R (R Z5590 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2525 49),Z3827⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5090,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6788 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2831,Z4147⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R (R Z5285 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u56 Z2050 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u128 Z3246 128)⟩,⟨⟨Z354,(R Z4799 u72 72),Z354,Z354⟩,⟨Z1354,Z5447,Z1354,Z1354⟩,(R u109 Z2359 109),Z3589⟩,⟨⟨Z545,Z4973,Z545,Z545⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5646,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,Z2575,Z3875⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5116,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1756 102),(R (R Z6886 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2928 113),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨Z148,(R (R Z4648 u39 39) u103 103),Z148,Z148⟩,⟨(R u88 Z1179 88),(R Z5327 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2158 u44 44),(R (R Z7481 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3337⟩,⟨⟨Z459,(R Z4827 u72 72),Z459,Z459⟩,⟨Z1386,Z5493,Z1386,Z1386⟩,(R u109 Z2424 109),Z3665⟩,⟨⟨Z564,Z5011,Z564,Z564⟩,⟨(R u93 Z1532 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2616 113),(R Z3984 u72 72)⟩,⟨⟨Z944,Z5156,Z944,Z944⟩,⟨Z1822,(R (R Z7080 u16 16) u80 80),Z1822,Z1822⟩,(R u124 Z2988 124),(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,Z5212,Z1003,Z1003⟩,⟨(R Z1865 u108 108),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z233 65),(R Z4751 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R (R Z7741 u44 44) u108 108),Z2231,Z2231⟩,Z3462⟩,⟨⟨Z500,(R Z4905 u84 84),Z500,Z500⟩,⟨Z1425,Z5537,Z1425,Z1425⟩,(R u113 Z2510 113),Z3764⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨(R u93 Z1594 93),Z6761,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u62 (R u56 Z2749 56) 62),(R (R Z4089 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4490,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5250 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u102 Z1967 102),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z302,(R Z4774 u72 72),Z302,Z302⟩,⟨Z1333,Z5426,Z1333,Z1333⟩,(R u109 Z2319 109),Z3530⟩,⟨⟨Z522,(R (R (R Z4944 u39 39) u84 84) u103 103),Z522,Z522⟩,⟨(R u29 Z1469 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2532 49),Z3842⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5096,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6801,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2837 u103 103) u120 120),Z4162⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4560 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5292,Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4805 u39 39) u72 72) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,(R (R Z5456 u39 39) u103 103),Z1358,Z1358⟩,Z2382,Z3614⟩,⟨⟨Z550,(R (R Z4983 u39 39) u103 103),Z550,Z550⟩,⟨(R u29 Z1503 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2579 49),Z3879⟩,⟨⟨Z908,Z5127,Z908,Z908⟩,⟨(R Z1788 u39 39),(R (R Z7002 u44 44) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2942 u125 125),Z4250⟩⟩,⟨⟨⟨Z161,Z4656,Z161,Z161⟩,⟨(R u88 Z1183 88),(R Z5334 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2181,Z7496,Z2181,Z2181⟩,Z3385⟩,⟨⟨Z472,(R Z4837 u72 72),Z472,Z472⟩,⟨Z1403,Z5511,Z1403,Z1403⟩,(R (R Z2457 u16 16) u44 44),Z3710⟩,⟨⟨Z573,(R (R Z5030 u39 39) u103 103),Z573,Z573⟩,⟨(R u29 Z1555 29),Z5737,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2647 56),(R Z4002 u72 72)⟩,⟨⟨Z955,(R (R Z5171 u39 39) u103 103),Z955,Z955⟩,⟨Z1830,(R (R Z7192 u16 16) u80 80),Z1830,Z1830⟩,Z3012,(R Z4312 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4439 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1010 u24 24),Z5217,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z7398 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3044⟩,⟨⟨Z258,(R Z4755 u72 72),Z258,Z258⟩,⟨(R u93 Z1299 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u108 108),(R (R Z7779 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3489⟩,⟨⟨Z504,(R (R Z4913 u39 39) u103 103),Z504,Z504⟩,⟨(R Z1439 u60 60),(R (R Z5560 u39 39) u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u113 Z2514 113),Z3771⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5075 u84 84),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2787,Z4118⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),Z5258,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 Z1973 102),(R (R Z7421 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z323 u39 39),(R Z4783 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1342,Z5433,Z1342,Z1342⟩,(R u45 Z2330 45),Z3540⟩,⟨⟨Z531,Z4954,Z531,Z531⟩,⟨(R u29 Z1477 29),Z5612,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2552 113),Z3854⟩,⟨⟨Z830,Z5103,Z830,Z830⟩,⟨Z1712,Z6837,Z1712,Z1712⟩,(R u56 Z2846 56),Z4172⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4624 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,Z5302,Z1164,Z1164⟩,⟨(R u109 Z2115 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3321⟩,⟨⟨(R u1 Z408 1),(R Z4813 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R (R Z5465 u39 39) u103 103),Z1369,Z1369⟩,(R u45 Z2394 45),Z3618⟩,⟨⟨Z556,Z4991,Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5686 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨(R Z930 u84 84),Z5133,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z7069 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u62 Z2963 62),(R Z4268 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4708,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1193,(R Z5341 u84 84),Z1193,Z1193⟩,⟨(R Z2186 u108 108),Z7583,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3399⟩,⟨⟨Z478,(R Z4848 u72 72),Z478,Z478⟩,⟨Z1409,Z5516,Z1409,Z1409⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3733⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5041,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1565 29),(R (R Z5767 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2677 u84 84) u120 120),(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨Z980,Z5182,Z980,Z980⟩,⟨Z1841,(R (R Z7197 u16 16) u80 80),Z1841,Z1841⟩,Z3019,(R (R Z4339 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4370,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,(R (R (R Z5200 u39 39) u84 84) u103 103),Z988,Z988⟩,⟨Z1850,Z7245,Z1850,Z1850⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4738 u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2209,Z7618,Z2209,Z2209⟩,Z3451⟩,⟨⟨Z491,(R Z4863 u72 72),Z491,Z491⟩,⟨Z1414,Z5525,Z1414,Z1414⟩,(R u49 Z2497 49),Z3756⟩,⟨⟨Z605,Z5060,Z605,Z605⟩,⟨(R u93 Z1580 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2714 113),(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,Z5229,Z1065,Z1065⟩,⟨(R u102 Z1951 102),(R (R Z7405 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u102 Z283 102),(R Z4767 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1321,(R Z5407 u84 84),Z1321,Z1321⟩,(R u45 Z2298 45),Z3506⟩,⟨⟨Z509,Z4925,Z509,Z509⟩,⟨(R u124 Z1446 124),Z5572,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2519 113),Z3799⟩,⟨⟨Z724,(R Z5083 u84 84),Z724,Z724⟩,⟨(R u128 (R u88 Z1641 88) 128),(R (R Z6785 u16 16) u80 80),(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,(R u56 Z2796 56),Z4140⟩⟩,⟨⟨⟨Z88,(R (R Z4524 u39 39) u103 103),Z88,Z88⟩,⟨(R u88 Z1125 88),(R (R Z5269 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u56 Z2047 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3237 u61 61)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4792 u72 72) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,Z5442,Z1349,Z1349⟩,(R u62 (R u45 Z2339 45) 62),Z3575⟩,⟨⟨Z542,Z4965,Z542,Z542⟩,⟨(R u93 Z1489 93),Z5633,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5110,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1751 102),(R (R Z6864 u44 44) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u49 Z2895 49),Z4205⟩⟩,⟨⟨⟨Z141,(R (R Z4632 u39 39) u103 103),Z141,Z141⟩,⟨(R Z1173 u24 24),(R Z5321 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z2136,Z2136⟩,Z3331⟩,⟨⟨(R u65 Z447 65),(R Z4819 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5487 u39 39) u103 103),Z1381,Z1381⟩,(R u109 Z2412 109),Z3641⟩,⟨⟨Z561,(R (R Z5004 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1528 93),Z5697,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2613 113),Z3947⟩,⟨⟨Z936,Z5147,Z936,Z936⟩,⟨Z1818,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1818,Z1818⟩,(R u124 Z2976 124),(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4404,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,Z5209,Z997,Z997⟩,⟨Z1857,(R (R Z7296 u16 16) u80 80),Z1857,Z1857⟩,(R u124 Z3032 124)⟩,⟨⟨(R u65 Z221 65),(R Z4744 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z5366 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2214 u44 44),(R (R Z7716 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3456⟩,⟨⟨Z497,(R (R (R Z4882 u39 39) u72 72) u103 103),Z497,Z497⟩,⟨Z1419,Z5532,Z1419,Z1419⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R Z615 u108 108),(R (R Z5065 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1591 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2734,Z4070⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4482 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1962 102),(R (R Z7413 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u102 Z293 102),(R Z4771 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1328,(R (R Z5423 u39 39) u103 103),Z1328,Z1328⟩,(R u109 Z2314 109),Z3524⟩,⟨⟨Z513,Z4936,Z513,Z513⟩,⟨(R u124 Z1455 124),Z5591,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2526 49),Z3829⟩,⟨⟨(R Z750 u13 13),Z5091,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6789 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4551,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1135 88),(R (R Z5286 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u102 Z2067 102),(R (R Z7444 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R Z3263 u125 125)⟩,⟨⟨Z357,(R Z4800 u72 72),Z357,Z357⟩,⟨Z1355,Z5448,Z1355,Z1355⟩,(R u109 (R u102 Z2360 102) 109),Z3591⟩,⟨⟨Z546,Z4974,Z546,Z546⟩,⟨Z1500,(R (R Z5655 u39 39) u103 103),Z1500,Z1500⟩,(R u49 Z2576 49),Z3876⟩,⟨⟨Z883,Z5117,Z883,Z883⟩,⟨(R u102 Z1757 102),Z6907,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2933 113),Z4226⟩⟩,⟨⟨⟨Z158,Z4650,Z158,Z158⟩,⟨(R u88 Z1180 88),(R Z5328 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2159 u44 44),(R (R Z7484 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3339⟩,⟨⟨Z465,(R Z4828 u72 72),Z465,Z465⟩,⟨Z1392,Z5494,Z1392,Z1392⟩,(R Z2433 u103 103),Z3668⟩,⟨⟨Z565,(R (R Z5013 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1534 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2617 113),(R Z3991 u72 72)⟩,⟨⟨Z945,(R (R Z5165 u39 39) u103 103),Z945,Z945⟩,⟨Z1824,(R (R Z7145 u44 44) u108 108),Z1824,Z1824⟩,(R Z2997 u126 126),(R Z4295 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4423,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R (R Z5214 u39 39) u103 103),Z1004,Z1004⟩,⟨(R Z1866 u108 108),(R (R Z7346 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3037⟩,⟨⟨(R Z244 u77 77),(R (R Z4752 u72 72) u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R Z5377 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z7748 u44 44) u108 108),Z2232,Z2232⟩,Z3464⟩,⟨⟨Z501,Z4906,Z501,Z501⟩,⟨Z1427,Z5541,Z1427,Z1427⟩,(R u113 Z2511 113),Z3765⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5072,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u102 Z2770 102),(R (R Z4090 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4492,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z5252,Z1105,Z1105⟩,⟨(R u102 Z1969 102),(R (R Z7417 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z305,(R (R (R Z4776 u39 39) u72 72) u103 103),Z305,Z305⟩,⟨Z1335,Z5430,Z1335,Z1335⟩,(R u109 Z2322 109),Z3531⟩,⟨⟨Z524,(R Z4947 u84 84),Z524,Z524⟩,⟨(R u29 Z1470 29),Z5603,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2549 113),Z3847⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5097,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6811 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2838 u103 103) u120 120),Z4164⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5293,Z1141,Z1141⟩,⟨(R u45 Z2096 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4806 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1359,Z5457,Z1359,Z1359⟩,(R u45 Z2383 45),Z3615⟩,⟨⟨Z551,Z4985,Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5680 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2586 49),Z3880⟩,⟨⟨Z926,(R (R Z5130 u39 39) u103 103),Z926,Z926⟩,⟨Z1799,(R (R Z7009 u44 44) u108 108),Z1799,Z1799⟩,Z2946,(R Z4256 u84 84)⟩⟩,⟨⟨⟨Z165,Z4670,Z165,Z165⟩,⟨(R u88 Z1184 88),(R Z5335 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2183 u108 108),(R (R Z7515 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3393⟩,⟨⟨Z475,(R Z4838 u72 72),Z475,Z475⟩,⟨Z1406,(R (R Z5513 u39 39) u103 103),Z1406,Z1406⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3716⟩,⟨⟨Z579,(R (R Z5031 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 Z1556 29),(R (R Z5761 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2652 u60 60),(R Z4003 u72 72)⟩,⟨⟨Z958,Z5173,Z958,Z958⟩,⟨Z1831,(R (R Z7194 u16 16) u80 80),Z1831,Z1831⟩,Z3016,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4442,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1015 u24 24),Z5221,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1871,(R (R Z7400 u16 16) u80 80),Z1871,Z1871⟩,Z3051⟩,⟨⟨Z261,(R Z4756 u72 72),Z261,Z261⟩,⟨Z1304,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R (R Z7797 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3493⟩,⟨⟨Z505,Z4916,Z505,Z505⟩,⟨Z1440,(R (R Z5561 u39 39) u103 103),Z1440,Z1440⟩,(R u113 Z2515 113),Z3773⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5076 u84 84),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u56 Z2789 56),Z4124⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4511,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),(R (R Z5260 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1974 102),(R (R Z7434 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z3211⟩,⟨⟨Z340,(R (R Z4785 u72 72) u84 84),Z340,Z340⟩,⟨Z1343,(R (R Z5435 u39 39) u103 103),Z1343,Z1343⟩,(R u62 (R u45 Z2332 45) 62),Z3542⟩,⟨⟨Z532,Z4955,Z532,Z532⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5625 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2553 113),Z3855⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5104,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1735 u38 38),(R (R Z6841 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u56 Z2852 56),Z4188⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4625 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),Z5306,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3323⟩,⟨⟨(R u65 Z434 65),(R Z4814 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5472,Z1370,Z1370⟩,(R u45 Z2395 45),Z3619⟩,⟨⟨Z557,Z4992,Z557,Z557⟩,⟨(R u29 Z1508 29),Z5687,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2603 113),Z3884⟩,⟨⟨(R Z931 u84 84),Z5137,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z7071 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u62 Z2964 62),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4733 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1200,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1200,Z1200⟩,⟨Z2187,(R (R Z7590 u44 44) u108 108),Z2187,Z2187⟩,Z3417⟩,⟨⟨Z483,(R (R (R Z4851 u39 39) u72 72) u103 103),Z483,Z483⟩,⟨Z1410,Z5520,Z1410,Z1410⟩,(R u128 Z2469 128),Z3735⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5046,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1566 29),(R (R Z5817 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2681,(R Z4023 u72 72)⟩,⟨⟨(R Z983 u84 84),Z5186,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1844 u44 44),(R (R Z7199 u16 16) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z3020 u60 60),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4391 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R Z5203 u84 84),Z991,Z991⟩,⟨Z1851,(R (R Z7258 u44 44) u108 108),Z1851,Z1851⟩,(R u124 Z3029 124)⟩,⟨⟨(R u1 Z195 1),(R Z4739 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z5358 u84 84),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2210 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3452⟩,⟨⟨Z492,(R (R (R Z4876 u39 39) u72 72) u103 103),Z492,Z492⟩,⟨Z1415,Z5526,Z1415,Z1415⟩,(R u49 Z2502 49),Z3758⟩,⟨⟨(R Z612 u80 80),Z5061,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5831 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2719 113),Z4050⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4466,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z5230,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1956 102),(R (R Z7406 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z290,(R (R Z4768 u72 72) u84 84),Z290,Z290⟩,⟨Z1322,(R Z5411 u84 84),Z1322,Z1322⟩,(R u45 Z2302 45),Z3512⟩,⟨⟨Z510,Z4926,Z510,Z510⟩,⟨(R u124 Z1449 124),Z5576,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2521 113),Z3823⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5088,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 (R u88 Z1647 88) 128),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,Z2802,Z4144⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4526,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1132 88),Z5271,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2048,(R (R Z7439 u16 16) u80 80),Z2048,Z2048⟩,(R u128 Z3242 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4794 u72 72) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,Z5443,Z1350,Z1350⟩,(R u109 Z2356 109),Z3582⟩,⟨⟨Z543,Z4966,Z543,Z543⟩,⟨(R u93 Z1490 93),Z5638,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2558 113),Z3873⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5114,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R (R Z6867 u44 44) u108 108),Z1753,Z1753⟩,(R u49 Z2913 49),Z4206⟩⟩,⟨⟨⟨Z146,(R (R Z4646 u39 39) u103 103),Z146,Z146⟩,⟨(R u88 Z1175 88),(R Z5322 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2156,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2156,Z2156⟩,Z3333⟩,⟨⟨(R u65 Z452 65),(R Z4825 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5488,Z1382,Z1382⟩,(R u109 Z2420 109),Z3649⟩,⟨⟨Z562,Z5005,Z562,Z562⟩,⟨(R u93 Z1529 93),Z5701,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2614 113),(R Z3975 u72 72)⟩,⟨⟨Z941,(R (R Z5149 u39 39) u103 103),Z941,Z941⟩,⟨Z1819,(R (R Z7076 u16 16) u80 80),Z1819,Z1819⟩,(R u124 Z2986 124),(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z5210,Z998,Z998⟩,⟨Z1860,(R (R Z7297 u16 16) u80 80),Z1860,Z1860⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z226 65),(R Z4746 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,(R Z5368 u84 84),Z1278,Z1278⟩,⟨Z2229,Z7718,Z2229,Z2229⟩,Z3458⟩,⟨⟨Z498,(R Z4888 u72 72),Z498,Z498⟩,⟨Z1421,(R (R Z5534 u39 39) u103 103),Z1421,Z1421⟩,(R u113 Z2508 113),Z3762⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5066,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1592 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u62 (R u56 Z2736 56) 62),Z4074⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4483 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z5246,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1963 102),(R (R Z7414 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z294 u72 72),(R Z4772 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,Z5424,Z1330,Z1330⟩,(R u109 Z2315 109),Z3527⟩,⟨⟨Z518,(R Z4937 u84 84),Z518,Z518⟩,⟨(R u124 Z1458 124),Z5593,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2527 49),Z3830⟩,⟨⟨Z768,(R (R Z5094 u39 39) u103 103),Z768,Z768⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6795,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2835 u120 120),(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4552,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1136 88),(R (R Z5287 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z360,(R Z4801 u72 72),Z360,Z360⟩,⟨Z1356,Z5449,Z1356,Z1356⟩,(R u109 Z2362 109),Z3595⟩,⟨⟨Z547,Z4979,Z547,Z547⟩,⟨(R u29 Z1501 29),Z5656,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2577 49),Z3877⟩,⟨⟨Z894,(R (R Z5119 u39 39) u103 103),Z894,Z894⟩,⟨Z1762,(R (R Z6935 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2934 113),Z4230⟩⟩,⟨⟨⟨Z159,Z4652,Z159,Z159⟩,⟨(R u88 Z1181 88),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2171,(R (R Z7494 u44 44) u108 108),Z2171,Z2171⟩,Z3357⟩,⟨⟨Z466,(R (R (R Z4830 u39 39) u72 72) u103 103),Z466,Z466⟩,⟨Z1400,Z5498,Z1400,Z1400⟩,Z2435,Z3703⟩,⟨⟨Z567,Z5016,Z567,Z567⟩,⟨(R Z1552 u126 126),(R (R Z5727 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,Z2626,(R Z3992 u72 72)⟩,⟨⟨Z953,(R (R Z5166 u39 39) u103 103),Z953,Z953⟩,⟨Z1825,(R (R Z7189 u16 16) u80 80),Z1825,Z1825⟩,Z2999,(R Z4296 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4426,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5215,Z1005,Z1005⟩,⟨(R Z1868 u108 108),Z7349,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3038⟩,⟨⟨Z247,(R Z4753 u72 72),Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R (R Z7769 u44 44) u108 108),Z2235,Z2235⟩,Z3465⟩,⟨⟨Z502,Z4908,Z502,Z502⟩,⟨Z1430,(R (R Z5543 u39 39) u103 103),Z1430,Z1430⟩,(R u113 Z2512 113),Z3767⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5073 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1606,Z6766,Z1606,Z1606⟩,(R u102 Z2779 102),(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4494,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),Z5253,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1971 102),(R (R Z7418 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z308,(R Z4777 u72 72),Z308,Z308⟩,⟨Z1336,Z5431,Z1336,Z1336⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3536⟩,⟨⟨Z525,Z4952,Z525,Z525⟩,⟨(R u29 Z1473 29),Z5607,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2550 113),Z3850⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5101,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6813,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u56 Z2841 56),Z4168⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4622 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5297,Z1146,Z1146⟩,⟨Z2107,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2107,Z2107⟩,Z3317⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4808 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,(R u45 Z2385 45),Z3616⟩,⟨⟨Z554,Z4986,Z554,Z554⟩,⟨(R u29 Z1505 29),(R (R Z5681 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨Z927,Z5131,Z927,Z927⟩,⟨Z1800,(R (R Z7053 u16 16) u80 80),Z1800,Z1800⟩,(R u62 Z2952 62),(R Z4262 u84 84)⟩⟩,⟨⟨⟨Z176,Z4690,Z176,Z176⟩,⟨Z1186,(R Z5339 u84 84),Z1186,Z1186⟩,⟨(R Z2184 u108 108),Z7517,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3395⟩,⟨⟨Z476,(R (R (R Z4841 u39 39) u72 72) u103 103),Z476,Z476⟩,⟨Z1407,Z5514,Z1407,Z1407⟩,(R (R Z2459 u16 16) u64 64),Z3719⟩,⟨⟨(R Z586 u16 16),(R (R Z5035 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 Z2662 124),(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨Z960,Z5177,Z960,Z960⟩,⟨Z1834,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1834,Z1834⟩,Z3017,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5223,Z1042,Z1042⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z7402 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z270 u38 38),(R Z4757 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1307,(R Z5398 u84 84),Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R (R Z7798 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3495⟩,⟨⟨Z506,Z4920,Z506,Z506⟩,⟨Z1442,(R (R Z5565 u39 39) u103 103),Z1442,Z1442⟩,(R u113 Z2516 113),Z3774⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5077 u84 84),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6782 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u56 Z2791 56),(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4521 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),Z5261,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 Z1975 102),(R (R Z7435 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z343,(R (R Z4786 u72 72) u84 84),Z343,Z343⟩,⟨Z1344,Z5436,Z1344,Z1344⟩,(R u45 Z2333 45),Z3559⟩,⟨⟨Z536,(R (R Z4958 u39 39) u103 103),Z536,Z536⟩,⟨(R u93 Z1484 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2554 113),Z3857⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5107 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z6849 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4196⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4627 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),(R Z5314 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z4815 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1374,(R (R Z5481 u39 39) u103 103),Z1374,Z1374⟩,(R u45 Z2398 45),Z3620⟩,⟨⟨Z558,(R (R Z4994 u39 39) u103 103),Z558,Z558⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5688,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨(R Z932 u84 84),(R (R Z5140 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z7072 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u62 Z2965 62),(R (R (R Z4282 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4734 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1229 88),(R Z5347 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2188 u108 108),(R (R Z7598 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3430⟩,⟨⟨Z486,(R Z4852 u72 72),Z486,Z486⟩,⟨Z1411,Z5521,Z1411,Z1411⟩,(R u128 Z2475 128),Z3737⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5050,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1567 29),(R (R Z5818 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2682 49),(R Z4026 u72 72)⟩,⟨⟨(R Z984 u84 84),(R Z5193 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1845,Z7212,Z1845,Z1845⟩,(R Z3021 u60 60),Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24601 ok24601)
