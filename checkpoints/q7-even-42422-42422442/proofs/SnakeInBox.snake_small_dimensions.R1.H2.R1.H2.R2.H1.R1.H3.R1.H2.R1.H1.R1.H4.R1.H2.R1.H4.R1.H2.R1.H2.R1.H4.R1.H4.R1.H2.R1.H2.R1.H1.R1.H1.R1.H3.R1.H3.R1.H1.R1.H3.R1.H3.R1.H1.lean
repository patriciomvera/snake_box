import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s23772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 1130538758749208632) (lf 11745419399) (lf 11745419399)) (node (lf 8560226109437932765320) (lf 13960265798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059)) (node (node (lf 13490004101) (lf 109962706092076) (lf 13490004101) (lf 13490004101)) (node (lf 1089971177462849682) (lf 17180983304) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510330671253) (lf 936857587298123844) (lf 121510330671253) (lf 121510330671253)) (lf 1112522164304265398)) (node (node (lf 29139004497941) (lf 9298113888429124780108) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 8707836057283482812428) (lf 12953526425) (lf 12953526425)) (lf 778333) (lf 3178789)) (node (node (lf 48929945329673) (lf 1130504671606538262) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575609) (lf 1153030366190682132) (lf 12953575609) (lf 12953575609)) (lf 9445746397716005191888) (lf 3473761))) (node (node (node (lf 1409392645) (lf 109961632350236) (lf 1409392645) (lf 1409392645)) (node (lf 1908873) (lf 140754334302278) (lf 1908873) (lf 1908873)) (node (lf 130305886871749) (lf 129756868477016) (lf 130305886871749) (lf 130305886871749)) (lf 1067481769849749676)) (node (node (lf 5167620109) (lf 112161863598126) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025301) (lf 8707745983091911983112) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 1153049061109858372) (lf 135804250415315) (lf 135804250415315)) (lf 9445872513900345131228)) (node (node (lf 99516339626117) (lf 10402988040) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 129751902421006) (lf 1564827) (lf 1564827)) (lf 1728667) (lf 3424565)) (node (node (lf 972861642219094152) (lf 1704091) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276964864197) (lf 17181098006) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7315726437) (lf 3457393))) (node (node (node (lf 1105927) (lf 8264925058224903012382) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059404) (lf 140754334580840) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1504253957554880526) (lf 17181884534) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 7986913395)) (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 140751448113160) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1153049061244076102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 1130484879725854732) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 936857583674245134) (lf 4094009373) (lf 4094009373)) (lf 16980386013) (lf 3547567)) (node (node (lf 121506572181645) (lf 2097307) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 13959987236) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3441021))) (node (node (node (lf 13355835527) (lf 116558836432926) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 936831194992132104) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 1153040263003439142) (lf 1744981) (lf 1744981)) (lf 139104664461493)) (node (node (lf 149534520999944) (lf 109964048269376) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953558581) (lf 7305586270103599759372) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509781) (lf 1099008065410072684) (lf 123709622509781) (lf 123709622509781)) (lf 3178773)) (node (node (lf 118209782210711) (lf 16845537300) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 1153052356020912142) (lf 4228309039) (lf 4228309039)) (lf 15101321375) (lf 3490127)) (node (node (lf 8191210140077751713934) (lf 1130512369261789222) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 108863999754296) (lf 128107132035271) (lf 128107132035271)) (lf 15638257863) (lf 98966247473176)))) (node (node (node (node (lf 1106053) (lf 6715389547731715719196) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1130531062973005892) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 130855172161606) (lf 1663051) (lf 1663051)) (lf 59930564993069)) (node (node (lf 1006739467) (lf 116559775957036) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 7305658325498614562824) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406036) (lf 1153030369411907652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1024123)) (node (node (lf 83418980840614172431630340) (lf 117661971955796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516147) (lf 8781316789903305113614) (lf 516147) (lf 516147)) (lf 778315) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 1130533258909286422) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17248559289) (lf 140751448211476) (lf 17248559289) (lf 17248559289)) (lf 1153045214564909264) (lf 3162467))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (node (lf 3020251147) (lf 138004682899566) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 129757942218856) (lf 114912724033677) (lf 114912724033677)) (lf 7449960495)) (node (node (lf 95118293049483) (lf 138550143057966) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 7969885227341442498568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 972891882009591878) (lf 135804250415303) (lf 135804250415303)) (lf 9335178535360133824700)) (node (node (lf 7822122132367603810436) (lf 1130511267736879112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056371) (lf 8781388847497343172622) (lf 2056371) (lf 2056371)) (lf 6510321749) (lf 3277113)) (node (node (lf 972878684850651272) (lf 15570526312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1026937276964839556) (lf 936856484699471894) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315693637) (lf 3424627))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 1130538762373087342) (lf 15906218149) (lf 15906218149)) (node (lf 15034097868) (lf 1153049058962374692) (lf 15034097868) (lf 15034097868)) (lf 16443662515)) (node (node (lf 385039) (lf 138550545711156) (lf 385039) (lf 385039)) (node (lf 135802102669463) (lf 9002983960264349253640) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 1044953874765250648) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 118207768879251) (lf 1130537656284774412) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 1153030365788028942) (lf 12953559197) (lf 12953559197)) (lf 14832803997) (lf 3342661)) (node (node (lf 990895282651873420) (lf 1130511269615927332) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745223) (lf 135250937036836) (lf 57730333745223) (lf 57730333745223)) (lf 1892455) (lf 3383707))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (node (lf 1433773) (lf 90169080578056) (lf 1433773) (lf 1433773)) (node (lf 64327135043605) (lf 7969876246530466807864) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596)) (node (node (lf 18253709320) (lf 116561118134336) (lf 18253709320) (lf 18253709320)) (node (lf 1405154423445291032) (lf 108861046964236) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509721) (lf 8707908156658962727000) (lf 123709622509721) (lf 123709622509721)) (lf 3424537)) (node (node (lf 7896026205551489900690) (lf 1130512368053829652) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575599) (lf 101165002326036) (lf 12953575599) (lf 12953575599)) (lf 1585320401457348696) (lf 3359063)) (node (node (lf 10773348927599370608644) (lf 1130533259983028262) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128106595147913) (lf 130854232637496) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (node (lf 1908903) (lf 1130538759554515012) (lf 1908903) (lf 1908903)) (node (lf 15772246155) (lf 14497218648) (lf 15772246155) (lf 15772246155)) (lf 68726792233005)) (node (node (lf 11476787339) (lf 138550008840236) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 1153012773199069192) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 1071971073677705284) (lf 1761367) (lf 1761367)) (lf 2056427)) (node (node (lf 99516339626131) (lf 1753174) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 90169483231246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2056413) (lf 3309863)) (node (node (lf 119307280507029) (lf 16845668388) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940561512800755716) (lf 101165136543766) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1892581) (lf 3178857))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 1130534362850115672) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 17181769832) (lf 130305886822541) (lf 130305886822541)) (lf 16040935654)) (node (node (lf 112710479093893) (lf 7896026217641687826484) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 9076689871766028861448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1098992671576195142) (lf 118211661586583) (lf 118211661586583)) (lf 141304157438144)) (node (node (lf 7822230220957885309060) (lf 1130522262853320712) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 8781478919489890746382) (lf 1548349) (lf 1548349)) (lf 6241820749) (lf 3522875)) (node (node (lf 221195) (lf 15973179502) (lf 221195) (lf 221195)) (node (lf 127008023060679) (lf 140751448227862) (lf 127008023060679) (lf 127008023060679)) (lf 6778560549) (lf 3162487))) (node (node (node (lf 4764917767) (lf 105563719991326) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 8781289765007005958152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 1153030367398641702) (lf 5839167571) (lf 5839167571)) (lf 68727329415221)) (node (node (lf 96217938911367) (lf 109963377180726) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 9076842994153359736840) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 1108004269548552280) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 100615582834823) (lf 16845488142) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 140751448162318) (lf 16980091061) (lf 16980091061)) (lf 1826911) (lf 3293511)) (node (node (lf 10551960982613777399830) (lf 1130533259848810532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933166948361) (lf 13960003622) (lf 48933166948361) (lf 48933166948361)) (lf 7047274535) (lf 7895918115857467949080))) (node (node (node (lf 4899020805) (lf 95669054717996) (lf 4899020805) (lf 4899020805)) (node (lf 12886327468) (lf 108860778528776) (lf 12886327468) (lf 12886327468)) (node (lf 134704738771155) (lf 1153030368606601272) (lf 134704738771155) (lf 134704738771155)) (lf 1135041811574325428)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 129751768203276) (lf 12416639157) (lf 12416639157)) (node (lf 119311307448473) (lf 1153056759033544792) (lf 119311307448473) (lf 119311307448473)) (lf 3473693)) (node (node (lf 1253401) (lf 1130533258775068692) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 127553281785876) (lf 12819226783) (lf 12819226783)) (lf 193520556802136) (lf 3440987)) (node (node (lf 15369412773) (lf 1130511270958104632) (lf 15369412773) (lf 15369412773)) (node (lf 128107668906181) (lf 13960249412) (lf 128107668906181) (lf 128107668906181)) (lf 9076870068535266164902) (lf 112160387203096)))) (node (node (node (node (lf 872488965) (lf 7527136358968959959068) (lf 872488965) (lf 872488965)) (node (lf 15637880997) (lf 1130533262130511942) (lf 15637880997) (lf 15637880997)) (node (lf 12249124504285601153036) (lf 16376266868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127590605)) (node (node (lf 1155085) (lf 100067235512366) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 7305793433487435923464) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 8560262135479863541828) (lf 65426780905495) (lf 65426780905495)) (lf 114852565098911132447113276)) (node (node (lf 117108525703317) (lf 1130480481410842632) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548443) (lf 108861181181966) (lf 1548443) (lf 1548443)) (lf 2056415) (lf 3522861)) (node (node (lf 119307280490633) (lf 13154607172) (lf 119307280490633) (lf 119307280490633)) (node (lf 112713432342661) (lf 127553416003606) (lf 112713432342661) (lf 112713432342661)) (lf 1990887) (lf 3342697))) (node (node (node (lf 13221601413) (lf 94568603549726) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1130533264412213352) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 135255903092846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407344877742)) (node (node (lf 918820095354028164) (lf 105565196386356) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34638441930791) (lf 1062963870396416008) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 9002983994349209714758) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 47830836387863) (lf 1130537656016338952) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389140541) (lf 7969876223440722624526) (lf 8389140541) (lf 8389140541)) (lf 6241755165) (lf 3440961)) (node (node (lf 1269899) (lf 16510050422) (lf 1269899) (lf 1269899)) (node (lf 117661167575174) (lf 1153052356557783062) (lf 117661167575174) (lf 117661167575174)) (lf 15638241445) (lf 3187075))) (node (node (node (lf 11208302727) (lf 9298077834343338311710) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 8707529810309797806088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295916691) (lf 1098992669428711462) (lf 14295916691) (lf 14295916691)) (lf 13724904574675183108148)) (node (node (lf 95668115988618) (lf 9298122883533751631926) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076626847213796245654) (lf 1153052355618258952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 1099005866386817128) (lf 48933972287513) (lf 48933972287513)) (lf 3440913)) (node (node (lf 118208171532435) (lf 1130531059349127182) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 1153040261392826382) (lf 1564735) (lf 1564735)) (lf 778327) (lf 3490125)) (node (node (lf 855771350710796430) (lf 140748495478820) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119310502125765) (lf 130853024677926) (lf 119310502125765) (lf 119310502125765)) (lf 7986798631) (lf 94568200896536))) (node (node (node (lf 110511187370119) (lf 100067101294636) (lf 110511187370119) (lf 110511187370119)) (node (lf 12148170899) (lf 129751499767816) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1071971072872398904) (lf 134704738771141) (lf 134704738771141)) (lf 135805189939383)) (node (node (lf 14161207443) (lf 117661166649416) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1153011673955860492) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905638552) (lf 1153056760509939822) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3408159)) (node (node (lf 31337759301641) (lf 10403102742) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047702584) (lf 135249863294996) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 123709890961617) (lf 3318163)) (node (node (lf 1324114368627269638) (lf 1130531062167699512) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119311039013001) (lf 130855037943876) (lf 119311039013001) (lf 119311039013001)) (lf 15638241481) (lf 9298122867041077215256))))) (node (node (node (node (node (lf 155653) (lf 7822131141761518780444) (lf 155653) (lf 155653)) (node (lf 12282290311) (lf 1130512371275055172) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 118760544075846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15772246187)) (node (node (lf 13490135177) (lf 109962706092076) (lf 13490135177) (lf 13490135177)) (node (lf 1482805) (lf 7969732104954111623176) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7969885260326791331908) (lf 134704470204565) (lf 134704470204565)) (lf 135805122822326)) (node (node (lf 46731190542357) (lf 138552156323916) (lf 46731190542357) (lf 46731190542357)) (node (lf 864792845495992472) (lf 9076770938758344933388) (lf 864792845495992472) (lf 864792845495992472)) (lf 761931) (lf 3195173)) (node (node (lf 48932092846101) (lf 1130511268676403222) (lf 48932092846101) (lf 48932092846101)) (node (lf 17248559295) (lf 972891878654148628) (lf 17248559295) (lf 17248559295)) (lf 1013431976714764496) (lf 3490145))) (node (node (node (lf 2483134469) (lf 7822338307344378200092) (lf 2483134469) (lf 2483134469)) (node (lf 15637880969) (lf 118761215713368) (lf 15637880969) (lf 15637880969)) (node (lf 112713566560397) (lf 130856380121176) (lf 112713566560397) (lf 112713566560397)) (lf 1135037413930401964)) (node (node (lf 5167751181) (lf 116559910174766) (lf 5167751181) (lf 5167751181)) (node (lf 103915996881045) (lf 9002893888271801679880) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1153052359644790852) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345131196)) (node (node (lf 117110136348821) (lf 1130493675550572552) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 130851414065166) (lf 2056383) (lf 2056383)) (lf 2056395) (lf 3408183)) (node (node (lf 972878684850667668) (lf 2056400) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 954875284611965060) (lf 7305658333195195957270) (lf 954875284611965060) (lf 954875284611965060)) (lf 7852597349) (lf 3482023))) (node (node (node (lf 1006706695) (lf 95668115193886) (lf 1006706695) (lf 1006706695)) (node (lf 11611234445) (lf 1130534364192292972) (lf 11611234445) (lf 11611234445)) (node (lf 1504262754990112782) (lf 1153029267752779812) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 111830139851395719213236274)) (node (node (lf 3154239495) (lf 116560312827956) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 8560262102494514708488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1153052359779008582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 84023517546408279848181766) (lf 1130494775330652172) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389107757) (lf 7969885230639977381902) (lf 8389107757) (lf 8389107757)) (lf 15101304989) (lf 3178821)) (node (node (lf 846763051944411276) (lf 2097403) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964805) (lf 118758262374436) (lf 48933166964805) (lf 48933166964805)) (lf 16443547813) (lf 3473789))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 7969669054559328321544) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610181) (lf 8707908129171172032550) (lf 64327403610181) (lf 64327403610181)) (lf 139104664330421)) (node (node (lf 149534520999944) (lf 7822338327135587500096) (lf 149534520999944) (lf 149534520999944)) (node (lf 31339772813337) (lf 7969669056758351577100) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764553) (lf 1108016364176457838) (lf 119311441764553) (lf 119311441764553)) (lf 3277077)) (node (node (lf 118209782145159) (lf 1130493676355878932) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 1153055654555844622) (lf 4228309023) (lf 4228309023)) (lf 14967038111) (lf 3539279)) (node (node (lf 1351717) (lf 138002669289510) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 13960151096) (lf 114912455614601) (lf 114912455614601)) (lf 15638257831) (lf 7379517368183718068248)))) (node (node (node (node (lf 1138821) (lf 94568469331996) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 1130533261996294212) (lf 1368229) (lf 1368229)) (node (lf 630859) (lf 134153707094086) (lf 630859) (lf 630859)) (lf 8389501005)) (node (node (lf 9597722763) (lf 116559775957036) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 936839991085285384) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 972891881875374148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007731)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (node (lf 516139) (lf 82472901722126) (lf 516139) (lf 516139)) (lf 104576584825608356753915930) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 1130534358420930582) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1153027620231151800) (lf 8707836061681529323540) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1153045214430691536) (lf 3195235))) (node (node (node (lf 4630814725) (lf 9298113862040845713436) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 138005085552756) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 130857453863016) (lf 130306155323533) (lf 130306155323533)) (lf 7449927727)) (node (node (lf 112710479093899) (lf 1425454) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 8560181037701221892104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1044949476047650886) (lf 119311441649815) (lf 119311441649815)) (lf 141304224555201)) (node (node (lf 7822230220957885309074) (lf 1130512367248523272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 1153011674090078222) (lf 1400987) (lf 1400987)) (lf 6510321741) (lf 3359035)) (node (node (lf 237595) (lf 16846225512) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 936857584211116054) (lf 1630279) (lf 1630279)) (lf 7315693605) (lf 3539315))) (node (node (node (lf 1543626759) (lf 100066161770526) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 1130538762775740532) (lf 12684992653) (lf 12684992653)) (node (lf 15034097864) (lf 936849888703348774) (lf 15034097864) (lf 15034097864)) (lf 16577880275)) (node (node (lf 25840603750411) (lf 105565330604086) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617327796375) (lf 9076770936559321677832) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1062968273274765400) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 87421443301511) (lf 1130538755796418572) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980123837) (lf 1062963870799069198) (lf 16980123837) (lf 16980123837)) (lf 16980353229) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 891802896575283236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 17181212708) (lf 48933166964745) (lf 48933166964745)) (lf 7449944167) (lf 85772107743256))) (node (node (node (lf 1677795335) (lf 1294366) (lf 1677795335) (lf 1677795335)) (node (lf 12953444525) (lf 91268592222216) (lf 12953444525) (lf 12953444525)) (node (lf 102762089264516544363790356) (lf 1153029269094957112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513849524)) (node (node (lf 1204243) (lf 9298113881832055013440) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 13959790604) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441666201) (lf 9076843038133824847960) (lf 119311441666201) (lf 119311441666201)) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 138002669142036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575583) (lf 108861583835156) (lf 12953575583) (lf 12953575583)) (lf 1585320401457348696) (lf 3424599)) (node (node (lf 12148121765) (lf 1130534359494672422) (lf 12148121765) (lf 12148121765)) (node (lf 119311039013061) (lf 135252279214136) (lf 119311039013061) (lf 119311039013061)) (lf 16577781959) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 7084369465202851627036) (lf 1204363) (lf 1204363)) (node (lf 1515685) (lf 140754334285892) (lf 1515685) (lf 1515685)) (node (lf 128656552321162) (lf 15570960488) (lf 128656552321162) (lf 128656552321162)) (lf 139104127639757)) (node (node (lf 13624270987) (lf 1409068) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 936849886690082824) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1098992671441977412) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 117108525670547) (lf 1835104) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 91268994875406) (lf 1564861) (lf 1564861)) (lf 1810587) (lf 3326247)) (node (node (lf 119307280507017) (lf 11141341222) (lf 119307280507017) (lf 119307280507017)) (node (lf 11953940565910847266820) (lf 108861718052886) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1925349) (lf 3211625))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 1130537661385048152) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 135255768875116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131407344877742)) (node (node (lf 112711552835717) (lf 100067638165556) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 1153030365385375752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 1107999870830952518) (lf 135804116164759) (lf 135804116164759)) (lf 17248813248)) (node (node (lf 1237015) (lf 1130531058946473992) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 1153022669206519822) (lf 4362575925) (lf 4362575925)) (lf 8389369941) (lf 3350935)) (node (node (lf 1286299) (lf 16846274670) (lf 1286299) (lf 1286299)) (node (lf 118210990497927) (lf 8707836062781040951318) (lf 118210990497927) (lf 118210990497927)) (lf 15906709733) (lf 3277175))) (node (node (node (lf 4765048839) (lf 109961766567966) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1152999579059339272) (lf 1433647) (lf 1433647)) (node (lf 7718232147) (lf 972891879862108198) (lf 7718232147) (lf 7718232147)) (lf 64329148440629)) (node (node (lf 783713206178758790) (lf 112162400469046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 1153049057083326472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 140751985573976) (lf 48934106505241) (lf 48934106505241)) (lf 3326217)) (node (node (lf 118207768879239) (lf 1130494775464869902) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 8560262105793049591822) (lf 12684992669) (lf 12684992669)) (lf 6510338135) (lf 3342663)) (node (node (lf 10551960982613777399822) (lf 1130534359360454692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 118758396592166) (lf 57729259970569) (lf 57729259970569)) (lf 7986864231) (lf 86871619387416))) (node (node (node (lf 4899151881) (lf 98967589650476) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 13959757832) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 972891881070067768) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 12013707411) (lf 1572928) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 130851279847436) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622395033) (lf 9003074085033454960744) (lf 123709622395033) (lf 123709622395033)) (lf 3490077)) (node (node (lf 13745439023113) (lf 1130534358286712852) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 129752305074196) (lf 1581121) (lf 1581121)) (lf 123710025179345) (lf 3473755)) (node (node (lf 99517413499013) (lf 1130512370469748792) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 118760409858116) (lf 119310502109321) (lf 119310502109321)) (lf 1908841) (lf 116558433779736)))) (node (node (node (node (lf 1409359877) (lf 7822284264148849655836) (lf 1409359877) (lf 1409359877)) (node (lf 15637717129) (lf 1130534361642156102) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082885) (lf 16510484598) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965)) (node (node (lf 3020005387) (lf 105564793733166) (lf 3020005387) (lf 3020005387)) (node (lf 134702322573461) (lf 936856483759947784) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 9002983993249698086980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304224719085)) (node (node (lf 99516071190661) (lf 1130481580922486792) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056381) (lf 13959806990) (lf 2056381) (lf 2056381)) (lf 1826971) (lf 3359023)) (node (node (lf 119309428007061) (lf 16845930564) (lf 119309428007061) (lf 119309428007061)) (node (lf 125908377215173) (lf 129752439291926) (lf 125908377215173) (lf 125908377215173)) (lf 1990891) (lf 3285391))) (node (node (node (lf 11074183301) (lf 9297933719155262193694) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 1130537662458789992) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 17181818990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449976937)) (node (node (lf 918828891447050372) (lf 109963242962996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 1071971069651173384) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 9076770970644182138950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847)) (node (node (lf 47832447000599) (lf 1130538755527983112) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 8560172033800502018062) (lf 4094074925) (lf 4094074925)) (lf 8389369885) (lf 3473729)) (node (node (lf 1286173) (lf 16509788278) (lf 1286173) (lf 1286173)) (node (lf 126457260597382) (lf 91270471270436) (lf 126457260597382) (lf 126457260597382)) (lf 16443613413) (lf 3219847))) (node (node (node (lf 13355786375) (lf 112160789856286) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 82472499068936) (lf 11745452199) (lf 11745452199)) (node (lf 16309215443) (lf 1107999868683468838) (lf 16309215443) (lf 16309215443)) (lf 139104664576213)) (node (node (lf 95668115988614) (lf 138550679928886) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651826838) (lf 1153055654153191432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 1108013065641574504) (lf 53332287234073) (lf 53332287234073)) (lf 3457297)) (node (node (lf 118209782145171) (lf 1071934784895041550) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 8781695092272004923406) (lf 4362592311) (lf 4362592311)) (lf 6376054815) (lf 3539277)) (node (node (lf 999886538786652302) (lf 140754334023716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 135251071254566) (lf 128106595147973) (lf 128106595147973)) (lf 6912794663) (lf 95667712540696))) (node (node (node (lf 13490004103) (lf 100067101294636) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 130851011411976) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 1098992670636671032) (lf 119311307415701) (lf 119311307415701)) (lf 135805928259798)) (node (node (lf 14161436819) (lf 117661166649416) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 7969885229540465754124) (lf 12953526453) (lf 12953526453)) (lf 977398781112287384) (lf 3440927)) (node (node (lf 48929945346057) (lf 16845553686) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028284) (lf 17181081620) (lf 175926223028284) (lf 175926223028284)) (lf 141302345474265) (lf 3375457)) (node (node (lf 1324114369164140550) (lf 1130533261190987832) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128107132035209) (lf 134153572876356) (lf 128107132035209) (lf 128107132035209)) (lf 128108541542600) (lf 117657945423896))))) (node (node (node (node (node (lf 155655) (lf 86871887822876) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 138002669535300) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769480) (lf 127556637229126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224444023324234301610)) (node (node (lf 900803497552822404) (lf 112161729380396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 8707601867903835865096) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 8560181070686570725444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1112522164304265398)) (node (node (lf 46732801155093) (lf 1671244) (lf 46732801155093) (lf 46732801155093)) (node (lf 516157) (lf 1153040261258608652) (lf 516157) (lf 516157)) (lf 1007709) (lf 3260709)) (node (node (lf 48932092846089) (lf 1130512368188047382) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559225) (lf 1044949472692207636) (lf 12953559225) (lf 12953559225)) (lf 1153045214564942040) (lf 3514795))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279761125512) (lf 127557308735592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301381) (lf 135254426697816) (lf 121510062301381) (lf 121510062301381)) (lf 9298226494919463764140)) (node (node (lf 24740957888517) (lf 117659421818926) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702859460757) (lf 1153029265873731592) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881991) (lf 1153055658179723332) (lf 122610110881991) (lf 122610110881991)) (lf 9445872513900345000124)) (node (node (lf 117110136283269) (lf 1130494775062216712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 135249460641806) (lf 1466539) (lf 1466539)) (lf 9224371956932425629850) (lf 3178809)) (node (node (lf 7969822186296669536392) (lf 14496784472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026932878649892996) (lf 936839992024809494) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047258181) (lf 3506545))) (node (node (node (lf 1543577607) (lf 95668115193886) (lf 1543577607) (lf 1543577607)) (node (lf 15906218155) (lf 1130537662727225452) (lf 15906218155) (lf 15906218155)) (node (lf 123709085556937) (lf 1153030367264423972) (lf 123709085556937) (lf 123709085556937)) (lf 16577896691)) (node (node (lf 3154370575) (lf 117659824472116) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957911) (lf 8707836055084459556872) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1153055658313941062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 87421443301523) (lf 1130531059214909452) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107741) (lf 8560181040999756775438) (lf 8389107741) (lf 8389107741)) (lf 14832804045) (lf 3195205)) (node (node (lf 990878240020267148) (lf 1130494776941264932) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 130852890460196) (lf 57729259987013) (lf 57729259987013)) (lf 15369543845) (lf 3506557))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 8707538817509052563464) (lf 16040452239) (lf 16040452239)) (node (lf 48933972254741) (lf 1153049059096592422) (lf 48933972254741) (lf 48933972254741)) (lf 134705544077493)) (node (node (lf 18253725708) (lf 112163071557696) (lf 18253725708) (lf 18253725708)) (node (lf 35737953558553) (lf 9076473701182937939980) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441764505) (lf 140753864622196) (lf 119311441764505) (lf 119311441764505)) (lf 3162391)) (node (node (lf 6715326495144419672198) (lf 1130494775867523092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 1153056754067488782) (lf 4228243487) (lf 4228243487)) (lf 1843297) (lf 3391829)) (node (node (lf 1315106069726666756) (lf 1130522264866586662) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 128107668906183) (lf 118759604551736) (lf 128107668906183) (lf 128107668906183)) (lf 16577847527) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 1130534361507938372) (lf 1515687) (lf 1515687)) (node (lf 15772262603) (lf 135253218738246) (lf 15772262603) (lf 15772262603)) (lf 8389500973)) (node (node (lf 11476770955) (lf 117659287601196) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 7969741112153366380552) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1044949475913433156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072827)) (node (node (lf 99516071190675) (lf 1736788) (lf 99516071190675) (lf 99516071190675)) (node (lf 352283) (lf 936831195394785294) (lf 352283) (lf 352283)) (lf 1827037) (lf 3211559)) (node (node (lf 84122774184073) (lf 1130537656955863062) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 8707908119275567382548) (lf 1613893) (lf 1613893)) (lf 942183) (lf 3309923))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 1130531064315183192) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 134155988795496) (lf 130306960629957) (lf 130306960629957)) (lf 909359)) (node (node (lf 112711552835723) (lf 138550143057966) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 8781541966586139164680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1062963874557165638) (lf 135804250415255) (lf 135804250415255)) (lf 17249042656)) (node (node (lf 7822230218758660702340) (lf 114359612276744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056347) (lf 8781397854696597929998) (lf 2056347) (lf 2056347)) (lf 8389402717) (lf 3391803)) (node (node (lf 253979) (lf 15838961772) (lf 253979) (lf 253979)) (node (lf 5839069255) (lf 1153030366324899862) (lf 5839069255) (lf 5839069255)) (lf 7852564549) (lf 3277173))) (node (node (node (lf 2617368583) (lf 100066161770526) (lf 2617368583) (lf 2617368583)) (node (lf 15906218125) (lf 8707493781512778776584) (lf 15906218125) (lf 15906218125)) (node (lf 123159329734856) (lf 936856485773213734) (lf 123159329734856) (lf 123159329734856)) (lf 16309182643)) (node (node (lf 3154370575) (lf 105565330604086) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418983) (lf 1153040260990173192) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603545) (lf 1071975472529522776) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 100615985504407) (lf 1130484879860072462) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 1071971070053826574) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3211591)) (node (node (lf 1302559) (lf 1130512369127571492) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 107763280150566) (lf 57729259986953) (lf 57729259986953)) (lf 7986815079) (lf 85772107743256))) (node (node (node (lf 4899020807) (lf 138549069316126) (lf 4899020807) (lf 4899020807)) (node (lf 1581231) (lf 101164197019656) (lf 1581231) (lf 1581231)) (node (lf 102762974726248130400632852) (lf 936857586492817464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937314840) (lf 118756651761676) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622493385) (lf 1153049062452035672) (lf 123709622493385) (lf 123709622493385)) (lf 3391773)) (node (node (lf 7896026205551489900678) (lf 1130522263658627092) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292335) (lf 13959856148) (lf 12819292335) (lf 12819292335)) (lf 193520556818524) (lf 3178841)) (node (node (lf 15369347237) (lf 1130537658029604902) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035269) (lf 17181376568) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927) (lf 109961363914776)))) (node (node (node (node (lf 80273610948740) (lf 100066027552796) (lf 80273610948740) (lf 80273610948740)) (node (lf 1351817) (lf 1130522267014070342) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 15839395948) (lf 1679437) (lf 1679437)) (lf 139104127639725)) (node (node (lf 13624500363) (lf 138550008840236) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 7969822176946659196936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1107999870696734788) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675216444)) (node (node (lf 86321931657349) (lf 2064508) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548467) (lf 101164599672846) (lf 1548467) (lf 1548467)) (lf 1827027) (lf 3391789)) (node (node (lf 119309428007063) (lf 16845684774) (lf 119309428007063) (lf 119309428007063)) (node (lf 11953940565911115702276) (lf 13959872534) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1990885) (lf 3260777))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 1130538760896692312) (lf 15771984011) (lf 15771984011)) (node (lf 8117504253868195217548) (lf 17181802604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040935598)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 972891877848842248) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 140751448621126) (lf 135804653068487) (lf 135804653068487)) (lf 141304157438144)) (node (node (lf 47830433718291) (lf 1130533257969762312) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362575917) (lf 7305793436785970806798) (lf 4362575917) (lf 4362575917)) (lf 6241820701) (lf 3375425)) (node (node (lf 1302683) (lf 16846323828) (lf 1302683) (lf 1302683)) (node (lf 127008023044231) (lf 1153040261929697302) (lf 127008023044231) (lf 127008023044231)) (lf 16443580645) (lf 3342711))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (node (lf 34637770711055) (lf 81372987424776) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 1062963872409681958) (lf 14430150867) (lf 14430150867)) (lf 68727329169461)) (node (node (lf 86871016292486) (lf 112162400469046) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925158) (lf 9003074032256896827400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1062977069367787624) (lf 53332287332425) (lf 53332287332425)) (lf 3375377)) (node (node (lf 118209782161559) (lf 138002669092878) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 8707836058382994440206) (lf 16980091053) (lf 16980091053)) (lf 794719) (lf 3391821)) (node (node (lf 105014031999119) (lf 1130537657895387172) (lf 105014031999119) (lf 105014031999119)) (node (lf 57730333745161) (lf 127554489745446) (lf 57730333745161) (lf 57730333745161)) (lf 7449927719) (lf 7895981166252251250712))) (node (node (node (lf 9740205143286557491204) (lf 98967589650476) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691421747) (lf 118756383326216) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1044949475108126776) (lf 117112149942421) (lf 117112149942421)) (lf 13798700558169410289718)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 135249326424076) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905638600) (lf 1153055660595642472) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522845)) (node (node (lf 31337759301653) (lf 1130537656821645332) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047702584) (lf 130851816718356) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141302345490649) (lf 3490139)) (node (node (lf 1026919682631049348) (lf 138002669436984) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595131529) (lf 127556503011396) (lf 128106595131529) (lf 128106595131529)) (lf 1621353597059760200) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (node (lf 1515657) (lf 1130537660177088582) (lf 1515657) (lf 1515657)) (node (lf 130306155323595) (lf 2097360) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604)) (node (node (lf 3020005381) (lf 109962840309806) (lf 3020005381) (lf 3020005381)) (node (lf 103916265447573) (lf 7969876220142187741192) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 1153040265016705092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719037)) (node (node (lf 117108257235077) (lf 1130484879457419272) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564851) (lf 118756785979406) (lf 1564851) (lf 1564851)) (lf 1728715) (lf 3522863)) (node (node (lf 119309428007049) (lf 13288824902) (lf 119309428007049) (lf 119309428007049)) (node (lf 125908377247941) (lf 130851950936086) (lf 125908377247941) (lf 125908377247941)) (lf 133056612319460) (lf 3375473))) (node (node (node (lf 13221666949) (lf 94568603549726) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 1130538761970434152) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449698375) (lf 135256305746036) (lf 7449698375) (lf 7449698375)) (lf 24696963180)) (node (node (lf 918828892453707914) (lf 109963242962996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508519) (lf 1098992667415445512) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 1153040265150922822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3285391)) (node (node (lf 47832447049751) (lf 140747891343368) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 8781532962685419290638) (lf 4094074909) (lf 4094074909)) (lf 15101305045) (lf 3506497)) (node (node (lf 10478164998020038606868) (lf 16846340214) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1035945575462789254) (lf 107763145932836) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906676933) (lf 3391869))) (node (node (node (lf 10134610055) (lf 116558836432926) (lf 10134610055) (lf 10134610055)) (node (lf 11745452175) (lf 6124994647185017716744) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 140751448358950) (lf 14430134419) (lf 14430134419)) (lf 139104664576181)) (node (node (lf 783713206178758790) (lf 1490998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 1153056753664835592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 140753059315816) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522833)) (node (node (lf 100615985488007) (lf 1130538755930636302) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 9003083042754686468110) (lf 4362592303) (lf 4362592303)) (lf 778271) (lf 3359055)) (node (node (lf 999903581552459926) (lf 1130504672680280102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 17181229094) (lf 110514274869385) (lf 110514274869385)) (lf 16040927463) (lf 95667712540696))) (node (node (node (lf 10268778629) (lf 105564659515436) (lf 10268778629) (lf 10268778629)) (node (lf 12282388627) (lf 134149546344456) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 1107999869891428408) (lf 134704738771093) (lf 134704738771093)) (lf 135805928259766)) (node (node (lf 7748434236364146507923) (lf 1638472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 9076689873965052117004) (lf 106115288703129) (lf 106115288703129)) (lf 1008925627905540248) (lf 3473695)) (node (node (lf 48932092846103) (lf 1130493676490096662) (lf 48932092846103) (lf 48932092846103)) (node (lf 175926223028280) (lf 936856484565254164) (lf 175926223028280) (lf 175926223028280)) (lf 141302345474257) (lf 3408225)) (node (node (lf 10847144912193109417990) (lf 1130534360702631992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8560262142083443769540) (lf 135253084520516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976939) (lf 138548666662936))))) (node (node (node (node (node (lf 1161938600137375748) (lf 86871887822876) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 1130522266879852612) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443753096) (lf 129755660517446) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613)) (node (node (lf 1138699) (lf 112161729380396) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 1153011673687425032) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 9002902928456405270596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056315)) (node (node (lf 46732801187861) (lf 138552156323916) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 1153049057351761932) (lf 499755) (lf 499755)) (lf 778323) (lf 3309861)) (node (node (lf 10330573011789929414664) (lf 1130531059885998102) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17248559293) (lf 1062963871201722388) (lf 17248559293) (lf 17248559293)) (lf 1153045214564942032) (lf 3539297))) (node (node (node (lf 2483200005) (lf 9298077833243826683932) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 138004548681836) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 17181638744) (lf 130306155323589) (lf 130306155323589)) (lf 1135037413527748780)) (node (node (lf 42334217805837) (lf 123156980039726) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 936857583271591944) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1153056757691367492) (lf 122610110881943) (lf 122610110881943)) (lf 9445872513899808129212)) (node (node (lf 6641530511650192507012) (lf 1130504670667014152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466523) (lf 17181032462) (lf 1466523) (lf 1466523)) (lf 1810525) (lf 3211577)) (node (node (lf 972878684850667656) (lf 16846094424) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1026937276696404100) (lf 936849887629606934) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047258149) (lf 3539313))) (node (node (node (lf 2617319431) (lf 98966650126366) (lf 2617319431) (lf 2617319431)) (node (lf 11611185293) (lf 1130537662861443182) (lf 11611185293) (lf 11611185293)) (node (lf 14027423944) (lf 1153040262869221412) (lf 14027423944) (lf 14027423944)) (lf 16443662547)) (node (node (lf 253967) (lf 1474612) (lf 253967) (lf 253967)) (node (lf 101717107859607) (lf 8781623031379431981064) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1153056757825585222) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 100615582834835) (lf 1130533258238197772) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559221) (lf 8781541969884674048014) (lf 12953559221) (lf 12953559221)) (lf 16980353237) (lf 3293509)) (node (node (lf 990895282651873428) (lf 1130504672546062372) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 40136939708425) (lf 134151425392676) (lf 40136939708425) (lf 40136939708425)) (lf 9003074085041038983332) (lf 3539325))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1153003977105915912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 936856486981173304) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513980628)) (node (node (lf 18253725704) (lf 112163071557696) (lf 18253725704) (lf 18253725704)) (node (lf 35737953542169) (lf 107761535320076) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509769) (lf 140753998839926) (lf 123709622509769) (lf 123709622509769)) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 1130504671472320532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575607) (lf 82473304375316) (lf 12953575607) (lf 12953575607)) (lf 1585320401457348696) (lf 3424597)) (node (node (lf 1315106070263537668) (lf 1130531060959739942) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 119310502125705) (lf 127555697705016) (lf 119310502125705) (lf 119310502125705)) (lf 16040911047) (lf 100065759117336)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (node (lf 1368201) (lf 1130537660042870852) (lf 1368201) (lf 1368201)) (node (lf 13758980235) (lf 17181491270) (lf 13758980235) (lf 13758980235)) (lf 7315497005)) (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 8707610875103090622472) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 1062963874422947908) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056435)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (node (lf 1007659) (lf 8781325797102559870990) (lf 1007659) (lf 1007659)) (lf 1810643) (lf 3260711)) (node (node (lf 101715094462613) (lf 1130538756467507222) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 91269531746326) (lf 46734412161093) (lf 46734412161093)) (lf 1594336947366314084) (lf 3342691))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 1130533263338471512) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 135255500439656) (lf 121509793800333) (lf 121509793800333)) (lf 7449960495)) (node (node (lf 95118293049477) (lf 7379517383576880857140) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 9002902895471056437256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 1071971073811923014) (lf 135804116164807) (lf 135804116164807)) (lf 17249042624)) (node (node (lf 7822230220957683957892) (lf 138002669043720) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150015983770) (lf 936849887092736014) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6510321693) (lf 3506491)) (node (node (lf 221203) (lf 16846258284) (lf 221203) (lf 221203)) (node (lf 12027736550504451858438) (lf 1062963871335940118) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7852564517) (lf 3342709))) (node (node (node (lf 2617434119) (lf 105563719991326) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 78074452492296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 936857585284857894) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 96217938911371) (lf 7896107283534492270646) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 8707908112678497615880) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1098997070293794904) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 118208171548823) (lf 10403037198) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 1107999867072856078) (lf 12685058205) (lf 12685058205)) (lf 16980353181) (lf 3260743)) (node (node (lf 10551960965571011592206) (lf 1130522264732368932) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745221) (lf 108862791794726) (lf 57730333745221) (lf 57730333745221)) (lf 7047274567) (lf 6420178589958019465240))) (node (node (node (lf 1677795333) (lf 95669054717996) (lf 1677795333) (lf 1677795333)) (node (lf 1581229) (lf 107761266884616) (lf 1581229) (lf 1581229)) (node (lf 119311307530437) (lf 7969885253729721565240) (lf 119311307530437) (lf 119311307530437)) (lf 9298262528114529304756)) (node (node (lf 82814444134824463330082835) (lf 117660629778496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719541) (lf 127552744914956) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 1153052360986968152) (lf 123709622493337) (lf 123709622493337)) (lf 3440925)) (node (node (lf 7896026205551422750854) (lf 1130531059751780372) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 118757188632596) (lf 12819292319) (lf 12819292319)) (lf 193520556818520) (lf 3277145)) (node (node (lf 12148056197) (lf 1130538757541249062) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 108864805060676) (lf 114912455598217) (lf 114912455598217)) (lf 15503777959) (lf 7896125281440327368728)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (node (lf 1908901) (lf 1130531063107223622) (lf 1908901) (lf 1908901)) (node (lf 59928551661581) (lf 15973613678) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029)) (node (node (lf 7453250302387237781643) (lf 9297978763947629002798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1153022668803866632) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 140751448604740) (lf 65426915254295) (lf 65426915254295)) (lf 14020088513050138345532)) (node (node (lf 99516339658901) (lf 137997836312584) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548459) (lf 107761669537806) (lf 1548459) (lf 1548459)) (lf 1827019) (lf 3457325)) (node (node (lf 101715094446217) (lf 16845832248) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747322053) (lf 118757322850326) (lf 117111747322053) (lf 117111747322053)) (lf 1925351) (lf 3309929))) (node (node (node (lf 11074117765) (lf 7527046288075924013086) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438154) (lf 140751985139800) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898132620) (lf 134156391448686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040902830)) (node (node (lf 774704907278172292) (lf 105565196386356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 1044949471886901256) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 8560262136579375169606) (lf 122609976533143) (lf 122609976533143)) (lf 3162371)) (node (node (lf 30238650343447) (lf 1130534357481406472) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575901) (lf 936856484162600974) (lf 4362575901) (lf 4362575901)) (lf 8389369933) (lf 3408193)) (node (node (lf 1269907) (lf 16509747227) (lf 1269907) (lf 1269907)) (node (lf 126458200129735) (lf 8707908120375079010326) (lf 126458200129735) (lf 126458200129735)) (lf 15638241477) (lf 3449251))) (node (node (node (lf 10134560903) (lf 112160789856286) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 936830095480487944) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1071971071664439334) (lf 16309199059) (lf 16309199059)) (lf 13724936101522781798452)) (node (node (lf 95667109314694) (lf 116560447045686) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 1153051256106614792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1071984268622545000) (lf 53332287332377) (lf 53332287332377)) (lf 3408145)) (node (node (lf 100615985488019) (lf 1130522263255973902) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 8781623034677966864398) (lf 16980091037) (lf 16980091037)) (lf 6510338079) (lf 3457357)) (node (node (lf 122606218043535) (lf 1130538757407031332) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614661) (lf 129753513033766) (lf 114912455614661) (lf 114912455614661)) (lf 7986798663) (lf 94568200896536))) (node (node (node (lf 10268778631) (lf 7084369473998944649260) (lf 10268778631) (lf 10268778631)) (node (lf 12282405043) (lf 127552476479496) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 1062963873617641528) (lf 121510599237829) (lf 121510599237829)) (lf 135805995245751)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 17181016076) (lf 106115288719513) (lf 106115288719513)) (node (lf 8265118743802991411352) (lf 1153056760107286632) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3359007)) (node (node (lf 48929945346069) (lf 1130538756333289492) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702584) (lf 134150351650836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141302345490641) (lf 3539291)) (node (node (lf 1368103) (lf 1130522266074546232) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 129755526299716) (lf 128107668971721) (lf 128107668971721)) (lf 15638257865) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 1908921) (lf 1130538759688732742) (lf 1908921) (lf 1908921)) (node (lf 114912724082829) (lf 127557845188696) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413930598572)) (node (node (lf 3020136461) (lf 109962840309806) (lf 3020136461) (lf 3020136461)) (node (lf 101716973625493) (lf 8560172030501967134728) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 8707908145663846449220) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653533)) (node (node (lf 117110136316053) (lf 1130485978969063432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564843) (lf 127552879132686) (lf 1564843) (lf 1564843)) (lf 2056403) (lf 3391797)) (node (node (lf 828746454143238280) (lf 16845946950) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289221) (lf 135249997512726) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 3408241))) (node (node (node (lf 13221798021) (lf 6715398556030482104350) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 140753058881640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449665551) (lf 17181868148) (lf 7449665551) (lf 7449665551)) (lf 24696946792)) (node (node (lf 918828892453707908) (lf 112162266251316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508503) (lf 1107999866670202888) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 9076843028238220197958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443)) (node (node (lf 84023517546408279848181778) (lf 1130481581190922252) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 8389107765) (lf 1153029266276384782) (lf 8389107765) (lf 8389107765)) (lf 15101305037) (lf 3522881)) (node (node (lf 10478164998020038606860) (lf 2097179) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 126458200121478) (lf 108862657576996) (lf 126458200121478) (lf 126458200121478)) (lf 15906676901) (lf 3416479))) (node (node (node (lf 11208351879) (lf 9298113863140357341214) (lf 11208351879) (lf 11208351879)) (node (lf 12819226791) (lf 7305586267904576503816) (lf 12819226791) (lf 12819226791)) (node (lf 1089988771796639890) (lf 8707836071577133973542) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664461525)) (node (node (lf 1006739465) (lf 138550679928886) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 8781289767206029213708) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1071986467645800556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3522835)) (node (node (lf 118208171532423) (lf 1130485979774369812) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 9076870019049658892302) (lf 4362592287) (lf 4362592287)) (lf 15101321431) (lf 3457359)) (node (node (lf 999903581552459918) (lf 1130511269750145062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013063) (lf 107764488110136) (lf 119311039013063) (lf 119311039013063)) (lf 16577798375) (lf 98966247473176))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308953267) (lf 135249057988616) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 140751448506424) (lf 134705007206597) (lf 134705007206597)) (lf 135805928128694)) (node (node (lf 1220629) (lf 116561923440716) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1062963870664851468) (lf 12416622745) (lf 12416622745)) (lf 1008925627771322520) (lf 3522847)) (node (node (lf 31337759285257) (lf 1130494776001740822) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223011896) (lf 936857584076898324) (lf 175926223011896) (lf 175926223011896)) (lf 141302345441489) (lf 3440993)) (node (node (lf 12282355879) (lf 1130537659237564472) (lf 12282355879) (lf 12282355879)) (node (lf 7969930299079227113608) (lf 17181474884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 1245208))))))
set_option maxRecDepth 524288 in
private def p23772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14926d8c3f10bf507a66af81e88f7b0d741bb46c38f7a1b0c6d7c77d0ad536b63dc874a9b4b015c0424d898bba17ea6acc68f0c8e14926a9c28b0b4e009c0f34d258b4a0f3c2fa4bcf809e0aec0fc872585d21c2c3dc8724977f198c35240bf81e204a205ec0bd001602fa5ddc36f1a491ca6394856a971f06b41b280cd03a52c461ae8da492f3197c32d859c8fc70d0c30886968f2b0ce429685530edf15b4394c37b0e131e0c3c2873c83bb06d40ee46fb8a6e182c3cf46a7893a1b1437d41318a961a9a095c12b001a04c2374c03d07451af6047841f0175036e03280da858f1edc37440db897217ac1df406d8b6e0e82020c045008e0124021806d00d62eec06d8b1917262f3c13080410b920b1a35dc5a703c90b1e1088c050002082c1068bbf17c2169c1634041808208446028001041a08245f0820b05a22efc60685a70b9a0b1e2fa87930f2a1aec35e87030e520794175823906e609c206dc045008e010c02082c712f22c2c5c782610bde036c1df8d730ac60dbc0ee42c7808e010c02082c70ede2c6c5e887091b591dbe163806b00da011c02180410e121f8c5ec85e70ede0eec1eb8bcc8fc701042f782111ae636b41688b1f16462c942e683bb0c660f5c2ff8b171ab22c82384c709162609945ec470984c6098459142c780da02640238043008200043f18b1b17a2268413082111ae6304c163820b0b962f8c5e085a70e1217d45f887930d761c0c0f381e505060a2c146823d16da306460a80f1007a120c09785c11b36354c33847e3808e010c02087e31b122c441088dad163d36266c78bd4962309841088b1e8fc72eec035806d008e010c0208d8916222c4c3b780db179a0f5c1dc8161029e1f8a588c0410bde2c446d6cd730bde036c0b083be9b1301ac0368047008636b43b78d889b5b09842f7804116230eec1eb8b170e12082c588447f88fa13e2239c47308fe14926d5c27f065d36a613b82d49b4f00f40964da586720dea393cd930e4d368e3dc87909b3f340441280a31015362e078816a9b0b1e6c3944bbb808a011c0218041056a36145dd8b0b171e09846b94d85856a01b40238049008601040008c0116322f3c13082090b22165c2e485e90bc6082c6048c05177e169c38485f51b0a1e4c35d870303ca08e411e8d9f180d2eee035806d008e010c0208da317a2264c58989951b16036c06b81d70016024c3b78bcd07ae0eec1dc859109620e9421285248edf01046c88bd31b1e2f545dd8bd90bce0efc25c876f0b9a2f6a6c5cda3008e01045e88043162636445e98d8f17aa01ac036826517b22eec6c4cd8907ae366431d8bd6977701046c78bd50b961dbc1df85910b2e17ac5ed8d8b082a105c3848bd717760924310476f8082363c5ea85a5092212e45ed8d8b082a1dbc2fa4da3856a010c0208d731b46098458d4da380820ad46b985ef008e010c6d18d8907ae0eea6d1c2b5008235cc036804304c60984108820b16462c7c3848b109b4311542924d9f884e18826cec3db1add366e2de842d0751366621384469b2f17d46c987929b2b171401f83a48e8f1de43a34d938f761c0a6c8c4ab07be0ee23b7c7950d7a11243b7856509bd363e1f08d6f8bc20eea384c5cb0b4a00046b785f501461e640f286c18d821c2204bc1b9012d097e12f825b065d356620b8d589afb1e6c3b746cb8dfe15b436587868def35f437b44418882363636386fc9b1717346ac4d89962e09845e64d878bde0eea6c2cbef1ae62f326c1c0f102c9360622285828de7150c3794d7f86a6071a6bec7c90ef535ee087811d0029071e2a481c69af315142434d779aca15b26bac5ef077d358e0d98d629ae717bc1044d718a7e111421a4d6f8b9635626b6c5a50b5218fa6b0c1b31ac11d763e4875c8dc71e6c3714d6b8c8a199a6b4c68d0d4d359e3dd87448ed31f243b4475f8dda1df2363c6c70ebd1c563df87149acb34543be46c58d8a1daa6adc1b31ab5358e2a68d61869207226afc7470ef21c1a684c54d1a1135760a781a69ab7153c6a94d59800216941c88d578bea35563a287bb0f25354e1ab81c88e431c843db87c09aa3177c2fd4d4f8b6a19a42cc85fa9a9b164433e4d4b8b32166c3184d498b22164c31846c98d921f126a3c5e50cf91e8636387a09a6f0d0469b42dd85ba351619282669a8702c40e447438e161ee43a14d41862e099a69fc40f0a4934f634683550c361aa2694c6891a5134ee02e80d49a731cdc376c7bf0dd91c7e39b87bf0e3d34de29d860d0d2d34d613b822b069a0cba699c1ab0a7606f2698cd150e6d34be1a7811706fd34b60e481c5069e04b2695c2f9034d34a629d86949a4f047c0d44d25836a05340ee4d238b6a17ea690c5c1074d1e2638086378f721c2a31ac6350b2e18da06cc0d9001e036a39fc6cb0e7d1c76365871c8d731ae43c4858e9a3f05440d3479d84b21e7438dc7c90e35347607880149a3706d40ef4d1988aa122268bc1ef04491e7e31e86970f3e34563df87bc9a2706b41af837b03a6344639a8d0f8f921bda686c5030885342e18582409a1306cc05a86f386a60722364c6c90de5341e0d5809f037e34160728d038dda1efc36b4d01813e02844424cff8aaa15b20e3c1b30232071a1bfc1b3038d0df61bf830506f933f60d5852f066e06f22b8c083035115be2b885010add33ee172835b06f9) (q (ReplayFast.packedGroup 6 0x1a345df41bd8b6e36c20d5c1ab0379074e0d681d28ef315346a146998d121a620dfc1ab037d07460d681d0839f06b40e747418d1234da34ac6890d291a5e344869681df1d0407746ff8e821bfa37ac7410de91b763a086dc8eef1e143c147618f0a1d823acc7850eb11bae3c286ea8d7f1de435f47518ef21d423abc7a30ead1b6e3d186da8ee31edc3b843118f7e0c423aac7bf0ea91dce3cd87b2800f1ee400346438f56190a3b8c7a90c85163e3c7858e8e5b1e342c7450b8eee142a36fc7710a151ade3b9850a86231cb418840ef8dbe03ba003c6b7000d1afe35f80069c571a6c2dd8e2a9d4f179c1db4e0f89c2383a723c0531c8d395e1e58e569bcb16ac6f241318d1a04c2752c55d171d36460328d908de706cc37940fd836e03f20e1c1b3038507160d981c4839706cc0e546058d221812352c68d0d491a8e34686a28d431a3435041db836a076a0f0c1b503c107660da81d88d531a343544d29868a34a273cc5eb1cf135ce0338d729a7b152c69e4ea388520e92750c325063e0b5274fc45509753a560a280149cf70f3c74a4e358ba236fc0fd4e1781e238d23bac05b077d1cbe28583110e5e1dd2708c04f1cf6384470b4e8f879e3a3a74ec4910771368e02d8d358bce0eea385c5cf0e16368c6fb474b86da34d2397c7850e5d1cce141812c8e271ccc389470b8e161d2c0fd83af056a12440b54e9b881e10da74cc5e50cf53a5e04980d69d2b00a46928d551d1d1dae285876b09393a4e6e88dbf9b7e17d2313c54d0c4d2da62f58b689d231df43b2c7bf0ec93a3e2d284648da7011c2fa86d31d013a3669c83749d17356429280f981f2117a744c2611bc135d60338d749be703d429246398c7219ea240c4811be53a1e12b81f89d0b168c2fa4e838ba23992122c6010489377e03182d11bbd39362dd8e4c9d03006c0c080749cff12541d7476b8ed61edc3b847998b4637da369c7990da539f63a280749cf703b40bb81409cb712d472d43e580ca0f9273cc06509720ef270ac04f1c2939de02d83ba8f77011c2ec87ba9ceb13543f94e7382fe0a3c392c2bd0e4a3742709c04902e603b470940dd80260372709c2c10932384c7234e7188f213ea3e4c5b70f9139166e886410f5f1c4c32c87330f5d1f2623d8e448e571f2439583109ca717847294e6f8c8a19ea734c4950bb639a4736c2bb1c8d39ae0cc876d805e021226ec74b0f721db426e43e98bc20fa41dd47bb9ba21904247c6750f761c4a245c48b0a1e123a731c0531cc539a671983ae9ccf164c31946e58f721b92732c2bb03f50a5e14e8297065d398e7208e331ba13986248867e9c3b03b40a043e58bc20f9470e4e5f84a6035a72ec2c11c46391c719ce330ea110be21784230a49394e2db8e529cb712bc292424584ba091404882369cb305540d34e5780923902167c69b0d5d0b3616682cf065d1eee39987b48f171eec3c5858e8f631ee43d84e55808e37462ec8dd08bff17fc3104e5387b617ea728c01f0725393e2ff86329b17063c6c544c389861872726c6450d36199a6e0c4b70a491be637686f88e8b37043a24e4b803e118a724c5d9058207ea722c03d1c89391e2ed81fa9c8b0fc41d34e438bb607ec1d782b509221a02720c5d709260eba71fc7970be938f615d828f1c771c9470b4e398012170423c83a6849711ec09442438496090c1974e379ace1d3271ac2a1025938ce3bc87109c63145c2194e2f8b4217d2716c5e50d0a18e62cd8638894f129c25185249c57187c261c59b0ccd118e2d684630725130626085150985361e0338d869c53115425f446588ca0e4a713c5c108f236da001c0450282000c03a4e258582385a711c5d709320eba710cdf700921e5c368c07505b71de436842d985b20c7416d4e1f805a377270ec4ab0779386e00481669c3307e46e380749c2f174402781fa9c2b03b40ba82bb03f6384e0a08e118e1e1b9e3cd86e6856701841dd42af85660c541574e0f8a7a38362af85829c17053c2b184be9c1304642a4848896d312a41db4671888a19c20b6c16d16d206045f2416d82fe06145b7416982da00440b44a6994aa29f41498a689c0f0d7c2ab87289c0b38145b78be502ea2e5a702ce0516d205f45b34e05830605dc5c8412781e2049a701c655105119c629e84ed0b0519ae33885950cd5189e00980ab1a59188e31385930c4538062c283f90b0d10ee222853f087537fe344853701461f8c30882411bfb1f0c38bc7a30e2d37ee0e280f11a5937e635785888e331d0438c4df78b9e17d26fac5c503e937ce23a85249be3022c05b4def8c8a37b62e0866883bf0c64189856103bd37ae1b682d29bd303c40b34de7819218b45a647998e661e626f2c023047a07926f1c0f10259378604580d69bbb022c05d46838d1a1ac233fc67f0b321a0a089c1131bb9377e2f682088b1714f429f83a88b13162c28685888e630c443a087309bbb15241bf4ddb8cfa19ec16884bc9bb30b2425e41c9836607226ebc5610b05375604580d49ba708b400a4dd1857a07ea6e7c053075d373638287ad8f361eb26e5c277065d372601e81289b8f18dc3664dc581f2128c22f4dc386321492381c7031b831eec3674dbf8c6e1e426dec74b0f721b326ddc011002603526dcc9ff051625d23b3c7b70ecd1e7e344879e9b6f0fcc6dac033074d36ce2ce868f0c96) (ReplayFast.packedGroup 6 0x12546de4ffd8bb638527f6c5bd00660fbc7f64ffb836e06e401980149fef0fac7fb4f518b663d443104fd580763f5275ec2db0f2e3af27fcc3eb084e3fde23c83a09feb01241d74ff3854e04ba7f8c5bd1fd93fbe2e685f49fdb109c1d24feb80923fa60c280749fcf165c3124fe5836e0c8419381b502ce05bc0ca82d49fbf3f7c6f24fe387be34d27f0c41707a60e427efc70705b601027d8c5571f61387602281731c393f7609c81ce8f07151c1a887829fa7029c0df4f498a56029c0df8f491fa53f6e2a480930116149418d81c89fb314bc7a94fd79ab600d47ce415f82b2057c00a4fd5854e3e9a7e9c52b1ef5198632e86610b393f461b7856302c207727e7c5990b2219b27e6c40707fe17841df4fcb86de05340ec4fc98ac6053c0ed4fc78ac6053c0ee4fc58a5e3eb43af856a9f8715547e0c52f1f5a3efe3af856c9f7b1bdc2b74fbb8ade03947dcc6dd0f0d3ede2e08e73074e3ed605881ca9f67147428b84be9f63074c7d7c6f70ad53eb61a0809f037d3eae1ab86a49f531144266846c9f03153c7c04f9d8a9e3e727d3c5c303e93e7e2a78f9e9f270d3c7c947858a561b0c3c24fa583fe0b627d1c153034d3e862a18d2e9f3f045c7cec35706fd3e6e1ab8d5b085604c27ccc55f09d2160a7c8c5411f213e5e11387a89f2b0d2c3558f368f830d1c17e838a8ecf1d9c3e04f93822e070a38ec2590e3a110a791c5bb1e4618827c8c6ab1ad13e3e29b86969f1b03d47c5c64b08bd3e261a3838a9e9714f47a54f8786920e2a7c2c71b04b13e0e2e185bf0d513e061ab8d689eff14dc3c24f7d86ae071a7bdc40b08313de62af85869eef16ec2ff47678ece11b27bac2051bd51cb635f872c9ee70cfc32a86949ee307ac1544f6f8b7a0e9a101c20305a53db669886969ed7150c379837f006a02a408580148e430cfc390869488b3116407e4f69860201dc0d34f679ab6153c1268d689ecb07ac1554f6388aa12f27b0c55f09d216127afc40b08853aa675484369ebb047c1564f5b888e16227accd8d08853d5e2b08bba9eab17ac1db4f53820206aa7a8c5970bf51c8639082949e9f048c1bf4f4d8a8635f27a5c55f09c2161238ec71d0ec53d263ab86f09e8f17ac73b47598eb21f127a2c4130a493d0e3e1875708313d0624484851e7f00f470c461d8b36187279ec5431ac13cee2a181c89e7301941dc4f3786ce0bdc1c54ba3814603140e98a8981ca297e36d86fc94bb2e8c52f805300a2297252fcba31512013c52f4ba3808a011c0248ba29b7b011c1e585db00ea36f41d74f35831a37a2799cef7051a1c9a76bc0f1032200d476b4d5f80563bdc6af8462838300d409781b30382149268ec05d1a393cc62ed81f89e5f03cc14040dd80ba03740b74041808201d2747c0611a693a0600f81851cfb39f4231474580363a043a28e8e9d6b11a475a46b78d8e1ada796c5c507d63a8a795c2db0f2e3ca62e885f49e4f17446924f2589220eda791c59b0cd93c8613781f49e1717147854f1f8e06079a391c5b10e453c762b18d1a8c9319241404f1b80720e8a758c3d91d613c662d18f1780363c560bf87e2896f12dc1df4f138b8a00fc1d44f11803e01d2787c59b0b2619b21c2c385065d0a7e078829f02593c3625583d91a6d3c2e01f83a69e13129424f85249e0f106c29246e38dc6079a71fc2db1c7d3c161eb8ea29e0705cc03a4f0188f61ba277fc5b707da3a8a739c03d1ce53a8e01c8ea29dfb10643ab86b69b3b019c6ce4ef7851a3bda77dc0651add3be62d883909ddf17847774ef78b5e079a77ac40d0c093bce13b82d68e4f1c9c17446e38dc60422778c5d503f13bbe1f082b29b4b064c6d24eed80520a2c0f34e65809e3992771c02b078a3b8c0f34edb9db61e4a775c50d097d3ba62c883ba9dcf047c68c4ee5829203f2771cd930f2637da3a4c5150b05119601585b108ca0a2c360c7490d82079a6e0c4b11b813b861458d530e4e0bb23a9c753075d137673f849509b93b7e2e88edd9aa6169c6cb4edb9b26079a1f4c05b07d13b6620a84468dc71b8c3824ed788fa04b276ac117069e15341bf473384ca3782391c02b0726079c2308732862317440fc42c386221c8c1614ed3808e3a0275bc6371cbe391c0098eb69cbf176c02986371cbe07e273fc0511cfd3b460788da69d9f09dc154423384661672766c4970ce93b2e24183a89d93165c30e4ec7811a08da762c54d1af9137e720849309bd3b0e2a086a0858b0b140b54e83809e3a0a760c5e7077d3afe29e84869d7b16942fa4ebb856a38d275cc5a51c693ade15a816a9d6b16b41c94eb382760eba758c47b074d35f61a4837e8e9f0dac0ec44df8e9e35f426f4eaf84f203f2756c5df1cdd3aae13e80fc9d53145c2c14e938ac2076a739c4831a4139b602d83b89cd323e409e88d09cbb103c04b49cb9396273429242dd86da0b72721c6bf0e2138ce2f383bc9c4338cc7234e198b7a0e926ffcd491b1137ee6a58e989bb70dbc6d8c5611a35350e2a181c48ea71d4c38981f89a6f17bc1de4d2d80a6390a683c5ed1bb52efe0238e188fc70f3471047bf836637ea37dc6890df51eee0d98d2c8f730d0468347b78ba23a4a31cc5e50c711ece02387248f57014c73447a9868637fa3ccc3c90f311e8e15e87ba8f37011c739478f80a639723c6c0531cd91e1634487e28f07))) (q (ReplayFast.packedGroup 6 0x14d63768d151a660a3c6944107867a14d408381aa9f1f434c3648f8ea0a70d8c82951238b2219a2890c145050103de07b8280a23f16d4334511d87c612f288dc35121ca0e2a88cc42917bd406619a823e856340641585117866a090288ac0090251444e0078009017544461a886630a8e1aa2092c39f024a35e2887c5450872147424650758bca41d400a510d846202ac72e437586b60dd210dc21b055d43762ae80c721b91a663068698a217138c22a9109872e35e20aec15d1ee9187e2df861ea20f11542718545072e1212882c5970c3d055e0ae81570029440e1b19060a0db1a3c8365101806a00dc1574da18a8a368287fc00b010943f600480d6a1cb43947d54fb58a9a0d3c7da50fb8dda3eb287cc45d0a49429e1a78121214d43de19a837aa1eb0b1c0c44fa98c9e03fc7d450f38552170c1564dfd80ca05aa34cc343048237f434c420386de080a82ac27720a943c652f80e0a1df00bc094508fa11e09020b2c05d02c943b61b58d1aa1d71bbc163818682c3158c0b081e0a1d317ac33e50e781920392872c2a11f39438e35987828d4f11442ad86a6a1b714d486d50e18a9e3e7415086a8a1bf153c6ad824d0d5143761b19036a1b7040c0d550d982a23dd286bc36b0715435618e838aa1a70d1421650d1868a34ca867c3c5154d433613b82d2a197032459250c983ba017468d50c79bc20762862c02d0109430e0628a4ea183177c33e50bf88be1492681cd0301c142f66108c230c76307a85dc299065d07ce1a681f302420aa285cc05702d542de1e085f4a16b00bc157420382ba080a2a4d0570f8d09ce13982b08247152409150b3818e157481b50b1a16205aa6e6cdcd0cb142c613c80f1055142be19c86948d071a0c4e150ad823e0aba855c2f3201d42a63038240951341840638a88a10b421421640b7807202da853c1ef0551122e331848aa14b028468250a3818a344a128c31f04a1428619b842ca13f143c25e509d832a077284dcd0f21330d7c83050978672416a84acd0f20c1424e0a983b309814246287851d08713a562938d2e8297052c74a507d8a760d1484881aa81a3034483e47599efe1d648274fb582423ed282ec0c506ca4172848c6c91a51423e38b86f0a11b3e4c845cd1b011641aa844c6670559421e088812100291d5e3ab8f7aa10b34e41bd4d119a22074a827c5370c22413a841c15f03b94206207906a9ccf1644733507f864a0c5c155507d819e0052375c6eb0e7941e61fe9079075141ee0888014a0f30ff40048033077e101283bc40d081e08da83ac23104cd41ce1bf9073039108ce119832ea0e700d405d507183920dfc01a8ddca0df34e41be506d84f60cba340c5950b221a02828d051056141ae0ee8d1b00ba035a834c0390751419e009816aa0cb153460e842b0391418e325859c8eeb112460e43fd880e1dd41fe5061818e15740e9448b872e13c424541238246072a82fc55b20b1413e0518f7a9deb1844827422f845e3bd282ec55b03a5416e2ae9059818e344a3d4c3391efe1ea43e3830b20af1cfc1bd505586de0cba786c34f1e19414e09e855b03a13e3e3058f8e8e831d0429d86c91f5941461928250a09f028c120504d822e0d3c0e5502f869e0dfa5d1c3651745370e2a58dc2a0570f148154fdb83663f6a7a4c3411e913fa60238fe89fd70f2c7f54fdf80463f7a3a2c3cf0e893b8e2d88ee29d730f3c75c46278016189a7dbc5c11f6d407e2d18fee9fbb16bc80f4f678ab63f727b2c3551ecd3d4e19e8f52808300640204ed3869a3d923b8c3d51da50b1607b82c481df06bc077468b8d161dc2321c68b0c8538f60ba8e3c9fa70d047e94f73868a40ba744c05f1d113be60158ef89e63014c7984f4f8a663dca725c3d11c953ad60148eb4896f179c25b4f3580ae3cd2786c5491e9d3ac601e8eb09c470194786405180a2388a825c36b1b611de60d987788c930d240e3424f8b7e093a14dc29b0c913b2e2e08eca9f230d2c7c84fab8a9e3eaa69bc0671a6d37d601f8df49b871a34213841b1b8635a2824c36b1f8d411e295856c9fa714e47e950458ac213bc2c250438a720de469c8fd2a08307247eb80baa07f14cc0818345035540f60ff8dea9f6f0e842a68fb6a07714d47d6442d8a7210b27b5c3531ed540e62a9852f0ad51a9e35381d0a06f074c52f80e6a06b0d3c0e350338ab604e40e8503189a215ba285c40b0a62142a817c53b037d40b601e84811edd04c630d8130885b02840df424f806e093c0fa4421884210b4292502b803e16943f185cf0b4a37dc00f87930f22359c6d68393099a3fd2220c55d0882073a814c01d0b4e1f8a324c0f30c910c4602383108e47359c6c987229d9700f47655027805616c41c950258272408e09d884aa043179c31844c38b76130a80fc29303cd3fe62de8ff8a03b00241dd501b9c720eea80cc2130559405e15d8e349fe300ac2d881e49ddb0fb47f846d19dda05fc36887069ddb16c477646e58e021b940a050158b4a0e42809c3d71fe140461eb90109aef35dc34b5011884e3652727c3890d5d092e01e824a8bd317a41318e4ea01f05540d14ff389063fca371c5af05261b8a806c7031aa53fde2e08ff6a0171e240f25009805a02e2803c26501b1401627984e9076d400e29d83450d2d400668883789fff1c5c39d424b836e06cc1254dbd82f6) (q (ReplayFast.packedGroup 6 0xc8c16982150d1e1d348dc80032392471c8da89750d0a46dc2488a17079a0f4c5014a17842a473c495400394ba1a3c001867d1275000e50b80031cc1285e347867d131d000e15d817900061e347418a1680071a3c38787110dce0b6c00180750922007c3428a109cc31a3c8df474d842a297410b832906460b4c2e4874d13ce24944bf89e113de0f348e686cd1b5a39841d751cd82f20f3402080751286007c00d824713be25947ea89ed1d0a1e444f18dad1e5a39fc4f2474d8b92085452e82170e9a179451e893b131e287c1e68e8302f21c4431b82db0f22260e02080751d0a252c00d8a4b048e3f544bb474d842a297410b832906460b4c2f891cd0576247c4c3867f130a0f342c885c90d1e1464346851f092212f41d7874d0ea2359c3cb8e85131a199c23c84611306169472851cd8b92085c10a85190a3e07ec38787110dce0b6c3a8867f092212f48e88a17130a24ac70a817912d2000c1e083d3239a280a8e8c215075e0f048e783cd130e46d470a8f0b08f625ba8e7c3c1042a24cc48f83c51c2a24a448e91cd88f63c2a8e5ca2d079a24c28e4c93b143e0f1c50851c7924a27841e389dea18327744c089f30f1e28024bac95f126228541e38a0692bf257c49483cb1405257e1e183d11255236634790c0916311f433347af92ee38f45254651a36e19444bf89e112ca27b415f8499051e22c2328c2bd0ca226344af89850b460a3c32087af1c8d1946741870f0ee6194424c8a1d1c7a25a2328c2bd0d1a385446c88b10cea19444ba51c58b8a3ac28e1c4ab1e7147064cf83c9134d46fe33e89eea37b17ac25c8684a377164433d51b98d221a3c2e2859ca36f173c2e889e093eb27ec7f689f4a36b285c50483c7126546ce78584451e2546761a5919ca36315e478451af8b8234628d6c5a5078a37da14cc2991e5d1bbe08186ef21b546ae1af85570edd46a61a1860d1aed469e2b0836b03b907a62d881e88cb312d47aa458d8b1a19628d2c0550109373e2ed8dcea3470a3464951a18abe3d8a1cac545090907a60f48394a22b004488a519f868e46041c5508386d6420a09bc13706c6455a8cec6ab0d49346629e84e11a3141461a681eb20a13d7613b82f31eb9466e19c860d1eda43da8ccc63d0f421e028cbc5e1076d3d660668f588ecf3d3c32a8766a32b0cf40d551938e7e0df286fc35521bd122e08f848a9fd700747f546278366189a699c2f91a65411629e90449fbb009c7ee4fd9867a3f6225bc065096d464600e8bc08e17014c3854eb780ba3ada6bbc52d1aed463e1ae835b113139d626d8e74a31b0aac73982a8a3170d040df51898bd61a12772c10d1dc932662db8c98a30f11e41565149818a4522819c35f206546160318de8a2b345642b650698fb2136c4414ac38ffe136c47e4aa9886241a211ac2350c092a766418a9d15522b0a8c1c3510d51460618e8313055545fe2b7917d8e120df28bdc013001a02ea8bcc0f5025145de2a786a8a2eb02441974123869e048a843c3d3191541560da9054996f421c1bf4c9980720e9a641cc8319320f1c65b4aa9878a2aa2641c3cd07a6320a880d1011bb93b9622e8ee4a2e7055486651719b2a0e8437485c1055d41062a78d5b011641028b7c5b7074d43861a890e0a2db14b429488eaa2d7207c05088e6a2d335cc11248238a5e14ac294882290c721742648862a0870d0482150bf9222132448641c386a219843544121869e048401c81c284f309e4194827b217d199624384890cca0e92278c2ff023e13c28b3c35b0e5139a62678e689dcb09e47724fe78b223f9a413c52d0a5e14ac4135147a28e134426d88f8905714b4297852910554596472887d1fa620728b1c337067220c28b0cca919920f3455a515f9d960aaa8aec5bd074141a62de9068a2b72c6c57580df14e5456637b81d0a2af155c7d781d09a230d7c68851558aa615aa8a9c04f202d24260c681dc8fef12b40ee47f392121fdc26487f2a2a3166422f48f789ae136c47b514f9f2e215a8a6cd3106f9452e2cc85910ccd152619c8549215d45261b28fb0920314b429585291201451e3fb84cf0fd945161568645211343cc844490989a2135c4845067801e419a8a1c011001204ba7bbcfd31a7243da102cfab1eee3e020a8c151040a0b62368c01f0da1059602e816681a7034c0b25141815e04540e150fd801643f289fc00b00120352069c0130022034a831d0630a4944f67ce810b227a3f2a0e2c54d022a0712699c1471a651ef619c82e11e9e34c43de4f8985f63e22841c563210540de06290369b1b36347af42958132356a114c3330529026e114809b0481071605881c4a27b3f5c068513b86721a5a0f2c5af03c936ce2f58db2a103145c840513987f239aa89bc6350be144d67ce8fd7025944ce1b382f5071504c61aa81309ea70b9c8378f5289e313c42b8448d8a8a10e42468436a2631704336512f8026004406b448d872e112a211c5450a4a108c2464f8f868a3e3a896c64d08ba0a02895c27f05a942161f180848e43004c00680b88287195429981050e4104fe19b9084800b050c002813e8d93041c3648f4e9d1b0b9c7468f52a25318b445342d784fa0b5a893c08303493d9e0638f66a24b17842ce50f58c5a110a0b0c36f02c1390e0298e431e611bbe87a86ee8a6b0d1429a4d3384fa40f212dc25b1d41) (ReplayFast.packedGroup 6 0xc4cb81cd098a00ec0788417008e1ebc71a8a2d056a05c409681f1133e1a44291832d0a3214446fe8db3095628d220bc68f13c2105c4f744c587a6169419183290ce6173416a85f50f261e446b386371caa27844f680651c963ad44f28965095603c40c8816a839b0f4c2d2801f0d221a3c34685c3098a17342fa87930f221e5c6b3863705b639441c88e5508c2105433781ef03d60a9c312896513d205fc0e680751286010c6ee8952898b170c1e985a50d22148c347832d0a32144434684c50b3a36cc2e485f50f261e5c6b382db1ca210c42f2c461054e19ba262c3d30b4a1a3c34689e11e521e4c6b38e5108c2199a218c9ef12ee011c0bf8a2c85631a44291832d0a3214445088db3140500fe4cb84c50e220ac43998003007e03c42f28431126616842d1861f148924ce00c83cd0fc605c40c2870b01be01744ab4733807e120c499443188621cca3c7c185134d10c68dc868d0b42168c4a48a45048e10c47f34733932e17cc2628711056200fc2f283cd00920eac8dc85c900061edc71a8f29056a1e4431b8dad03f20ebc06484910cfe17c44a5895d00ba1cca2f2d1b913ca1e3c00c8943048e37d47ea89ed0f321e446d68e5713de17944f5843f12a6278c21491008f1f27940c2878f0fc609242d18fd513d900fe01f89650036187c3c7403f923e0f348dc85c9007e24fc00d896a807f247c1e691b90b9200fc4a2801b128225b412384291cc637744bb894d0bca10fc4b94945879a24fe3f18bbf0b4218b412986350c3e290a499c5c50d1e1a34333491f830a05fc4b6478f93ca27a40c285a10fc50ac62628711132e0ac42e2893313da168c4f183eb1e5a3c2c4a1847b00323c544b242b18e2213148dc85c5132e000c347868d123e1794256878f2372172418d8329128a0ac46fa8249048e25544a0895902e224fa4acc3cd0c5a2efa4a0c019003625024aaca471e3225ca49fc3cd087e251c74287910f2e3adc16d894d127e05fc02049478c7629124a2c3cd01e2064423d8f0b07d628a4515843f0b46255402e870a923f131438883cd00920eac8dc85c90be6265c2f8891f128a292c74287910c6e07e41298634928b1714499c68f0d1a1e3a48fc3cd00921edc2d085a30c3e18d452282691bea3f54141897102fe1eca388c4c50b8a08544cb868f0d1a249448f878f00a646e410a89390b4624cc785846108f6247414787111c8a24ea499c3eb125d247e10a91b912620f24731893b0e231794388479b807e3fca262d1b9042a1314495874d8bce1c463188936898b265c8dc838d0c3e13144f08a19008e168431d8a1b0bca287c3db83c107aa3c2c3a6847b08f225a43cd8a1c898b46e42e286910a460cb428c85111b66179c2628a490c7630ca262d1b90bce0e342628a4313d6168402387b707820f54785874d238a11e44b9879b148d13162e2838d0c7613145138e551e0a0f5c38889471e160b6c00c87af145e471423c89710f3629123d7c3d51fd11e8e1368634882f12e40f6c5eb0cf5000e191832905a6085c00189f9082e2804347861f1a8e07b44fd45bf8ba2011c3c887970c6e36b416d8e47075e04ec5164417842a000c49389dd008e260410b89f906360ca471287110c6e0b6c3c884170b7e0f041ea83d3079a27dc4f889f3238a37d48c38f0a8b7f407c4ff8fd512ce006c7814417842e000c4fc8215124e09244fd85bf079a105c4f945bf8ce6430420bc65103db18ec4fe41cd803216847f04051882e0e42001c217042a1a4434780030ce616fc02889e7130e011c15e85d91caa05e438787110dce0b6c3d78a09003e01d41e091b50f660a0c48f87a303da07342ce47a39f4e07d451d85911e4a1e8a48fc009007625bc74e8e148f5f085c4f38e550e220b6c38786e702f20af433991b9039a37d414187b28f1f11e433341cd842e091c134894500820f0406f8959226e036403081cd07721244002405180a218ec30f89ae898b278c4ef89e1202227a2028c0030b7e0ca419182d30b9a187c26289e912fe27ac2d087af0bea1e446d680510f1d1ebe1e6878f8ca22782262c61f0b9a011c6e886370f2213144c589891c5e0f3432889848c3f1a44346861e898b011c6e886370f221c4416d85cd02f21ecc14184c50f6e01d40208e2f0b3e005c0fa8249048e251a262c1790f660a0c0238dd10e220b6c51683c107aa0f343a684c50ca2283478591c508f225cc71e8a468ca31a4481044c58ce6146428f84c514063c2c230847b08f219423a6ca15140e28c42f391b88b7f085c10a8933124a247c2e885bf0c6224dc2f3892b0f1e12648e783c9126118c6348868d0c7624d430fc2490c3d16fe10a86910d1e16742df89350c7618c449b4003842e0ca419182d3042a1a3c001874d21d224ea3a6c6910a461a3c19685190a221d344f3897f13de01140bc85eb1b6646e434285c313be12a44f68a2d13ca285c367474d808e1d342e485eb147a263c74181790e2218dc16d8791145a28444c183c107aa3c2c51a847b08f21eba516c3d31e211d3602386910d1e46e42ce859f0b861d345168e610d0a12a452e4e61a02e263a52ec68f0a32147c33e84be945b1d343478987147a282451d81790d0a007c03a84a90d9e28b450bcd671c951d36347874d147a282434283d1095228b23a6c68f07aa0f4c5088a0709521a12001c2170652)))) (q (q (ReplayFast.packedGroup 6 0x454c4bd42e9886219444d383cf05d227f44f8863b13e90ba64ca897b0ba205f415d8e650e1e36141748a0f051a3fb44a38a4688631464288868d0b061ab21d7c32d007e47044cf8997134e26543d5897a807f26ac110803e85db27dc1468a32810f287414689f2807f26ac196803f010e24c449380030d1e0c6c191868d065208441768939223e348c15485df0bc239cc16a895f08610bb649280031246249c348868f06360c8c194864f051a0aac176893b0bbe289c45d859d0b6e25d2176c673057a0b5445940878006248c493831b065222c410882ab12722494043828d11b2282449d403f9356270c196803f13d222c41b989b501de000c194831b11620aac4cb801d051a3bdc38288bb1b0a0bb2077c003132100fe4d5832d0422000c38189cf01de0ebc01f89d481df000c1e883cb139227844e6403f8006271402389c70a461464288851f1d0227242db803f1396398c07789d68e0726ac1968211003a286c1d7889f144e27b43d98a3514021c0c4f747b3803a227c51389ed06520c8c16a800306360aac3d989f713ca0a3415e88ae8f67265c0c289df051a1eca4f6c9ff146627b45258fe91b8e3952513c323065239e416988d893bf27b46af89df13c316dc01f489f934e265c00e889f143a2784381cef70e063fa244fc01d00923fac36786cd1b2636b477b8e4113da03bc52543af9356270c196868f0d1a447c69186af05060ebc136889e9437286c4d383cb133d286e4d58e53134e0f444cd4a0f93e20a3450749678006259c4e389d5051e258a4b3cdb9051a0a4c4b349778006275c145897689bf01241e584de91f312ec47c432d865a270a50bc0030b4e168c4ea4a1188c219aa452c62d1149227e316889e941b177c33d40878d1e0c8c19482d505a6177c04348b180061a3c18d868d065216d4458911e94130af44594a05805e27ee02b89f9831a02124f5c45509c21212192c325062e0aa24f4c68d0d5d279e0068e1a93c71264601472d8b6200ac39649dd86660b9c1bc49af8672381a4c7c5110a32161a4c5d09d21ad26161b3898493130bbc6d4498797b630e412b8b24930b0bbc77942c5858a0cba4c1d0fb0ef9260636184b8916322c41544937926e3f624bfc35f21ed25ce1ae837a92e346642b7496f86160c14120496b8c1e3d223a9c5db00a61d4a4b2c1391741257619b86ee92b314bc19b91aa92af0b945c8495589a23ebc81949538e120de24a6c4d70ad21d7c86d47b98a5e1ee24a5c2ef071525261b29036928b102c7a1494386ae072a4a0cd39035524fe13b82ef06ce0b4a49bc75f0add24ce3be8d151e9d247e28d85849237157c25d491988c62e5a48bc55f0979233e1b58f1c8f6f15842a185848f5f0dc47e3476b8a1a0dfa3a6c49915c51cce2ea8e6485db01cc17646578e0a1eb432b471199060f2c1ea83d119091afe1e183c9153d07a601581e88d170f3c55543638aae0d8c8ac46878f123bda342c3d3219d18c613b834d1ee118be17991728c4b0dc40ee443d8dda10f230fc0ff21a117962aa856a8b9b193c07f907c83e30f4c2d281f08b8716442cb86208b5318dc6d68eb303f5163e2b08584898b198c7ae44b9868618342968696804b16a4012446388c62e4c24b8c0c88c712542498b9e88a700ac1c9443f8a82467221ec77d19fd10c628c851f0976249449d892b12620af424988ce882f0f7473643af8bba177c2f18a49146227f44f581850f650cb63468e4e85a3094c188405188c635546924025804a0142077c5df01dd07c63c987910f2e359c6d682db0b9e007c72881f11fea0e442288559081614c43b542b78092006c0bf8074856315fc34686ac853f019c7f141fd8c820b042c7871303f907c602281791459000e105800283db1a3c2f682d10d09073634785ed0cf5000e1098002836300ec14f41af8b4a0f4c72840ef8d1e19ec33e8491056a03ba001c003042e26aa077ce211b9d021e256867a807f1a4434791248007265c0018215007e06bc49289290b4a021c49580ef0002013448d80db12760af40d88f29078218c474789368363085449d85a50ba21a3c34687930f22359c3d881b1092212ac33a89310c820f3c73d8939072624742e185e48363019410a874d077d03be10a80871256174434780ef0f2218dc6e881fb12760ad48de40ef842a021c49580650b4a3c9c49884ab01de24ec3db83c10c6238cc49b40ef8d1e07b2043c215235a16941e280530f6e24ec2e8891702661a1c3c987910f2e359c31b8dad03f207ec1d78253056a0adc24885591c5a24dc21f843d0c5e246c3c5805d1bc2397c2298919010e009435f8393072214c428586df01de3ad434541af807e265c00181330d0e07342e78049079a266c00f85a5205646b43c987910f2e359c31b8dad1ca20e441d7853108a2102c2ac81af0dbe1b1424e8e55132906be0d781b10d7d073601f8997000607344ef8a03008e07c472a86370f220ac41ea8a051b22281a158c5d11c5e187c50541f194061a3c50882b1097217ac73c859f0d0a0f0475d41cd932e000c2d283d3039a13140f88d670f2617d479491b701b627ba0f8c003132e073426283d30b4a07c416d87971e52105a0f8c003132e073426283d303e210c419689ed1d6a2592196c3d30b4a1a3c0238e35145a0ad40bf891f12d212b48c441f18b4a007c1e98e5108c2) (q (ReplayFast.packedGroup 6 0x3cc4129862d0c6a30e2503c05f185e2de46128a0114fe281c504c2131791281e0c090289403309410a8bc91402017c6178b79041e08745ed8edf17d5280e6c38bda9403017c61783c913ff303460d8fed13a630cc4fec63b187127e623c8f0a80bf017c4fbc22114fd017e02f8b2513e3037c57a8eff1835017e4f8805f17b61c8c4fa49f193e227d610b8bc893e32de44f889f384222f6a4f8c9f1181a3bbc60d49f1844229fc01385b7137226f460d8eff07da2bd44f889f3079630944fa8c331bca1c0431b8f3104a6112c06b8573001627924fac3ed1b3127ce02380751fbe1b346198e5f00163bb24f8c17f13df087c5f54723844229fc00e85b7001201740308b9f181a36f461283f10f9238e41d38b79187a11840b986e381da1b8a232c5a5043a08541078beb17922f6c8a984651e4e2e7c5bc87230f2527b600483b893d70d5c8bb49e985ee19fa4f2c3a5074e277e212841b08de149227bc5251e1215cc27b49db803e0f4473e416b801a00240b549d78686453434b49279fb21d7c49349d5866e1ca2384c70921ed126e264849a92db13944b646bf87961afa4e3c5571745262629e89c68ecf13843b3461786ce2622262c53d13d506c61a884c4831f063c0d8422f8c2e08ba4e9c3e31b45274600189da8bdb17b483a49cf892239a2193c34f196d09e619382788ec70d0c77a471d86ae41947c0450186ba140428184430e3a1d8c183905692a7254c2b549b184fa051c6f542759a1209c2114c2e104ea08a24c9c5550edd1b2e2ab86cb1389253e4c9894f04ae26c23dcc0c90f71273619e842c93970a841814995a14a428248fc26704e11a165f886851825144e289891e92d30bc44b44309855617341544143932a0c240a149c98a5a42ba4e3c55f09c216023d5c4d70f55250e2a78942938b155c5c749c38a7e3aa24d3c493181d268e06380e4932b3d3c69889dc932306b42ae840b1df9263619e8e8c8e4f0a2c6a981830e4d25f63598d6892ef037c54049759a220df24b6c6631dcd25a60ff8da8858b1afc54c40b9801e002405c424586d6158486491a7209606d4346834b1f221aac1c582450589259e80081d0855b09dc17982ac92c70dc46d8495f827213448ab494786e223ea49dc5b51ad524e67dc80e6926313442b5492b8692150c79d892306fd24a62a987aa924f134481c4925a17200346d24923a34e22c482546eb86723db41bd46c38a521b0c7a74379899211442b48e9108d9062e0c586eb06f123ee2b08db11a3a077247ccf591d49236600e8047201607ea3d8cef70c821c043d88674917b01fc03c8014917716940238f2b145922c604580351a3922be8378fac913f15042b0835706fe3cec7eb8db103ba022c68e408782e6021a3d9c06107711eae294856a893711442a9849a8883031c20584408ecf157c74f470380722aa41d485c10d5119be2e880470b4e007433781fb0e0601d41718edb1e511c0e2d38e3e8cdf17442d38dbe8b770eec2cb84128b1b168c2c68e8488a7064425583d9086311ec27d432d832a0fac7fb8e71084a106c25342ed88f6064476842b188f6369a01fc9c3007e0ac44d142e98a661d9a0f6c033074500fe1748d87007d021e00e804500e900fe1748453007e147c29180030a3214444e58087086207b433988f883db0ba401f851f000614643478d0713ad021e0018491092612544eb81ed12f900fe19682ed0862000c18d8329007e39cc15488bd065a0ba4218868f0d220bb401f85c10b3a39cc28f85190bda12ec22980870b76124c47d45bb93e60a2c4b4408792ee280201fc32d007e169c174845305da10c42dd808712ce173c6fb803d0f221e5c6d682db1cfe265c1468feb131a24e403189f88b77000c194831b065a0aac21888ba88a70bb421882e9007e0cb400189cf13ee169c3818a151bee1e4c6c98d5312da39cc5198ef7003a083c49842ed88620ba401f832d0f56281c6c38003139e169c347868d142a3b8c6fb828305da1e4c6b38d9308a63be47f884610cde16ec3078a2e8f5710c4174803f065a1c0c07785a70f5627c45018df70f2e0b6c7f5820f12511eae4cb85a70d1e146428f8d5f041e1ecc8158a1d0f5600ac2d3868f0d1a359c6c984531df23fc40f38461050619bc2dd860f14311ece2d3868d125624e47718df705061e4c6b38a1108a51eae3c98fef1a0e287a391c0f1031a00bc39147039b0e0ba2218c03f05d210c46c38a150be6083c8e5443187aa0f246c3820f12550ba601f85f3065a000c1748224875f0b841ba42eb9e8e12f2174c03f065a270c174899705d628141d789a708622582328c66b1bde121a175c9a7132a265c175897a88631a340c184311dc10bae346817d05763a0c3878d8505d610c61b986ae875f000c18d8329138e273c4e283af055239cc50289c912fa16941e79152875f000c4e285d1138e273c347868d086225f450289631cf60eba218c0030d1e1a3415d804f1d720ebe6f689c885d300fc19680030a461464288851f142e0ba44e389cf138a0ebc4b38a0512fa0aec0278eb9202e27241e48bc1139619447f689d30c7627421d7c003138e27144e783af12fa05f415d8e3a875f000c4ea89cf06520c6c15585110a3e2814244896308ce230a174c32d06520ba4502896700060c6c15588c685d30cb401f89c3075e265c1748a17132a) (ReplayFast.packedGroup 6 0x30cc012823b0c122bd48898d8f181a176c7988dcf0d72095422887310c8500e65ed8c39130e3bc200ec21117b6011c00c8bfd00361b445bc801f1fd2309460d801917fa16c41fb801d03ce3bdc1418c3d1a4611f47e7401d8e0e1d1c76c8ef8803708445ed801917fa007c1e083c707a2303461285e107ca2e7c691817905763ccc61e4019803630bc00c89f68037006453f803907de306a00cc01b1792006410b8c2e80370064617801b181a0f6c6ce8bdb003a1c8c6b7401d964a00644f88c2e8037006461789f30036006461787c9184a0f2c043801d0b6e00f44dc89bd1b7a176c5cf8c1b1dfe0fb4776841b15ea0e9c61984810b56379411e8fdf0e0223640b88637056a037c7988b2504a6075c06940878036006461785b7007a0e941f68c1a80bf16bc00e8feb051a3c7a00cc01900be2f6a00cc0390782006c2e88019010e1b3c3668d931b5a04a41cb8c1b07d60f5c2148427184a303457a8c331cfe37945cf818f179104a604382db0f2e00e41e0801b1d9630f42d18f28810f011c01c83c10036021c5e485a7003a01d40b88c1b07d60f5c6128c0d02f62e7c07881291d9630f43cc87910e1618dc02e90cb062104a6078803d072e10a421287bb017d021e109801980720f045f5866f1792021c00c8af5048e37d460d84291e263c3405e40878ba200e41e0801b0d9a0b6c31b87971d063a145cf8c3d01e23b2c7ea8d090f35006600c83c11fd227f4612405f80be30340948c25010e283a094c9fd0071021e0c2902904162f2202fc03907ae306a01cc01b007a39cc61e85a30072017c0438a7f02522f2400e8ef71b261e4c0cd8f6f186618ec61c82491bee30340338d3484930f541e68c25181a0a7c60d419b82522f2401c801b1ce630f40438a7f003a3bdc6c987930e0a1eb4146846108f616341ea8c248253021c53f805f003639cc61e80390b4600f47858d9508c211ec6c38c25181a0f540c285cf09ba1f8c3f68b9f0032043c08f806315ea00540568df4810f083c02fc01b1ce630f401c85a317b6021c23d8f0b179204a48a9866f173e29fc0c6805e8253006c043847b1e162f245ed80391ce630f40948a7f079a00746068ef708a61c045cf86371d0504a65ed801b010e11ec01c819900be2e7c741870d1b2604a202fc03d01e2015c02f80148253006c043847b1e162f2401e8f6f18661ba46f2863315e9021e612808707aa0f244ff8a7e810f00e42f9801b1ce62f6c2e88c3d0b4600f474291530f2e2e7c16d808713f629fa043c2df003630940348185044a01043f68f0b15ea047c1238df480732fac5048beb00721dc202fc03d0dd2189c05f403997d6017c00d8e73187a168c4db89bb0ba2087453f801d008e00e46128f291c6a1e4c3c887971b2618dc16d86bb03ce07e403a828705220d84113817b058500e610e8a7f008e174402f801b007a26e44de819b08f61ba47b78c33183600e4214841b084a03d40788af509ee2e7c6f28fdf181a16a4380405f803626e44de821d14fe0f541e68c25181a306c0cd847b00721ba407a841b084a13da01cc03d08f60ac43748129053a10a421281c880370cb4606801b07b22e7c372803917d6017c6178b79010e30f478b8e3d077a29fa043c01b065a303401c8beb0da6017c6178b791c4e11e453f8f0b079a0adc8068bc880370cb4606808700722fac369805f185e2de41e083f314fe006c0bf82b70d9e0b6c6c987971aa63a145e48c3d188211e43f185a11866092471543d987b21b96369805f185e169c2d18bc913f230f21ecc03917d6017c6178b79065a30343698f1714fe00cc6d2432d80722fac369805f185e2de41ec832d1792082c7858bdb08f230f471e84a5a3862e7a196c6d307b200e45f5805f185e2de41968a7f0066389c61e8da5173e38f41dec20f17b50cb6043803917d6017c617832d17b60ef4337432d8da60f646c3408780722fac369805f185e2de42e785d10b9630345ed8c3907b2082c7118d37041e098c5e48b9f092229fc6b98d53008a05cc07682b50dc900e602f8c2f140e1dc45bc82131792087453f80470e4e002c004803915ea021c61e8fdd0e0218dc0fc80df04a6035c59240878e4e00e457a82131792129410e8a7f0da62de44dc89bd1402021c60d832d173d2806369847900be30bc5bc80270d9e364c35d8de5047230cc7158c408e4f084c5e484a50da61c9c61e85c108f20e9c4fec3eb18351c9e02f8c2f0b4e2de46cb8fdc8c6710a460d44a584262f241de8477843a29fa1dec3c100be30bc0fb86d3008e0f346068c1b077a002c00480391fc62bd423b87010c6e07e412980d7130d11de3698b791fba379461e8ff918650ef636989b9137a404c61984a5047208f457a8ea30852164478d91130d7a11dc78483bc894b404c619805f185e2de401386d3137226f435d87010c6e07e412989fd0bce18cc1db8593094a2792369c72717d6282402f8c2f0e4e2fac5038c25140229fc1ea8b790b4e28443698bda94231c9c507c20d17d5281e2e88771841a2f6a393ca07181a017c6178c25140229fc1ea8b790ee22f243378edd0e4e2f6c2e582b51872098c6b9477180be30bc6128a0114fe281c60683d516f2082c5ed85d10ee20b6c3cb8e2f1866404460d4a0796f230945008a7f00be30bc1ea85cf140e2fac15b8edd0d9a2f2431b820b17b6))) (q (ReplayFast.packedGroup 6 0x411c28484190eb61cfc38c8324924b0cd43be87870e2a1cfc192c241061643da120c0a30c1e090207cc64b01f108b622482038d6630720f9c2f103d609dc82a8325040607cc116907a9213155406488c58c5a3d7a109c1450216084a3f1c33d037d1f7e29f8577088a16fa3e2c4f30939130e26184f3088d1f0e319851502163aaa3d6c3532281001637380048f3f02c46b1479d8f021b6c4d1479b8a9a358c0e28d7d0156042c0a586328f3333fc37b91028f0b14b42b68d651efd1dc6303848c8ed71a3c6d54751905e263446240af8a8602ba391c723074d1bee064862d0df51c5e03980e68df7182c37d863d060e0c143ce46cf9a0a3dca242c3ed090918fe0bd8ba08b972ffc2bf8bf283370d3c393409d8a5a466c367819b0972183418582e70f861f1438b87a10eee445c80c863f0ade02742d381e70b96136c6cb453581a244321ecc62d07b10d0e3be87870a6a464a0c7c343031d044e6b18779022602ac0ab86328e8f10242214745a0da19ea398c985230a185a397c37112c607740a280d08e4f150c79d837f006a0dbc15d808b1b6103362ae862d019a36347524723801a117a184c34d03d609dc184471f89f2309a122c56106d60d2c3558245131617a2385cf9d0216356c7eb86330156052a383c6ab22351c161cc8fcc8dcb119c69446a386aa04c41d0915d0b821a8a371c5c107411aa61b585630d52233a0f0c56302be0782114c71f04511b1621486088d770d5c3628fb70d76250a36fc1531ab602c605580b100291b4e2da85b313d51b3e30689d68d8b00f47398f6f13d51b061458be48d772aa44f546b98ac6233c1b58d5b1f3a1aa645881dc8cdf15543c2464388ba05640888eae8c670dc406881d88c43193c69e460986ae153c3818943007a3b2c1d485bd13d517fe15c8ff70d4117d61608e108bd31504355858480a3157c02845db9af600541cf84868ba3198c69e45bf807e14922d4c3b70772164400483a48b470e9426245a1897a17ac15940af86a61bcc054837f015e251a2c6c3a30742002477445078066016c042450193da0e8a27bc4e7003a16242a086ae89bb087c10e8406898715842a18586894b1aac1a5854106d6469c2b0838b0b0a06542738244893b14fc6c044778c16400a232c64f220d114e1a38dca84b7096c13343db858223621ecc0c906ba1554280876f19fe0c1c7c2877a877b106c6f98da686c31d7c4e643398c261672196c4d71e9e0ba43e285070eee1eaa168c2d105c60b9445b42d18fbe0b843f442c38a821aa215dc56102ae077215cc42722b9098e0158262856f155c430429f86ba1dba14ec6b518390a4e1ab904085230c746a242899812124c611428585260a12143c6411d990a166e681e684c7409c2d886c084ab013c72442498a1a077211dc0270dc508362a18f9883e3460448482ae83af0d44336419b8672063e296860d0f3d04a62968cfe810f1cf43bb8cfe80cf1abc61d405188aa138425f404382fa05e453a4041964e25dc57b40398a961aa200ec4e71c19006e03283be8033006c617801917fa00741e98a7f007201045f5801d078200645fe801b185e0f14606818f07a629fc02d83cf184a361c5ed8e6b16f2354c38086371cca1292020c01b185e00645fe801d07a611da00ecc1b00322ff400d8c2f0b4a007460685cf1aae066c53f801d181a00645fe801f003630bc81585cf0b4a26dc4dd81af202a14c42fa879103e2102c6d68beb1fea11442ac86df0d8a12742df8770803b00645fe819b14fe007c00e801b185e0f7c61280410b9217442e58a0717b630e45f5826300ce17a40c28d73077e082c6198fd11792401c5928043145a04a4367404180322ff400d8c2f0b4a36fc00e83df184a006c617801917fa066c53f801f00a230f411d8b2500c2092412a8af5008205c40c2817b03022fac5cf8b79010e0a8410680f117b60c440fd8253056a035c06c8d8b0016075c258812d1fb6049a12ac19b14fe006c6178e891bc20b445ed424980322ff400d8ebd185d08ee00e83df184a006c617801917fa066c53f801f00a230f42d2823b035e118471f819b14fe006c617801917fa010c3a28b7901be28b457a8171030a05ec01a8beb1c2e2e7a11dc01b185e00645fe85a51aad084e3b581dc8337007400d8c2f00322ff460d83f908ca309200ecc1b003a00645fe801b185e16946fb85f5031e303200ec01d14fe00645fe801b185e007c3c98d671db240520c7c01b185e174450140d38d36130a043c0470ee100761de801d007308545e4401d803630bc00e8793010d007600e8c0d00322ff4015801b185e359c6c990150d76105411c80d30f2218dc0c78c330b86306c0fb89d305662c940268038831f006c617801917fa00ac094cd930d76359c307901481a7006c617808780322ff42d28f28804b166c310401d80322ff400d8c2f003a1d443cb91ac803b373c248801b185e00645fe8465184a08745f5802b003a1c346b39015082a111c60d401d803630bc7238e83056a2e7c0c98924803727dc4f789f504222f6c023801917fa007c4db89bb0b62006c00e86cf0d9a359c6c986371b5a3be48138ff103ce3bdc29882850512306c0128eef181a3cc47238dcf044e0ae4228855908161cba012cc3d0b6a08e400c8bfd1df210548138dad0c6e08445ed85b1136e26ec59280390bfe) (q (ReplayFast.packedGroup 6 0x93c479441984ee0bc4853815720790bb66f182d70259093e3aa896b122213442b28a310a561d544b5891109a2154c2b4877f058e09bc2b285090a9e21c420c8d7d05263f5c127917b089203fc3a7812d18222f0409982ed08c213f423f818917e20f0460c828d04c521c661c852b09a2154c2b4877d0e2a21d4424887112bd30e629584d10aa615a43be8715112621ac30780a30676342c4af45098a5613442a985090ad128c678684f9146110666ad8418984b3c34430496b84de20cc4b5889297933f5c6f18f9c93070d944af4775930615ba185c60f06151066356877486170cd47bb830b083121be0ff82248eab159406686b31469033613680cc8d330db46e545098efa345448a8f7f1125063e316818e88333f4c053908e819b03344824107844e1a62066c0cd020e106405188a90a562f2220cc107149221ba083c52b020e03343658c251f2e028c434856321da030407286d70db61d543c0856d0a12183c20c4c2f81923eea612ca491125306e3eb84d7111130364368f7f107928ae0c08b6c8fef1fdc209483b8c16183c41d496f945612ea403cea5100d21c630780a312dd03360668565020e112452486b90c6a21c447bc62d182d21c6408896b10e1033645580cd10d51fde301832e8fdb18b445547e791ee39d43f643798fee309a0f9c35303e5050e173814283fb154c1bc404f809e07f2151c2a30fcd093e01b824e92eb0db44ba4929899224a236fc1490dbd114e1b3845285770dbc15d4a3b86be28ea283ca4912210f761ee850692d30db44b443798a520de24b3c35f12cd07f62ec81fc92ab156c4aa4bfd86ba0d7c4224097812e00521bac2e506e92fae1a886610d492f6e305913a97931e147bf86110a123d0a5dfc4d710512e8e1728878820f2414455810711e614ac2aa856d0f0e1cfc4498b9f86ba43da1bac33706e9057e0af81da9727182c44a4235882208d25c7ca4904e107d60fa803b006e250a45dc3d311752de62f084ba92970d9c4a54b2580660ea21edc5d907b52bd65608ae3976205cc5c44aab93922c9a54fc0c516351a7e1b3876a8c2b1a7c30a8f44953335ec0d44a7f8a1a38c252ec50f0a1a12f2525c5951a9929261378106948b11545238a450109291e019802f090d291602b805b1ec528f6296852f106128ae6ef84bc93df361c7a382d88ca3194424449c9818e0324422494d83523b2c201418386d6158c0da81dd2106024c253416d82da2954536818314e91b962c88ec8872b148428f912d065d0a9e1ea83cf153508b6297894c83870e541538d78820f28b408381c30f062724116429d945630c20e1ca2d038627bc2b2822d02621b9414e8c2709d628f2372c82b19fe1df43768d1511d2207447886e521a11d7e3af90d2947b15bc3be86ed11da207c47a903f0fd528d62b287748f571eac3af903e92db151c4b64a3188923042516c5650d6528a608f910a90b7115425d80651c51070e0e1810710b617444e4c41508aa118408382830472159435a8a29220e0e5c5ff81e909c644241538bca90b7070c08385650d661e0c50441c38aca27bc0e18683146228d44ac8337020e1acc4e0874b147604fc42d8131145a0dec39e8777139128ee1ad884c9463070c51a8959066e28c451a852f010d28c64b98842838728d42978cff0f0e1cfc3be86ed19fa070c083834d036a0dc4115906d01fe0cdc2b286b3183a1124098837b06fa0d6c16f908904ee23720e1ca35066e14bc67f87870e7e3f440e149c98e6e1bb467e8d150ade119c4e48914916f1784260420386ba22aa0e1d18f06f506fe2a581c2820f080c51888b7020e27bc51d852f067a33fc3be86ed232a06fc07f910b22d528c645b8107147614bc67f877d0dda28c251dc9ef020e207245bc8b7020f080c51a852f19fe1df437690a119fa03fc083910b1209041e51a852f19fe1df446386ed020e243251ac9ef1065173688385cd221526361ad898c946714a44144a31820e23a24e6c9cd10d128b6416895910c128ae1e28c0e943f231c50f890c8407159422582028b43053c2b185a11c1528a62b2829d88960a72513c52f0a56209250fc107106528760198e18943706dc87c49fd93fa02b400a4a19963a037c576429f86660a7a50bc35306fd285666d8cd9170a323423485ad0c820a12508c615141f3c3c4f549ff8126104a168c9ff05a2232a4ffc2d113fd058e0b1815b002927fe4ff87e4941b22dc478865511d1282635a8774940f143c7754a038b22177c1d4840293fb27f400a4435889610d481684369403032444d4939927215ba3f3c00321751f8650087e705c21f82500c2e513ff0b9c45a432d820a0cb24fecdd31cb927ee19983ae937b054c4de49f98ffe135c48649f78ad61e1c39f87ff13ba231a4fac153097a016c0d049f380b642124f8c0851b4a01540ed41598ac60dc468d81dd02b203424f7cd09045b159411649ed89d6424a4ebc3330edd274e0a98f68939b217432a8846937b052400a49bb8292042c0d149b989d6005445e8fa2936f018400a49a39e8e38a24c5c0d91635261e13f8a0c804b0cbc14d8f2f13d616540124985802200240964977883a1122127cfa7049e27aa4bac1ff05f244aa4a3cf9b0b1124960638974852b0a54544489f86e2227a3f9cd5922611c7e3f9871e8e3b1acc38e4325866a14ac051860f124a) (ReplayFast.packedGroup 6 0x40945d0432782d225943ff420189c61d0a0f9c1e10506209c2b2826d0bad078620a8283104e15941bc86b303e612441008c2703c21f9a100c3790aca1acc0f98491082a0a0c41384ff03c308040f0854d0c4e0c9a100c3c10922094c10083b317ba1d4c60741e18aca07843a18c27183a0f7c1fb83eb07f2303c6188bff1502173c00f8642858b2a7416287110d7e1a2a4b6c15d0fb205743f887851871252e6698bb1092a32d23a1c565089630720f7c1ef2169175e87186b084172ec463f81751711034606885d7146903462eb80d109220a0c413825309fa07cc1e08461072e2ffc1318bcb0416085c10a8bdd062330c454081af0e860c421a0c3410a5e06aa35cc4d10d7123e62fb85f90b39175e14188270ac7159413686b281a303441bcc28304da209a0f0cc1b1f862efc3e5412584623972068c1250506209c488875501a2158c1b881dd149206d435c85650d061d542a587cf0d66438c60e8977094e27e461341258506209c48885650eaa03440ac8017082a29241b881e10d6a0de426385d708aa04922ebc4d7177e306c3a0890a86f3158c0ee856506f2309c00c84ab181e175c60e864388960fdc1f583c107f230c45ff8a81202a38dc7fa41e18ac60a0c41383710aca1d5406881dd149206d4346854b0f9e438c0f08bbf1f86306a0f0c5650d66309c2538977183903461b886431f6a034488681e0904f209c3ff46b98d721ff2477c3471295209e29388ab045a21ac4138f0d1306220e2978832904f2adc4c1482397420e245c848118aca1acc40845278a4e2442408c78303e5149e40888831156149c47786cb104e25b441148ef845a22ac44188110a4e159447788f914521ab406c844b018a2d4247cc82b0d9523be44188111156149c4b68a330d95149e69785270d95204644188ab045a20442b280d90d5a031459348118eaa159406c88ef1022112c54f48ef8aae23bc281862d11f123be4fc914891c315547e24883845a21aa440cd7312dd217e48684d511f9200e297852910051f460ae87d08f7314b4294885e8f572e3c48845ef85e6055433c82d90bde130237bc4d11ece1bdc2f247718a5a26ba116c22d115519362cc91228503193414046a98c0e1aa2116c22d118d1d866f18985218d1d7e87e91a48e370eb444046b98fae1d043e544438192110a354c4090919096647784cf11c108b61168c2504b223cc13786978f72224a12cc8f304b220ca27cc7770ec234342b34305899220a212cc36b1a5e1434846422d845a309447983051066159478686b913f213e431a8258860b0c1447940cd819a0c1e2a68d7d0d520722182c5650d5a0dac7c4422d8ffe1a5c3dc822d09a2141c449422d8c6a14bc67f877b0e3615943af822d149213e412cc62d184508b606487b90aaa222c316822d060e0c1412c475fa222181c31689708d2f1a5c0ae852f19fe1fc43af8c388d2f18d43ff85650d5a14bc67f87810db61df468a86ed0ef61d7406487b90aaa1a5c524850709a218b47dd844319de25c404c84090ee213e234bc52f112a0d143d586cf21a21a5c34a87171116026407f86070c9e220c1cb910e987305744004c2587b222aa606c54b0c361f3a5edc88909aa22025b3c02d1be12ade294890c946714bc5194a998932303a52ac90d106640ec4494a31825220d227ec565228e13f4613499386ba264a4fbc52f13a9136e26d856e93bb139454c45db8a8a176a16bc14705ad25f61538ab481fb0c5407e400d801a00240b742a7854e1f724b5cc2114f206045b9495f96de2d9c0bd8a5492ab2adc8b083c9154d254e01e83a4926301940b3445981e2372213ec1a705420682087c27d021e11620afc56302bd21c683f82669023198c88347cf86a225f20dfc619037d1bbe1138b9f1ffe4062266c4cd0ddd07d61ab854f1f0607d22d0c5a11f9115c617f8570821b043408d80148ec7153c6978f7d1f023c8c7d5475789ca3a7a308c0c9018e1f3a29bc5410d56161a186c40b0a6e1a2430880a3209e3bf43ad830d0e321d8a29cc53d09110c5e18b823120e5029e29c860f014e1d5c7e9480d8c6a2c8a3abc7570de11f766468cc907a22ada3a2c62d0fb90b1654e871105891c7e29b8bda850b16bc14246f9a2f6444c0b345ed8e7a1ddc818415d82ba24122b4c6f922c914ae2a9893088330d744ee432585de3b3a127c305085907ce2b2871e82bb1d54127891120621e1c39f856903e6093c3aa891120621e1c39f877d1a2a14ac4aa8325036620441b6880d04ee0d3c438837d05be057420c8969214e004c06782310bda1d12438c34f03663034346854f20e6205e1188698902307cc1278755122240c43c3873f11262e7c45541f3849e1d540f9891120621e1c39f85698ad20df20f9c26903e511fe173917e83e70c941a9824f0eaa244481887870e7e1df43b2852b12aa20344088f0d102e2c440f9847f0d1a243a40bc47f114520461a9847f18492036127880d05ce231a406c24f0eaa24448be90308a130cd4199887488ff09dc17881eb05523ea47694325849e1d54488903109a21df437690a1064a11fc40b82e522fd0c96192880c88ff2444818877d0dda428429584d10aa609a4408850908fd1d4619b88328ad30b9446e450986ba20cc2b5877d0dda09dc1a6833719fa254c07f82df1ee111fe295835d0ea2154c26889f6849f))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7407f8007045a13242a98529022d001e2648553000e009409e86c304da23d209ec00710ea230433788c8804b0dc40da868d1f3a153c89e835720e608c4012412180960c9c0038509024224447e48fc70f5e03041498359045a0dec39b873b1a2a1b6c0728f4f112a028c4834121809614a419385530992114409e81210d86245426485290aa6159c3c3873f227a27ec46e413d8992154c294822d027a13242a98529034a0d740d8413d85263f2c8c781b08243001c43a88c1027a0c3489e88c880970484025904911e5012e09083270a9a001c4888555217e11440e8822d031e072c6be80ff0095063e00381d1045a14a47ce8d5b01fe026408bcdaf08a21c543b2846d112622ac327833b044e045a090c52902423f1c1ac8555000e14243b741218aaa42fc09082030a5206c2090c327217e15541b981c50a52001c2b2870b024219ac358813d031e074e32a8c3e83a31e6c38588b903971b0c47a41b1800e142439441a58d8622b20c7c0070a12459c46f413d800e14248b388b482432eec0a687c2822f42a44f54109800e21ca065cfc31115029617c8fa4810f1bb450f407f8efa1bb452a404b85d2245201bc8f5031e21fa003c087014a001c14180370a4e08b403f804b100901fe1418109000f001c0658a3d00fd032e04380a5a06a070a03fc0370d9622aa003c283006e22ac1b280870a4e070c33191110362181c03f9035014a001c267889301962e7c377873503c6343c856905305be205446890430916234a065c1c30362124412c88cb091615a482940a58386021c81a807f2222181c3318351006e22ac1b281ad023e1414297881d1016089c5cf83350dde1cd439581e304e5001e14181c3010e40d403f81b1006e22ac1b284610a4e154c0b88fb10ad6455c065877b0efa1e1c09e8d0f0dda1cfc08b8b9f102608048c580a5000d045e0e18087206a06c408b880880ff0a0c0e182fd010e19240d8803711560d9408f85270aa6048403f81d11a1e1dec4418283006e07cc29341219f7a4172043c283038600dc11685270aa6021c09081a5100a3b5441c88690f0a215a0d2c283038604840e98087006e149c45581cb0349074e74a882a8397124418285d709923b544e388fe834b00dc8a488aa824300dc04381c31f3e28cc1418527115612441828553045a15ac3bd8d0f100d045e01b81211155021e14180370a4e154c248822d022e0a0c01b88ab0a4e14bc043852f037613f48a441218a5e452208bc8631f8a0a0c084c037045a20e2043c4910bae4522025c5531f81001e0e981d1009603b408480070dc101fe2638133224e273a01bc1c300fe00dc2b2826d0d6a13c43a1407f806e158c3c14037806e048404387b90396070c03f8117069e0bfc0f0884b06b6069441c870910c6455448841a5806e01fc09081cb06e6021c0d28233107106960e182ff098e06941a0423386b61c243dc85e48397048401b84fe834b3b9408b834f1f6a15340e580ab016226f40d242079726221a0f0c277228a25a2090c1e10241069603b81a483c3131c0e1807f022e15c442f4121838601fc090808704da078474a837883c3155c8b6856b0efa345425c88f08243021c136887d0ee22242043c1c31f3e01fe01b80871072021c0f0880b0bae021c0f08bdb06220d4434681c31dca081c13b82f321b20924090815500fe0052103c52f010e13d20f0c0871016155c29781e106be27520f0c08704da21f2043c4e3010e00dc4024087806e138c4018311038615943178373040e131c431830b10ae152c35987cf0c262fac2f7808703c1081e3178373006e138c18883510d1a070c2b286b30c86213413b82f306da092415681211d9e43cc32e849b0d06081c4e082328d07070c13b82f321b20db416a89b11d5a00540188d168937070c1b6849a8c870d6c2aa89f68c5f00dc27184ff84da213a271c83312b2138c136881c89c7155c7e04379866a381a188c379062220ac0e1862f09c613fc4888369093613d2317cfc3062220d42ab91a8862300dc18846279f8620121bcc26d06f1126e0ff862e86f320ac1bc85570ad61e1c39f84ff12fe126a182c305105d175e271888c89ff202c4ac887c89fb3f0c18244f58f3221e2271c4c91111126e43e8fc510390de601b883911c220121a6d09b0e690d0642b8869109e1ea441c4263827a259a124c27721b20434090c1b9102d00de1a083710506070c1938f9f069e3b547c981c7022e34bc28682491a3604cc6ee8e1f006e04847e38555122224042b286b115022dec5ff8bcb04c642fc61342639f8e1594263909d09ea15ac5f683c10ef61b4413187690092126a03fc4eb00fe06921a0c1c306e21f042b283271f3e1ab2193c8931f8620ca115c019172a126460041c38ffe03460ae81c3069a0a0c413822b01a215941a086ad04d60de42838a490d060c9c4e0869886f30344435434184d63032188c8051f8620e2100c813068221da0f0ca3b21ed070e0e181e101a208042a9896c840305743aa87d10fde1f543fc85570f0907ce2a9856c83c3070c3aa8379102106fe2c88593037d070e0f08f0d08c20a0c0f987830402131c35c891108aa1d0c1e0839717fe070c1318bca840307840f9846101a20a0c4138253184e080427e83c1072e2ffc27181ff04c62f745e58215042e0c420b2cdbb02c9138e48881690ffe) (q (ReplayFast.packedGroup 6 0x141c48880cb1fa225641b0886c8227033406880370aa603f647983111229033606880cd01fa04a40894135924e1ffa089c0d1019a03f4297811301961f8445787d9131a21ea07ec00700fe00dc2a990390efa1e1c376873f04d6027408481cb13f6428446a40cd81a203f40668129810e24dc29787750fb103362978113019604a44888fd112b20332094c553124e3f143ec4113813a141c4938109024103f600380d100fe09ac03f803720721df437681090619034604e8832819b1f4c41e82e7115d032e04e881f11c221fa04ec0cb013a034446340cb813a032c06682e706fa1cf43bb834c819b02740ae80cb06e60d0a065c0fd067e0274196852d02ba23cc06581291222141c06681130aaa15b43be8d150d2a193c88391a902e241a443d8137107904a62a991a9000e09ac44940cb91e603f406585070aaa46a4449411391160adc8d440cb813a0cb4296869302ba001c2a984d10a5634243be8d150226032c09486f7028d04a637b883c822714b44c0888a81fb02d447a809d06860572065c349022502d61368006813b1ffc04dc07f04d2001a043c26b000d00de283807e800f22ac1a0822d000e021c196833f006e026c2838911013a02d47ec86ed0efa04a205ac52d0d260574518877d0f02032468a86db0e2e1a542328820813b032c41640378682021c296800702ba00dc1398d631222026426882e0806f0d041168087067e14b4349809d0a0e264c01b409d800e021c1a0822d065a027419f852d0d2605742b285530a560a7c3bd8a01006e1d7487a8d77016a1aa204ec8ed06ba027444587950a0d026e4938832810f0d04003809b010e03f409a85070d2e20ca09ac15d0aca154c268856f019218b43bd8fbb12e21d7404c8607061503f60ae8273122213446b18099185d030e7e18894810f0d04116800701360a0c0b8815d018628cc67f877d0506021a061c36b0a9a0d246b18d7d0ef21d8204dc007068208b406187ab0136001c1a0822d09a203f423f88f481fb001c1a0822d01fa17b420c40fd800e1344346855302ba0d040da8565140218b42b78fbb12e213e43bd87810132181c3d2875d0db6123428b82848137026c0038341045a030e3d5892709a211fc40f409b800e0d04116809b11ea243c17383348137001c1a0822d01fa1eac082815d08a207f431084d1013614a423f88ec81371344295877d0f021dfc3c387150eca1e84163873f083223b443f810503fa11ac113833b0c9e194c06189eb0c0e026c11f863d036218a43158189026a1cb2193c26f00fd001e00387ff064e0d0411688830666264a193c07f04de23ca174c52f087a1f8a090ca270eaa1f343f882e902410c3619e842d1209072e40f916b0a5e3efc3f14007864e0d04116800706c60c343fa81cb1e9e1fec3e380cd0e7e1fac5cf8d090fb10d8e0038341045a1d5448881cb1219001e0038327864e1ffa003c341045a0d8c0038333061a1fd42948992800f08b41418d09000e20043f59135179244bc3a743638aca18d422488f686c31f4c424815d1fb20cb449386ed10c221943be85cd09b621521a6c12912290d061a0886a8687159438e43419156271437e86c7018a155c365850321e90c462968310866b135c8bf43279afe01fa186cd0900fd0a162a3856521ce18b41868099050a0e5c4a1840908690c461a1856c861b18b487382850c7a0264204860721221492061c06b018624e2185c48d0c5a1d1a183c5e305b10c16881909911990ba62a987fa85c3439c7dc85e4855b2d3c58684991681073e06380e514be073a0eccbc30d822dba030c3b91e7201840ec42a78c02283a145c14f034104f609e85da84930bcc12442858aaa110a066c34901990a0626382a684e70d2418340d182e2034207dc0fb050105760b8815c84c71a3430a4259884a0ef20c1c183119d08ce1f585fe842717ac501420387d627920e2c02705090426516813080ff224c7e1810900fe192441941b7917a347c00a407f9126243403f8557235206dc03f8203038a13ac08485290d960c04041826d034e04cc0aa8363112d071608481b700fe244426485292292084a0d8c28d051607f203fc007021201fc0d88529040608cc275830104da26ec42181c5229d08ce48888630aa626020d8c1b7036108c63168844838b07146b180ab137108a605e8d9f15ed06de0db807f1ab60264294879d19fd01fe29482290aae01fc2b64229800e189a101c0070406042429488530d9609b444e421384da22a2101c109036e14a426a9149040309b445541f382aa34aa0f1c229075d078630689068213042447941d185f221ba084c00703a220e4084833320b507460d581b6839724cc49441b7800e21aa0d8c00710d1051e25c886c821f051c08741ab869a25fa09ec1b9027906961708262831f04bc0db8df2829b367c57f414b829a448209ec5450a4a103c2ed412186c215b2003c0070aca048409e8f7d0c92282209ec121017a159422488331a022baa090c007064e19240258270822f3efc0d54007800e243207ec8a307b223b2012c0250097071402581450a6a052a025c3710c66077408582130a2a03f2003c3270096048400390491f921ebc473887f11360a4c7cb88f4800f048402583271222154c2648007045a045c29481a50ace1b0c3bd89070eba242208bc327009604844888d5b0132) (ReplayFast.packedGroup 6 0xb8620282e111f90e3e32081c486fb0194760437988021a1447e42c5858a23f21bbc38f11f90c4604989b6804b3584012430985e20c22122c4a109f505de0bb87fe847f3c2c8c6422d8ac206d42a0868d234e09141168f910d56161c188841d047d0d8e1d291af0745001e1a68007101909ce29d8272864b0d1c19243618a86350c1bf90c500aa077a1aec4e903410d3606380b4812b0254197434384a608021a0d0250ffd0cfe7018830867b16548dd433b8c9a39ba196c32d0b450ce62ea8e86866b16c40f3433382020414414432d898a00f468c432795ae18ec56c4317910a240c3a088248003176400043118af2129a187c8e30142206a186c61906710c2e19b894112e50ba6178863085c325548b083d5079632aa15ecc2b14f60fa460442bb87ce39b215bcc2314f605ec5ce42ad98462fa40c28a7a82fb2e74611817d17d10aa62878748853f11ec22c42518626094214acb9b14f205cc5b942858c76305a140c281178e16b45de42818b6216bc5fd41298252365213ac185172d05de4af817702e606045cb417794ea05dc52d42738c16251423b42679ede0e8c69080388483281c7cc423f8ac214dc2528446845b15842f4422788aa117409641fd8abe13a42f441f587c639da07dc0fb065d078e53c8af101be2c820f0c59b1d8e1a7a0e9c59122090746103860f03c1072e41d88370c1a21620e3c32900060aa20e1c92b006d06c61fd8446835b0fd46da4001857a19043d8867500021ed43898dd0834b307c24a8c04800f001c894415d800e137a0a8d14b1a45051e08f8663091104de27981a6826b033c15d412989da3c4a090ca8102e62dea08cca810c7e309a08bc08b2011044e2a18d2f00490426273855f0939041e34786910b39032e04984808163150c817409d88c6278c00c4025806e150c0658f9d004a356c085809d00ee02c204ec04b122200dc01285430106111c7cc4025809624440d980370abe150c3468f9900f2356c7eb86bd0a4a116c2278f7d06ae009408386d30cda0b0c215809c804b01e40128270820f00dc6ad854306ae01e402589111f32041c161842b0abe06cc3468fd70d7a14942278f7d013b04242848905121a21ac04e8892820f3e7408382df00f203fc32782f911e628ec28483770e6a343c84c884d03c62122084c851117223b4473887f06760272083c0370a86012c4888f9909d2069c08386df088d041e6ad8fd71f3a042c4dc808f09d63df42a7868d0366069c6e084050d8a100a07ec4291e3503464be8281210e1f72066c55d124901e6137803700f2150c065c04b1222157c27486af0b0901e60258911006e3dac1a985430f5a34240e386f31f32157c274870314221a34007804b122206cc223841313da0ecc03c821308061b4c831404b8096030e7d08036814b0d7c14a404b8096231a043c5610e5d01fe0c682d2809701fc136803700fe029406186930d5e23cc025886b067e156c0d288dc8097012c04340c3814a00dc479891500fe227c4358d5b013201fc44f8a3b1511029601b807f0186029434986af0cd6074c48640c38a863df408c84ef0d5e161428a84871c1217046f789750cd1029606180a51ab62452052c037014a2452061c26900fd02960fa807f092234cc17c80a5016201dc86c8151130e0742052c07f03fe34cc7ce83570d1a0db47ab8543092206cc838831720e618243b182670ed6023c74c845f0a4a029425b85750aee3cd46a483ff1b12074205ac00710cd0276051860f0a623dec4c8875b061e1c64120407f806e3e8446388ab00fe00dc04e892b04e1027603f809d006e24ac7ab8d7f11e624343de88dc813b00dc48a807f125609d403f892b04e23e740858d5b1efa150c34684910ac20a0c0d98a110152104c292845f0c8e437a04dc3c100e9021e26187b680ff21ac043807f067e156c85188aa810f22ac4358037010e01fc04d8f3d0132192448686550a66041c449409b9e7a342404c809b0c92243204dc53308a21a2404d8904810f021c01b807f04e223a429984510de60264684868911ca026e305899080ff245403f809b013a2ff41ab8f3b01322a24422409d800e0ccc82f8840813701fc43583330ab6428a043cd7f04e101fe03f8087122a358c2a68d7d0c920a0c24880370d5610fc7ca8f9b128e3b5c06c89c909e619fc7e783b70559021e13a807f810e026c32480d90ab221b4456890700fe243a04dc2830c92036404d86ab1f2210fc7b28f228137001c31a84491bce229a043c8f11efa03642ac8851113623b4473807f939218d40d6862d08a214c420588c512b61ada01bc913000f001c04d81c2800f231c0438007006e034404e89f8806f0c9c043800700fe034401b809d9586032c04e8507122217340614037806e154c068808701f901fe00389f9000e01fc52490be810f033405a800701a227e45618087067a032c04e85550a5e042488580ff022d04267e0888e813b02740ae8120819b0c9c05a40cb89a21ffa05ac0d10a5e02d421e8fd8816b02d4068852f019600dc28387eb0fc222bc3ec40cb8aa602d4068852f11ba23cc1ad89d6816b0344065892712223f4405a886a819703443ff807f05d204240508904816b25644794007816a001c06580d0800f01fc003826b01a200dc81c87870e7e23744fd88f2819724dc3ff40b5816a03340688113026a))) (q (ReplayFast.packedGroup 6 0x16e42db859100ea0eec77d81a703ee2f9453683d117bd07de0fb8d4905223dd426c82d080eb17e4225824f0b6a16cc03881df1392087c0fb82210afe16dc2cf84390a12352403a85d5067217f4386878b0c8200643578a4b05860db46a0407580ea308a21cc5550aa5093e2fc844b00e215fc22385b70b6616d4136843903be16cc2db85f9043e09b421c8dff0b220884100824f232e0eec77d89d3091e095c23f8610891f123c3a28073149d093e21c80c9049d123e5288b5707a22cf221cc53f01ae022e049808b087101c62c885f9091e0acc6ff85b5043e16e42db80710aca088454b8ad9154a2a1c559802b1dee1c0431b862d1e6115961108ada80e301c42b28ca5078e33122b2c0470aca31ac6218c891dee1c0431b8dd11c8e329c15a8a4a8acb011c1e38cc318e231142ea8ef70e0218dc31681f8891f17e46ff844b0b6a087c2dc85b7044200fc2478a5316662cfc5958b63008e01cc1e883c7051a2d645a487250ac9123e2dc85b70b6a159c038807301be30fc2dc85b70ad231ac6218ca3091e3bda2b4c04d0b72164c1e883c717da15a477b828d1e661c0439282b50c6e292c19c8cf88ad327646228af9188e465c20f91b08acf2a5c56c8adb154a2a1c19c802b0d0d15965b48b648ac7064c4f38da48ab72a5463483c718dd155e42588db212e232a2aac55515460f0c557455587960f446434553993632e41e38ac883bf412c0ef82c30d5d122e2ec8641091515362a68c8b15360f2c640454d8a9a0f441e38ca88a9b2a9c1e18ab48a6f14dc647454b989a0f1c627452b8a563242226c0390899151e72d8f548a8b15f42df4537995a0f1c55c453594e60f1c600453389f215fc21f453192a61204297c591071a003c1dd452d97ce087453b452b878e32ba1dec3bd11090b767aa8ea71e720b72294c9a513320f44187452799622af41e38c928a1f1a6c7a0450994f22fdc1e38c068a0f2a045ff83c7181d025604a852489bf05b437480d089b3460443844c9857613e221acbc1232200ac54d43e9879a29ca1dec71f11210e362c9839d08250dde2648a7283df29d41e48a7082c3334c64b83d11581056e01b815b0af615e460e415b806e14fc29e8377006e113c3ff853d075e05840ad843f00e60c3c4f98e7705e2452c0f7430f94ee136453a415b806e05842be815b077a2ffa0b0c3af006e05841b98df882c300dc29f853d02c20c3c2be8bf106ef0bc48b8430f861e058401b853f089e1ffc29e8c1d0af211945f981ed00e629d2187c0370a7a14fc1779171061d058601b838d02c20c3e47782ef068e14f41d782770af6110c0a882170555058601b853f11ca00dc29e84ff0a7e137c22787ff075e0ddc039830f01820584071885c877b309c1e88a8084370ef440e415b889e00dc29e84ff075e1434287843507d2056c25d84fd21de24ec10d444f806e13a40aa82f3086a069a221c4430afa113c609450595da2b9c1e78aee8a070bcc49f820f034d13f6286850f09f913fe2a1803689fb376425d44f998022fc41e28c1289eb2b041e38cb489cb14fc2c744e38c8a44c2216c41b09010d1689c911c861f23ac40d830f068a340c21644df90360ddc40c44db95a60f3c55244d9879e29ba26bc4d716722d0c1e28b5289af135c59a83cf1689135e1e183c9167513565668ad307922aca269ca71078629ba268c3cb07aa2d12025c04b1221133e64a8cb3078e2afa20fc08f083d132660983d317e1128625084c889972c641e68b1e899329bc53b83c514e1130e1d68c00897313a46ae43118a7a11547b183110a4912de538849314e912963578ab315ba124c56644a189422fd41e38c0489430f341e98bee89372ba41e68aee883f107c209448f8f120ce2246c55f1b41035e06c80d700ba469a245c2550582123a244c009074d11fe5f48a7b02f22e7223bca6d17ca05ec5c8446d8276032441f446b8a86012c7b0891088cb10144744463940e3d8222cce6d087f10fc6028c1f07862fd2227cbf1079e3042221cc2717fe0f3c618443f887e0f241e78bee887f300c1e28bf2887b3d8421ac50f140e3d1c48b424f963a2c641e18b1681c7028406380e30daa1b5c68786ed049e4182212c55f0b1238041f1909e8783125c57042eb8abe0aa41758240834b06945cc439387820e4a1c8c3c107210f461e888fc87a70f4c47e43cf879e23f2038c07111f9106626988fc8803132c47e43cd879a23f21e5c3cb11f90f261e488fc878f0f1c47e43c5878a23f21e1c3c311f90f561ea88fc839f15740e743f189ca1002120c4e90481045e1f88116804b41340124135826a258a0a3c547028d0ce60268338853f064414f440f8e0e00da07cc4b301f1071e18d81c6835b16dc0d6440b875e460a131c61b04c51026004870480eb01d453d83cb07a230247298bf880eb29ec47e83f707c20fb42fb8c23055a30245fc804913b6007c61b80750d9a18dc6d68e4100321914696821117b1101e736919701a1101626c88fc83af35a40eb86a08803115442d8e29029204f204ec09d1231045e3ff84ef00d9015602a8117088a43121ffc7f70a490fee20182e1088a3b2a039c07311f90fd602b90b91bb6059a0b6c1a902da1ffa1f3c1a102ed0f667e783ba877b040c47443b3846204e445240d181a2101c47e43af8a8200da14ec8fd053a2ffa1d6c3ad11f9) (q (ReplayFast.packedGroup 6 0x58c25d83e107620f5c2e381068137150c7a68f3d038605c4039809b025a157c08484e70b0a0e240f982751b05058e5258213020e19f43258104825b01cc0b88f3d1e9a00d40e181b302c6073411384ed07120e044c782371b760364096825d052d08de1c4826d1555089e1c48588839b01cc0b1809b00d209b40b88445039a0b7c0e181691e7a3d3431a8227056e0ecc4114227806a13b417d812c839b08dc79e4163813605c40e1816900e63cf47a6803503e613b41138163025a0734222823784de45ea113c09b02e2070c0b481f30ae607320b1cf4d022201cc04d8171038605a40f984ed122201a41a4822708be058c2bf8d4b071611fc1b487ec82c705c40b48162844f3d3404d8171038605a40f98f3d006a150c1a481b3039a15fc1c583230a4a09bc35e41cd813605c40e181691222058e1a08b94813701cc0b88f3d1e9a150c0038349038606cc1b3816309da139c17a838b0aea03cc13b81110e620cf47c58d6b0556000c15182470a4a026c136907681e700d409682ed1bc603d407982d3039a0b34292825f0486180c763416385ea01cc0b88f4d1e7a070c0f98227046e304422281631bd209d61379112846f3d3479e88b100e605c40e18185162a2f8c22281631bd2444c13589c882c73cf47a6803502c6023c10242278f1e265a102c55f1e7a3d3401a85430366149404d822683e701a423b817904e902ae02582f71cb1001e00380371f02356c102842b0b1207cc0558293046e0da40e182eb8fda18d406c89c9164508de7ce854f06921a9414d847d0d1a06cc207832f04da08da149c3492265081600383492266001c7ce8d5b03e6153c1a49073011a081414986a50d1a070c0d9829b065e0da4100862d13922d82153c3bf013907ce7b28007800e080412981c301b1001e1a186ab0386001a0adcd631d8a1de405580f11bc600540a9804a826f16f4592410f93922b7a028c051021e056c0128155010604da0adc2f70d5d043e3568051806e00942758155084a07ca016ccd919260f3c6674025804a112c0284025854e00fc028802d02aa157c274857d021e0be44f7900f1ec6245c017815b0a3a063c01280fd087e0be401582ea854f01441538f4b08950a9e0288155054e112c274846b1ec2118c1ae81a709fa113c33c914307750a9e0288155054e112a186c3d507a23282183c4db1599014660e805105e713a401b42eb83ea0c1c2fd42a58f92067a028c15500a2130415281f505c10a960aa828f85d600da124c28f118d01460aa805105f227ba028c1551b0e014416c82f704821aca028c03f02aa19e425a84af0776003c00481f501a201440d381a105ee0924210842f13861aca124c6e9074a0e3424041f580563542028ca23144a0f54496402d806e00b47ca81f500a100b6152802d0d5d014601b84e9007e0554124866a805b00dc08984e90abe0a940aa85410d361a742c1844700a20c3413382f3005a3f3c73b891684cf00cc133402d88ba00dc27482f3212200b409782f9201d0c3601b810f89d207ca028c03709d2157c2a08583088e00fc0aa810f08aa01447b1865b0cbe04f433c8f470b3a17ec4fa840d090614a46d042f3806e13a401f8155049309f412490aa854b00dc7a582a505e60c9433542a5854a13a472c42a589d2055421e415b82b63d840aa84e905e627bc0ad8f99098219dc2f78447054a140c35742a5861a102a124c15509d2157c17989ef097a1474260843d0bde0a94726824905e618d410790cd127e0c7c35786050cc10ce65d68497198d0c962a08f6083eb383c270855f02aa0bdc8d08e29034e17ac0fa42a789d210f2127c057049d01e67d080788087010c54a4237854e08da16dc4f309de45c20b3c27705de0d1c8af8324820b02541ff409b83660d1c1b3827708a6090c0469072805300a43c987971ace364c16d839303ce041404d40b981721c840b3424f8a7a02140b584e1148907ee29f8e9a83ef00ac2fd407586be04fa038c57f0d5a1acc1a5844c8057084401540538a6a2fc2023c52b157500ae2dc80711782087c2db85b30b6a17e42c8804718ee323c6708c5500563bdc380863700a639dc1598b4b1a9207da029c0710b66011c2db85f9044214da023cd49008d013e6338c6d044201d2023c5b900e22f0410f85b70b6a17e42c8859f008e39dc15991971df610d4248804f00a607ec0fb8b2f169a1ccc58641fb989631645458c57174a0f446298b6918b6174c15f87b083ef0ce455d8c791caa0f446718b691999014e6268c9106722cda027c70d1b26079c247870d1b26079c0298c7b18962a4c63c8b2f174e0f442fe8257009e31cc5b48c7c80a70a3460c40478b72087c2db85b50bf2011c3868d930442093a023c21f0b6e17e41108053008e07da029c54b1515011e2a68053154e32bc0238e550baa07ec2678e65056a134c5d540538a9a014c3c68e471ba20ad42678681095a29841e38ba889a712b4340448fa346319a21cc4f5192d093e5e084350a4e3bdc0fbcc6718da01d61e38a9280e301c403a821117b901d603885f9089616dc110857f04222f4c53583d1179901c62fc807100ea08842c882b3089615fc2db81df14ea172c1e38c0283bf134c1e883cb17dd01d62fc8071089615fc2db807504422c5c52783d1163901d611085b50b6617e4225807103be2724127857f043e) (ReplayFast.packedGroup 6 0x7dc0fa8b78832f1154222413783ee07d445b405186460ebc07980510dca07dc1c98323075e03cc02884850c461094126826901b2456a028c323054604dc23f82f301a20bcc154825f026e063425e82410bd60c8c07983af00a2292c30e867c82b306340cb825f005e05640ed81f1225e04ba09bc483064603cc1d78485026d12361378622890b1b9404181f6826f0c8c151848305e603cc09b80830885120e17981a1029e120c15183231b3644fc1518aa922b5120e17981a9064603cc1d780d10b661b9426e85fa88ff00f46cd439386020e4a23ec25f08e511b66398c67078631b2235c7ed19ae33341e48cae83f7322c65483c5199100de0fd803680f301e401b44638a8a00da229cec3006d093e1278036889f14cc01b42db85b600da221c443006d11362358036887b10f401b444ba34200da224c463006d111675f80368877123401b4311862200da215c4e5006d035e06b8036884b12e401b43fb87f600da08bc117006d0426084803680ab015401b44218a7200da207c513006d0d8e1b18036841b083401b432d865a00da1b0c361006d08b611680368483090401b4129825200da206cf79006d07f60fe80368337066c01b42a9855200da205cf61006d02c60588036826b04d401b4087810e00da089c113006d02be05780368807227c01b43ff8fbe00da1fac7c5006d0f1e2e5803687671c9c01b43958bd200da1c9c4f7006d0b0e1618036871b127401b4381931200da1bfc58f006d0da63b3803686cb23ec01b435d924600da1a6c963006d0d2e2628036868b469c01b433fa36600da19dd04b006d0ca68228036864b401401b43239f3200da18fcf95006d0be67c8803685ef3cec01b42f59e7a00da176cf4b006d0b667ad803685a737e401b42cd9eae00da162ce93006d0ade6a180368547383c01b42978ce200da149c58b006d0a0621d803684ef375c01b42759ae200da12fc55f006d090e2ba8036846f15cc01b423189c200da113c4ef006d084e2768036840b139c01b41f38a7a00da0f0c4f3006d077e2b0803683a71aac01b41cd888a00da0e5c589006d07262c3803682fb161401b41638b0600da0adc581006d05462bf8036825b15f401b410b8af200da07cc577006d03ce29f803681df30041e18bf081d30f2460940e1923600da055c591074d026e88f8484811f00a401b868d0a2214642c286af04da18d43f689b28053023c04d803f006e1a3427983f909da0f7c1fb83eb0cd61ffc09580ab00522582062c33f118d00a6001806b133603bc4cf89ab050200a42e790b68157247419988c6811f023c04dc283006e15fc4e8803f07be0fdc1f58a2114823b8c509408f806e023c276803e811f00dc2bf846b0a2207241bf80350a320c8c3468de303ba00fc273866b12221ffc4da89cd027225ea038c4030589011e0ef8a7518060f1c5f94043a1d6434200ec07301d1001e04d80371e7a0264021891101e6007401b808d0ffe001c021891108323d3479e809b0692070c0d9826f04da011c0f0913305ea023c1078a0505b224fc31c867b067608c40e9817d00e2305a047c63504622b1c2bf8aba808f244420c8169008e408c5338a630afe2982023c16904da244401a821d234a0214110805b0c6a08c40be804709f611ec299404796c211b45dc4043806e3cf404c809b0402010c062836501c2425436a404384da070c31a82311876010c10e8037011a1ffc023826d0c6a070c118817d0afe305a021c1c3006e011c00e808d0ffe150c7a68f3d013606cc047803f04de157c01a86bd01561614292838908aa2174202804314c502ae2bf8a80811f026c5394047806e007404687ff1e9a3cf401a85430136001c0e181b311622814137826d0402430c023826f0abe12442c2858307121af42a28455096203e442e80fd080a0b142ad8acb042e08440a88a83151a000456440479e9a281479e855f006a150c04d81b309c2128c6f182fb008e0c8c291892f0a8a3e1a023c4ab09460d240e181b3094e023c35e9073085e18d41188046803b09bc01b8f3d0132026c00e8911015603ce0858200815700dc0558007003a02343ff8f4d1e7a150c04d8349038606cc1b3826d22660bd40f0812d09da15d4079873104ee0cf433d86670b2e0aac76382a2825b18d406c823102fa03c41fa8a7a8157007448880371e7a026404d82010156042e06290f120b902ae00e808d038624443ff9025038600dc00e820104da02340b48f3d0136296c03d8de10c6a08c40648b0e803b00dc04687ff1e9a3cf401a8543000e070c00e855f0212139c35e85851bba444c1c480ab040a360c13686350fda05f2055c26d040202ac0628950815718d431181cb0462290a046c0371e9a3cf401a8543000e0d240d9807908d63e84324804b1f3213a408583830712157c35e812d021226e4046815b010602aa0add113009600d40838395031a0d12096c55f07120e0c2748545004a03f41ca808d137a00540d3805b044214ca05ac26d01b1026e04d81c3016a11241a6826d131502d60e18d630132026c10080b506ca2a2204dc09b0ffe11ac1c4812c820f19ac35e81b320e6188c223808d020d04b604d87ff00d2012c2a18f9908d615fc05585771e7a3d3401a80790c923e8400383490366069c4de815b011a188c33580350d7a01a42238383020f0e5429283290006)))) (q (q (ReplayFast.packedGroup 6 0x1160118aa1159e16dc2f08045203a0e92022c5b7126a26b48cb8d6f00120e9c21d841b1571008e4d68045154224d40118ac5157203ac56a8e7314b20a54079841b038a361c6198a8f0282124412f8525096217d453242958b821b8c1d2800b001216a42dd847c81d72ae449a89ad01d630cc0f3c659038a17ac7aa80ab077600241b141c581e6106c2a340eb80462b1455c8935135a190407580f30836361c54781410922097c29284b1091629920a0c9111e72125c53240eb926a26b46ca8a850b1a11840e28a590b52097c055402381d612ac0118f01052a0da2011c0eb04623c2c54285a7095629942548c33093e097c2488935135a10bc5268d8700462a3c12a870d1b26079c141848b15aa38e41ec40eb935a16a40fd8ab8808b2fdc0398044815714c4374404587aa011466580ab0b521ecc2148b5501be2c02055c3d5008a332c51789ad04be02ac0f984550a4a106c29783a5001600242dd40ab8b1a361c62f80fd1602097c2488a2f135a03cc20d85251cb612c46198bb30582095438786e71c3a037c5c58b55007a02ac1594045935a0da40fd83b505ba124411884a909563c2c6198baf178246446c380450b4e315416082550e1a1c3c6c986e703ce38740a08283170e03ac15842dd935a0da40fd83b51a6e31543d991c316d23a9c5a58baf1866337c12b82c10fb60b743f2438f87720e3c1db43b585e6089c19283b9071f164424443698ffe089c179850083f7042c11b841b03f6013c24f830f87720edc0089150861b0fcc0f64307860e2ac41e48ad0860f0f2c1ea8cbe856b0f3452b428d866e259a131ccd315820f2c65a41fb83e608dc237804e83cb26941e4899c80630c3c01883d307aa2fca0b5c5e103ed04a6183830d19da0f4c64e40d398622a041e98bfe80bf148428f84711d15013e231852502fa00a618d8028802f017c00b91c30252017c00b8da51c3205441bc85b31aa23d440fb84cf04721b94349869b0a4e19041bc8217043e013c5e080d3051a16bc32b412980be005c8e1801702a2017c0fd8c0103ca29cc29a83cd17e2304c094915d08f23d440fb85e3178208c460c82390b922f442d7816b056a23620f2c227032645741bb8bf107ca14d2069c43503ca2f0202fc05f002e05445ca80d303f728740b6c22109f1034e600853514e62fc41e68f0118262db40b9811680bf005c0a8805f0b5239b403ed19706ed017e00b81510462457402f805b076a07dc1bb405f802e08c48ae82f3093e090c0a88d6f07761b942e189a106ee43fc131401780fa005c0fb84470bc203ba00bc05f01a607ec0b6807d088e034402d8f47002d017e0fd844700bd07ee03e844703f505b603e844703f60144203407d80fa0e24223816c83df2b2c67583cd197505b68ae81f305a60aa4287407d9e7e28740b64031861e307c1e88bf4805b07bc1ea83cd1805005e042802d002e00c4017807d17821ffc1b48cd11706322c320846903890da62028a15079e32541c78b7c807300e40fb435184be07cc52241fb88fe07ea02fc2a30b52101a01cc5df062600e4110821f042e0d4402f891106d20ffc023405f8d5e12945f68bcb187e303c02f8c26887b30645f18a731822300402f8bc087ff45bc0d6803d035103be0778c1080730ebc01c8323072b130c4884039888e088410f81a9008e109c20d83af0d1a39cc01e86a1007245bc07c831909010c4e1898221008d0d466a78d2722950c4e10f82210352177c01e916f06d224442ee826d024a1fb414442678fda2b1c2498aac824b177c00c402580020eac179825f01e60fd40128455148e112c1b4803f03b1022e4e484d6804b088401280010756022a012c21d006604941d380251495076612f89bd09660e4a092c0331a423c2c0d6802500020eac1798069098206340a782af094604945b88c2d08ce307a092c3c903b2211c86e88b280ef03643f689c916122cc45948ee116b5000603e8077010600047fd8267024a0bb41d38d490b2239dc13680d90fda27245a3412584ce01dc0008ffb010601f412f82ed035a07b47b783a701e6164401f83231cee03f420d8a1b024a401c6028c090c76301a092c01513fa049413842ed85460bb422a844708360ffa133c00101060bcc824814f1f8e168421e831308aa099c35741598106022e179843e80030884221808305e6000421f404d811a044a000c215041e0874041807704be0bcc2488d35091e01341ca904904da03644e48f471cee1fb48a58b3116ba2cb45af8001165101360418f47043a1274247808300ee34d4223807d04be063417984bf0a3e044c5038fb3031e0a0c03b845d002a112410a820f043a020c012806902e239dc2e4815922961a6c04589fd04e200641298351217a129c026852d079e2f7a253cbd717aa18ec5ec4351962a2c2c5e78b1282b30bcc0c6825f097e148428f8449022601a40ac918120fe1abc1a88d3d065e09c414880c101ce1b546878305860a21aa24ec08300fa0bcc12f81a3137a12c424e803f0725128e42e90dd11ad12760418446891f020c179825f08aa11140c689a2809b0134392444385e6020c12f81630442110a013c0271e65120e1af90b288ff11fc2418c8c81c7038c4274485900a04fc4274483878632aa23fc1fb07920f3c640439381e606e469f40e391ca038c40e4241900a3e3c42b41f184be) (q (ReplayFast.packedGroup 6 0x1c404781cd00f20e241c1838701f204b44a681a9034e00f40788091025e0e6c04a8f210125025601e81b50676032c1b24093803600ec0388079071206a401a804b034e03c401e82e1039a0e1c07c812d129a024409784750706023c04981b7037204141658224812705bc0318224812300d400b8f1307520aac0b3859304f227fc209833b001e05ba03cc01b00760b840e6807100f2005c17e87c11e2625348c04079881e01e4166834506760dac194814500a2024413690fc8123006c01d82e1039a023c038803500960ea40978595035203dc1c24079803600ec17081cd006a012c137826d017a367c3f6863501b2043a01dc30100750146048825d01ad00ee02880351aea012c00d81a9034e03c403280db00b605bc1b583290f8204bc01d822480b70d9c16a83151e6d014601a8d750096006c1c481a9034e03c403280db00a203cc0e6827701a210240b783970c2e04ba028c0350712069c03283bf0b2e166406d837d035203c41c383831aea006c02880d1011e03e4096805b02de06d419d89ff0a4a117c00b8d7b1e5e45d202dc01b02e20b3416a80b505221fb44e4805b165a294445d8b3c80a300d41c481a700ca0efc2c8813303520eac1eb803d052609dc049401b8036014413681710c6a1fb4611801914f60574604405180f20c7c166803500a2012c0fa81cd04da036413780bd0c4602ea03cc0350cfd01462ef80351cde27a410b843c8037178401a83010036069a01ac2f300f200d40f8813703ee12c4189403580f207f4179803503e6005c151845507c20fb404d80e10c8a0d2a01ac301021207f4246826f00f2042417980830352069c0fe904900a2116c47c8035012a44fc05dc1d103c5025604a89bc806b00d405d80958f4608d2028c05105e6020c0d381490352042408f825f012a02f401a86bd0186070204ac1fd0106042482481d104da03640f14051821207f4106805104de02f40e8814c80f301e40fe809500020eac179825f03e6005c22a875708960634328409580f200041d58159004a020c0f640798602047c179825f0352069c0a98079002e0d1c086810701e604241c9840b09620254038831d047d041e08382f300f2005c0cb81a907f601c47899181012a467a083c2f3034e04cc82483ab012721ac220890480f3024c08d82f3034e05540d481fd04be047427f82f506920b742268079022a0e0c083411d81e204bc01e803b00e212c408e409385e6069c0a9811f04be07cc22a89dd03721494049820104da032431a87ed1645047612f822504da220208dc2f3034e054c0d480f1023e097c3cf8109023604740ec411b825e00f4018409585e6069c0a981a9023e4124086809504da051a04ac2f30352069c0a9811b02aa02540388f1307521644136820904490256179811f034e06a40a9810d032e07f40aa825f09620ec404a8f1304da45a204ac1b9068e03440968525012a104413d829b0532167424685c6832f111c26f414784be04241c9863501b21fb44e484b116ae1344528411f8a22023c191405b867627245ad401789e2051c1dd803f002e016c113811f03420bfc0d180571ff6065c07c841b08e608548564197844e051c0d08017004a39b40cb82d304da18d4235414780b6005c1139111028e109c15441a1823e089c0d482fd03420eec01f8197002e016c1cf82d301f20f040ecc1d907e10f0679c802d805a29dc60f83cb18090eee17f81f3044e102c0cb8d271cda0d866138c310792303a0cbc22705fe065a1a8c019134e309a0cbc2211a4d016e02d822100b6047c11381971cda07cc2228515089e05f202dc227023e0bfc0d44017888e07cc11382d9002e444408f82d305520bf433284450066349a008c05b01e6106423b81711222097c0b183511c0a00bc3b689f3002244545f087bb0786446202dc477083205c402d83511221016e23b81ed088e11dc0b8846d00b61db4702431b86c200bc50291a50589023e18d808e87731cec4b943a383da0d461188350828311540f8814084cb18d4132834c87432e8c43e4371899a027c444436384be41e2196c32d06c61d3457d436389260f02196cae51606125457e430786be21aa0f7c30703dd0afe0798436804f0afc01340e9980203a4608428b85e60a2a03ec1e105e60ed403e42dd841a012a15ac4570c8a1082158cc0107d2304a14aca1701760ada125c24b00450a1e4d48999078a0f4c4ce82bb1241098654c8ba0840700cc4f841fb83b607741b890fc838b106c0274141846203440e68231006103d65498c6d079a31d206ac0f5170900de01b913f074500de89f8dd501aa3dbc01b40f5856a2dfa075ccd918160f3453e40ab84c20d32022c151150100a666e8cb5079a2b02011c029021608dc780803d08f610a420d8203009e165401180f505e6117a005ca790016011460383cb184101160a88c34804700f407a87bb22f1002e005816b14f20f4c614400b8016008c0758045015605040e289ad03f633520e2cd8718c603cc4d68ce919aa106c0e28c33050e3ce44888497176d0a1e2ec89ad0922097c29284b1176e0b0412a870f0dce1dcc70e8287171a39cc67941418156002c01180eb135a465c6b7800922de10ec20d82a28157008c0b58c9e8017008c07589ad17ee16a412f80ab06c6002c00483bb0b7616441d08473065903ae51c89e11415) (ReplayFast.packedGroup 6 0x2c6c5758c1701da008404482571c8500de00684fb03e611bc1d28c1d1342164c1218f44806b003427d803f005608dc0a889c113be111a015c43f09f2054414e4027868e0d1419d805d2161008e24b848a801b008c01381e1001a01dc0068023004e078402b800d006a008c0f08027044e0bcc01b802b046e0ebc15c8dc30836017c2294037801a008c01a83af03c2009c11382330057470c250400d801a08dc01a81e103ee16641d7802b044e01fc0eb80231b8a178c6ff8017007e111c098839300f206d4190832b1a76247a006c07f03c207dc2f181f51bfe00d41d78023032a089c179801700fa0724351916f03be09c4004800d006e0db412d407f83c20544179816b072901f60f0807c806b005c357803480fb009c029407782a2015e8e182b0806b00d40f0844700fa009c0f08057006a0bcc03e8023004e078411381f703ea00ac2cc85e30a0e08dc085916f00b600247f2403580fa008c0ca8191004e0784113807701e607240ef8029087207dc785914b055e00d203bc07d004e0784113807700da10e203bc07d004606540c8802703c2089c1bc80d505b601da03ec02303c2470a03bc0f50cd60924075405b8e460712011c02700b6087c011819e80b7009c0f0805b02a201dc06981e1076901de02d8151004e078402bc0571501016e0f0808b004f064c013405798620f346074035844e19ac01a8c3f02a23062011c1e105e6008a01ac017022628344e6916320b5008e011815100a601f43e482b08047078426389c11502307401183c70a0e0f4c8cb8c30804b005c4794001810600941d580011cd9009600d803f004e00d407c812d088e0094488805b034a027422781e500ae08740d1405b806a111c0128911004e07d404e4057883614942168f8c806b009c147803503ea015a01ac027051e0274488402783c20bcc736801b02a205b417981e1003605440ce8199044e36dc7138b951cda244478581711782009c19e8018804f12645b58be1004e302a00dc01b006a077c312403580ee00d403481cd002e113407183070906121442b403580b601fc04881f5044e39b401a409180b62444736808f984e303c24a8ba0811b0ce465e407f80b639b403f891080ef072c113805b12220aec03b8db7067a01fe130801880ef072c15d81e102d9016e179800108160eac52e401b802e1134034801b058a22ac06088f31066039c19b86db077100d619e8db70539006e0348076802f00d400b81e10036016c02982210991016e1a1801700b601a40c9834500ef22ac435855d1291016e00b82370216006c04981e1044e00d402d84a10f660a1c192830f0b2e013c20f804080b7005c00d809303c200ee0fb85e10a0d006e03f8343002e0784113817100b6023c085823700ee006c0fb8dff022e45bc3e482110b32080420d819f21fa37144a785248037005c11381e100b60ae417c807f012600ec04a866b00ee00d448880fd011a2a040488345238609bc00d849b018a027c38d8c0e8123005c11381e100b601fc049807701fa0d0c04b83190046067c8e180d90121025e00b822703c2016c03f809300ee03f41a1803507163cdc1908023033e03748e18090812b0d1c11f40919502126c06f84ca80ef005c1138093068636dc73387ed1875016e00b822703c23c2c049807f06860dcc0b8809101e6072431a81df00b606640d6807680b7016c00b81e1076a01fc04a405b812605c400b822703c2024407981c903be0ed403f803503260ac40fa916f0422016c00640938686005c0f08227006a0544049838f012e064c158916f193243f48ad4097806a005c11381e102a2024c1c78911012e36dc19e822a812f00d400b822703c201fc0a88093071e025615282b08127005c0a881e1006a014c15d801703c205440298193006a244427c81f50455014e029816b06ed024608b830d06d20ac2045c07d056101fe00b8343032a0d141754079846e1074027401b985a302c1e68a80802f006c110801b002e00d404180579cda03a200bc01b0106005a01dc31521a9005e00d8035011e00ec22380f31cda015c2ca8079036a077c1a2833b06d610ac0288387065e052c00b8279083610fa03cc03b088e015c01a801b1cda244405a826d0116006c1368d49006a39b401d839d08523c2c137833d00360c041b9817100fe063403b4057806a006c01d8e6d00ae0b3405a826d00f2272458c83c9163d01e631a89c90fda2d5a02bc057007609b403c407f81220cb203cc01b041e00d473686350cfe17c202bc035003600ec2238e6d1222023c180837302e2024c03f8095012e00cc1d38ea3083601e400b832d00ae06347fd826d0c6a01dc07981df06760dac215852500a20e1c07d4097803600d422c409580360c0401d807f012600d42238e6d12220d9c16682d7016a10fc0198ea30836083c1968ea100ae025a03fc01b006a39b401d83010cfe19ec1b3843f04fe00cc1d3820f00fe0ad2049c26f012300d402580639126027c419403b8442006e180803b006a012c00d81a9034e03c479c82e100e2111c20d8e73007a03cc03c8063025e0d1c11f919f01f209e2031c01b006a00ec0d38f3900e206a423a82e1088e00f403c8911011e03c40b8826d044a18d40318ddf027a07bc0ef87ed04ce03644e48b4702ba2d5a03cc5c51e16005c790403b806a012c00d803b05c2))) (q (ReplayFast.packedGroup 6 0x3c00580070026097c005807d1222018c09c81ce802709bc005c1df10d6002c0128013066e154482c401384be002c02588328017003c3ff825f122204e400581df0032004c0b488f312ae237200cc1df05d5004e009800f0ffe097c48881390a361464479835f20660b9c37e88c70db6031c4b4874b01ce073c33981850132018c35381231219004e00780cd11e5003e0ef886a8017077c435800f098e004c00582df04be24443ff813911e620cc4ae890c801f087c00c8013006e003c005825f09ba105c02083bf00ca44541f3404183be004c16f825f122215440208833068223cc146886a808300dc2f3801900821fb460b40418032004c01b804105e23044005812b04be003c26e841704d237d44638a6914561ffa020c0370032072c007800b04be0b3c02783fd14fe1644020404f806e004c005825f082e013c0958fcf077e01940bb404f84be077c17882a102d205da020c363182630542f38284806f006410e821f05c1006610e8041001e07343ff80f903be004c005825f122200dc4f3816902ca0b2405c80bf0031010600781cd01f2077c009825f07c600dc0b280b90081003e005825f09f6003c8cb8e6d071e00c2007c04f01f2097c00584fb03be2444007822303ea011c04e89e722dd013e12f800b09f6077c488804f01de03a48b785b713ce354404e404f84be0162009c25f0016004c27d804f00ad01661c7840680af097c00584fb0d5e087c02e404f84be1aec02780f9080e03ba027c1cb1f360b62009c013048608dc60e40138026002c02782d31ab62aa426e404f80260734027835706a6188a027c013039a03e400582f7009e43947d5824d1e45013e12686228027004c0ef825f02d20bc4005801300b2143412f81df13ce1efc6f18a1700ae013a02cc00b0026016407c824305a501668708bc88027002c12f89110a2e143400981cd0866016412186af1f3a43844f5898509c63f3c15340598026015e0e68c1c80271ffc00980f9046e087408c40138016307412186af0c121372005c21d0026015c12182130015015e00980570ffe30445ca817b14e5015e07c8013006f04643ff402187c205aa009c21f04be004c02b8037072e3ce401082e08027004c02bc2370426015a009c1df04be05944f3850d00b203e41708065126237a400982950172456a00cc019096e2864249818116d5016601b81df04be05a416489110a2a01642108de900ca0d4201bc25f03be143428a8487006e01c202cc1df04be05a4164891106a2097c0ef89e70b820e941eb81ca809f097c0ef86f8803f097c346800d036a053c3d78fc9003e07ec8978310807708b446a88cd132a0304064834d113100a600684fa80470d6c09f402181f2008200ac08100f6005200fc25f075e1a340a78083084a0a2c7e481fb0c4a0bfc0c791431d2d006e060834c8013230c1848888800b002400280010ffd002e10e80048013001410e8171003e30740048005001600bc4f9829c80172e845f6817516f50026002801b000a08740028033010a01641ee80091742008c0058491070206b4690802917422db463f8ffd18b900a65c08c7118a2331471e8cc08017008c002800b00122e845e080291c4e13ec230820b171208ec67240298012072a011c00507ba002401183a31e02252c4884023801203cc206800507ba002448884311295007e1108004801708540024009800a006c00283dd00120b64079817d04be023c4884009800a00341ee800907460082004c0050066003404280591c4e00fc5d080091382106c0858237001a277c122804e801300fc11b800d1382277c27d849117ba00642458c3e800b0014004800d0016007c01d8c30803f002400284c715020f4c1e3400b84961ffc0908ba0800b002400285f30052002c5608ba107a6325c5b48ce7003e406c672401f803e003427d84911b0e122c62e401f87020eda005c0050be600a4004800d0b222b041e98c971d622b8c3ff4005958200245d08cdd000a1f245c48077196a07d467381bd0bc6384c62e400580122e8421c85e11b0e465c5b482b318ba12446738b510582002c12a870f018e0012005c00908722da467391970702361c62e8d6f192e007c0068ba102f22bd412a8c7f130a1c3410c82831b260cd45e040098012098c0b0800b19a633741ea8ac08017465c12f838102b603cc0364009807e2e8402f8129001228dc5668ced079a32f40118cf1088e106c21384291b0e002c5828c6104aa1c346c98de501be311c5ac833f08761eca011cacd079a32f451b80788013017c004802309aa0f541e58cc08047008c0948079807e079a011c93d07aa28fa004c05f02522e8403c84971222097c2608e29067e0ae407e800b004634840048d871a6a01fc1938ad280ff0f546248b0718ca16ac11e83da804701e424b802280f32b741ea8cf68047361c01183d518ca122c67a402395b6008c548405f80f201fc09b891100be07d4678407f80f22e8424a8137122101f600b87fe80f305ac09b81f5011a244203bcd6f232e00241c0916e80bf12642498bb480bb00841c78e6d025100de0328de8806b06cc21482f7056e0d3c2168258801f003c1b0402192220eb4607400f806a268460e8243001a13ec01a802b007e24441588563006602140078037172a11ec23c846f084608ac8d2808500b237ec6008bd116da) (q (ReplayFast.packedGroup 6 0x9a43f68c17039a01cc53d875f042a094468d401784ca2bcc008c2690fd9003e001800504e2100c1a680c10022367c07288330dae1bb400791648023002c0018271069a030400284030156033c312825304ca003400083af082a00440b18c1717a220cc2ea8017003229cc037806b03f21c346b3806301ca2bac36e80b70f4e2fc46b683908033002c138834d019e18940408b67043a055c5758be3013e0e8200bc00b02e201cc8e18a730442080c2274011801610540018271069a03043128133000a100c006800102e205440e6807301ce1b6436d82c70e76004453a81870442015410a91a5006620cc08081030a0a2fcc5e1809f03d100460b88003036a106420289111fa2009446b846506ea20a2006c26518761fb4134800b000a0ebc0be81c904ca30ec3f686251b22100c000800d039a08a2006c00b02e201cc5408221040600aa000c0050006000420180110ffe1ebc005834d001a0fd404387b3007200ac019802c80230d3406088f31066003e4ca89048003001400186350fda30ec000800f0c6a1fb413883af036a34f41178017182e05446118011003200845fc8069079e0f0c15e401980160bb420d87f280231fb431a8c231222100448689790022302414483c9024a30aa008c00b0081000600580030c6a1fb41388239000a0ebc0da828303d62f140008911002210540df8d3d002e174432e8029182e308c02d840103d22fe200bc00b07ea1ffa008c003001f1ffc02682cd106623cc02389048003001400087ff009a007a000c7ed0c6a000c1388c3b000a305c2238151037e174469e8001029e1ffa000c00b03f6076c0008137074e46940184005800a000e005801703860d14116800f0022000c00c801b003a073414b88c706662db200ec00f00063f44488836b0045006e0058127025600bc01e829700a601cc02280208033002c1a2833b03860d1c177805120aa148c01f81c7071a0a7c1ae82748007003c11683450386005c0da801b0006006200dc00b00220a5c1278073004a2a04539891102a2106453a4019802e04ac33588c706662ddc062890d0d922452001c22d0022005c00c8003007e0bec08480268033002c19d836b068a08b400880f3002e09b483590fd20ce060c0848017068a06d47e8822d001e0044012833b038600640398dff003629d453d840510661fb4135890b0e82222200dc0170035006600b8019003709b43af4019801603cc0b1803f005a00c42588f06801f08b40e180170f961ff43a0826f0fad001600d8009001e2394079800500321fa2002c00b0012003c47280f3003a012c00488f1001e239401a81d50d5e001201ac00b00e605c440e81b503ba04cc01a8fd1004a086c2328042806b008c488401b8012070c4794013801223cc0038013122a20cc3a0889280270024479826b05d5004600789048013003c48280091a12004400d8891035621a2008c00b001200d400881bb06de3f444888023052e004a01ac009009a1ffa008c009009a1ffc00789050016003c1b98009002200d467d8739058e0b940268109071a073448884c70276062407f80b106062f8a01ac00b09fe234c00ec1cd0d5e0722008c00b001201341b9800f007e01cc008855706362a045398151004200d4469401180e601341b9835b05ca33ec39d86db003a026417b82b706620d3c07f83030316131c0084023883201841d684c3181e054460140099066003c482800900921ffa004c00b122a0dcc011804b01821b3c0049163001e05c401b804f21a2015c39d86db01ce01cc0b9817f0212073414b8b951222419c1b881d504d241aa01bc53b1ea61b3c04c8d9f11a622fc1ad83750dd6152439b86070c9e1bb401b4009922a003c419853b0e82002407f90d106161bd402788a10f8e09a41de400980460dcc02580c1122a016400480e70db61cec02b4059859a1ffa004c9150a76003c0398f5300120c5c17488be8013002c48a853b1ea61d040278297207e002202bcb110e8222ac1348892809f24541b980230096030436780990e8203cc8b186f10dda1bd436d87370f8e039c588837b2006181c00c835b06b2013c13487d710f201cc09a83990501013e84087db057e0734039404b869a18d43f68066809303cc011837300331abc00c4023922a006e84b886a801f003c3ff8017009a006c1668049004623c2024c00f0ffe01347c7804b009d008e418802311b5006e00d883111e201d4434401b882a006c8b582731039006e20a90970481003e02c801b00ae105402481c3015e003c35786230f52081c61a404980160164344801b00ae094c27f8415000e1abc60e89bf02fa111c26383f707be0fe41f582051862303c54083c71222173c02485a5216e1e4c3c885591ace18dc0d781f908a22f7428581ff0dfe0c1202cc01b000e015c134800b11e2015c20a86231122183c05181ab186a30545788869088e05448bd8625069a033c00a88b112d5015e48a86fb1155006e00d8915009f1bec7c7880e8037012c02780a7112209ac4788075132a006c434404f9f1e012e20a88310c1609a431180bd1b3e2bc2008c07317ca29b45028010808f463c09f4045808a014a010c047004200c2020c7b31e72076a01bc61f20a10096005824f04620bb40a04001800209f200cc00d06fd004e4198915121a066c0a188c6801f02bc3ac887c8017) (ReplayFast.packedGroup 3 0x221ac00288f3018e000c00081d3016a2c9a002c00110d60014063855d0ea2344a002c00110d600140528008800b001c4794003802600060018005000205c40068265001e0d540058f9d1ab6100c1d98d0921be272c05487ed17d2305c1688151088e044400a82ac801720cc002800f00060034000801106aa005c00c824d0586091c1328c17178a09a4005826502a2308c0b8908b06de00ec00d8a7b055a06044e58b748037111c0d883e307de08746158c0917f22fa41718ee2803309940b880b304d202b43f68c1702a207342148c2308320084488875f02bd005e005826502e2005c05089050c36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23772 : (runProg 6 (evenMask 217) (s23772,get4 s23772 0) p23772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u56 := (R (R (R (R (R Z5870 u60 60) u63 63) u120 120) u124 124) u127 127)
  have good : Claims4 f s23772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5056 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z968 84),Z6528,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1867,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1867,Z1867⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z5470 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1304 u81 81),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2180,(R Z7733 u40 40),Z2180,Z2180⟩,(R Z3049 u124 124)⟩,⟨⟨Z471,Z5800,Z471,Z471⟩,⟨(R u84 Z1456 84),Z7017,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2297 45),Z3488⟩,⟨⟨Z580,Z6252,Z580,Z580⟩,⟨(R u88 Z1637 88),(R Z7264 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z2482,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5156 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z6600 u64 64),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1956,(R (R Z7469 u16 16) u80 80),Z1956,Z1956⟩,(R Z2783 u120 120)⟩,⟨⟨(R u8 Z262 8),(R (R Z5556 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1349,Z6843,Z1349,Z1349⟩,⟨Z2218,(R Z7758 u64 64),Z2218,Z2218⟩,Z3205⟩,⟨⟨Z502,(R (R Z5970 u16 16) u80 80),Z502,Z502⟩,⟨(R u93 Z1491 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2324 109),Z3566⟩,⟨⟨(R Z613 u80 80),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1759 u97 97),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2523 49),Z3829⟩⟩,⟨⟨⟨Z88,Z5230,Z88,Z88⟩,⟨(R Z1119 u24 24),(R Z6672 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z300,(R (R Z5624 u63 63) u127 127),Z300,Z300⟩,⟨Z1380,(R (R Z6862 u40 40) u64 64),Z1380,Z1380⟩,⟨Z2239,(R Z7786 u64 64),Z2239,Z2239⟩,Z3328⟩,⟨⟨Z536,Z6036,Z536,Z536⟩,⟨(R u29 Z1508 29),(R Z7137 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2358 109),Z3620⟩,⟨⟨Z715,(R (R (R Z6346 u16 16) u64 64) u80 80),Z715,Z715⟩,⟨Z1818,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1818,Z1818⟩,(R u113 Z2556 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5297 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1180 88),(R Z6771 u40 40),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2136,(R Z7617 u64 64),Z2136,Z2136⟩,Z2990⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5714 u60 60) u124 124),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1414,Z6923,Z1414,Z1414⟩,⟨Z2269,(R Z7809 u40 40),Z2269,Z2269⟩,Z3412⟩,⟨⟨Z557,(R (R Z6176 u16 16) u80 80),Z557,Z557⟩,⟨(R u29 Z1564 29),(R Z7169 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2412 109),Z3686⟩,⟨⟨Z776,Z6416,Z776,Z776⟩,⟨Z1850,(R (R Z7435 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2604 113),(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5090,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z6548,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1871,(R (R Z7457 u16 16) u80 80),Z1871,Z1871⟩,Z2744⟩,⟨⟨(R u1 Z195 1),(R (R Z5491 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,Z6809,Z1318,Z1318⟩,⟨Z2185,(R Z7740 u64 64),Z2185,Z2185⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z483,(R (R Z5840 u60 60) u124 124),Z483,Z483⟩,⟨(R u29 Z1473 29),Z7049,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2303 45),Z3496⟩,⟨⟨(R Z588 u16 16),Z6276,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u88 Z1650 88),(R (R Z7271 u40 40) u64 64),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z2486 u80 80),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5175 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),(R Z6616 u40 40),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,(R (R Z7474 u16 16) u80 80),Z1963,Z1963⟩,(R u56 Z2791 56)⟩,⟨⟨Z281,(R (R Z5584 u60 60) u124 124),Z281,Z281⟩,⟨Z1354,Z6849,Z1354,Z1354⟩,⟨Z2223,(R Z7769 u40 40),Z2223,Z2223⟩,Z3209⟩,⟨⟨Z507,Z5992,Z507,Z507⟩,⟨(R u93 Z1495 93),Z7091,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2330 45),Z3585⟩,⟨⟨(R Z617 u80 80),(R (R Z6326 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1763 u97 97),(R Z7354 u40 40),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2528 49),Z3837⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5246 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1134 88),Z6696,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7556 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5652 u63 63) u127 127),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1396,Z6866,Z1396,Z1396⟩,⟨Z2243,(R Z7797 u40 40),Z2243,Z2243⟩,Z3337⟩,⟨⟨Z542,Z6092,Z542,Z542⟩,⟨(R u93 Z1529 93),(R Z7144 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2362 109),Z3641⟩,⟨⟨(R Z721 u80 80),Z6364,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1826,(R (R Z7409 u16 16) u80 80),Z1826,Z1826⟩,Z2575,Z3881⟩⟩,⟨⟨⟨Z141,(R (R Z5310 u60 60) u124 124),Z141,Z141⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z6779 u16 16) u80 80),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2156,Z7690,Z2156,Z2156⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z5735 u60 60) u124 124),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6937 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2275,Z7818,Z2275,Z2275⟩,Z3434⟩,⟨⟨Z561,Z6200,Z561,Z561⟩,⟨(R u93 Z1581 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2457 u16 16) u40 40),Z3716⟩,⟨⟨(R Z908 u17 17),Z6432,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1854,(R (R Z7440 u16 16) u80 80),Z1854,Z1854⟩,(R u113 Z2614 113),(R (R Z5009 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5114 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z6564,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2754⟩,⟨⟨(R u65 Z232 65),(R (R Z5506 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1325,(R Z6817 u64 64),Z1325,Z1325⟩,⟨Z2189,(R Z7744 u40 40),Z2189,Z2189⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z491,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z491,Z491⟩,⟨(R u29 Z1483 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2316 109),Z3505⟩,⟨⟨Z595,(R (R Z6296 u16 16) u80 80),Z595,Z595⟩,⟨(R Z1735 u33 33),(R (R Z7296 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2506 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5190 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z6640,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1969,Z1969⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z291,Z5592,Z291,Z291⟩,⟨Z1358,Z6854,Z1358,Z1358⟩,⟨Z2230,(R Z7773 u40 40),Z2230,Z2230⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z511,Z6004,Z511,Z511⟩,⟨Z1500,Z7124,Z1500,Z1500⟩,(R u45 Z2334 45),Z3596⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6334 u16 16) u80 80),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1799,(R (R Z7376 u40 40) u64 64),Z1799,Z1799⟩,(R u49 Z2532 49),Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5267 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z6744,Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z7604 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2953⟩,⟨⟨Z343,(R (R Z5669 u60 60) u124 124),Z343,Z343⟩,⟨Z1406,Z6872,Z1406,Z1406⟩,⟨Z2249,(R Z7801 u40 40),Z2249,Z2249⟩,Z3357⟩,⟨⟨Z546,(R (R Z6112 u16 16) u80 80),Z546,Z546⟩,⟨(R u93 Z1533 93),(R (R Z7151 u40 40) u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2382,Z3649⟩,⟨⟨(R Z747 u16 16),Z6384,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1833,Z1833⟩,(R u49 Z2579 49),Z4931⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z5430 u63 63) u127 127),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z6784 u16 16) u80 80),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2165,(R Z7704 u64 64),Z2165,Z2165⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5750 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),(R (R Z6941 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2283,(R Z7832 u64 64),Z2283,Z2283⟩,Z3455⟩,⟨⟨Z565,Z6216,Z565,Z565⟩,⟨(R u93 Z1593 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3737⟩,⟨⟨(R u84 Z924 84),Z6496,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1858,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1858,Z1858⟩,Z2626,(R (R Z5028 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5139,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1030 84),Z6584,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1948 u40 40),(R (R (R Z7465 u16 16) u40 40) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2777⟩,⟨⟨Z247,(R (R Z5531 u63 63) u127 127),Z247,Z247⟩,⟨Z1341,Z6839,Z1341,Z1341⟩,⟨Z2209,Z7748,Z2209,Z2209⟩,Z3183⟩,⟨⟨Z498,Z5956,Z498,Z498⟩,⟨(R u93 Z1487 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2320 109),Z3534⟩,⟨⟨Z606,(R (R Z6310 u16 16) u80 80),Z606,Z606⟩,⟨Z1751,(R (R Z7301 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2512 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5219 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z6656,Z1095,Z1095⟩,⟨Z1975,(R (R Z7484 u16 16) u80 80),Z1975,Z1975⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z295 u72 72),(R (R Z5607 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1365,(R Z6858 u40 40),Z1365,Z1365⟩,⟨Z2235,Z7779,Z2235,Z2235⟩,Z3318⟩,⟨⟨Z519,Z6020,Z519,Z519⟩,⟨(R u29 Z1504 29),Z7130,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2338 45),Z3616⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7394 u64 64),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2552 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5283,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z6759,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2116 109),(R Z7609 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5696,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1410,(R Z6880 u64 64),Z1410,Z1410⟩,⟨Z2257,(R Z7805 u40 40),Z2257,Z2257⟩,Z3394⟩,⟨⟨Z551,Z6148,Z551,Z551⟩,⟨Z1553,(R Z7157 u64 64),Z1553,Z1553⟩,(R u45 (R u39 Z2393 39) 45),Z3677⟩,⟨⟨(R Z771 u80 80),(R Z6398 u64 64),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1846,(R (R Z7419 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2590 49),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R (R Z5451 u60 60) u124 124),Z176,Z176⟩,⟨(R u93 Z1286 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,(R Z7708 u40 40),Z2176,Z2176⟩,Z3045⟩,⟨⟨(R u65 Z447 65),(R (R Z5776 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1447 84),(R Z6958 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2291 u124 124),(R Z7851 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3462⟩,⟨⟨Z573,(R (R Z6234 u16 16) u80 80),Z573,Z573⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7200 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2472,Z3756⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6512,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1862,(R (R Z7449 u16 16) u80 80),Z1862,Z1862⟩,(R u84 Z2670 84),Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5066,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z970 84),Z6536,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1868,(R (R Z7454 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2726 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z5472 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1307,Z6799,Z1307,Z1307⟩,⟨Z2182,Z7734,Z2182,Z2182⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z472,(R (R Z5814 u60 60) u124 124),Z472,Z472⟩,⟨(R Z1462 u124 124),Z7020,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2299 45),Z3489⟩,⟨⟨Z581,Z6256,Z581,Z581⟩,⟨(R u88 Z1641 88),(R Z7265 u40 40),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R Z2483 u80 80),Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5158,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1035 84),(R Z6602 u40 40),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1957,(R (R Z7470 u16 16) u80 80),Z1957,Z1957⟩,(R Z2784 u120 120)⟩,⟨⟨(R u8 Z263 8),(R (R Z5571 u63 63) u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1350,Z6845,Z1350,Z1350⟩,⟨Z2219,(R Z7765 u64 64),Z2219,Z2219⟩,Z3206⟩,⟨⟨Z504,Z5976,Z504,Z504⟩,⟨(R u93 Z1492 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2325 109),Z3574⟩,⟨⟨(R Z614 u80 80),(R (R (R Z6320 u16 16) u40 40) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1760 u97 97),Z7323,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2524 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5232 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1124 88),Z6676,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7530 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2916⟩,⟨⟨(R u8 Z306 8),(R (R Z5635 u60 60) u124 124),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1383,Z6863,Z1383,Z1383⟩,⟨Z2240,(R Z7793 u64 64),Z2240,Z2240⟩,Z3331⟩,⟨⟨Z537,Z6052,Z537,Z537⟩,⟨(R u29 Z1509 29),Z7138,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2359 109),Z3632⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1820,(R (R Z7404 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2557 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5300 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1181 88),Z6772,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2150,Z7618,Z2150,Z2150⟩,Z2991⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5718,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1416,Z6925,Z1416,Z1416⟩,⟨Z2270,(R Z7813 u40 40),Z2270,Z2270⟩,Z3417⟩,⟨⟨Z558,Z6180,Z558,Z558⟩,⟨(R u29 Z1565 29),(R Z7171 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2421 109),Z3688⟩,⟨⟨Z883,(R Z6420 u40 40),Z883,Z883⟩,⟨Z1851,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1851,Z1851⟩,(R u113 Z2605 113),Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5099 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z6552,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7458 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z221 65),(R (R Z5493 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R Z6810 u40 40),Z1321,Z1321⟩,⟨Z2186,(R Z7741 u40 40),Z2186,Z2186⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z486,(R (R Z5850 u60 60) u124 124),Z486,Z486⟩,⟨(R u29 Z1474 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2312 45),Z3498⟩,⟨⟨(R Z591 u16 16),Z6280,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1655 u80 80),Z7273,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2487 u80 80),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5176,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z6620 u40 40),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,(R (R Z7475 u16 16) u80 80),Z1966,Z1966⟩,(R u56 Z2794 56)⟩,⟨⟨Z282,(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),Z282,Z282⟩,⟨Z1355,Z6850,Z1355,Z1355⟩,⟨Z2224,(R Z7770 u40 40),Z2224,Z2224⟩,Z3306⟩,⟨⟨Z508,Z5996,Z508,Z508⟩,⟨(R u93 Z1496 93),(R Z7094 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2331 45),Z3589⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,(R Z7362 u40 40),Z1765,Z1765⟩,(R u49 Z2529 49),Z3841⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5255 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1135 88),Z6704,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7580 u40 40),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u113 Z2933 113)⟩,⟨⟨Z314,(R (R Z5660 u60 60) u124 124),Z314,Z314⟩,⟨Z1400,Z6867,Z1400,Z1400⟩,⟨Z2244,(R Z7798 u40 40),Z2244,Z2244⟩,Z3339⟩,⟨⟨Z543,Z6096,Z543,Z543⟩,⟨(R u93 Z1530 93),(R Z7147 u40 40),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2363 109),Z3642⟩,⟨⟨Z722,Z6366,Z722,Z722⟩,⟨Z1827,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1827,Z1827⟩,(R u49 Z2576 49),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u88 Z1229 88),(R (R Z6780 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2158,(R Z7696 u64 64),Z2158,Z2158⟩,(R Z2995 u124 124)⟩,⟨⟨Z406,Z5736,Z406,Z406⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2277,Z7821,Z2277,Z2277⟩,Z3437⟩,⟨⟨Z562,(R Z6204 u40 40),Z562,Z562⟩,⟨(R u93 Z1582 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2458 u16 16) u64 64),Z3719⟩,⟨⟨(R u84 Z920 84),Z6436,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1855,(R (R Z7442 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2615 113),(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5127,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z6568 u64 64),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R Z7462 u16 16) u40 40) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2768⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R Z6831 u40 40),Z1327,Z1327⟩,⟨Z2197,(R Z7745 u40 40),Z2197,Z2197⟩,Z3158⟩,⟨⟨Z492,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z492,Z492⟩,⟨(R u93 Z1484 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2317 109),Z3506⟩,⟨⟨Z600,(R (R Z6298 u16 16) u80 80),Z600,Z600⟩,⟨(R Z1736 u33 33),(R (R Z7298 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2507 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z6644,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,(R (R Z7481 u16 16) u80 80),Z1971,Z1971⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z292,(R (R Z5595 u60 60) u124 124),Z292,Z292⟩,⟨Z1359,(R Z6855 u64 64),Z1359,Z1359⟩,⟨Z2231,(R Z7774 u40 40),Z2231,Z2231⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z512,Z6008,Z512,Z512⟩,⟨(R u29 Z1501 29),(R Z7127 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2335 45),Z3613⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1800,Z7378,Z1800,Z1800⟩,(R u113 Z2549 113),Z3855⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5274 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R Z6747 u64 64),Z1148,Z1148⟩,⟨(R u45 Z2095 45),(R Z7605 u40 40),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2956⟩,⟨⟨(R Z347 u72 72),(R (R Z5677 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1407,(R Z6873 u64 64),Z1407,Z1407⟩,⟨Z2251,(R (R Z7802 u40 40) u64 64),Z2251,Z2251⟩,Z3359⟩,⟨⟨Z547,Z6120,Z547,Z547⟩,⟨(R u93 Z1534 93),Z7152,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2383 45),Z3651⟩,⟨⟨(R Z748 u16 16),Z6388,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1834,(R (R Z7416 u16 16) u80 80),Z1834,Z1834⟩,(R u49 Z2586 49),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5440 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1254,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1254,Z1254⟩,⟨Z2170,(R Z7705 u40 40),Z2170,Z2170⟩,Z2999⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1442,(R (R Z6942 u16 16) u80 80),Z1442,Z1442⟩,⟨Z2286,Z7834,Z2286,Z2286⟩,Z3456⟩,⟨⟨Z567,Z6220,Z567,Z567⟩,⟨Z1606,(R (R Z7197 u16 16) u80 80),Z1606,Z1606⟩,Z2466,Z3738⟩,⟨⟨Z926,Z6500,Z926,Z926⟩,⟨Z1859,(R (R Z7446 u16 16) u80 80),Z1859,Z1859⟩,Z2628,(R (R Z5039 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5141,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1031 84),Z6588,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1951,(R (R (R Z7466 u16 16) u40 40) u80 80),Z1951,Z1951⟩,Z2780⟩,⟨⟨(R u8 Z250 8),(R (R Z5541 u63 63) u127 127),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1343,(R Z6840 u40 40),Z1343,Z1343⟩,⟨Z2211,Z7751,Z2211,Z2211⟩,Z3195⟩,⟨⟨Z499,Z5960,Z499,Z499⟩,⟨(R u93 Z1488 93),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2321 109),Z3536⟩,⟨⟨Z607,(R (R Z6312 u16 16) u80 80),Z607,Z607⟩,⟨Z1752,(R (R Z7302 u16 16) u80 80),Z1752,Z1752⟩,(R u113 Z2515 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z6664,Z1102,Z1102⟩,⟨Z1976,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1976,Z1976⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z296 u72 72),(R (R Z5614 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1368,(R Z6859 u40 40),Z1368,Z1368⟩,⟨Z2236,Z7780,Z2236,Z2236⟩,Z3320⟩,⟨⟨Z522,Z6024,Z522,Z522⟩,⟨(R u29 Z1505 29),Z7131,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2339 45),Z3617⟩,⟨⟨Z671,(R (R Z6343 u16 16) u80 80),Z671,Z671⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7398 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2553 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5284 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1175 88),(R (R Z6764 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2121 109),(R Z7610 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2978⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5705 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1411,(R Z6882 u64 64),Z1411,Z1411⟩,⟨Z2260,(R Z7806 u40 40),Z2260,Z2260⟩,Z3395⟩,⟨⟨Z554,Z6155,Z554,Z554⟩,⟨(R u29 Z1554 29),Z7159,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2395 45),Z3679⟩,⟨⟨(R Z772 u80 80),(R Z6400 u64 64),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,(R (R Z7421 u16 16) u80 80),Z1847,Z1847⟩,(R u49 Z2591 49),(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5453 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1287 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,(R Z7709 u40 40),Z2177,Z2177⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5778 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1450 84),Z7002,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R Z2292 u124 124),Z3463⟩,⟨⟨Z574,(R (R Z6236 u16 16) u80 80),Z574,Z574⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2473,Z3758⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6516,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1863,(R (R Z7450 u16 16) u80 80),Z1863,Z1863⟩,(R (R Z2675 u120 120) u124 124),(R (R Z5046 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5070 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,(R Z6540 u40 40),Z979,Z979⟩,⟨Z1869,(R (R Z7455 u16 16) u80 80),Z1869,Z1869⟩,Z2731⟩,⟨⟨(R Z189 u72 72),(R (R Z5478 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1309,Z6801,Z1309,Z1309⟩,⟨Z2183,Z7735,Z2183,Z2183⟩,(R Z3051 u127 127)⟩,⟨⟨Z475,(R (R (R (R Z5815 u60 60) u63 63) u124 124) u127 127),Z475,Z475⟩,⟨(R u29 Z1468 29),(R Z7021 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2300 45),Z3493⟩,⟨⟨Z585,Z6260,Z585,Z585⟩,⟨(R u88 Z1643 88),(R Z7266 u40 40),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R Z2484 u80 80),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5162 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1039 84),(R Z6606 u40 40),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1961,(R (R Z7472 u16 16) u80 80),Z1961,Z1961⟩,Z2785⟩,⟨⟨Z264,(R (R Z5576 u63 63) u127 127),Z264,Z264⟩,⟨Z1352,(R Z6847 u64 64),Z1352,Z1352⟩,⟨Z2220,(R Z7767 u64 64),Z2220,Z2220⟩,Z3207⟩,⟨⟨Z505,Z5980,Z505,Z505⟩,⟨(R u93 Z1493 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2328 109),Z3581⟩,⟨⟨Z615,(R (R Z6322 u16 16) u80 80),Z615,Z615⟩,⟨(R Z1761 u97 97),(R Z7324 u40 40),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2525 49),Z3831⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5234 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1125 88),Z6680,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2067,(R Z7538 u64 64),Z2067,Z2067⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z308 8),(R (R Z5640 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1389,Z6864,Z1389,Z1389⟩,⟨Z2241,(R Z7795 u64 64),Z2241,Z2241⟩,Z3333⟩,⟨⟨Z539,Z6080,Z539,Z539⟩,⟨(R u29 Z1510 29),Z7139,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2360 109),Z3633⟩,⟨⟨(R Z719 u80 80),Z6352,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1821,(R (R Z7407 u16 16) u80 80),Z1821,Z1821⟩,(R u113 Z2558 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5302 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1184 88),Z6774,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2151,(R Z7622 u64 64),Z2151,Z2151⟩,Z2992⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z5722 u60 60) u124 124),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1419,Z6930,Z1419,Z1419⟩,⟨Z2272,(R (R Z7816 u40 40) u64 64),Z2272,Z2272⟩,Z3422⟩,⟨⟨Z559,Z6184,Z559,Z559⟩,⟨(R u29 Z1567 29),(R Z7172 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2435,Z3708⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6424,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1852,(R (R Z7437 u16 16) u80 80),Z1852,Z1852⟩,(R u113 Z2612 113),(R (R Z4999 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5101 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z6556,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u109 Z1905 109),(R (R Z7459 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z226 65),(R (R Z5496 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z6811,Z1322,Z1322⟩,⟨Z2187,(R Z7742 u40 40),Z2187,Z2187⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z488,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z488,Z488⟩,⟨(R u29 Z1480 29),(R Z7060 u40 40),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u109 Z2313 109),Z3500⟩,⟨⟨Z593,Z6284,Z593,Z593⟩,⟨Z1712,Z7278,Z1712,Z1712⟩,(R u49 Z2496 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5177 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z6632,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,(R (R Z7476 u16 16) u80 80),Z1967,Z1967⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z283,(R (R Z5586 u63 63) u127 127),Z283,Z283⟩,⟨Z1356,Z6852,Z1356,Z1356⟩,⟨Z2225,(R Z7771 u40 40),Z2225,Z2225⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z509,(R Z5998 u40 40),Z509,Z509⟩,⟨(R u93 Z1498 93),Z7103,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2332 45),Z3591⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u39 Z1770 39),(R Z7369 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2530 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5257 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1137 88),Z6726,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7589 u40 40),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u39 Z320 39),(R (R Z5662 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1401,(R Z6868 u64 64),Z1401,Z1401⟩,⟨Z2246,(R Z7799 u40 40),Z2246,Z2246⟩,Z3351⟩,⟨⟨Z544,Z6104,Z544,Z544⟩,⟨(R u93 Z1531 93),(R Z7148 u40 40),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2364 109),Z3644⟩,⟨⟨Z724,Z6368,Z724,Z724⟩,⟨Z1828,(R (R Z7413 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2577 49),(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z5312 u63 63) u127 127),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z6782 u16 16) u80 80),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2159,(R Z7697 u40 40),Z2159,Z2159⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5737 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z6939 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2279,(R Z7822 u64 64),Z2279,Z2279⟩,Z3452⟩,⟨⟨Z563,Z6208,Z563,Z563⟩,⟨(R u93 Z1590 93),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3725⟩,⟨⟨(R u84 Z922 84),Z6440,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1856,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1856,Z1856⟩,(R u113 Z2616 113),(R (R Z5018 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5135 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6576,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1924,(R (R (R Z7463 u16 16) u40 40) u80 80),Z1924,Z1924⟩,Z2769⟩,⟨⟨(R u65 Z239 65),(R (R Z5508 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,Z6832,Z1330,Z1330⟩,⟨Z2198,(R Z7746 u40 40),Z2198,Z2198⟩,(R Z3181 u64 64)⟩,⟨⟨Z496,(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),Z496,Z496⟩,⟨(R u93 Z1485 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2318 109),Z3528⟩,⟨⟨Z601,(R (R Z6300 u16 16) u80 80),Z601,Z601⟩,⟨(R Z1737 u33 33),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2508 113),Z3797⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5192 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z6648,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1972,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1972,Z1972⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z293,(R (R Z5597 u63 63) u127 127),Z293,Z293⟩,⟨Z1360,(R Z6856 u40 40),Z1360,Z1360⟩,⟨Z2232,(R (R Z7775 u40 40) u64 64),Z2232,Z2232⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z516,Z6012,Z516,Z516⟩,⟨(R u29 Z1502 29),Z7128,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2336 45),Z3614⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6340 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1811,(R Z7382 u64 64),Z1811,Z1811⟩,(R u113 Z2550 113),Z3857⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5276 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1165,(R (R Z6749 u16 16) u80 80),Z1165,Z1165⟩,⟨(R u109 Z2110 109),(R Z7607 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2965⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5679 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1408,Z6875,Z1408,Z1408⟩,⟨Z2253,(R Z7803 u40 40),Z2253,Z2253⟩,Z3392⟩,⟨⟨Z548,(R Z6140 u40 40),Z548,Z548⟩,⟨(R u93 Z1535 93),Z7153,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3672⟩,⟨⟨Z767,Z6392,Z767,Z767⟩,⟨Z1838,(R (R Z7417 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2588 49),Z4960⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5442 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R Z7706 u40 40),Z2171,Z2171⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z5752 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),(R (R Z6944 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2289 u124 124),(R Z7841 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3458⟩,⟨⟨Z568,Z6224,Z568,Z568⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7198 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2467,Z3739⟩,⟨⟨(R Z934 u81 81),(R Z6504 u40 40),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1860,(R (R Z7447 u16 16) u80 80),Z1860,Z1860⟩,(R (R Z2652 u20 20) u60 60),(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5145 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6592,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1953,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z1953,Z1953⟩,(R Z2781 u120 120)⟩,⟨⟨(R u8 Z259 8),(R (R Z5548 u60 60) u124 124),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1345,Z6841,Z1345,Z1345⟩,⟨Z2212,(R Z7753 u64 64),Z2212,Z2212⟩,Z3197⟩,⟨⟨Z500,Z5964,Z500,Z500⟩,⟨(R u93 Z1489 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2322 109),Z3543⟩,⟨⟨Z611,(R (R Z6314 u16 16) u80 80),Z611,Z611⟩,⟨Z1755,(R (R Z7303 u16 16) u80 80),Z1755,Z1755⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5221 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z6668,Z1114,Z1114⟩,⟨(R u39 Z1989 39),(R (R Z7486 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,⟨⟨(R Z297 u72 72),(R (R Z5616 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1369,(R Z6860 u40 40),Z1369,Z1369⟩,⟨Z2237,(R Z7781 u64 64),Z2237,Z2237⟩,Z3324⟩,⟨⟨Z531,(R Z6026 u64 64),Z531,Z531⟩,⟨(R u29 Z1506 29),Z7133,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2356 109),Z3618⟩,⟨⟨(R Z694 u16 16),(R (R Z6344 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1815 u97 97),(R (R Z7401 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2554 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5295 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1177 88),Z6766,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2122 109),(R (R Z7611 u40 40) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1412,(R Z6883 u64 64),Z1412,Z1412⟩,⟨(R Z2266 u60 60),(R (R Z7807 u40 40) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3399⟩,⟨⟨Z555,Z6164,Z555,Z555⟩,⟨(R u29 Z1555 29),Z7167,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3680⟩,⟨⟨(R Z773 u80 80),Z6408,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1848,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1848,Z1848⟩,(R u113 Z2602 113),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5461 u60 60) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1292 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R Z7710 u40 40),Z2178,Z2178⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z455,(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),Z455,Z455⟩,⟨Z1451,Z7007,Z1451,Z1451⟩,(R Z2293 u124 124),Z3464⟩,⟨⟨Z575,Z6240,Z575,Z575⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7249 u40 40),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2475,Z3759⟩,⟨⟨(R Z962 u17 17),Z6520,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1865,(R (R Z7451 u16 16) u80 80),Z1865,Z1865⟩,(R u49 Z2682 49),(R (R Z5054 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5072 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z980,Z6544,Z980,Z980⟩,⟨Z1870,(R (R Z7456 u16 16) u80 80),Z1870,Z1870⟩,Z2734⟩,⟨⟨Z194,(R (R Z5480 u63 63) u127 127),Z194,Z194⟩,⟨Z1316,(R Z6805 u64 64),Z1316,Z1316⟩,⟨Z2184,Z7738,Z2184,Z2184⟩,Z3105⟩,⟨⟨Z478,(R (R Z5816 u63 63) u127 127),Z478,Z478⟩,⟨(R u29 Z1470 29),(R Z7026 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2302 45),Z3495⟩,⟨⟨(R Z587 u16 16),Z6272,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u88 Z1647 88),(R Z7267 u40 40),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R Z2485 u80 80),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5163,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R Z6612 u40 40),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R Z2786 u120 120)⟩,⟨⟨Z267,(R (R Z5580 u63 63) u127 127),Z267,Z267⟩,⟨Z1353,(R Z6848 u40 40),Z1353,Z1353⟩,⟨Z2222,(R Z7768 u64 64),Z2222,Z2222⟩,Z3208⟩,⟨⟨Z506,Z5988,Z506,Z506⟩,⟨(R u93 Z1494 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2329,Z3582⟩,⟨⟨(R Z616 u80 80),(R (R Z6324 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1762 u97 97),(R Z7345 u40 40),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2526 49),Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5244 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1133 88),Z6692,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7551 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1394,Z6865,Z1394,Z1394⟩,⟨Z2242,(R Z7796 u64 64),Z2242,Z2242⟩,Z3335⟩,⟨⟨Z541,Z6084,Z541,Z541⟩,⟨(R u93 Z1527 93),Z7141,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2361 109),Z3639⟩,⟨⟨(R Z720 u80 80),Z6360,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1822,(R (R Z7408 u16 16) u80 80),Z1822,Z1822⟩,Z2574,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5304 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R Z6778 u64 64),Z1200,Z1200⟩,⟨Z2152,(R Z7689 u40 40),Z2152,Z2152⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R Z5724 u63 63) u127 127),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1425,(R (R Z6936 u16 16) u80 80),Z1425,Z1425⟩,⟨Z2273,(R (R Z7817 u40 40) u64 64),Z2273,Z2273⟩,Z3427⟩,⟨⟨Z560,Z6192,Z560,Z560⟩,⟨(R u93 Z1580 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2456 u40 40) u64 64),Z3710⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6428,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1853,(R (R Z7438 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2613 113),(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5112 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z6560,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z227 65),(R (R Z5498 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z6813,Z1323,Z1323⟩,⟨Z2188,(R Z7743 u40 40),Z2188,Z2188⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z489,(R (R Z5852 u63 63) u127 127),Z489,Z489⟩,⟨(R u29 Z1481 29),Z7064,(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u109 Z2314 109),Z3503⟩,⟨⟨Z594,Z6288,Z594,Z594⟩,⟨Z1723,(R (R Z7294 u16 16) u80 80),Z1723,Z1723⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5180 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z6636,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,(R (R Z7477 u16 16) u80 80),Z1968,Z1968⟩,(R u39 Z2803 39)⟩,⟨⟨Z290,Z5588,Z290,Z290⟩,⟨Z1357,Z6853,Z1357,Z1357⟩,⟨Z2229,(R Z7772 u40 40),Z2229,Z2229⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z510,(R Z6000 u40 40),Z510,Z510⟩,⟨(R u93 Z1499 93),(R Z7120 u40 40),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2333 45),Z3595⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6332 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1789 u33 33),(R Z7372 u40 40),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2531 49),Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5265 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z6733 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2083,(R Z7597 u40 40),Z2083,Z2083⟩,Z2946⟩,⟨⟨Z340,Z5666,Z340,Z340⟩,⟨Z1404,Z6869,Z1404,Z1404⟩,⟨Z2247,(R Z7800 u40 40),Z2247,Z2247⟩,Z3352⟩,⟨⟨Z545,(R (R Z6110 u16 16) u80 80),Z545,Z545⟩,⟨(R u93 Z1532 93),(R Z7150 u40 40),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2365 109),Z3647⟩,⟨⟨(R Z746 u16 16),Z6376,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1832,(R (R Z7414 u16 16) u80 80),Z1832,Z1832⟩,(R u49 Z2578 49),Z4923⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5428 u60 60) u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z6783 u16 16) u80 80),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2164,Z7698,Z2164,Z2164⟩,Z2997⟩,⟨⟨Z429,(R (R Z5740 u60 60) u124 124),Z429,Z429⟩,⟨Z1440,(R (R Z6940 u16 16) u80 80),Z1440,Z1440⟩,⟨Z2281,(R Z7829 u64 64),Z2281,Z2281⟩,Z3454⟩,⟨⟨Z564,Z6212,Z564,Z564⟩,⟨(R u93 Z1591 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3729⟩,⟨⟨(R u84 Z923 84),Z6444,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1857,(R (R Z7444 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2617 113),Z5023⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5137 u63 63) u127 127),Z35,Z35⟩,⟨(R u88 (R u84 Z1028 84) 88),Z6580,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1943,(R (R (R Z7464 u16 16) u40 40) u80 80),Z1943,Z1943⟩,Z2770⟩,⟨⟨Z244,Z5530,Z244,Z244⟩,⟨Z1336,(R Z6838 u64 64),Z1336,Z1336⟩,⟨Z2199,(R (R Z7747 u40 40) u64 64),Z2199,Z2199⟩,(R Z3182 u64 64)⟩,⟨⟨Z497,Z5874,Z497,Z497⟩,⟨(R u93 Z1486 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2319 109),Z3531⟩,⟨⟨Z605,(R (R Z6308 u16 16) u80 80),Z605,Z605⟩,⟨Z1749,(R (R Z7300 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2511 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5213,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1091 u81 81),(R Z6650 u64 64),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1974,(R (R Z7483 u16 16) u80 80),Z1974,Z1974⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z294 u72 72),(R (R Z5605 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1362,(R Z6857 u40 40),Z1362,Z1362⟩,⟨Z2233,Z7776,Z2233,Z2233⟩,Z3317⟩,⟨⟨Z518,Z6016,Z518,Z518⟩,⟨(R u29 Z1503 29),(R Z7129 u40 40),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2337 45),Z3615⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7383,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2551 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5282 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z6756 u40 40),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z7608 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5690 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1409,(R Z6877 u64 64),Z1409,Z1409⟩,⟨Z2255,(R Z7804 u40 40),Z2255,Z2255⟩,Z3393⟩,⟨⟨Z550,Z6144,Z550,Z550⟩,⟨(R u93 Z1536 93),Z7154,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2386 45),Z3675⟩,⟨⟨Z768,Z6396,Z768,Z768⟩,⟨Z1845,(R (R Z7418 u16 16) u80 80),Z1845,Z1845⟩,(R u49 Z2589 49),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5443,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1281 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2173,(R Z7707 u40 40),Z2173,Z2173⟩,Z3041⟩,⟨⟨(R u65 Z446 65),(R (R Z5771 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1445,Z1445⟩,⟨Z2290,(R Z7842 u64 64),Z2290,Z2290⟩,Z3460⟩,⟨⟨Z569,Z6228,Z569,Z569⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7199 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2469,Z3741⟩,⟨⟨Z936,Z6508,Z936,Z936⟩,⟨Z1861,(R (R Z7448 u16 16) u80 80),Z1861,Z1861⟩,(R u84 Z2664 84),(R (R Z5044 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5147 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z6596,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1954,(R (R Z7468 u16 16) u80 80),Z1954,Z1954⟩,(R Z2782 u120 120)⟩,⟨⟨(R u8 Z261 8),(R (R Z5550 u63 63) u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1347,Z6842,Z1347,Z1347⟩,⟨Z2217,Z7754,Z2217,Z2217⟩,Z3198⟩,⟨⟨Z501,Z5968,Z501,Z501⟩,⟨(R u93 Z1490 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2323 109),Z3564⟩,⟨⟨(R Z612 u80 80),(R (R Z6316 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1756,(R (R Z7305 u16 16) u80 80),Z1756,Z1756⟩,Z2522,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5223,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),(R Z6670 u64 64),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1996 39),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨(R Z299 u72 72),(R (R Z5622 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1370,(R Z6861 u40 40),Z1370,Z1370⟩,⟨Z2238,Z7785,Z2238,Z2238⟩,Z3325⟩,⟨⟨Z535,Z6032,Z535,Z535⟩,⟨(R u29 Z1507 29),(R Z7136 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2357 109),Z3619⟩,⟨⟨(R Z695 u16 16),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7402 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2555 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1179 88),Z6770,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2133 u97 97),Z7613,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2989⟩,⟨⟨(R u8 Z354 8),(R (R Z5707 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,Z6897,Z1413,Z1413⟩,⟨(R Z2267 u60 60),(R Z7808 u40 40),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3410⟩,⟨⟨Z556,Z6172,Z556,Z556⟩,⟨(R u29 Z1556 29),Z7168,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2409 109),Z3684⟩,⟨⟨(R Z774 u80 80),Z6412,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1849,(R (R Z7434 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2603 113),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z5463 u63 63) u127 127),Z182,Z182⟩,⟨(R u93 Z1293 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R (R Z7711 u40 40) u64 64),Z2179,Z2179⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z459,(R (R Z5799 u60 60) u124 124),Z459,Z459⟩,⟨(R u84 Z1453 84),(R Z7011 u40 40),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R Z2294 u124 124),Z3467⟩,⟨⟨Z579,Z6244,Z579,Z579⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7257 u40 40),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2478,Z3760⟩,⟨⟨(R u84 Z967 84),Z6524,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1866,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1866,Z1866⟩,(R u113 Z2708 113),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23772 ok23772)
