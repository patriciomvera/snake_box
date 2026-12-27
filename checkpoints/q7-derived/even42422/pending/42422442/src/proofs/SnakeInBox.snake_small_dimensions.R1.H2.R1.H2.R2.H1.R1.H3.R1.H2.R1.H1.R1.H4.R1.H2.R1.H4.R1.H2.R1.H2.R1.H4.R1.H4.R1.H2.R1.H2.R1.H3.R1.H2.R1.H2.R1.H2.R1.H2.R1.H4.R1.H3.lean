import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s32829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 11142328842320922066958) (lf 783720896249823262) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436399631) (lf 9298122893429356281928) (lf 5436399631) (lf 5436399631)) (node (lf 7449976937) (lf 7674584203072756809742) (lf 7449976937) (lf 7449976937))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1144030862041055262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 138000521658388) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113038991888536552793096246) (lf 882802295128490022) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 954862087049461892) (lf 954858784151683107) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 17181311131) (lf 843877) (lf 843877)) (node (lf 114852565098911132447113276) (lf 1153051260133146692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144912192639614982) (lf 139651063988288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 954862083492184116) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 747680004065902600) (lf 15503777959) (lf 15503777959)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450157) (lf 918829986595848222) (lf 1450157) (lf 1450157)) (node (lf 6510223433) (lf 1117010363385905238) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 140749300727828) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 98960543219742) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 783720899605282860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956272712) (lf 1071941933532561430) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204310192311) (lf 1062950678941237304) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145159) (lf 98966986031156) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 900815589428756526) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 1062957274601717828) (lf 1892515) (lf 1892515)) (node (lf 141304358953199) (lf 1153056760375722092) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416589989) (lf 963882476215304259) (lf 12416589989) (lf 12416589989)) (node (lf 7047094345) (lf 900819987475267638) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 114361021104136) (lf 7449976939) (lf 7449976939)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 1144013269854748702) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 138001997414408) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 140749300744214) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1712271) (lf 117660831105054) (lf 1712271) (lf 1712271)) (node (lf 2039993) (lf 963864884029161516) (lf 2039993) (lf 2039993)) (node (lf 2056403) (lf 138000521805862) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 140750777352262) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288081172555022350) (lf 100062001020963) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630403) (lf 9150548926545760272430) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1130533262801600592) (lf 7852564517) (lf 7852564517)) (lf 17249059064)) (node (node (lf 15772000427) (lf 116561319559252) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 954873077803057216) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 140750642249736) (lf 68726792233005) (lf 68726792233005)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 139646432968734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 138000521592844) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 140749300858916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161436819) (lf 918828892922937388) (lf 14161436819) (lf 14161436819)) (node (lf 1466539) (lf 9298113870836938735660) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 107763951951940) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284664) (lf 1153052358839484472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12148121765) (lf 116553870237760) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 954862082686713908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1108015258960576620) (lf 7047274535) (lf 7047274535)) (lf 3383707)) (node (node (lf 130304812884133) (lf 136347495694371) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 1144030862041055296) (lf 130305886871749) (lf 130305886871749)) (node (lf 909415) (lf 1153003977374351372) (lf 909415) (lf 909415)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 900814488306286622) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879407054918) (lf 1144024264971386952) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1657385143260479568) (lf 140749300678670) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 42334217674763) (lf 3408255) (lf 42334217674763) (lf 42334217674763)) (node (lf 100617327796375) (lf 1144031961552699422) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167561) (lf 1062934734143586324) (lf 5839167561) (lf 5839167561)) (node (lf 136905775538391) (lf 1107982276497424422) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650327047) (lf 107214061436974) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091053) (lf 819750796135940142) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1130531062167699512) (lf 942183) (lf 942183)) (node (lf 141304224522429) (lf 1153035867104346182) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282290311) (lf 963880277192015939) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 1144013269855109172) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 96768029392904) (lf 8121032805) (lf 8121032805)) (lf 3391773))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 7717969971) (lf 1116988373152940062) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 1144050653250650208) (lf 7718215763) (lf 7718215763)) (node (lf 2007157) (lf 9076861015148939018260) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750407) (lf 10939269150) (lf 25840603750407) (lf 25840603750407)) (node (lf 1405189058262908980) (lf 810742497369554988) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778315) (lf 140747891458070) (lf 778315) (lf 778315)) (node (lf 9372063017957968232630) (lf 891820490170613828) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1515671) (lf 1135006073083625524) (lf 1515671) (lf 1515671)) (node (lf 1441187619047702584) (lf 7822338317239982850094) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 140750642700356) (lf 1990851) (lf 1990851)) (lf 141304358887615)) (node (node (lf 101166882275492) (lf 112156629106755) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614661) (lf 918834385984782390) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 134152230699016) (lf 16040943819) (lf 16040943819)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 33538661720085) (lf 954863182198259742) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852433429) (lf 138004547862536) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 9076861016248450646038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14027202701) (lf 13087014942) (lf 14027202701) (lf 14027202701)) (node (lf 516139) (lf 1144008871808335916) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1130517866820010022) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300021) (lf 140753327489132) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 319523) (lf 1116992774085738550) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1135002771931267118) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 140754334384208) (lf 15638241477) (lf 15638241477)) (lf 3195139)) (node (node (lf 24741897609229) (lf 1135023662652096579) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1135017065582231616) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590605) (lf 1098987168514752520) (lf 139104127590605) (lf 139104127590605)) (lf 3424565))) (node (node (node (lf 891803995751956615) (lf 3277175) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 9002857884217955877012) (lf 1135017065582231582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 1130537656284774412) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040562678857908) (lf 7674728330355460833316) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5704425491) (lf 963864889196724268) (lf 5704425491) (lf 5704425491)) (node (lf 2056363) (lf 9298122878036193493036) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 114361021718608) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 8560181070686570725444) (lf 1024123) (lf 1024123))) (node (node (lf 15369412773) (lf 117660831105088) (lf 15369412773) (lf 15369412773)) (node (lf 5839069255) (lf 1135006070465888308) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663)) (lf 3293449)) (node (node (lf 8707709976289488486564) (lf 138546787385379) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1144031961552699456) (lf 114912724033677) (lf 114912724033677)) (node (lf 909359) (lf 792724803277864972) (lf 909359) (lf 909359)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 94564442800158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 963882476886474828) (lf 1712209) (lf 1712209)) (node (lf 202317388120144) (lf 792716007721582612) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 1135043453861691422) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885321) (lf 1130494776001740822) (lf 8120885321) (lf 8120885321)) (node (lf 140204444672183) (lf 1153029267886997542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777031044682629126) (lf 819754099167117364) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 918829986595995694) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130537659237564472) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 9003074071839315427408) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005338427527) (lf 1117002666804314179) (lf 127005338427527) (lf 127005338427527)) (node (lf 4899528713) (lf 918834384642506806) (lf 4899528713) (lf 4899528713)) (node (lf 16712016103) (lf 140748494503944) (lf 16712016103) (lf 16712016103)) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 98960341893150) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 137998641561608) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 792724803948953622) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961448981879698046982) (lf 109964249595934) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12416639157) (lf 7822239236948668891180) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 936838892849070116) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 1098986073030033476) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 100060054945846) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 9298077843139431333934) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437)) (lf 9445881521099733975230)) (node (node (lf 127555698294948) (lf 1135019267223158860) (lf 127555698294948) (lf 127555698294948)) (node (lf 1044949476249747652) (lf 963870382258569270) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389501035) (lf 1071957873766367240) (lf 8389501035) (lf 8389501035)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337364) (lf 1144014369366392862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 17181138952) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 882802294994272292) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675923) (lf 138546787147806) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 9371846803936382615596) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (node (lf 141303956299961) (lf 140753998577782) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1368227) (lf 1135014320695902262) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 7379517383576880857140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 11068316684945203691532) (lf 117658683703382) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 112156629106752) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1062963868517138440) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424567))) (node (node (node (lf 1188989884648439812) (lf 3449251) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339772698647) (lf 112156629106718) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 96767426281486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827109511223) (lf 8560226089090658467876) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645083369476) (lf 107213927219244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 1144008871808598060) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 129754184507500) (lf 778327) (lf 778327)) (node (lf 2072827) (lf 9076689904751377694788) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565637) (lf 136347495432227) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 900818887963639860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 140753864188020) (lf 16577798375) (lf 16577798375)) (lf 3162383)) (node (node (lf 8707709976289488437388) (lf 139646433230883) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1135043453861691456) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 1107982274752593932) (lf 140203773485231) (lf 140203773485231)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 810743593928343582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 963886874932985940) (lf 663625) (lf 663625)) (node (lf 111830139851395719213236274) (lf 828759098391986196) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13758472325) (lf 94562496643102) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 783720897457799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967241) (lf 1130511268676403222) (lf 8120967241) (lf 8120967241)) (node (lf 140204310421719) (lf 9076861025044543668262) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 954862087988478004) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 1116988373153087534) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 9076861061328427384936) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637733541) (lf 1144024264971190339) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 1116992771199598646) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 140748628738056) (lf 15638241481) (lf 15638241481)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 963869282075574302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 11812167688) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 891809493309505558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171597) (lf 116553870237726) (lf 1171597) (lf 1171597)) (node (lf 16711622839) (lf 9371765739143089799212) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 140748495478820) (lf 1827019) (lf 1827019)) (node (lf 8121147497) (lf 1062958375522631750) (lf 8121147497) (lf 8121147497))) (node (node (lf 156136825323532) (lf 954863187500105782) (lf 156136825323532) (lf 156136825323532)) (node (lf 581699) (lf 9150539919346505515054) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130538759688732742) (lf 7852630117) (lf 7852630117)) (lf 141304291885304)) (node (node (lf 7181033515) (lf 963886881576763476) (lf 7181033515) (lf 7181033515)) (node (lf 127557309112516) (lf 1135007169977778230) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315693613) (lf 1044942872669356040) (lf 7315693613) (lf 7315693613)) (lf 3506477))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 117653516058654) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 698140415009931276) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 1062946280089419812) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10109185075051545919507) (lf 783720904101576748) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1564851) (lf 9371864818334892130348) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 8707800052675719594040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894341157) (lf 112155286831139) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 9297978767246163886132) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1130534364192292972) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 130303739125901) (lf 1117010368419266646) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 963886874261880896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 140753326931976) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309881))) (node (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 65424633258007) (lf 963886874261880862) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1062934733740933134) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 9076734923155465437220) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 819750793317302307) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 810743594733699118) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 134152231018612) (lf 778271) (lf 778271)) (node (lf 2072701) (lf 9076734940747651481668) (lf 2072701) (lf 2072701))) (node (node (lf 56628540203047) (lf 138546787147840) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 918833286473154612) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 96766418583560) (lf 16040911047) (lf 16040911047)) (lf 3195157)) (node (node (lf 34637770711055) (lf 1135043458626453624) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 9150503904843137646664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 9076861010750892507148) (lf 131407344877742) (lf 131407344877742)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 810742494416699422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6376005647) (lf 9371909869724328706120) (lf 6376005647) (lf 6376005647)) (node (lf 7449976913) (lf 792724803412082702) (lf 7449976913) (lf 7449976913))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 117654187327518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 1130504671472320532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113039213253971785714155574) (lf 891809494383247398) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1237015) (lf 95663954444323) (lf 1237015) (lf 1237015)) (node (lf 1024061) (lf 7527091332868290822190) (lf 1024061) (lf 1024061)) (node (lf 942181) (lf 17181925552) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 1153055658179723332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282355879) (lf 918844288233209928) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 963869282746941492) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 96767089754120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 954858784151683102) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 1135024762163822678) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1153022669609173012) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 100066497314846) (lf 25840603750411) (lf 25840603750411)) (node (lf 66524279136309) (lf 9297942734051098345516) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956256328) (lf 1130534358420930582) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 135805189939383) (lf 1071957878195994680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870385950048390) (lf 98962489499700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 9150485876150976970798) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891)) (lf 141304358953183)) (node (node (lf 15637815461) (lf 963882483530252364) (lf 15637815461) (lf 15637815461)) (node (lf 5436416009) (lf 9150485880549023481910) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 127555160834056) (lf 16040960235) (lf 16040960235)) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 100059853537310) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820741) (lf 138002668584968) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028083) (lf 1153022669743390742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14027202703) (lf 6442737694) (lf 14027202703) (lf 14027202703)) (node (lf 516157) (lf 94564442964012) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1130504672680280102) (lf 1728667) (lf 1728667)) (node (lf 8121131065) (lf 140751448440912) (lf 8121131065) (lf 8121131065))) (node (node (lf 1288081174635470870) (lf 100066497658934) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130537660848177232) (lf 6778560549) (lf 6778560549)) (lf 17249042680)) (node (node (lf 11745452171) (lf 1117009263874179139) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 963880277192015936) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 936857579513495560) (lf 139104127639757) (lf 139104127639757)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3162487) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 918844280247222302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151175) (lf 1130531059214909452) (lf 5839151175) (lf 5839151175)) (node (lf 9298276040563618382004) (lf 7674674287159932289060) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 9371900847131911159852) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 138001864065092) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 9076897063737167347768) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11611185285) (lf 116561319460928) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 963869282075672628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 1130538762238869612) (lf 7986864231) (lf 7986864231)) (lf 3178761)) (node (node (lf 130303739076749) (lf 136350381572192) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 117654187327552) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 792723703766220812) (lf 7449927727) (lf 7449927727)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 918828887084204062) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322848423588385046542) (lf 9298276015816687157320) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 202317522370664) (lf 1153022669206519822) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 3020005381) (lf 3441023) (lf 3020005381) (lf 3020005381)) (node (lf 135801968418983) (lf 136347495694366) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120885333) (lf 1130534358286712852) (lf 8120885333) (lf 8120885333)) (node (lf 136905775538359) (lf 140749300875302) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836371463) (lf 1116988373152940067) (lf 47830836371463) (lf 47830836371463)) (node (lf 138551150149804) (lf 9150404811357684154414) (lf 138551150149804) (lf 138551150149804)) (node (lf 843843) (lf 1062950677531951160) (lf 843843) (lf 843843)) (node (lf 139104664527069) (lf 9076861042636729712710) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503646887) (lf 963880284506996808) (lf 15503646887) (lf 15503646887)) (node (lf 5436416071) (lf 9298276004821570879540) (lf 5436416071) (lf 5436416071)) (node (lf 8121032777) (lf 882795691481792520) (lf 8121032777) (lf 8121032777)) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 1135002771930857502) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 1144052852273938528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 1153051256911921172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080497671) (lf 4496818206) (lf 2080497671) (lf 2080497671)) (node (lf 1405189058732695606) (lf 9297969755648862617644) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12765696389844770111562) (lf 140754333909014) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9150697582724241866934) (lf 936856486444400708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1515669) (lf 1144013269854748707) (lf 1515669) (lf 1515669)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819)) (lf 140204310388927)) (node (node (lf 127555161342116) (lf 112163273048140) (lf 127555161342116) (lf 127555161342116)) (node (lf 128106595147973) (lf 9150503894947532996662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 135251742343176) (lf 16040943787) (lf 16040943787)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 100062001020958) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 138004682096648) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 792724804888477732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1712305) (lf 136350381572126) (lf 1712305) (lf 1712305)) (node (lf 1007679) (lf 900814489917128748) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 1108016362028974190) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 1116992771199623222) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 1144009971320225838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445)) (lf 3219847)) (node (node (lf 59926403964941) (lf 1135023667417153620) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 1144024264971190336) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1107994367903711240) (lf 139104127590573) (lf 139104127590573)) (lf 3522869))) (node (node (node (lf 145136138895364) (lf 3309943) (lf 145136138895364) (lf 145136138895364)) (node (lf 9002857885867424645268) (lf 1144024264971190302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 140747891376140) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 1153029267752779812) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 94564442800163) (lf 3556941829) (lf 3556941829)) (node (lf 2056347) (lf 9371909854331165917228) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 138002669371472) (lf 794719) (lf 794719)) (node (lf 1040507) (lf 8707755023276515573828) (lf 1040507) (lf 1040507))) (node (node (lf 15369281669) (lf 6442975267) (lf 15369281669) (lf 15369281669)) (node (lf 5839052807) (lf 1144013269854847028) (lf 5839052807) (lf 5839052807)) (node (lf 7986798631) (lf 1130538762373087342) (lf 7986798631) (lf 7986798631)) (lf 3326217)) (node (node (lf 8707655931444491223180) (lf 138549404860512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 136347495694400) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960495) (lf 1153012773467504652) (lf 7449960495) (lf 7449960495)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 1116987273641295902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 1117004865827766348) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 792723704303091732) (lf 1990771) (lf 1990771))) (node (node (lf 11610988683) (lf 116561319460899) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 1144050653250650142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256201) (lf 96767426347030) (lf 6510256201) (lf 6510256201)) (node (lf 136905775440087) (lf 1153030367398641702) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777044238822162438) (lf 98966985769012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 954858784151830574) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 9076861048134287851600) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707295297670) (lf 1117002671837872200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 954863182198341686) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 96768163627016) (lf 15638257865) (lf 15638257865)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 900818886352863262) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 137998775795720) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867093) (lf 7305658333195195957270) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 112155286855710) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 819749696624312364) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 936838890701586468) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 1107993272284790852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 4093812749) (lf 107214598045750) (lf 4093812749) (lf 4093812749)) (node (lf 175926223011896) (lf 9371864819434403758126) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 1130534361642156102) (lf 7852597349) (lf 7852597349)) (lf 9445881521099197104318)) (node (node (lf 1400875) (lf 1135019264605519939) (lf 1400875) (lf 1400875)) (node (lf 114362699792580) (lf 9150548930943806783542) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315742765) (lf 140749836845064) (lf 7315742765) (lf 7315742765)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 109955995140126) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 17180876808) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 891809494249029668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 138551552344094) (lf 3422724115) (lf 3422724115)) (node (lf 1548459) (lf 7822338316140471222316) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 1130537658029604902) (lf 794717) (lf 794717)) (node (lf 136905775456441) (lf 7305793459875714990136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 1144021519950659638) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 7527091336166825705524) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845)) (lf 3326211)) (node (node (lf 11068532865973856059428) (lf 117654187327555) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59929625468997) (lf 1117004865827602496) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598572) (lf 140751447654408) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178809))) (node (node (node (lf 145140366778374) (lf 3187075) (lf 145140366778374) (lf 145140366778374)) (node (lf 65424767508519) (lf 1117004865827602462) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 138000521609230) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440279095) (lf 8707800041680603316260) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 12147925139) (lf 1116987276527599660) (lf 12147925139) (lf 12147925139)) (node (lf 4362575917) (lf 9298276000423524368428) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 138004548419692) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 1153030369411907652) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 136350381572160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 9150485879449511854132) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 140753863925876) (lf 15638257863) (lf 15638257863)) (lf 3244303)) (node (node (lf 1433647) (lf 139646433230915) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1144050653250650176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1153022669072302092) (lf 140203773452463) (lf 140203773452463)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 11879702701) (lf 819750793317302302) (lf 11879702701) (lf 11879702701)) (node (lf 794705) (lf 1117009263874277460) (lf 794705) (lf 794705)) (node (lf 16577896691) (lf 882802293920530452) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 95668450738206) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 7527055302971760164908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 1130512368188047382) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310421687) (lf 882806693846089784) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282159239) (lf 963869282075697204) (lf 12282159239) (lf 12282159239)) (node (lf 8523341879) (lf 1135002771931004974) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 936856485035114564) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 9076870070726705397868) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416589991) (lf 1144024269602144328) (lf 12416589991) (lf 12416589991)) (node (lf 7047028805) (lf 1135007169977516086) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 101166881374216) (lf 16712016073) (lf 16712016073)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 98962489376798) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 16845766664) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 1062946279149895702) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11879440525) (lf 116561319460894) (lf 11879440525) (lf 11879440525)) (node (lf 1515701) (lf 900814488306450476) (lf 1515701) (lf 1515701)) (node (lf 2056415) (lf 140748495216676) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 1071965574777389126) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 156136825651220) (lf 954870335600754742) (lf 156136825651220) (lf 156136825651220)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 140750776918086) (lf 7315693637) (lf 7315693637)) (lf 141304291885304)) (node (node (lf 90068884478223274941366282) (lf 116554675683363) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1144014369366736950) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1062957271447273480) (lf 8389501005) (lf 8389501005)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 6442975262) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 738675560435449868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461493) (lf 1071953479344177188) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 7896161321232462676012) (lf 1564843) (lf 1564843)) (node (lf 761933) (lf 101166882185272) (lf 761933) (lf 761933)) (node (lf 141303956185273) (lf 1153035866164822072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10773132750418740527108) (lf 112163272884288) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 9371765743541136310324) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1099008061853302892) (lf 7449944167) (lf 7449944167)) (lf 3482023)) (node (node (lf 97318390243469) (lf 1135024764781297750) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 116554675683392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 1108019656671526920) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3359035))) (node (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 65424633159703) (lf 116554675683358) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 140754333843470) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113039213253971786519593046) (lf 1153035864822644772) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14295408773) (lf 95668450885678) (lf 14295408773) (lf 14295408773)) (node (lf 499765) (lf 7822230230848925761582) (lf 499765) (lf 499765)) (node (lf 8523603999) (lf 138005085290612) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 1153035866970128452) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628003266567) (lf 138551552344128) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035937878814244998) (lf 9150503893848021368884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 96766552817672) (lf 16040911015) (lf 16040911015)) (lf 3277077)) (node (node (lf 61027123585063) (lf 1144050653250650179) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854107422429315212) (lf 7896161336625625464904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663150) (lf 1153055654421626892) (lf 139654017663150) (lf 139654017663150)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 11142328850567594819598) (lf 819749693805658142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747471) (lf 1117002666804510792) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 882802293517877262) (lf 7449944145) (lf 7449944145))) (node (node (lf 3020005387) (lf 3359103) (lf 3020005387) (lf 3020005387)) (node (lf 135802102669479) (lf 1117010363385823262) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1130517865612050452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213249465437307715638) (lf 1062946280223637542) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 30238650327059) (lf 95668451147822) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 7822239238048180518958) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1130511270958104632) (lf 827459) (lf 827459)) (node (lf 141304224719037) (lf 8560226107782356140102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745419399) (lf 954873085252239432) (lf 11745419399) (lf 11745419399)) (node (lf 4899528773) (lf 1116991671688233012) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 891795194289242120) (lf 1908841) (lf 1908841)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 963865983540641822) (lf 3691421747) (lf 3691421747)) (node (lf 14027423944) (lf 1144031961552781398) (lf 14027423944) (lf 14027423944)) (node (lf 16309182643) (lf 1153030366190682132) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080497675) (lf 100060054863902) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023607) (lf 9371729710346070769708) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 1130537656955863062) (lf 778333) (lf 778333)) (node (lf 9372063017957968363734) (lf 1107986675215024184) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1237141) (lf 107214464090164) (lf 1237141) (lf 1237141)) (node (lf 17114325175) (lf 9298059828740921819182) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315)) (lf 141304358953151)) (node (node (lf 15637880997) (lf 112156629106723) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 9298059833138968330294) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 129754184122376) (lf 15906726091) (lf 15906726091)) (lf 3309861))) (node (node (node (lf 882795696851353733) (lf 3178857) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 64325255864357) (lf 900819985864507422) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433477) (lf 138004279394312) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320661) (lf 1153029266813255702) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1450125) (lf 10939531294) (lf 1450125) (lf 1450125)) (node (lf 499755) (lf 1116987273641459756) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1130511269750145062) (lf 2056395) (lf 2056395)) (node (lf 8121032761) (lf 140753059053672) (lf 8121032761) (lf 8121032761))) (node (node (lf 1288081174635470862) (lf 100062001127478) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 140751448268880) (lf 15906709733) (lf 15906709733)) (lf 3162371)) (node (node (lf 15772016811) (lf 1117009268907638868) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 109957605818432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1044943972181000200) (lf 139104127639725) (lf 139104127639725)) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3211639) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 109957605818398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667591) (lf 1062934733606715404) (lf 7986667591) (lf 7986667591)) (node (lf 9150688575524852891828) (lf 1153022670682914852) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1220629) (lf 954857684640038947) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 963864884700430380) (lf 2056371) (lf 2056371)) (node (lf 138553297895628) (lf 108863463579718) (lf 138553297895628) (lf 138553297895628)) (node (lf 1153058410315186360) (lf 1153055657374416952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15369347237) (lf 117658683621440) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 98962489475124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 140753327317100) (lf 7449927751) (lf 7449927751)) (lf 3211529)) (node (node (lf 130304812884109) (lf 136347495694403) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 1117010363385823296) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040495) (lf 7674584201973245181964) (lf 1040495) (lf 1040495)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 954857684640038942) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 9372062992111659581512) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 202317522370640) (lf 8707745986390446866446) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5167489029) (lf 3473791) (lf 5167489029) (lf 5167489029)) (node (lf 135801968418967) (lf 138546787385374) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510272585) (lf 1130538756333289492) (lf 6510272585) (lf 6510272585)) (node (lf 140204444672231) (lf 1153022670817132582) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47832447049751) (lf 1135002771931029550) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 9371765740242601426990) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 1130533261190987832) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 1153051260267364422) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059360903) (lf 109957605818435) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 9372080995515052818484) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 891802890870751240) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473693))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 1144009971319816222) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 11812429947) (lf 14430150867) (lf 14430150867)) (node (lf 66528306159701) (lf 792723704437309462) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239495) (lf 13086752798) (lf 3154239495) (lf 3154239495)) (node (lf 1405189058732695604) (lf 819749694476828716) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827037) (lf 96768030367780) (lf 1827037) (lf 1827037)) (node (lf 9372063017957162926262) (lf 1062957276011003972) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12349259924) (lf 1144013269854871604) (lf 12349259924) (lf 12349259924)) (node (lf 1441187619047702584) (lf 918829987938271278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445881521099734106334)) (node (node (lf 127555698213028) (lf 1117004865827602499) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107132035271) (lf 954863183003811894) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 17181310984) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 93089501971846011145191444) (lf 1116992771199516702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726246480931749908) (lf 138005084798984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028069) (lf 7674593222366639472676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114361021612172) (lf 136347495456798) (lf 114361021612172) (lf 114361021612172)) (node (lf 11585104751533025017898) (lf 9150485875051465343020) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 1062940781927301158) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554745) (lf 140753461706862) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 417827) (lf 1116999922186387510) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9298276001523035996206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413)) (lf 3260675)) (node (node (lf 33538124849165) (lf 1144030862041055299) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 954875276826345536) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 140750776483848) (lf 130307497500845) (lf 130307497500845)) (lf 3359031))) (node (node (node (lf 1188989884648439812) (lf 3342711) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1499191) (lf 954875276826345502) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 140754333827084) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440377399) (lf 7674737337554715590692) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5704425477) (lf 94568939520044) (lf 5704425477) (lf 5704425477)) (node (lf 9224227824150015983770) (lf 1116987273641721900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 127555161251944) (lf 8523620447) (lf 8523620447)) (node (lf 1007731) (lf 8781541999571487998020) (lf 1007731) (lf 1007731))) (node (node (lf 99517413499013) (lf 6442999872) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912794631) (lf 7527172400960118521908) (lf 6912794631) (lf 6912794631)) (node (lf 6912794663) (lf 140754334629998) (lf 6912794663) (lf 6912794663)) (lf 3178765)) (node (node (lf 8707709976289488486540) (lf 138546787385411) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 138546787385408) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 882802293383659532) (lf 8523735143) (lf 8523735143)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 1135001672419213342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663629) (lf 1135019264605683788) (lf 663629) (lf 663629)) (node (lf 7986913395) (lf 7674584206371291693076) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 94560953065502) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 1144052852273938462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 138000521674774) (lf 8120967253) (lf 8120967253)) (node (lf 136905775440055) (lf 8707800042780114944038) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044239291965446) (lf 98960543318068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523358271) (lf 963865983540789294) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 140749837656120) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 1153051260938453072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11879637157) (lf 1135017065582231619) (lf 11879637157) (lf 11879637157)) (node (lf 5436416069) (lf 963870381587300406) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 828753594659684360) (lf 136904835899593) (lf 136904835899593)) (lf 3408159))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 918833285130780702) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 137999849668616) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 828759098526203926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 112163272884254) (lf 11745222791) (lf 11745222791)) (node (lf 1515703) (lf 9150404810258172526636) (lf 1515703) (lf 1515703)) (node (lf 1810587) (lf 1130517866685792292) (lf 1810587) (lf 1810587)) (node (lf 8121147509) (lf 140750643134532) (lf 8121147509) (lf 8121147509))) (node (node (lf 6241296397) (lf 900819991971561526) (lf 6241296397) (lf 6241296397)) (node (lf 1597507) (lf 7896161322331974303790) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1130537660177088582) (lf 7047258181) (lf 7047258181)) (lf 9408965512754617893054)) (node (node (lf 3154485291) (lf 1144026463994478659) (lf 3154485291) (lf 3154485291)) (node (lf 127556839325892) (lf 9371909859828724056118) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478797) (lf 891820483057057800) (lf 68726792478797) (lf 68726792478797)) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573477) (lf 112155286831134) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 17181925384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205941) (lf 936845490522816548) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570207763) (lf 139646432993310) (lf 5570207763) (lf 5570207763)) (node (lf 1548443) (lf 918828888426643500) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283625) (lf 1153029269094957112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1466531) (lf 109955995140131) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 7822239241346715402292) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 140754334580840) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 11068532865973856059404) (lf 117660831187030) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 1135019264605519936) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 140753058463752) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3211577))) (node (node (node (lf 145140366778372) (lf 3219847) (lf 145140366778372) (lf 145140366778372)) (node (lf 65424767508503) (lf 1135019264605519902) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1130511268139532302) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440148023) (lf 8781587017975575740452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408787) (lf 1135001675037114412) (lf 14295408787) (lf 14295408787)) (node (lf 532541) (lf 9372062976718496792620) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 130853696135278) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 8560226106682844512324) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 136347495456832) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 9371846808334429126708) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 140754334679156) (lf 15638257831) (lf 15638257831)) (lf 3424531)) (node (node (lf 25841409253391) (lf 139651063988320) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1144052852273938496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663206) (lf 8707745985290935238668) (lf 139654017663206) (lf 139654017663206)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 95661806960670) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1135023662652194900) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 891809493175287828) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 95662008287262) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 7822203208151649861676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956272724) (lf 1130531059885998102) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140204310323415) (lf 891813893100847160) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642887) (lf 963877534721294388) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 1144009971319963694) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130517868833275972) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 9076897092324469669996) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815463) (lf 954875284275494988) (lf 15637815463) (lf 15637815463)) (node (lf 4899512329) (lf 1144014369366474806) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 107763951239176) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 1116991671687872542) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933445) (lf 138001057775624) (lf 5704933445) (lf 5704933445)) (node (lf 68727329169461) (lf 1071953478404653078) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026924173) (lf 117658683621406) (lf 14026924173) (lf 14026924173)) (node (lf 16711622837) (lf 918828887084367916) (lf 16711622837) (lf 16711622837)) (node (lf 1826971) (lf 140754334023716) (lf 1826971) (lf 1826971)) (node (lf 8121147449) (lf 1098987172541661254) (lf 8121147449) (lf 8121147449))) (node (node (lf 156136825651212) (lf 963870381587324982) (lf 156136825651212) (lf 156136825651212)) (node (lf 680003) (lf 9371900848231422787630) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 140754334302278) (lf 7315693605) (lf 7315693605)) (lf 141304291885304)) (node (node (lf 11745468587) (lf 116559172075604) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 9298276005921082507318) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 1071964470836232200) (lf 8389500973) (lf 8389500973)) (lf 3408175))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 136347495432222) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 1130494775330652172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1098975077108449316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 94568939257900) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 954857685445673004) (lf 1564827) (lf 1564827)) (node (lf 1024093) (lf 101166881923128) (lf 1024093) (lf 1024093)) (node (lf 1153058410315284712) (lf 9076861034940148318264) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10773348923200854310916) (lf 116553870213155) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 900818886352961588) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1130537662727225452) (lf 7986815079) (lf 7986815079)) (lf 3514795)) (node (node (lf 130304007577765) (lf 1135024762163740739) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 1117009263874179136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 140753863868424) (lf 1957999) (lf 1957999)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 1117009263874179102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 1130494775867523092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113039213253971786519593014) (lf 9076861023945032040484) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14295670933) (lf 95662008434734) (lf 14295670933) (lf 14295670933)) (node (lf 8389107765) (lf 810743596881182766) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 135251742646390) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 9003074065242245660740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846928735012479320070) (lf 139648916504640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 9298077846437966217268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 96766955520008) (lf 16577781959) (lf 16577781959)) (lf 3293461)) (node (node (lf 61026049777679) (lf 1144050657881211000) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 963880277863219272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017630382) (lf 792716007318929422) (lf 139654017630382) (lf 139654017630382)) (lf 3162439))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 94562295316510) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449665551) (lf 1135017065582428232) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 1107982274886811662) (lf 7315726417) (lf 7315726417))) (node (node (lf 5167489035) (lf 3383707) (lf 5167489035) (lf 5167489035)) (node (lf 135802102669463) (lf 1135024762163740702) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 1130531059751780372) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672243) (lf 1098975077242667046) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836371475) (lf 95663954616366) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 1130512370469748792) (lf 827427) (lf 827427)) (node (lf 141304224653533) (lf 8707800060372300988486) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503581351) (lf 963880282359513160) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 1135006070466150452) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 140747554865160) (lf 8121032807) (lf 8121032807)) (lf 3375389))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 3691405331) (lf 95663954444318) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1135043453861691488) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1153035863748902932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239499) (lf 4295254046) (lf 3154239499) (lf 3154239499)) (node (lf 66524816023605) (lf 810742495222071340) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007709) (lf 1130538756467507222) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968363702) (lf 140749837828152) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12416376981) (lf 1116991674574110772) (lf 12416376981) (lf 12416376981)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283)) (lf 141304358887647)) (node (node (lf 15637881009) (lf 112161125564492) (lf 15637881009) (lf 15637881009)) (node (lf 7047028745) (lf 9371846809433940754486) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 130853695766536) (lf 15906726059) (lf 15906726059)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 918834384642424862) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704818709) (lf 129752774836232) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320629) (lf 1153035863883120662) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1712269) (lf 6442999838) (lf 1712269) (lf 1712269)) (node (lf 1007677) (lf 1135001672419377196) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 1130512369261789222) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164280) (lf 1108015262517346412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 303139) (lf 107214598307894) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1116988373153349678) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 140751448006736) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 1417261) (lf 1135023665269669972) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1117002666804314176) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1062958370958917640) (lf 130307900154029) (lf 130307900154029)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1117002666804314142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839052823) (lf 1130533258238197772) (lf 5839052823) (lf 5839052823)) (node (lf 9298262528114529304756) (lf 7305793448880598712356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3556941843) (lf 954857684640227372) (lf 3556941843) (lf 3556941843)) (node (lf 1400987) (lf 9150548925446248644652) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 138001998282822) (lf 1826911) (lf 1826911)) (node (lf 1153058410180968632) (lf 7674737355146901635140) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12148056197) (lf 117653516083264) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1116991671687970868) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 140753327054956) (lf 7449927719) (lf 7449927719)) (lf 3260681)) (node (node (lf 6936768500368374268044) (lf 136352529055840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1135024762163740736) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1153011673955860492) (lf 8523735087) (lf 8523735087)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 7010555477762724118670) (lf 963864884028997662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407022094) (lf 954875277631717452) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 202317522337872) (lf 9076861011850404134926) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 5167751181) (lf 3506559) (lf 5167751181) (lf 5167751181)) (node (lf 135802505322663) (lf 139646433230878) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967255) (lf 140754333892628) (lf 8120967255) (lf 8120967255)) (node (lf 140204444672215) (lf 7305793449980110340134) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256632915856606773254) (lf 819754091852234787) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 900815587818078254) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130534360702631992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 1153055658313941062) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875364007) (lf 109964249792584) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 900819985864589366) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 936838887815544840) (lf 136904835915977) (lf 136904835915977)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 819754091852234782) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 137998238859272) (lf 16309199059) (lf 16309199059)) (node (lf 66528306159669) (lf 7674584207470803320854) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3154370575) (lf 109955995164702) (lf 3154370575) (lf 3154370575)) (node (lf 12416639157) (lf 7379517379178834346028) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 138000521789476) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 1071964475265761348) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269907) (lf 100066497396790) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 9150503890549486485550) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 1062958374113345606) (lf 1876069) (lf 1876069)) (lf 9445881521099734106302)) (node (node (lf 127555698294950) (lf 1117004870861127756) (lf 127555698294950) (lf 127555698294950)) (node (lf 128107132035269) (lf 9150539923744552026166) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 891813885987192840) (lf 1941613) (lf 1941613)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 1135007169977434142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 138005219033096) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028053) (lf 828759099465728036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 136352529055774) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 9298059827641410191404) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300009) (lf 140753864360052) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351843) (lf 1135007169977540662) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 819754092523339828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933)) (lf 3293443)) (node (node (lf 59926403915789) (lf 117654187327523) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140365) (lf 963882476215304256) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127393965) (lf 1044949469739221000) (lf 139104127393965) (lf 139104127393965)) (lf 3408183))) (node (node (node (lf 1188989884648439812) (lf 3424633) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339772796967) (lf 963882476215304222) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 747682759824424974) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1153030367264423972) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687637) (lf 94564442988588) (lf 5704687637) (lf 5704687637)) (node (lf 1548349) (lf 1135001672419639340) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 138004279984232) (lf 6510338079) (lf 6510338079)) (node (lf 1007723) (lf 9002902928456405270596) (lf 1007723) (lf 1007723))) (node (node (lf 125906229502117) (lf 13087014976) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883271) (lf 7896107282434980642868) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 1130538762775740532) (lf 16040927463) (lf 16040927463)) (lf 3195149)) (node (node (lf 8707709974640019669132) (lf 138551552344160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 139646433230912) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 891809492638416908) (lf 8523735087) (lf 8523735087)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715618958) (lf 1144008871808172062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 1144026463994642508) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 792724803814735892) (lf 7852679251) (lf 7852679251))) (node (node (lf 11610988677) (lf 94568939094046) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 6715398563727063498796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868937) (lf 1130504671606538262) (lf 8120868937) (lf 8120868937)) (node (lf 136905775308983) (lf 1153035864956862502) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282159251) (lf 900818892459933748) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 95663954591790) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 140754334187576) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 1153055658985029712) (lf 2089087) (lf 2089087))) (node (node (lf 12416508069) (lf 1135017070347386952) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 100062001102902) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 891803990382395400) (lf 16712016101) (lf 16712016101)) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 954862082686615582) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 11812429832) (lf 16309182611) (lf 16309182611)) (node (lf 66528306044981) (lf 882802294054748182) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 95667109314694) (lf 116559171977246) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622839) (lf 9297978762848117375020) (lf 16711622839) (lf 16711622839)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (node (lf 66528440393785) (lf 936857585956028486) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 156134677839884) (lf 900827140072210486) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 954858784957300782) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1107994368239648838) (lf 7047258149) (lf 7047258149)) (lf 141304359002361)) (node (node (lf 3154468875) (lf 963886874261880899) (lf 3154468875) (lf 3154468875)) (node (lf 127557309112518) (lf 1116992771199860790) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389501029) (lf 936856480001851400) (lf 8389501029) (lf 8389501029)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 116553870213150) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 1130484879725854732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641074869) (lf 1044931881579905060) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3422740499) (lf 139651063988254) (lf 3422740499) (lf 3422740499)) (node (lf 2056381) (lf 9150503889449974857772) (lf 2056381) (lf 2056381)) (node (lf 761941) (lf 140748629696550) (lf 761941) (lf 761941)) (node (lf 141303956283577) (lf 1153030368606601272) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1351717) (lf 109964249595968) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 819754094670823476) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1071986464089030764) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 130303739125925) (lf 1117010363385823299) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1144026463994478656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 1108015258624950280) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277113))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 1144026463994478622) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1130531059349127182) (lf 122609976533143) (lf 122609976533143)) (node (lf 65428660084791) (lf 9002947946860493013028) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117110136283283) (lf 1144008871808360492) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389140541) (lf 9372080991117006307372) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 138004682637422) (lf 1040479) (lf 1040479)) (node (lf 2056427) (lf 8781587035567761784900) (lf 2056427) (lf 2056427))) (node (node (lf 30239724199943) (lf 136352529055808) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575462789314) (lf 7822338320538517733428) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 140754334695542) (lf 16577847527) (lf 16577847527)) (lf 3178773)) (node (node (lf 61026049810471) (lf 1135043453861691459) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 7822338331533634011208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 1153030365653811212) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 1450159) (lf 900815587817930782) (lf 1450159) (lf 1450159)) (node (lf 6510223437) (lf 1144030862041153620) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 1107982275289464852) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 98966985670686) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 1549304248285167688) (lf 1062934734277804054) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 140204310323383) (lf 1044936280431722552) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429905047) (lf 98962489376803) (lf 14429905047) (lf 14429905047)) (node (lf 8523341871) (lf 7896107279136445759534) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 1153055660864077932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637880999) (lf 963882481382768716) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 108863462883336) (lf 1925227) (lf 1925227)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 1135006070465789982) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 138001863180296) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1107982275423682582) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1450127) (lf 117653516083230) (lf 1450127) (lf 1450127)) (node (lf 16711622837) (lf 954857684640202796) (lf 16711622837) (lf 16711622837)) (node (lf 1728715) (lf 96768164585510) (lf 1728715) (lf 1728715)) (node (lf 8121131113) (lf 1107994371796418630) (lf 8121131113) (lf 8121131113))) (node (node (lf 52228882882575) (lf 963877534855512118) (lf 52228882882575) (lf 52228882882575)) (node (lf 1614019) (lf 963865984212058158) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1062963871671484496) (lf 7852564549) (lf 7852564549)) (lf 17249059068)) (node (node (lf 11611234443) (lf 116554675683395) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 918844280247222336) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 1098986069003108360) (lf 7315497005) (lf 7315497005)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 138546787123230) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 96767426265100) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513108) (lf 1107982276363206692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 900814488306475052) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 9150539918246993887276) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 138001058758712) (lf 14832804045) (lf 14832804045)) (node (lf 9445854497302812360888) (lf 1153051259327840312) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10773348927598900822020) (lf 116559171977280) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 918833285130879028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 1108015261108060268) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 130304007577741) (lf 1135024766928781398) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1135023662652096576) (lf 114912724082885) (lf 114912724082885)) (node (lf 909419) (lf 792716007184711692) (lf 909419) (lf 909419)) (lf 3440955))) (node (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 1135023662652096542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 96767426330644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113039213253971786519461942) (lf 828759099599945766) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 117110136283269) (lf 918829986595848227) (lf 117110136283269) (lf 117110136283269)) (node (lf 499757) (lf 819750793988456494) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 138005219508342) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 9076861041537218084932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144907794593103878) (lf 139646432993344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 9371864822732938641460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 140747420631048) (lf 16577781927) (lf 16577781927)) (lf 3162391)) (node (node (lf 11142328850567594852390) (lf 1144052852273938499) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747527) (lf 9150548940839411433544) (lf 7449747527) (lf 7449747527)) (node (lf 1144045712696983726) (lf 792723703900438542) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p32829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc00480cf024542d619c856908ca0dc2859c041025942c63678e7aa15f08ec15450a98ac21ac40388e7b0ed220bc3d78601215239d2856c8130ffd42ae41787aea15305240c0908d02fe09b473c81f30bff15dc39085ff2099429e298858ca14b15dc35785ff8a4617fa851d0271089428601381251c29427e381909d8ba6148c32f509b866e14fc84cc445069d425e1db9095833a3952241c76510ea1de40918125019e38542248027048e03c2240c481096e120a7dec0671f79424e216847ea123186c2a9852ca11f111c1a74f57867e3d5a001c04b0226000c038508d84f6219a845c6c50d7e398c12d8e76a11300a40128de4a10f15a42378370a10b419c0279083909201c414dc82f0ed10a6614c82d90535420602880770011407e0a3901ea0f7197c11885da90cf052483d477390ce1dca83fc14902fe41f681b8070a0f7158402b8180a0f3186c36686aaa0ef0d041bb507582920344138818102261eb4839c84d0f0541c6030837a84d7059c07f826784d60b44133506f9e6e050a836c3af0a921672555c2f705e20bcc5554669896612b419287308cc71a443be45db8cd2145433145d78bb6144c2eb506b90fe1ede42a87b6a0d318d431c8bdea0cf157c2c650658d9239ea831c1b5040541862ab8172a0bf113c2644879840621e443d87bca0bb186c330505b8c36154c330505986460a4a82bc54f07e2176a82ac7e5109505760a3802f039e0572356c61b0cc91aa6354851d0d59414e2bf8192a0a322443f1c2cd0fe61f8a827c28111161f4643887d0a09b15dc39086a6a0971a9c352829108f94126217862690bb21d442e504782a606fc0105045a05a01ca821c7290e8141061398180a07f005c2964ee38d7e1b14771503d8672016c1b8485f8f46213442f503b845a0bb281cc1510af614b281bc5fd0ec540d603787a18f4240ce43a8764a06317f4422502f80de40b63fe88730ec5188629686f50c421322815c04106c521be188832a8eb31d644375029866e0d32813c8730ff9409625a84c707e9408e0a3815c8df71ba437d50218ade167230ec6f50c390e5e19b8535072e0d3230ec61d0991407e12185370066057a80ec5350736163280dc2a90f5221cc3e950198cba1c4280bc4df06a60fd280ac6f309fa1a843985013863a02bc0a24fe386223f8a808c6590c9214b2807c3010b821bfa806c4ff20170cbc804c83710721fba803c6f109c2193c38a4f4789b216ec7a3481d903a1e5a802c44902751c4e2718712a0071bc438887130c36153429650018eca1d2e004874b0e913fe60328ff89fff1bcc3438731096e189a7fec4ff0e3a3fee44288309ff30d0423c857d06fd3f3623c8fcc9fef0c9c39a4ff58a920d7a7f9c53702b91df6192872e8ea31d443be4ff18dae1d027e6c2911f993fbe21d83629fdb1a04281858c9fd708d41764fe989be0fe27f3c6570dc51d863b081409fcb08b414a4fe385ee0cba7f0cfd10fa93f7e1798f328e6b1bcc39a47d7909a1f5a7eec33f029e010c0104fdb885a13227ecc3ab0f4d3f5e3008cce9fab21d43bc4fd38aae010c1b047f9905e1fe27e8c8750f413f3e230849e9f9b186c3554f9f875a1e9e2b98fc88eab1d543d3408182620202411c84d10451e4e7cf87929f970d041bc4fc986820dea7dec3411f793f1e12a85550c3e199a7dccfb90f253f162ee82149f87102c7e0c75b0f311d863b087929f7f3e9c43b4fbd8b020dea7ddc151032520464088fb9910e20c27dbc0f501f600827dac4df08ad3ece1a0837e9f633e8427f4faf868216041bf4fad82a216040c94fab8bba18327d4c42d08b93e9e44388108ef721343bd47cb8c36197a3afc75f0f953e963788712902721d43fb475b8eb6204a3dac87b0f691d863b08fa3906213fa7d0cf4310653e7e4438876903b1d6440e4f9d8ff220bc3d24f9b89c60fea7ccc7f710ea20823c4c7c910e21e2a3abc8330eae1e2409d472f8de61cba7cbc7f710ea211a7cac63505fa1bf27c9c5a30ba53e463e4887110f93e3e0de82109f1b15c42ce4f8b8a22144c2fa4f898eba22027c3c0830b5e3dea7c2c5770d4d214e3ad88529ecb0bfc7b24f83910a21da7c0c6eb09ee179438c4f7785f63dda7bfc29d05c208627bec15302aa0bb27bdc1bd03d93cce37585e51e653de637883090b9e1c527acc6e91eb13dde37484dd0c6a1bf27bac30f1eb53dce3f48f7190f61e223d9cf5d06551d1e18281bd043605847b783eb03d106ee3a387b303753dbe0b0830503cd3db63f487c790f61f1a7b5c343068a13227a2cf450c213da6072862908b13d9e032837a9ecb13742de86fe9ec708b47b0c1bd060a0bb27afc4dd02753d767a187e89eb708941404f5989ba1bf27abc55306c53d563cf85fd90e61ea22fdc5fb0a3617f27a9c7e706553d464488f4f86561fc63af87f0907b1d1c41e850e9e9b080c44687bf90aa1efa7a5c3270e751eee44387ba9e9310b422c4f478c1a1bfc7a2c8511e8721ec43c4f3b8dd63cea7a0c313065e051479fc7e71e7b221c3c94f3b89f21794190871d1e73051479bc88f0f3720e43cd4885910e221279ac30503d13cce18a84f70e3a3cc61978f2f910a221c3f3475d8eba1e3a796c41b066713ac27f433186660b0c1984f2b89a60bd409d4f2989de0c4c0a14f278bd2183a792c3bf07e53c8e2d682e70991) (ReplayFast.packedGroup 6 0x602819c33f007a40ca85dd0b5213219de0a48676a1731fdc22388751042128a85bc0d1022542ae28f85210041427e19c827b210e430484cd0ab1009425e0268070a0f71fdc43a876500e141061a08545007a0eac819c3f106c140ae7348fcf8a92432a7a5c4730991033e0958071004e3852039ce7100e6033a659c1271c2901ce283850100e632cc73c90951c9a3d2c0268273217132ce85880728b3f1a1c296428f809e42d2039c5070a020a3c73c90951c9a01340398769105e1ebc0c082730b3d1a0e30f82ec851f14043418507212a393402680730eca1da443a882f0fee1ebc0c0826d219a40cc7318479217e38ba145c28b051e0bb2341cfcf1cda14bc84b8e4d009e1a0c283850100ea1da441787af02fe07cc2f585e91ce91a0e739853b1cd20cfc65985730d0532ce7368cb31f9f15c485d4cb3809e39cc29c8e7700ea1dac3f28807216a39e430d85050a021dac3b487e5105e201c3d78371217a118423390b71c9921ae3f2886c90c702fc700483f90ea20fc28746858ad20ce4843846f100a1a14417886a83b321cc431411588a6096c33240cf9ce2033c08a81d919663d2e8698e6299670764358854500ea1d943b5876910ea1f9441787f7104a1ebc84a8e4d029201346598e770d9619dc73c4cb38ae632cc1d58e69066e00ac84c4cb386820df47e7843b205507660ec859fa19a398a0ecc59f1cf201d43b4882f0f5e0764726894b8292013433bc56b2081076603a876510ea1fdc2cf8e790d7a15cc2a28cb5196219dc1368fad033a3f241d58e69066e00ac84d834f1cee10ec0ec8e7a83cb168c2ea41d9a1be427c38181e503b241ec7a582ec80eb01cc00080748cef15cc2a287650ed221d441787f70fb20aa411d859d0cee0eac19b8e688cef15cc2a2859d075639a4015909b069e39dc21d8e7b0e06176a2cfc573068219dc726804d00e61d943b48875105e1fdc3d787d90b3e398c4a58cb28b3f43642cf804d029215cc2a282a9030208ec28590c91cd2432e1d5859c8cef435433b8001009601d4717876508f20a4443a87f7206519de2b9854500e61d943b588750fca1fdc412859f0cee40cc230849f087616741d58e690056426c73b90c71cf519de039876310e61dfc3b4882f0fb21dac3f288250eca21d43fb829f04da0a4471782a90476432c73483372191167e2b985450d8639ec73b90c70b3a10ec1d58e6909070cdc015834e822b39c47368339009e0454726856d0b3e42ec36986cb1cc639dc85f8e2f00e61dac3b487e5105e201c3d783712182118413684828bd7168c2fc459f9cda15b4027833921ba398c2cf80271c2a411423390ce8b3f15b40a4804f067201bc3b2876b0ed221d43f2882f107e201c3d78371218205fc0f990db1cf219dc287859f0bd639d4870c56f0bf1436e2b6814902fe07cc19c90daa1bb39b42b6804f217e38bc850856d0292013c19c806f0eca1dac3b488750fca20bc41f88070f5e43040bf827303e6437208ace7121c239b402780730ed61f9440390b5022943867388575019e151484bd0970b39437e84f8703037a3dbc2ed50dd9cf2436e2b890bd0a46184c28785eb0bf239d2863c61b0e06197a85bc6ab052238ba067ce711ce642dc84a8e4d009a033c731807321a61d9443a87f7218e1e9c1d58e69066e00ac1a784471296385473c827b219f049c71750cd834e39524a5c3371295431e02681490eca1da443a882f0fee1ebc0c0850b0ad639e43d383ab1cd2252e015834f2136111c8648e7704b63852067c04d0ae60d0403987650ed221d441787f70f5e033c4a5827104e638bc73c84792199252e0a48181099b15ac08ad0b11cf1033e08a804d00e61d9443a87f70ed220bc3d790db0fb2033c71784cd04e639e423c9032899b01340a4818112960aa45d1856b04760eac73c90c91cd1033e02680730eca21d43fb8769105e1ebc86d876310e61dfc3ec876b0fca209413882a90476033a08ac04d00e61d9443a87f70ed220bc3d790db0fb205242b9826d022a06041548e2f0a1615ac11d8e79219e133486490c6a1b7013435886bd1cf639e486b90d984da09c481984791c5d435e0a4818102fa159c0f98e750e4217ea86ac19f1cc5434e36d8e7aa05711142248e6920563852868cf710f2940ce2b9834106fa1aac1d5861b1cd20d3473b4cb39cd21a0e1d5837a8ac740cc3fb44cd8682047c1be411584da012c03987650ed61da43b188750fca20bc43987f7104a21b43ec877f05560aa411d80cf219e39e4234849f0942045426684ef0626158c73d467f8d06142433f456399661b5473b86150d0219fc2b18ffca19f15cc1a08697219b1b2c1be8e77075639a41a6c02b2135033e025829f219639a419b802b069e0d34864843b088e0f5473c8e151bca11a401c80cf0225432e081857306820eac1be8461025a127c08980410876033e0678100a19300ac1a7909b087639dc2a386aca18f0eac73450c5829215ac13d8180a16f42dc73850c39cea101c70050c1829215b40c050bf829209c485cc18121721ea285ec339029215b40c0837104da11843555045a08a0dc285dce6d009e39e482290b4a17321cc3b18072a16f39b484a8e4d0ada0524027833900e61d943b5876910ea1f944178749100e1ebc1b8818108c2119c1368e2f1caa39b40278339018a02fc6f290891c02)) (q (ReplayFast.packedGroup 6 0x1cc35886b91cf23d9c7348207805601c20c9c0cf08c239546c780731cc61b141bf828b008e013402580491c9a38bc70081510b0211e41038e79032609b47f684738fca1dac03a428b88ee0494731837f00e61614145806703590a2e06780731cc61b141bf8d8f1c5e1e1473c867d0afa11cc23a84770682395465a8cb120aa41142ad85611cea393410481930d2e1a842fb85ab0b520a2c2648e7b0e121cea822c0731fde411473450559b1e32ce42487d9905e1da403a467d80e616140a881ac88ef398c1bf8d8f00e61b1406784611caa3854850876b0ed21f944178825109621b43d790e51cee04b423c847700ca39e42ae86771fda16348538e4d04da140c73981510b02064c33e8ff71cf61c0c39f437f9b1e01cc36280cf08c2161473683b70672157c02783711fde20143fe8e69105e21cc42487630b1a429c038852f1ce640cc84440cf8fb2033c09387d91caa363c0cd8e4d009a033c6c78cb31cf2385482a8e6d00ca0d04039855d20be1f648508fef0ed639a43f2884b0b1a429c29785331ce639dc1bf83790a3a146c73d87030dae17441a9865e83bf43740ef5055809e42d481690a09967033c3ec8cb30fb2033c143905f1caa363c03990551cda15f483c819b1cee39342998561009a16341bb90a0a0ab009c039804f210a428429990f11cee415472640cf9c5e1f648418e4d20be363c0259057019d42be7b98328a0af01cc2b0876b0ed21f94417884b0f5e163484685331cf2415c73b50838fb241960cd8e54a0bf1f646c780730d621ae435f8e791cee39ec30d90551c9a05242b0804d20be38bc143904d1cea049c70a90a10ed220bc3d785e902fd417e03986b91cf21afc73b90551c9a01343589057214201c470a802b1ece39a282bc07320aa39342b0876b0ed21f9441788070f5e219c13690790afa39b4815c339205541562bf828520f11f6682f81250fb13fbe015908320391f666c790551c9a013403985611fde398c3628e1521421da441787af0cee39e42be87d88cfb054410485a3032617dc13687170cf9077e0ef9056a0bf363c73180731c5e012c82a8e4d0ac242fa3c2c4690f0941564358fee8fb31da441787d90ed61f9442580730b1a429c29785331ce639dc30d8e7b0d921c0c35590af0cc11146228905ea08b0104039858d214e14bc2998e731cee186c229909106ca170c832865e9fdf363c73180730d8a161473683b7009e41147178fef1cf2430c726905521e30524039855f0ed61da43f2882f10961ebc853817f1ce607cc8784fef809e01cc2af86c5216a119440287fd131620bc43988490ec6207c2c6901d00e2127c2978e6900463fba861ce6d1caa430c82950459cda119c82247858d7609d43c28fed8aba3fb287ac14903fa05fa1a7c337069d43ce0a48180a19305242b090c8a08b01cc2af83391b1e013c82250f18bd239d42bb85eaa0a7018c0a8829120a5430e1038209218542be13690aea1df15348634fed909621b47f647858fca1dac3c28002899b012c85084cd216d43b629986bf20cd42860138070a0ab4284038502b88ce0dc27d7c0611f653d9e30d81158aa60452738c5a30e4217d2435c0671f5d200638185d086ef41543b54073900201cc1c08e710ae60d047b383771ce221ac3698e79205609ec2b5814900ae1b6473b86150d6211a43408869109a1eb40c050eba06e01aa7a5c4751e950dee1a0837a9ecf3d9c71750e98682019423c837ca05739c44008573068201cc1c0902b1c99435e2da863ea0eb015c83a50cd89be11621bbd0cd1c9a398c400834100e60e047388d8f009a435c00580651c5e09c41bb8e790ad611a41ce86b720ea39a473b8e150a920d8e229836286ef435c00b800b10d6363c73888010ae60d040398381196a32c41ce8e690a920d8c1b084df06ee11cc23a868909920efc296437790020d04738807307020dda1bdc38106f521ae6c780731ce221ac2a4839d1cd121ae4008e710ae601cc1c0859c8d6f01342b586b710d5435e400807307021e9c73850cd9ce220042b9834100e60e04815c06706f53ff62768ffca037091c35b87da900339b403983911b1d1f6e139901b0ced1dc643987708f53006c05b4783910e1f6c16644cd8f0621343b340739ce201cc40090cd00ce39346c780651c5e011c00c8e63205613343d443778ae60dda3d4c271029215cc0c087a90f5a21cc42687630f0601c4001802b08c239a41d58376a05739347318e2f04e240ac2b58e791f9e39a401580710ed220bc3d790d71cf53f3e2b98fcea05709c40a4857303021ea4439876300e200ac81550e781a2111c01a80f0a1cb112424f48019ce201cc400812921ca393440080471c5e363c736856d0672119c1b887fd10e61d8c06750e5833e2002858c54503c920067318e6d008e2004031805d023a046c72690bb1cf242c47318d8f1c0242ec73c85710d56186c73b86c3024a39dc2b68e631c2a099c0138247147a02bc83f50e38a4617e2400c8011cd942562b690be900338bc7318339008e119c84a8e4d0ada200486fc271218143763818e7a90d719dc30a868110d61ec222fc6970531116e22d84af08bd42ee02d90baa1b71a5c240407380e6363a86cc33f06c5200684c83708ee71dcc40050d58a2617e2869c4bf097211ea3bfc8730efd432e01c81008a0f141c28090c984e2) (ReplayFast.packedGroup 6 0x3f6285fc24521d142762a386d50b39425678d8dd7218242fc6fc8025033a3a642b3909d212a383c0fe90eb02fd43be14d806aa17b01943d350959bae425478590dd07463c4a84ecf1b033a3a646eb90bf1bf2430485e8f1320fe4272876c543205143762b98e2ea0ff159c012907ea17b3c6c0ce8e99034639f46eb90bf1bf2009486e90a907fe42f2874c54102bd43761c08dd7217e37e401290c11e3601bc3b2881321ca437477f50e58a8639ea86fc5e902fd43761d583ff1e15433e07e8264a1930efc2d650c7845a0a5a861c02500d542f678590bd1c1d3f867f082a8a183375c026819d1d3142fe06490be8ef71dec07850bf9e263c6c05d84051c1d42f603087a6a1730e8c6eb504ba096383a854c567009a41fe0fe907ea13f3bfc1ce8dd69c5f0eb4717509d8186383a84ac3911bad42461d58360a11f1d14845c76d0121422601a824302bd421e02b827121e54216256847ea1070c147bd508181360fda838c0fd1e91419608c80e28eab00dc2a1906104861fec3aa815ea0c3111c1a7505f88ce0e2c1b8505b8a86408c7ce834ea0af0b6c0f650558c0a3c4a825c4071e151e8e7e8815e8ef71dec3d150498ac205fa3e7c7650ec63f442fe815f204605fc87982f9047a06d418b874d0f9e0a021fec04d21410fde1fb84b107f90d2e01a834a821f0344087502b80b240aa822c6430a5940ce3c8813ca037181472d5019845a098280ac1c50a59404e2348680a01f146c2e8434b888e0d2a802c32505d93fd641188029fe742d42328803104612827f8c05721913fbe3f087869fdb42e43c74fd381ee038a7d6c5330d82163273bc0311ced3e5629f834e9eff11a472f4f7989be3dd622b84bf07e93d9e03b874a9eaf114c7ab4f6597fe04345d14f63878202027acc3231efd3d1e170829c9e471d3c3d74e7b879a40a273cd0991c9939de1e683969ceb153c1b040098ef600221bec58106f939ce051874a86ff1b241bf4e6d80b642f2734c4d32009221e2bf904a90f7013483f487587264212439c6e91e8d0a2e2b0828a8fb701343ed468580b21a12438c05b212921a637b8f2287d30cfc1f4485b871e43b235bc2730d6d2166026901a8a0f015c2834855867e4242426c05b213d210e19c90869083016c86f4839828e3fca41bc6e9201d20be37890188e031ba4380415b828e056a0afc14702bd0d2e19b834a86a30cdc1a8482d85423dd20bec14902f90dc619c837082ff05240bf471f8dd61c7a38dc6eb0e351c66375871890571ba47b248298dd23e5237ec6e90df91bfe37486fe8e3b1bac38e478f87361e3a3f9c6c921dd1e763f9879c8f231fcc3c847df90721f7a406c839106d1f9641c880c8ea71f943a9476b8fca1daa3e1c82f0f851d3e417874e900b20bc402480b90aa202a06cc87101b11f2643887c8902f21ec40b47dd90f61f723a6c87b0e99202643d88088c33221c30c47e1910e1f823e6c8870f99209e42688688edf21d43b7474590e61d1230cc8590c31205e42d86188a1f210c28748159082143a255c82d09551f8641384aa8fbf20ac25547dd905212aa215c81708551f0e40a842a859b1f8416647758fbe0b323a6c7dd059908ae3e1822a81b31dd406c40098e9a00223a2c74500111d3e3a780088ea71d4c0044e638e06153484e4e558a46174a726c05b21810a3e1c8828e9c5f0d048384e15829e4182700c6f52091057629e815c8e271bc43894de589f2404a6c7c33f1fe9038e09780e28c4f1bd4313472d8de61cb2398c6f30e611cce3798732878b0d0c1e24173829e05ca1b2c33f06c916b637b85ac8e231bc4388470f8de21c3a386c6f10e190df61a0837c8473055411c4439868a10e238ac6f10e2932d61818f5886c30cfc1b0435f867e0d7a658c57d21d121b6192901490c7019c7d6484b867e3f4a40cc4e31ef10fa61f483608ffb0b8416d82948fef08342fd47b1885a11ea23bc39b08ed07c63a0864f0e7d06061439078819f15840a480cf030107ae0f582d303e10d8e1cd836286f30d0423083788f1f00d41b147858af23f223bcc55d019e42323b4c5a30ba11d262a790328e130c8c7b1467d8f1e0b3441c87e08cf71f943d8450389fa3fda266c5a30a5911de01a901d1f2e0d8a145c6bb0cee033e818858c80e7363c03983a7019d077e0338fc8832721ec40c40cf9b1e1334726804d0326140c70a90cf0a0638546c780cf03260a2c2668e4d08ee01cc2b08e551fde39a482a858d214e14cc7398e7703be42240388769105e1ebc8468e790d9a3d9a281cd8f019e064c14584cd1c9a11dc039856108c242843b587e5104a212c43690e50b1a39dc281867d1c5e11e473c867b0e2e3fc473d467d9caa363c067819305161334726847700e615847f78e6921421dac3f2884b0b1a118441290e51cee429c73981df1bca0524282876510ea1d2401380d12102218a23bc46100e61ac435c86bf1cf239dc73d84790c3638bc23b8e1521163d9c734802b215239cc2a687030cc11336832819288ef186c039802721421334068876504da21d482687f70ef239d41b18e6906fe1804739437f8aa6431c381843b20b608ec0784363866e14d4847428b8326033c2308d8f00e6161473683b70672157c0278371100a1ff4417887310921d8c87690a11cee38541459067203a14bc734833f00820d8a145d0a11c2a))) (q (q (ReplayFast.packedGroup 6 0x1bf2719c4a907b538a63198cb49c1f3e0c37e4df98cf21c6a6ebc31b1b0b19c438d4d81844a1e0a6b1c80b0f1935863f288808fc7079c0e085d08f53040c33582968eeb060c10745638ac61dd402d80591b011dd62b18d9700ae36122b1c04b009a013c7194523809a0e442b68071205a0dc2201d0bf048a3f821f7c5470a923bf21e7c2c10b390f262b6817e86c707cc166c05d0f52048a137c7d90f49089e030878483f332cc2c641df805641ec84d4135804e42842b18362821f112c7ca4089811202fc7634089821e04ac044413383e617ea06cc5610d8a4072044cedd01b2375c707804901123bfc015806f0ec617f43b2881303be3a640998e490a0e40a476380c5019637e41e68f128267049408740d9a13e022606c8df902663c648788f1321720222099cdd7074e022682a81df1d32375c70780490ec617f40448f190ac204cc8798ec7220a04d476e40898ece208c06c8df9021e010470780890ade15248788f132172100478583ab21b210ec83b8461093e1ac48104133853621243b185fd01b237e4087804103be3a646eb8e0f009202246af8561074e4124879858d03e604d435886bf1dba3c74790855308a604541b2851d0a460fbc1f185f70e4e187206cc10f0082077c74c8e0f1bae036478c856102663d5c78e8533074e1afc87e83770b1904ce0ef8e991bae036478c85611c1e0e0487e87630bfa0124879813502663b720fac51d21c504d60ef8e99021e09c40928e48826704ac08740d99c1e03641d7826e81b3043c6eb81331e160e440ef8e990ada0ce42a48e0f00ee009402080e5029201246b08361078e43f43b287630ede1d2c2fe9027012205fc726902b06e20bfc0fa81f9044e118c06c87748267152408780890ade01041d590d9089e04cc25c87a720ee019423f4133821e152402083ab21b202242b78d631abe114483b84fd0bf6087c763410f83be3a646eb8e0f009238a401381351dba01ac3b2810f1026392409985010ada15847858f1900ca3f64156c027073a4182099cdd71c5204d476e8ec702663c641568eff01963c4c1cc8755034639f2156cec7079e38a46eb80271c1e04d476e804900d63b1c0998f19034639f43b28fd1011242fc78e856f21f509be84a8f128267077c74c81351dba375c70780491c52009c03587630bfa43cc137817f03f207d4763829b10921d9c3eb87651fa2407c73e83c91dfe010c2ab80cb1e260e9409986c5055a163411d8505059a05ca099cec7018a383c71481351dba077c74c8dd70092009c03587630bfa43cc137817f03f207d46b08df902661e0c0e643c99d8e0f241e7c0cb1e250f266eb8e29004e383c024806b0eca204c7638e77018a37e2087c7630efe17f43b28149210e09c4068850b02fa39cc08742cd9bae38a401381df1d32383c024806b0eca1dbc0a48d61038e076c6fc807701221d2c1e483cf026603543f18403095507363f3832e826b38a48808f191d8e44148808f191d8e03146fc81df1d32383c6eb8049074e0ff43b185fd209207e40fa80271ac2440c03b85610eca3f4414f81491072057c3e781cd047a03443c182cd0e961f9c19d833d065622ac09a813f0fbd441629b9103834239f221ec557087944060d38ec6a1ff187c11c50fba12a427479050958756100478541df83be3b1a1bdc55700860d920efc1df033a3c620efc0890af6383c6eb837b212a0e041c981df1e1542566eb8049032a39f4825c02900e10dee1bd81951cf90dee044857b0a6e066c76e904b1e16019c1bd80890412375c2bd853700521d947e8815f0476066c76e90bf1e3a412c785886300ce1d9c41180891f6617e42fd84610a46144c43686c5093e10ec33287370ccd412e14d88491bae0e4c36290669e37148c289866481133b1c78d8e99220a383c044819b1db93c6e6eb8f1b009a43fc87d8df920fe412c7074089a12a3c640448e7d0a6e43fc87d8df91e36156c6eb90fd05362124362858ca1fb0094024806e8113375c78d80891d32013487f90fb1bf241fc7078ec72097425478c86052205022687e80891c92425478c8f1b00c6181478991052202412a882d0951e323c6c3028ec72207030c78950fda1fe415603a8dd6811343fc6eb90fb1bf2009402580711e36425478c90550ec6409c2fe80891cfa375c02590ff1e36425478c855b20563c2c87e91019d8e440c77f83a92201440e14d88491e36425478c855b22064072880d0951e323c6c763829b10921d9c41190ff0ab6155c02190d922021634881c6c503423b72880c43b21fe425478c858906f2127a21ec04321b1022687f8f1b212a3c642ad86051e260224785843d0f8b1d8c30cd027205510f687f8dd721f637e402580d7804a01c2044d0951e3214dc0a38dd7009643fc87d8df9004a3c6c2ad8d6100e21d943b1829b10263f44424883902be16340e68ec70d8a1afc0448eff07524402044c33720c240a41a78089087a1d1406b82510f8a18642ef883ca203375c87f90fb1bf2009403887630bfa43f487f90fb1bf23c6c6eb8fc90b02030c74c907f1c1d43fe84a8f19074e375a87ed0951e323c6c03380611d3243e4707477b8ef6057a87dd0951e323c6c3028ec701923c4a87cc1fd209143de1d483e8a12b425476350f18a920ebc1f450eb80823d5a1f4c03d07d13f667ec8efea1d3152484850c180ce) (ReplayFast.packedGroup 6 0xdfc42a86a70b461cca812c55d0d721632717c5350a6e33840218cac8a4f05b40f3404580860104656901f18fd00c61f38360805f317c098812f008a00bc010833f19c200c41a08ce50a4a42ac137854505ce0b541c2852703ce32b42ea8543078e45fa293c34119ca0cfc6708385006214a461b8527009e06940cc8cdb197e01c485d876319fa17f48138e6c8a4f0d046728c37009e0cfc6708385006238ba017cc5f029e32b401782d505ce079c2938151008a42ac1378545231a0e042ea83c7231e40948c08ce5186e013c8c391918ec601ba8c7c381029e32b41d783ad19c233942a191870fea40a28c6c151197e053c65682d505ce079c2938545025e0b7425a82e3231a17542e9859d07ce463c38886d90d96193c3288cdb052a33f4080827318fe090c488518f99c2053c65682d5096a0b8c261909d0db633e422a8cdb04c611141228918a31b054465f814f195a0b5417381e70a4e151416e84b505c617542e9859d204a43643278cf90e221b6c3678cdb052a098c67e824504e624428c3c151197e016c2b6812f0bfa409c815837119261184091826d1c9942ae0978131215538be03683cd873a1d943b18813204e0d341478cf90d9633f20f2c51b0bb1011661b83cd0ade09bc2a2800f0022168c29681e519c20e740228f9f19ca01d444bc04f073a1d943b18813204e0d3485a8cf90c3633f2022cce118be33a48128e2f0baa058c02243cd83ca338462f8c37073a225c67483cd1c5e31fc8c7834a9c5f0e74011803f195a463c872489783ca338461b839d004609bc17382d5112e00fc0f38cad0a8601d43b28813069a40a467c83c70bae1c0c680489784de07946708c37073a33d4011854518be0b9c16e8c7f008a01d43b28813055a0d2c28083c70332058c65f82110baa21ec44b851b03fa33947178c7091c3101c638489780b604c41c4907f11c1079613782e705aa010c0f38c370046079444b85750ae615c465f8ce519fa363e232852283cb15141aa83af075633a467283ff03ca33d244bcc370082010c65684b50986225c1f3906d1b1e175c3278458912f008c2a28ce9074601d43b28fd11a02167484e86db19f242fc66d426f912e33c462f918719c230dc137838107220e9c8c6426f986e010c656826f02b9461e62f8cf1112e14ec8c381cf195a00fc61b8c7f073a0ab48c7c4730ff546368c68ceca30f12d4263834707f6317c67883d5112e0b5417381ed231e00fc63f8347096a130c8c3518f868e317c6788897004601140958c37195a0f5429d815d0f4a06c43fc902907020e248c6c7a719c9462e025806aa3130e0403a518788ae111c56950efa1de1e928c2c04f00d502de09880b691c302dc638489785aa0b9c0f684c7025e12d40988cf118be461465681cf11c20fec19f802102a2148444b8cbf23060574672879f0ada016c2fe817f03e602dc0578c7091c332b40e7812f026223841e883d519d2338419f802102a214641b083af0355461662f8cf1025e04c40a78fdd004233841a083d50a7600c4672918522ff40a43fd8c370ed645fa8c2c389186d238e189832c91c304bc09888e111c600828c1cfc923030eac0d5517f809e01ba417c4e1060e20ba8bec08f027945ee0c182b5035d45e607e9177857604b28bac345068211f28b9c54f0a9a11528b8c4d1065545be196916d8fa21faa8b5c6f722d316a4264516782a60544107516589da1bac26987dca2c710b422b516184be45328afc1c30429457619f834307e5456e26783daa2b3192c32d852c8a3b14742888664a2af0ee41d985731f65361618d8d84a2ab12fc25c847ea2a713b42778a60a20f1ba488351518b0a06aa8a7c2c1043e452a82ac2d3059e061482a514d8aaa05ca8a5c1850351452615a81890351451e19382178d1e13f43984213842e0b6c109514589fa1a3c23f514383060a62883d1070dfd44ce350913296a3450c5b982a516a1450e15382a1174545062ed8ecea27f060c3fe8210a27b152c0b9513b864e1cca89ccf2f0e3544de10a819b04313d362f78f4d0e3d44d60da80af040544ce08f8296a2630c8427d871c9e430394790512f89b21bfa896c6eb0ce20894828871a9f8b02847e247c18f82080a895c6910e611f063cd87c0a253060c1085127844a0a8c1274d8589da3612892c1b503a9448e442902c906f136441b51218c7a39f21edc3bd07b5447e0c690588e9f1d3c40a4fe189e63f8288ec6291969446e18a871aa05b13dc8165119910638a284ac6352129445e17e863d0df944560b0822f04c1443e04b910ea22706f410e83270429444627c83212059443e0498020a21b02d4091510b844205840d451098a9e4362883c7df110144163d986fc8ebf09443af881aa20713ec6eb432b865644067ae86fea1f7116425f83f8a1c716ec1de86ff1ac335841eb50b9877a0f5a84fc0fd08b142561128e7ca0d705d413f4e7d85fa39f437e47978fa21e5a830c4151e4d038e21880e2a0ab02d4107502d8bca1c727f0c66f0e353f6618184dd0b5e1bfa7cac1611eae3e4638181e89eaf05841314f39885a11f2790c62904c93c761de840c9e33017c0104f13813607b2785c25b0bb53bfe83581d29dfb0c8479c871a9dbb15f483b4ec782ae079a74cc5ef0e3939f67c88250905322247a188289cef0b840f44e73885a1152724c4d50c66)) (q (ReplayFast.packedGroup 6 0x409c2b88e6d197e0624031847d0d550fae015804f00de156c1e68f8d19f900c61d78030874b0e041c4838d0ef1018605b83ef00c20e8c1ce8ce919e23382030c3a500c231c416e8341016e17fc173820f197e013405e857307de175462f907f07d517561d282dd068202dc2ff82e700c2083c65f804d017a15cc1f78c5900e21d8c2fe8cb707d717ac67a43a5868202dc2ff8cbf009a02f41f7812f026200bc0108c592082053c6708cad0a860e74038876510263f448769023078e327a05bc00b005e00f4670839d001600bc01c8c7f007632b401e8ce1017a02dc0cf875519b502de05b8ce5001600bc01180bd07de32fc1d28cf5215202e463843a58ae6002c017800f002215142d183a4816f002c017803918fe00ec656803d19c2008c007801107de02f42a2804f0baa336c0cf83eb19ea02dc47045d5a06a0e5a1f5c5a30ade0e9629683a50b46003c00882d5096a17d48708c78874b174404e85d2872f150c84440bd87de0e9405e83810e92333205ec0bd19d904d61f5809f038e078c2858cac817b0e9405e803d0072338463f80b918e2012409a40bd874a175468580bd068217fc63783ef0eca204c1cb4d0b817a0d042ff85d5074a04c404f81c71a1620e43d2829b18df01bc0268049017231ba685c3ef0262027c0f18cac8bab0e9462c83ee817b0e941f780bd0b460fbc0988ce5009e316403787650536204c7e888491a160e5c04f803d007238bc6708c7f20ce0d3c08786b1087633e473185d4872f0f1c1f583f119d20e5c6704d0b87de071c0f18839195931660988c58993f071c04f4c598046316205ec3a519ca33d420380bd18e13166015802919c232b41f881e3013d02f605e918e874b00bc62c805f197e31641d28c9f005e0174672909b19253286649884319f931661d28c5919c931e625e82dd05c6130c31387030e613166017804719da0e4c63c806318b200940378763204e31c4017806307de101c6858ca10b4615ec0c285f89a17157c8154c598abe0e4c62c87c500e931e663c8c9f804a317a63ccc7107260b74173820f07de101c67a85a310ce156c67e47cf8d4212121d2c3a5005e019c64f82dd00c20b9c107800b07de31e467887cf197d33c61d480308f9f33d43e7802f008e32dc3d7829b00de3336676839f19c132de2b3817f03fa31c264fc2dd005e01841738067041e011c1f783a518f2322467a8ce1197e31c46768c5f073e41fa644c3a9188d31e62d185790bf10e9616e802f00c20b9c033820f00ca0fbc65f8c7119da317c6498ce9004a0e9485490fd19ea1d8c2d185790bfa423467e85f70e423402632cfb10dfd311e1f3884a8bab0b5425a85d70baa153438848678aee17e23bdc54104961dea1f7c3ef19e11dc67aa902287df0fbc0658d3e8bff04bc098815100ce0082285c543006e40d481143ef87de31940628cf087df33c41f780bf18f10fbe623808307de142c01780670bfd142e2858d0b07de009409783a3032a067487e8cb71a961d9429b88131fa2057c87290bf203e08ec6908d5b1912010422981008bff1004697450b83360fbe1d190fd206e01dc0248ccd080a355c6af8c9f0292009487e87650ec60a6c4098fd10ee221242008d2f19e217fc87988670a16352c3a580d1034e322468583ef034632da1f7c411098e12d404183f921ca42fc69083ef008242422ffc1f304da09c40bc827b1a1602240d38d4b034232dc29b858d1aca1ac42ff4d5f999a009402483a321fa1d943b18813080234bc6af85fd21e609b48cc4d5f8a0215842b58d4b1abe32c41d58e7b1a414666024812f080234bc032812308f2022433b81291a15465e1c0806c8ee305243b885fd02fe05f4058850b020a1d128cac4fb0289464e26e83030dfd463e67483ff19c9463626e86fea30f1edc3f6517f89ba0caa8b0c2f506263d4e6f28f3d1ea5438673890028013002407850ab8d1e11ea438c39110e1426e2338522a05f168c8704c5b8e6e1c4205bc2e705ba02da616c6430c4d1fce8048f2c816f084405b47cf8052009462d46ad807e45822adc04f205e0a3a137c76500d503fe0278370808b168c81c402f84de317c0178ced01fe336c3628c37004a0e9c03a87650536204c7e88849008a0cfc1a08ce119ca13362af901c808b1b140228ce10a6a426c06c901d204a33e465f85590ab633f42a6861b02a2133467a4045825e04c47ee8045195a008429b81510b1a158465f437f867e0d041da40ff86fe00bc676826f01fe1fcc0948c93025e04c41bb8021067e0d0467283b508ce262a1bfc02f01fe04a409784bd026245d40108377829e05440d540ff805e33b41378e2f01fe32fc1bf8cfd186e0e9c03a837720490dfe71780230afe30dc1d386ad19c20dfc0948c9281ff38bc011829f185a158407f8c93024e30dc63f83a7009a01d409a829b19c2212402190250f9e32b23f9c38107360e843bccce119d200c62a7803081ff03fc1d38c3681ff158471782e705aa12d4261877919fa42ac2c686b10d7e33e4680854d0c361c0c3f9866101fe096422b81e706ba175a855c849053601d461b47798d721de2356c19700ea32b43b288131fa2426c1a7815f19f210ec11d854d0d9a1ab21bfc04b074e38bc011800f097a0b740218041195a31fc06890a10eca0a6c7ea8fd11092057c1258cf9204a33f4366861b050a) (q (ReplayFast.packedGroup 6 0x15f435347c18bd21f0291ed1ad0f0d48ee1168e6ca003400403847018f221c0291cc4ad08ad48762b7921ca46f06f410d81e8a23f11243634ea18236447a74fc2e104aa07a21bdcea31d42180474f403d86ca0dec01e81e6a46b147c29285f4a4670c1432d85cb0e1d478e335810323c548c62ee9130a45f098488ed22f0f22220c88e522f81ca48b61818f5ea45710cc3448647233d48a635386711da1487e79e921ea2470c6c8915227863640b28edc30323b548961168292a427020c90951dd860613748ee470191061c02911c6ab0e463ce2910c7950285487e26e8303060a1e1c43b8f5f18b2447437f80e5010609942d782e103d948762b88734a437040c90a521985c2079a90bc5710d4d44661818f5f0f224462837c4f5064232fc086906e84a7094c176521581ca04b2909c75d18b148460b78c6e85071e5c141515b864e456a907c4490df948362798e70a41713641e886fea3fb08b48eb87090dea47f287dc4df21f5482626f8f48a40f217c320520585ee1bf2901c6a10e6948060818142a3ff129409d51fd845a1c2419186f71e3147ee17a8f32898f131c2d651f98cae47de07e8266a16342c437351f58be63fda8adc5f30be2456a334c7370d2219a438851f38caa05a413351f189ea3d028f7cf6b200547b60b38266a3d7197479051e9a35a1f9a676c2f519d9479e07c82609d3313dc74c51e5823a0dd424051e3a0de33a23d4cce90f52050a8f0c4af097e0fea8efc15522f9475618a91d49f8b44c47e29194a3bb1bfc7c48c58a3b73d0c7b884dd18b21bfc04185af2105476637b81c105d9475e182816f0caa098a8eac8771106474e6508f4ea3a30bdc8da51cf854a3a9a8e6d1b71ebd472e3f4832ea39305bc32a8266a38f04348e2c4f523870ca48e0cf3f028546fe097822f1ec146f626e830302763e2465a47b78f6e1e328ddc35322c546e61708210a36f3dcc19751b59e7a07328d9c103025946c61888313144d46be2d181e8a35b3cf46f250d58a22435282ad05505c2339282ad05503d946ae1528a4aa3530b8416982e72029469e17082d304c546960928264a3470edc1f383b4a343166c373519f8462189a8b8c59522e146764a3830f065d23b647688f10a59466e2cd8fe6a33316f456a518f8462191c7ff518b8dfe40d681a88828a071a3c281517d845e00828b8c6550dc5456e1828f611efa08c4296513389be0d4c7fd84548f83379418e87c0a25f0c0426c85c10dfe22043ae8cf4a1131a7c84451179f660eda87ec3270de61a7c34d90159efa405417650f984460b8413f8175043143b6189830f14951f9618887e4a1cb45d429647e5861e2c22134c7e504d1438627c8144a13f13542de86fea12317cc29650898d3614b283fc42f08a9419e0e090c8a0bf0c3c3d9505b996a4166072862908b541560418c58a09313d40a250418626051281fc5f1219140d63f8832ea03f04347fec4f502853fee25f83f29fdb16ec8974fb186a63d5e07e845a9eab05a40d84f2186a6116a78cc52d0d2a063c14a47e585c207ba34ac68b0d2a14b23dcc7e50f713bf60b081b09dc71bac7fe4779870e1de22adc56d0ab539ee17b91709cef0e6c7f64e71863e3a621f7c53307dd0fae2a083ea9cdb0c948994e638826456a717c0272315385627d8efc9bf30c147ab43fd874e0ff26b2c04d21f1357e01b905a8f870cf43e1442b867a10aa115c14d0455205e37688168377052c0dd4d0b8436342a6adc2ff19e933a627d8ce8997f0c6c65f4c71860e31c262cc30318b10f2602d83c89087087c82a434d89aa445a087c39d069900d601a810e80b301644214d578d723b8a1bec06706f9352e0218e149a7f4444697cffb1e59348627d8ce9028619ac081847e9a170c9c2f981871f1d33f62678cf9883e13fa67ac4db22f933b626d832d1ee645f23a4c84b0e92079a674c3210e35339618184dd1ee23d0c09d8f211969336e18380fd0cba0992666c18320b132fe2798df8996f0bcc1944ca189f63cf4442814304ea1c6a649c2db059e08840f4400980ee00b40044c7f9ff61c6a3bac3230ee931e632b909e98e31944387407d8422085403e8f1898df0c1473b826298bf0bdc7244c5989ba04f2470c68f0dc1167e2e7871287db1a342cf43e187c20fb426448978a9a01123bcc02b0a6a157c03888750eca1d8c4099027069e122c07f4755805214dc43a45ff809a41222eac0370a860d3a2add02b2132421a280c5790be90fbe2ae86b30b190fae125815e879b002c7e443a586a60ee20f1c6bf0b1906062fa868f1db904d613880ce817b193c38840b787ce1742030c061186d027e00c903e80c302dc05e83ef00c233941d2813519d20f342808cf5013e00bc0c081e2813f0fbc05e8545013e02dc0308ce5074a1d241f58ce08a0304d4030918e879b009462c8c5e83c7013c03787630802409c638805d1941027e09a8ce907de02dc0308ce5074a02f41d9809f18be00941ff855b19ea33f40c0c56f1ce2340204fc33f026a33a41f780b700c233941d2804f017a15140988c5907e2027c0e381e3195a01bc2ad87650ec633f47e890270ae2408c280854120be0dc467c8c93231e118430d8cf50302168c81c81a8826b0fbc05b806119ca0e9402780bd026200c467081350056339402784bd098600bc037855b0ec60f3444b8cfd0bfa) (ReplayFast.packedGroup 6 0x2f929aecf3f24a14d6e18a903494f34d6c247849514f14d6e53e848715093a7e1828e9ea6b308bc0915357860e456438a535585ea238a9a3c14f268d1d862778760a6a70d84007852ca6a32f0c24c8be4a69f02640104fd3845e3f4a832c22f20c9079628881e4a69b0c4c197534b97a6356c56253499736407c5f3534782a206a29a2cf711ab54d0e2a7835ea6830c9434d92dca6573ee40a150058de608b48024bd9a6562f9424a8bd8a67f017402f9224a67b2c5480f8afea2fb3df48be82eca6773d7419853399522125453f503585ee40d490247b398be0bdc3d9533789de0c4c99ac4ff1f720512997d32f17ba124c5e35333861e09fa998ca05054a284a997c499092a2f02996cc390f054cae247848717b94ca652e9327891e2962992ca6d092a29ca7e2c8851e7a06f410e83231f894b5615c859125a94c8e94190d1203d49ee322927aa643356c98fcf7324a13d4618a8f511fc14a8e27092a2a63b0c541898a8e8f6f023c2df87b6a637407c5c1518d89c240443884d8186063dc47a18c59231a020c6c047898c721e2298ccf830dfd4c5e08d818d05314c562a2854d0dbd4b560c581ae8c3f4b5430f4f938a8a3e4a97ec5550cc14b9697e92e5170d4bf631a92fca6270adc0c187fd0ee94c460318fbaa5974b2c5c351f3857a47ca987c6071d8520b6187882ca61b13f4399530b8b961934387530989fa44ea0b3c2bb02ce06a2983c62304710a0618c8280a60b138422a434986923bea94cc11725314c0e32b90cea09f04348275301a366050a97fc6290f1108161918204a5fb18cc5c052f1844a1e227b6c2f125e23db297dcafd05422c2297cc2f70dfd4bde344843308f518862be8620a5eb0c641908bbaa5e706d417c874ca3c70c8c0c1832109f633348f182948df73d0c37d823f8f6a1d3411f81d2a333466460a85bf15dd46662dd91988b3f0c242cf52f182ea45b230fc61f212145b6112830f24d645b413f52ef8612190c38852ed9e7e49aa8a8c30905d920b6150882c9edb0a9c19787eb0eb23db48a886c68f130bec3c49282a5d720642e787210d3a419c808407f80fe0f12974c68f21254b9e1508328a5cb18e460e4d818b5e07aa18bc3171b014b8e3509092a5c33e1c3f452df8c4a10d411c52b5a56a2d9495b8b56a56b4b7c95b92b4a5bf2fac1518b96a5bb08d414a424f844a093a96dd01f18454b6610d818306463e3a92fc31524bd10de21b8626a5af1bd411b82eca5ab14a400f8238a5a73cf44428fc4a5a3166c1d252cf85ea0cba95dc2f51eee3d7495d529f8c9e20627afcf5f196a039494f4f6d844a0a847b652cd9ee24a0a965c2a117714b2617e8feca58f4a0c7c4834ca58b3dcc9414f4f8606222444887971e9d4b0e34b86e49d9b17ec76640bd89c202f2960c5e50bd22d2a3c4c0ef0f1102760b1809d03d54afe1198296a57b158487952bb862a4ae6153832ca0d719c483552b785420a945c24f2386723c8a95ac2a7176d4ace2c586c6a563072c3c152af872215b443d520389c6480a956c4f518494aae32786e0a0d70c6c151822509f633a470a912d111602840d987d120d6083a901c5c90c9a1c32822c325240518de27187130e22170c2e490448c5f18bc31b850ea55315cc29652a7a5062b72952c2d1052d4a8e327870c99eb3ccc5a547b7a24a1edc67a41d1847a0742105c1830eea084c170820a9e47016c79183c8a543166c0d7529ba5361dd294fc6291e9146e60a081032286333439091b8a53b1e546f2529b85c233323cbc3030f2d4a661198ccca52f0c4465b5295886210bc11c529381421dd2948c66b20d5413e18d8679209e32fa947c0e701d61d4a946c18d041d0a26144820ea51708cc17647a98c8a3802102cf3d110a1ea41708fc4840308141648200a513152c0f552878b5e0fda8b7d265097e405a891d12310ed20b68b7882c8ca7194c3229090a50b151c333528385f6135c077813aa24313740779120a2071fa49354f87860613747b88f431f0d3f161908fc4a03f0c6480f4f8798b23e1c37f482989ba20a488152818ae21aba93fc78b24fb1f2412647979ee23d0c7af824719690a0608684f505021e5c0a14f6d86523db4127524585ee491419447898f12094293dc6530a591c0604184dd06061c0462c5279868a0cfc22a4039807600e41305277862a40b293ac2f303a542462f89090a3cf059c8f3527389f60c840a15271860e1974270871499430c84650519586424652937c4df07f612fc22e526d8bca27d2935c30f065149a62a5854704cd375e1968f2f1bad499e216926586a63ed2931c54d0ba5498689d872f09fa15fc355525f9ea21c72105c721041549760a9815104211c6e79b871aa4b715442e9420b84160a5292cc42d09be0d4c22a46b38d6609fa918c51b0ba509e644292310dd60c6479e8885232a09e405087830366085292bc2e1042909e618d84fb19d209e40a14c5b860e194462d4fdb89be3f6a92ac5850c2145460ab9150a4a73cbc928c2f3065d269e4d389ab00411ea627d83211e7a22143d4512b864a44aa927c2610aaa0992926c1b50f813d3627b8f4c83ab1edc0ea524b8aa23e4a920d2410dfd47b607c91ec8e9f0c54197417782f205dc3a74e99863e3a62924c1b503a1491e3488296a48b3d7465a43f389be0fca921c58b0c214906252871ca47f))))) (q (q (q (ReplayFast.packedGroup 6 0x33da65cc6f70dea053c19f85570a5932a62af8561198d31ee6968d1f07123112636c80f0f22356a635c41f0b763192320c4450a7e1902628c5610b192366365905c85130b8414447d58bce3b8a3e9c31309de4032284c0af2499141e18085bd18c9127e379915a88eb13bc268933488e71fa4228cf711e8639a465a444f854a49aa1e6c4ad1e7106063678181079a0f8e1f1844f1b990f36367838103020f34228839d1f7a3662228ce91033a3ad21e6c6b10d9e1b2c05d818107020f347818eb503460f8c6e08e6b1de600a4658840304e239121e6c6cf07020e741c283cd196237321e6c6cf073a11441e681a31b59114636786cb073a37721e6c6b10d9e02ec222839d079a09142838d86879b1b3c6c841818d9e06041e68451093e0e8c8608d9888a33a5c860849e879b0604367849f03021b3c1e68d45074631421e6c6cf0d9606041e687d508e60e0465888d90176165c2b886b108ea0e8c039814f087a212c21d8507048e389c83b833f08a111d61e686cf0d9606043ea8473070232c446c833f0176165c2b886b11b22053c21e884b0876141c1238d7f20ee1146344847508a214b2283c27105521f4c28485fd0a0d1f5678b83a31bb911ce05d86cf03020e0465888d904e2165c35882450a8211cc86c843b055214263ea87d310ba17f428448d99c8e0e8c6c34451877e1142239c02308050f360c086cf1a920e8c62a4181867e0e042cb85710d9e43c423990dd18d60f3416f82d70dea0ba437b8c7b030214b49a98d6d029e05441f381ef197a336410c8d69039e07f446c43cd98d611cc1c08cb101761b2c36786b1079a35c465490c119ae31441388025080634040d18cb8879b0e042398cf108e60e042b883cc98d711cc87886cf18d643046f54c6ba1e21b3c05d838108e632c46f08c6b0d9637ec63686b104e233c401180430806379a678c7a70b2e1b2c2b890d906c20f941ef84511d191e9e23a8edc8edf43bc85f44739a2a1b3c8788df30f4e36cc36786cb19e202ec026802500d600943b28fd1217e11cc0d1876e9be70e446fb4db387223a4a68ac6cf019636b23d3c19d0f4d33c66ee83911e1d1e9e6d6876f87223b0224fc49f07220e8c784449f9ba60e2c6e644739b220e4473740d781ae3c241ca8ef2889f0e7477943e3870a0e446e040d786ce0e2c84340bb81760e0476a86d30d961b3c772859701ae01040218e231cca36cc1f583910f4a3b5c14d8cb11c5e390a06bcdb307460e4476d8ed721ee33c486e8df31dbe382c012804900d61d947e8815d089d02ee36986cf1b661b3c3698ed50176390c1f18ed70d963b942cb86b10b36035c24f847310490f8e36786d31daa02ec72190b321d20f1c025859707c63b6c87b8cf121ba37cc76f8e0b004a01dc03687650ede02440e7844f9cca068c75343e38d9e15c436586d30b2e3b5405d83ab216643a42088ee121b2345468b844f07c64ea4228444f9daa165c1d586cf0d961b4c05d90b321b215c48748ee1089e137c68a8d170f4e0f849d4c47520ed1e9e2cb857107f23b743d383bf0d12027a770d0b321b2137c746cf4920ed035e21d844921b2010471140bb9daa1b4c36780bb1dae0eac65840bb8d9e1b4c06b80bb1d19035e36986cf033a3a9a05dced50da61b3c06b87650ec63f442fe90271dc237cc8788edb0802382c05d8ea69dc31b4c3678ea70d9e1b4c81e84611c9a0f2413681f3059a382c2038ee1205e068c76f815d1cc9035e02793a91db643c406b53a9809e100470580b901af035c6f94ed58da61b3c76a8ea6893f119c24f4ed58d9e1b4c76a86cb1dca36cc08787fb0ed600ac9d4819d212e3a3281ec56d20794ea636986cf27523b52843cefb070a3c22284c6410a12421a42fc85f02bd4ec62b2883c9da73b4c1ce8dae89ab135431e9034a39b0bdc8e653afa36e3caa9d6cf71275720cc7965139862a13cc89c874ea7530e746d952c5a58a0ca29d3cd9d070a367a6c5cd8b070a36329d2c4bf0962115263fc4ed18fd4e8e26f8454a743032c06283f69f3b00dc85f8f9d06a14a1e4198f711e8631648c98083250d433e11682b1219d440617b85bd220249429cfc65126dd4e76193872ea73715cc83b4f5185e20a9c7a853998b8643229cbc5c90cb21c529cac2f12571414637581b520a239c29c9c0af0f814e4617d813aa71f0b048d051eb81fa47aa3bcc04f0ef14d9e0149184a6170bd49b3529986124c2a8f6c2b5253140fe15d91ec886f071481f43eb80660faa11bc237086d497617380610b5e0b540f64d218642348203ed25d00f9441e17b9106a25b0c6c8964f95860a3e52632c4d118c94e3618d8afea15f0bd485752d7825e4b5a908c54724214e2e34b847aa7130bfc09e50db823e436a9b3c2ff26cd4e1e9c2898b090e26128fcc2bf23f14e16246849313714e0e6ad8aaca15f42bc09e443581e610d29c0c4ed09de13a4544537f95fe2c748378b14a6fb20cc27f532ba65613fa9bdc5810a594de65ef848717cd4dde52c848714ad4dd617a900ca6e712fc2588458a6e30bfc09d536f860e1c5263fcc7f09fd446e276911aa6db0b641678262a6d713b418a900ca6d340241985065829e41929b3c303158d3f4e2188fd2a6cb0bd409e506582a607a23a7c2f70e9d10d621a9064a6c7047c91253618a8e152c131535f8a9243625f2c6710cf2) (ReplayFast.packedGroup 6 0x10f421183b688df333c2988874879300940138c56855307dc2c281af004630d465c838f2176313c2bb82a883ef32e42c281af03ee31041bcc5790553081c62541f7804616140d78cb903f607dc6638d31009a14c43008d330aee0aa469c41f79972155c19f86f7098a0bac25d84b3029e18842bc81f71ad6180404441f7997215e40fb8d5919a214c402682a9874e0a2a0fbc557068e180430284cd1a82252c87b87af18ce0a6c0128133874e425a011c0231a0a32e40998d070ae615e40d782a91a1104ce09981f71a1104ce0118d05197230f4661804d0b0a0e4c0d785590de607ec68686011a1e15dc68986b9214e21142fe813302fd008e0118d0703ee34243bc8c3c83ef068c66f40238dee1bd40a78341004634242a592a88047330c0a78003187a01340118d13068216140d781f70af20aa6687860103f634320fbc5350ad630f419b804d02921bdc37a86f3029e14b42a8855502d2343468882a90c2a211c422883f0bfa16840bf8d0f03e617da011c3410dee131437a82eb097612cc3798cb108f215f431083810d5e1a94297859704da1ac40678d0880070b7c172829308de068c0018c3d1986342464b804d0ac207dc6898379079234142ad85350dea1bcc2c686b103f63e140118d0c8ab7212414d8134879330f40d18d0906f2158437b84c505d612ec259814f067e155c3108d070792186442243c98976053c19f84b30dee131417585570c42341c61e81a31a120de42b086f50de2216c68883c902c2077497e8d0d0d62429a1e4c4bb029e0cfc25986f7098a0bac2ab86211a0e1ab4641802721350de61cf83931a0a341c2be8cb883ef000c61e8cc3009a325c23781a31a1242343d785fd053621140fb83a707de344435690a119050aa637a86f10a6a0e7c2c683ef0d624bf468841f788de068c0018d09187a077468683a70cd635c415480238c02343a001c46f0346000c01181f719963274026856b12961ebc14d855b1a3e00ac038838118f60f2411d8379044245340b98d510a221adc230907686f3002c01f8c8706f241d22b1c73b1aa9156e0d18ccb0442352c11d83c98d7a1f6a0fbc46f00060f240fd8fd703ee008a266ccc9198a331c6448cce8793000c23780230d7615740fd81f7199e32446688531099a1634422902700b20f22266c39307930aa466341fb8dee1bc40fd41f7809a07dc33b42a98dee1bcc28040238346311461a8c330d76008c1038c4b0af231041c7884c840f1bdc3788601189207ee0ee925a804742342fe88450dee1bd4379814f197230fc2668c41068214b42a88c490c0217d4625400388de068c17282df05261bd437980030046311461a8c33189e15847f8857d0bfa32e43538845187e1ac480e402386821bdc26282eb097612cc0a780231996324466a804b0afa188465c8555198a334c0fd81348047008c2be8d53194e3fc40fbc7af05360e9c03a4135873e081a011c04d06821bdc37a86f3029e32e4296852f0aaa008c154813503ee1aba09acca71ade1b0409a41f78ac2013437a84bb0de6130423f86a70d6204d42c68c99194a07dc42342a98046347c0ef8d5083f71d940fbc813021d008e1d3839d1a3d000e23781a305ca0b7c1498023197235142b186f50de607ec0018c45186a313c61f82710d4e14d435880ce800707ec00181f683f71bd43798c9d194e326c64c8ca90d5e1a9c23086b106e2428c266400384e2000c4208ff11a59000e37a86f30f5a1ebc839829b000601c4230802b0d5e349a0fbc6f50de6332c6638cd5198a1a9c29a802b0d6221d2011c46f034615640118ccb186a324466383930f8a0e4c03a402388de068c01185771aa6313c6538d3907263fc43ec87ae804715642b1846f03460b9416f82930de6160c01182711936328c0fb86a903f621142fe85e9079107de25d84c108f9008e25d84c108fa156487985fd108a1eb43eb851103461bdc37886f30d521ac436481f703e6086c2e980230ab6311462586011891008e2ac8023188a429c62440238a22156443d802305511b262ac8d2d10e23eb469e86c91a6921c61d38c4083ef1bcc354855921e617f442287af05361eb43eb9073034607dc0fd455b87260aa463d823b1a95008e11d802302e507ee6198c9d07263eb465586c9194907de0fb83810ab507de37986a90d621bc443881f71896353c1c9800305562e9489c8ba683ef1bcc0fe81f703f63d342338bb490e3119c583446f85ca0b7c14984bb0982053c0d7854b1a2a25342c8856f0ae612142378c4f1a26335465388711a7111be16f82e50526337c67382e905be084437989531922334413a846f161a179c5da495392a63252586cb0b160e19bc586495384e611bc35e8bb2929b053c17282df052606bc2a58d150dee1bd465c8d490a5924fe4a9893f0cde25326b8ccc3192e341c4268d129a930d0417282df052635146a4859b1b0e30f46618c971a0e35c46824d87897613041a084851b0e32446638cd508ca09d449f4d878682351425d84c1090a361c65390bb1935361e1a086f304e2254c49f894d0cde313c69c8d271ae300ac84d4d49897613041a0848505ca0b7c14986f3126e262c4cd86791a2633541388ca69a8b351461f83911a3135161c2839d1881345637b86f509761bcc2b890e50d5d340668b86bb1aed33c62be84790d5d335e3028ce70af2)) (q (ReplayFast.packedGroup 6 0x40cb819519bd000e00081950ef2338a000c001034233040018001034230ea01ac6f50de648fa011c3870069000e011805d0bfa21140018001034203641c98ce300de04ca06cc023000601742fe88450f5e0a6c00081a101b204ce42d8cfa81b3155c37a86f104b2199c97e84530dae05f2001c05d0bfa21143d7829b0f56204c01180010342000c09980d882fb0ff4647413382fa32e2001c00301b30364671810f19f5036637a86f104b2155433392fd08761b5c6958535073e120a001c41100060364099400381b215840bf80030752339a0bfcc89188e34d41c081e28007155c17482d70966130421e83e908b207b4001417d99ae33aa02ec023074e0172099c5310a6635746a18c891a6901be015806e80bb00040d0802300ba15840268ce3005614d40378cfb0ab6078a037c5350dea1bc412c85550cce4bf421d86b1069e3e5c628405d804600040d281a10dee131437a82eb097612cc378814f067e155c037805d0c4233fc1f78cfb04b24bf436b8d0280bb01bc65c85ff03e61bd43788ce710b633ec12c92fd0d9a01742c140d98aae1bd437882590cce114c1fe8c8080df32e4422902700de33dc2bc857719ce0a3c67f406f9aca31cc424829b009a01bc01280b918c1017637985fa804700040d281a119dd000e12b8d4a8003000c011800101b204cc0d78ccb02fe1ac402e8d5303f6010c0ed81dd02fa321a0edcd5312961ebc14d81db18c60094103843d0de61b8c0f886e4840f0e0484b41fb80ba347c0158d5312961ebc14d804d073a01c20eec6ad0dc505f642c87db1aa208ec8a6405d83ba347c65c85771a9e12ec0be814f09661bdc26282eb067e188469686930d2a07ec2038c7700ba036c09141fb880e31dc643802706c64aba0eec17d068e00ac14581fb212e1d9440981dd1a9a14ec10382ad0d5a321a0eec6f70de207742ec86ad078e0d2c64341fb868e0a2c11381fb1a990a2e1c08cb118f5089e6a8853f02fa0b5c1728207234a16bc6a88347098a12cc2608173007e00ec643845d18c60fec123844b07aa2dda103c02b009a076c63183d520f640a20bec04d0dea1bcc28885571a3e00ac0be8d2d18f615b410390f304da1abc230852282fb347c02686f70dea1bcc658847907021abc136820721e605f42b381f30bee353a103c02b20f907de37a86f30d4a1a9c230826d026905fe00081330de21bcc2b1413381b2008c25d82df05ca13040a781a30a96030c09985910ae2164c14a81f708f61bcc0bf8207044e2e9c5cf866f1aed089e37982a517962f946bb42078de62e8c6068bff0cf235da0fccb51171e2d741518bc683ef053c2a580c30722339a0bfc6f10de61ce2099c14f0a96030c0d180d90046000c37b86f5197214b40998d190056351437a86f303ee05fc3678d3c83ef331c69c894b0f5e079614d9096826712ec16f86f305ca1304099838903ca0a5467f81f70b36266c49b867908f6262a0fbc6f303ee07e435e89fc83f312ec26086790ce211ec4ec41f785ca0b7c14a84bb0de6130423d893e83cb04cc1c484b30982079436786cb0b3611544c284451ae9079637a86f302ff1a9408f86a6826b39e481e41338dea1bcc662856d0266349c09a86a50d4e11841368d451c9a426407f41358d9e34aa099ccc512961ebc402828e81b3000462281a31875030e37b86f506824aa2000c023000616140d781e5026630d461f85350186310406c800100a630bc7fc8c4f0d7609cc09a8c510702081c1138c4a826b313c29a85610dea1bc442388451026076409a84610d0218541cd8477189a0d3c6188555079104d603283791f6503660618c410ac21bd437980d9108a17f433b90f3189e09b467840c381b214d41c3805b0516313c2b086f3108a17f4813817f21e60dc40f9826d08c24294625840707fe30bc0618c42826707942c281af00460d940998135005614d443a41358726157c66281351a4e07dc1c9804f0abe1bcc42285fd204e05fc879837103e609b423090a51a4a101c1ff8c750182347209ac94b206207e2099c36503ca16140d780230006053c0998cc5009a04d44a585fd108a0e9c0fcc56103ef429c0fd8d22826b346437a86f31a4e07dc23c857d196214bc357838104da033a099c3650046000c29a839f02660aa409a8813108e16346288ca91ff2335209ac36502660e7c29a81350536212462881f8826b0d94099813503f10aa61cf85350aba16344238845102617f44a581f9821e334a099c39f0a6a04cc2ae81f8826715541cf85350dee131437a82eb097612cc0a78133068214b431085590b1a212414d82a8879310ec12f866682670e7c29a802b198e3144424829b02650d9636280228553335409ac04d026907de37b84c505d612ec2598d271a320d0431041e580461b140118585035e07dc154836503ca0f24298853303f635721e4c02510e90d961e4845306c907962c281af08de32e437885310a6631a46ae81db07e20792237c0230b0a06bc0fb82a9079211bc1c98cb318a111be1c9846f004a31740ed86ad19a632cc42d446f88de21d40ee85330d5a334a1e4c3c918fa1b1401381fb08dd0f2636283931972156437983c9099a0e4c0138c85217632342bb83ff19150f2665c85590c3203241e4461987261bcc266c87510f614c42f481f30bf607ec6ac436586ce155c021858506ca) (q (ReplayFast.packedGroup 6 0x42747788eef0882112c1f88393079617441ff8eea8897149428f8341067e0de493685f51dd9110630a839d07220d0419f848d09261adc74781991cce00a42a090bf048a481a215c33f068207ec20183810a2e147c2ce86db07c5100e1c883a7073a3ba21fec4fd09910ec61c2838f1b710e4e32783fc83f70e4c0fd833f06820e0428f838507360ec46e243ff935616ec4f7439383f6149428b8341072611841c2848d07e20f2c1fe89ab0ba227bc2dd8dc687fb0cfc1a29304872707ec292851706820cfc1a2838507fa0fc41e5845509c217441c98dc687fb145c28f8381068207ec1c2839b1b8a16746e4833f068a0ff422a84ad030211ea1fec5170a3e0e041a081fb070a0e6c6e2859d088a0b0486d8daf1276258c3588341070a0e6c6e2833f054206046e5861504e607c46cb81991b150fc69c289d5091227021d8d09d07c50e4e4d185bb13bd07ee19f81fb1b390de627e837883f7032c0fd437f87363712166c4ef06324caa154c341068a4e2a103c20701aa07ee0fd8341067e0aa46da838b1b6d0aa61ca83851b8507ee1ce81fa840f0c0c19f8207059a2704464896f06260aa48e5434b869648b21a7c2b126c50b3606a8381084a0b344198f43232616bc10380c701aa1be41a1833f07f6137c256838106820cfc24c938707c627141bc873e859b104406a84dd09fe126424684e709de13b419a88ce844f052c0a6874c840f03542498259258e24940638207044d0ab626e8d612325089e008801f003a00644d386f90a4a147c28b8529067e16ec2e88df506ca023c476420781960304063841101aa1be4292851f0a2e0d04294833f040e23b42e985bd105636ec7758e0d10fe0e4c20388530c11081e28f8525082203541a0833f0e8e05841b289090bf236042d785e91dda214430483931b79035606a82cd040e09644e04207859a089c4fa80d5069e081c00f80190022007415684df134e0ec4428837f0b0a16ec2f2860886670d0c19f84df08460fd2113c333059a0d0419f834505521e5415684ad044e275423d91750d42040c4a388c90632050a156c33f068a0ab21b2c22102c207aa113c33f05522144166834f040e007c00c8011003a089c21189a70b7649541bf4227859a0ccc21d834f0606137437c86e90a4a145c1a08365044e0ef42e88fed0b7621dc78384630fc10de61a0834521550cce16684f911910b361a784dd06660de41668207067e20cc7b88f4318b2464c04185af07df108c1fb437981aa0de441983b19ee23d0c62c83d523250de61a784dd06650cd61a08345118242ac46b42cd869e13741fe80d5067e20cc166846e81ab03541a7820709ba0cfc19a82a910660ccc1bc433587de0ec41a7833513810fbe06a8423040d0f2e26f927887930d0419f859b07690ec61a784dd079213ac27f883306db3dc47a1922d089232d219ac44b133903561f8834f040e0d0419f83451df63b9c06a83b10d9e3be423289d508f613f44fa92350bca3bda06ac34f067e137419a80d509d64a1c27f4335869e137419f83ee81ab0d041a7833f1dce346c68e84dd0df21ba419a84e51ed6139c27f883110663dc47a1922d18b232d48c9802d0a720ffc04385b507961f8406a861708c611043e1842b112620541b6875287ff32d4916844913390fc61a784dd0792114c1a783c907e2020c20183ff067e0c0c26e84eb09fe20cc7a191931c9216bc1fb846f855226721ffc4dd067e26bc1ff83f688070d3c22583c887e30d3c1e48207080611bc041842308960d3c1f8446f869e0f2426e845398b23dc41f4444b860613746358fed0b7612a46b04403869e13741ffc5af23262204406833287e30fc426e86f9067e13941fe82a910650ff627f84ef11690fc61a1833f07f626bc1f880e5223248b44ce8791110632d4314927887e30cfc1a2849508ae26721f7c2a907d320cc19943c9869e081c1a0833f07660de618184dd003e0064008801d0846438c4d3434f869e081a1b2c9c1044e26aa1b1c9b9091e27121a7c41104ad0aa67b88f4320b648b212bc33f06820eca103c98f09ba095c10384ff09de22c2103c2071065095e4c78341068a10441a788890f2a104c4c182270552095c4c284ad092a11ec4c9868f116234844cd434f88220c0c19f8f711e8631648c98083241616bc1fb8982855b0ab422a434b9f12464a166cf711e8648b42258cb4855b447422b42a986860cfc8ae83f50b5e0a2e04191dc84b3111422391bc844f0d0c19f8345044d095e1a1833f068a4e1c113c4df08aa0fcc1fa86290b5e1c02103cf431ee20cfc65a922d0c520394224845b130907ee1a0833f07460e4477341f18a8200dc42f864083c7012c82541dd885a48e479c41db8cba433a0d2c3010b7a134437f41a18d82100a0bfc467195505f668b86c51aa904ce181917e81b3013c85040b78dea1bcc2bf82850d4d01be378805d8de61cfa001c1491e450006001805d000206540cc814f0b0201642a88cef19e61bdc37986010bea33da02ec001032a339a02cc6f70dea0d049bd40038002065461d8001032a06646778001032a1bdc37a855f0726000c19f85572072017402c86c5214e01bc37b86f119e602dc675406f8c0a33da02cc001000632e42bf818b030e1bdc37a8557067e40e41c9855f032a211481380ff08c233fc67b8059080e32541668c7280bb) (ReplayFast.packedGroup 6 0xd46bb84bb05be0b9426080711a56027c655847f08d20df466c829d04f62e7c1ce8c54813f01c401a8d77013e42f46aa409f9a5601642ae86b908ee049c647407180e215cc6aa809f006a01c42c0857319b2030c62a4071806a01c405d805918aa030c66c819b1a05030e0008cbd1aee355429b90250052079442440bb80e2355404fc3a718a901c637b86f50a92027c7e4403580b20a7c01a8d5501760ad4103403598aa32c46558059000232f4014804b074e01c43b185fd01861ac405b803519b209b495e40c3996232ac0008cbd00520e9c02580710536212429b8c511f7a336202cc001197a01646aa81a102fa31540618fbd0eaa34f2061c059000206b202cc1a102fa345c0008cbd18aa0b5c17281e31aee030c6ba82630dc2091430a8b73124e1f6c0f8839119b234ac69e854900b1030e00881e31aee31540008cbd00521bdc37a8547048614b406185751a7a363c66c424383c635dc62a8d17034205f40008cbd02a2336413987db126a090c1ce8c8f21d634aa0f1c0110342345c0008cbd0dee1bd416b82e50ae2081c2cb86cb030214b46ba8263048a245a0becd170d6205f410386bd1aed068619a817d18aa0cd46aa825702a2098469e8059000232f468b802904da06846ba85531a560e7c1be846105be1bc437982e5023e32ac14b81e30d2e1d9c6068c0b0fae208c15584a109a24d6a19ac25702a2098469e80591a2e000465e8c550052151c2a48d751a5642fc3d287f9021d098612b82611aaa0674681426186ce095c0008cbd18aa1bd425d82df0de60b942608261052e1d54358888684c3000465e8c5504ae0a44680875484af09b40008cbd18aa0b7c1728cd9052a0a4c6588d3d1c9a1ebc14d9366840f1bd4379921683f715dc37a86f31f0a1abc2308371071e06046aa403980220c8c0de822d0e1246fc098925d0072008499f928c83bb0b84169826081ab004404a934e803300442a880448023004419f833506820d1400c88cf091e125446088bb09fa11f406a812509110066008833f066a07ec1b184ef0032134c10381dd01ca3cac7b888330a7213fa0eec011067e0cd4262848903b907ee00884ef067e00641a08345079213f423e81031e523cf43f3883103f6095c208853509fd07ee0fd8011067e0cd400c899307b624da352ce991e6e379229ac4d300210cfe29a87e700320ccc19f4535803214d419fc0190022134c17a86a511ae004400c8341067e0ecc20887d28d4b266c00c88d70022176620b837887ff03949d74333862a4b3a154c7f107b5006600885d913020cd44bb801909fa123c4b44019866617644c086f300320aa41ff8f6a8667095c19945d9915a1c5c3528831110a176489846a5915a13ec2ff80108cef1d0441746418e82167a310c1bd043a085230cc4e10e85185e10e90828bff134c2fbc41b09fd17662f289808b6b13f479c458389a634fa2b1c4ed1ce114a618f87d48a2f039409d44c58a2e14a419f84c486c70d8c24a848713b1158617f831f20a1156e9698fa28ab30c6c77140bfa63244c2017c0bf017200ba2abc31324a115560728083027114fe17f87b68a77134c796453988360042299c103059911be18992ce88a70bdc7f6444b85420bc4976901e87270adc8a1437989a614ca19ac4530726134c1bc83351372258c17a84e908de20ec3f8832f062622ea19ac4530726134c2258379090e25a429c8f7110660cd42374539867e4a0c795891d0892111c3288f0288a7081c229444b840e07ec39b844a8a670bd43e945258e6e167a266c2b90999147e4058834881b4d1441943c989fa0d041a283c887b70a9419843c9823e1f3a1a1c5dd08190cce0fd895681ab081c469401f882a0f6a00ec2a70661004629989e712de081c4f782f501aa149428f8517003e00640088529003a0d0c3f483331ee223b409d83c909b6269a1a1c32f06262322199c96f05ea03541a1833f0fd21fb47b88853027604dc6ad84cb09ae020c4d589c107f60fd419985af0822490c4c745338a6625bc17a80d5067e0d144648313065e1fa47b8813b09b6135c4d58fb5138114ce4b7820713de0bd406a85330ca20c1c07e89c109ae04ec3c38f710fd214d44fa8669233914d644292768a67007c008833f068a040432793048a63050c86892828a47138c62d44e58ca20c1c13244cd845a0c9492344b38c661332140c225054619d414043c986860cfc2e7809b1f3503560fd83c901aa27ba1e4c1fb131e03943788489138203bc25983c913cd133617b9104898b116c2448660896712cc464892503f6263c1a08019067e25bc17a831307660ed4096841108460ffc2c28103135613e40a187950f323cf47b888530fce356c793844f11e22424384894689670aec4924489867e0d14241c4e108ad11e615e816104cd11be9c38341067e13fc20883b2866b139c27684ef09d20cd20eec97b03ba272c24a89f908a707ec225c3c9132d077619f81dd13f2110632b8f5683bb0d0419f848f13be03f40ee811f0206234c4a882f51e523cfc227442b877a4592154c96f040e25ec271895b083e13844b184cb095a0d041a28495090e25dc4b4847d055222b408182cd12650ffe06580c7005d0fc67c18c5e87973ae472981cf1bdd082e192820a83f70cfc1a081fb08060e04292851f0a2e0e441ce859d0d6210ac76983e30302)))) (q (q (ReplayFast.packedGroup 6 0xec2144c2d9051123a608f92e29177166445d46cd89c21b320edc30703b5236e271939691b3151c46c424585b6091246bc5c720cd234e0008cae919f0a947b6423f85f208fa0bbc14902ed232e37891ee91930b6487c41e58646079230fc1550c3d0aae155859e91830a848b648bd864e4982416c2f11059090e159824291770aec7aa48b78a8a484245ac2bf260522c615c92c285d30aec8f3424585d20912456c7212125227e27e8ff70a6a147a44bc4fd0a3e1cc2449c7370179221e8d6883090f70c242e78f1290f31bc48a84875864e0bb2438c0b903cd1d1e17a874690bf13e48e1485b844a413a42cc4db215d213617a936a90930bd49d748478e261c5436a8740908b04ac22b484189de3d0240acf71106633f2402c2a526d233f23e0c4d109890b166f280af1e7a1f9c19782c50f811fe620d83788fb70bd426d813a8fb3107c1bc445f8572117a3ebc2f506261f56239832e8f9f46cc79447c585ea46d23e1c31122011ede18991008ba706d42f48879105514ae15785d2879b0a8413bc2f720be1bf20e5d1b50285005e2689204801f4d1c007877111e60ad44b982f3053e252418787c2801f003c9a385190a561ac400b82bb0cc1005e9a382b5002e072c9a382bb04ee0a7c1e687d511890f3635389d1079a250a353c2f50f890f36140848f1241005e358800f268e148428c8151002e14ac0a782b5057604a4095866509c210b422b91830a4214ac79c86a70901072e358800f268e148428c8151002e14ac0a788a9056a0aec094812b125e244c33281ab050213844b2842d08ae072c3db84fd07991ede49786b10a4214ac914897c83971ac429085190b3a14840a8852b029e46043a092230901003e0078771268e0a7c15a82bb025204ac3db827703961f0e46587c513c5072e13b81cb04ee1edc3e7889f1242244427791c3021a1f0c24a89188f9f09dc3e78943065a1fa47b89283091e1f0c49c47cf844a1f3c4628789116e138422c842d0fab123c45e47cf844a0a043c487c3137a1f1627784d3065a42bc3f387ef01063cf4406814509fe028420880cc8f87138422c842d13a223a4676899f1e4212644c3427786260c3c45141cb8f6e0cb43f48f430396236c7bb88f483970cb43f48f71039627ac494848f19da4a0c4ed89b12412271a0e5c6e9065a1fa47a18f7102a2053c0998c591eee072c0e789110e9a392c13b8e2c801f1dc49a38973001e22a21e6d1831e71003e14f8151001e053c15a82bb025204ac49781ab12260894140878912ca257c216845b219a116487483cc8f6f0bc417988da8f5f13b438e46a789fa1a9a139c7e724a109c63d7827104e638d2138c27b04e239fa3d7cea504e238fa3d2c3010b7a1084632477d9c06381c13d8dfc8ef348bc13146038e3a180c27f477185824d1a3aac2a106611d1e1508d8122051cee11291208e730adc2cd86e28e03040c939445f823e117a366c64f1e911b2627e92e88d7713d48e046af8e823e92356c2070ef91aa634e84888d2b0a849784653882a3c7231bc1630351181632e90708c0315cc7d745d383063f922c6c12f026200840179166808b0854022820e8af70ec46da455d821a0a8c33a83191eb514e6220884b23f114de11682b104c9103e188932086d30da42074535838a4e62296c5470f95147e34e8699019d131617b918a803306f4310821d041e3dec00c81e689773dc47a18f5e893f147c1eb448989fa1cb223bcf711e8648b47b486fc888700a4026877121e5075e0eb81e105d909c613a82711d1109ce71f82731c610fb620a887287931c4425684b50e623df40fb439f86124bbc94c8fa50b8a033a07fc5771f4a168c07f43638b4615e406740498092430a1a2c3f71a9601ca1a0c2f726990026916800918b10cfe08b811b01a900460089356866b00448ef42e5802245f216fc01123190b5e008927a85570044975429b802218da143c01121210a16008865284c3004424f425780224052122c0112351090e00891fc840f004484441fb802243f203ec01100f907de00883ec808b004402241f18022225a0f2c0111e31078e0088694834300447db419b802245620bfc011221d05f60089046826b004481c41278022404207fc0112005033e008852c8043004401040c386724ec205dcf9f001643a205bc4fd0d1e1cb204fc4ed10ee2204442880d0e3a181427f40718fe20a84935406f809e0e447f9403580de00d202cd2f30fd100d601a8d5500b2069c6814035806a34f425d86f309820e3c04f8d6d00e235dc23d84650bca300a038c0351a7a0e3c02c86f3017602dc66c81f70a2201c4354826d050e05fc09a4071806a34f404f8d6d071e000465e8461207a01c40148c5481770e3c2af8001197a14dc35886cd0b1a35d442388451fa2409c1f5902b191e049c655409f806a34f41c7855f00b21bd425d86f30982027c66c857b0176221c14286cd0d5e31546ba846101fe428c42d40bb80221bd437b80351a7a027c66c90390af605441c7858500b20a7c25d86f1098235dc23d84650d7230045ff86dd0caa18a493d855316de2fec6958443088e39f411282b7173d027e1c78001197a14dc02d809f1aee409485190b4813f016c0008cbd071e157c29b857703ee1ac462880cf108a09b481381fa80e3000465e86f70de21ffc7e88839038e18042e98d68806b) (ReplayFast.packedGroup 6 0x31606282f512d9031606281030d42251434789e512da24f4463830f10bd031635089450d1e279434c869d119627b419b833b130e26fc26b8193209a031416f825512460c1c919815312ca23bc38784e305fe16bc4d4808f07ba40cc407425589ae0bec1128639054603bc3af897c818b41344df84d7128a2794062892303df08941518788818b17c448385ab0b461cac46589ed0de60cdc19d830712ca1c3c38984b513520bb420a80c511de0bfc04785bf07b21ee489240c584aa07bc0628e9e8327261c4df84d70d42251434789e5119627b44b682f5127a0c3c0c984b109c626a41ed90af19da1fa404188ef1ee24a0c09d892301ca09a40e085c50b5909a6184869d05be054c2e5816f04d1064e46589ed12da1a3c4f2893d130e26fc35089450d3a064c16f830f07b61fa47b89283124600442e485cb0899064e18788cb13da0f6c3f48f712506248c18381930c521c542e285c3089b23bc67689a88327135c19b833d0fd2064c22680e522ed261e3508945119627b427e896d061e1a3c4f2893d09c210b434c869d118e261c4b2904d05aa0c248b588ef024e0b7c676870d0b9226a24c3c66b0d42251446589ed12da1a3c4f2893d05ea238c3f38f3d061e138427c8de5028a241c05083270c0a444c49188ef118233b40ba89a904320e7c16988da930b172c38a48cb918e232c4b64393864e040c10b89d3021a25143488392930717a418e913493031ad437e497d866e0cf4077844c92f7108c8b7481d9bca241a238c10d203e20742384811883620424b2c72101fd22e64b288b892ef25d424a8960921b106c40889130bba140c486449f866e0cec267841f093e33f21fac35308464e941fa497393ba123c4fb49578f2a407a408cf2d1022255a4b7c63504ed25a6256873092cb1254466496392c6275c24a89b692c7123c24389c292bf22fc24388b892b7259c2438960880b101438e493d853e0a9415389452476248a48dc2a5054e24f40ed891a92af0ce419d84eb0811254e39b897e92a30cb44ba4913863a244a4a6d131080b10148ca494ba45a13747f74949a43a16724a3c15500420d7422b4913815e244a4a1c5dd222521ce17b841510e524fe2f2925e90e717a4439493b9eee0a9c99d4939834e0ee2497c22d056239b242ac35310aa18a489993a50b5e0a2c80b491386720cec27c8fc30289003e10e800e920b0bdc47148fba4e6050c189897e91bb16ec262446f9ee21fa423748cb89ba0cf419d86e909f212ac3f88340918b16ec8c948b7860e194433448a3864e0b44169829d0e42086244fc33b067a1f7244dc323227d225e1818c6490ab137c8de8cb501ca22049098f7487e7137c32793a508aa0fcc21785c3019d21469728b85183618f461345d580b60e1485a90ad0ba9191e2c881611e6a22dc63781c10c8e033a427c3e7268520de18a82f709a20cb435e86c31c1e446a3e0c4ed09de2a023bec31120191dee179936a8c071fbc40687e7110a0c5427684d10c061f023b8c327043a3e3a2b1cd2f0ac51ab64278851110a3d0c920468381823b0a290c4d11e590b1618982c48a3316ec41b424b8496146228fc6150d6a404a28cd20702bd00662a685a5019d003e00780188a17003c48943eb801e225a1cfc00f113d0dde00786ac867f003c19f4363801e0d8a16fc00f0a3d03fe00780fe85af003c1cf4039801e00e206ac00f01a9004600780108557003c16f429b801e0b5a143c00f05550a16007829a8487003c1434207801e0a120fbc00f04850796007820683c7003c46541a1801e07da0cdc00f03c905fe00781e282ab003c0d04153801e066a0a8c00f02fd053e0078854824f003c09340cf801e033a010c00f0041015e02b90c480eb1a0c388405d889200cc3bd400f918a0b040958129001e054c44d85210a3205440a7859d070238847308e8b1c8236b401980572136142c7e78ec0801f226c007805d061201d43a1415391360dda03ac89b0ee1017644d800f02a6055483285af00c201d47be887900b901d644d814f02a6003c0f390650a4214640a8830d118a04a409582c1056a06ac2ce874120861d0c1c087250e0602e403a88a3125d01d644d8151029e1df446e8075120a3b2c72f88fb1b5501d644d8151029e392c6c98e8700ea1e841f549059136053c13d8e2d1b0638f447dc0332151237644d81511c2e387c13d8e10918b226c9a3450b9136003c0e3814f1b5a39842858eb491470ad414f889b11461a9c4a148a9a3d23f8a44dc89b1152087c44d88fb0a12088446e489b843e0bd444d832f0fde2034482889b065e1f9c79e88c5126f0cbc49ac7ef101a14ea462cde51189241629d890492670b7425e8732925316ec099489b86220c4c44d483789b213122e0c301106e170477f49278c6a40d2492c305200924860b29236866b138c38a416d82da0cd248ec0d100a21d1206cc38901b1019e03387848ef703443bd49198ade41b248bc68b046a0a5a1a1c0a10685077e1ce81de922704bc0bf925c922347447944909843a06f43ba48f58b76477209ac323043a1bd437986210dee06f41078f8b0269006619181bd041e06343788309003205fc097928a80330c243788323037a49747f5801891e713f43478737064e1cc2478c2bf09c923a627e88e891db0bdc269841b0fa5230617888c083af00040eb43b18722)) (q (ReplayFast.packedGroup 6 0x13bc19c8143203e040c234894f05721a4414c886b1a6d09a606284ef0c7d078e41985f6832733e44d940ff86760cf406284d309de12ac3f8934c80db001c06284ef0666134c19e833b13fe1ba4181826909561f7c44f80e50f222204419813d196a1bfc27f8083241618a473485af082226d487d89cc800f001c036842d09c20e4c0f184fd093e45cc28287110c9203fc24486a9032503fe07f836308f5141627e82cf05aa1ccc8b583ea893f13f421684e10de21c347d28659059e0b541f591690e65078e0368393105e138400380c509de0ccc496850513f612644cc853701ca46ec4da849f1f4a25fc18482a703c623da24fc0c50b5e127a29bc333105e24b417d80c509a60cf419d813b0f0e3dc43f087e905964ae44bf4505866601b4417892d05f6001c06286cd12fe039418993ae87270e4c003806d0a0a14da349c53b018914de29b80c487270ccc4a98975000e01b428280c50d260e4c4748931044a0a8c20d800700da13844748931063213f421680c509de134c27f82cd106220cc0818f3d0f9a3dc48498145027619ac39287210d321a7405080e504fe11640ba89130cb223f412282188d270ccc4bf450585ea0bec1c9c4e10c0a2452036c0c509de134c03686930a0a0e4a349c333018a254c4bb450590761fc44198f7110623cf406282f506260cb42828f2880db0314277806d018a18fe2698639913e20cc1c9c39309fd0d7e184859f06be4d0c2a9870e80db031427784d3066e0ce41638d291a760e4c27f8d4710660ea47b8884f087a04f46b38cbb039e01b4184859f0e1e154c1af406d818a239c24988de800f0314003895b018a01b429bc4d307261f4a286c6510a6d01b6062800705ea256a003c639018a13bc269833d0676001c286806d01ca04ec3c38f710fc21fa4165832f12e9143617a897480db001c31c80c509de134c19e833b00da020c09e87871ee23cf43f087e90a1901b60038639018a275c246899109de18fc41d806c8c7f001c31c80c513ae12344c884ef09a60cf419d879d0fe201b441887e10a1b0b2c0a18103025a0a7c4a8406d818a134c27f841122de104c4d64007818a13bc19984d3067a0cec00384ab0f3a1fc43c8806d12fe23ec17a8313065a1416795810305df0a7c90a406d8c9e138406284d30e6e224c95182cf05de04ec072845b08b2153c25b87310e66168c0d040078c720314349848d058e0b2c32780c509de0ccc002897f1332001c4da83ff1e41001e19980c5093e16fc2d788f70612401a002c64f08761be42868007000a141439b8d730c7e21843b5806d18a51a4e06287f912cd18e606286b10c72258a29bc3070a6d18e606284ef09a618e44b382f50626246c19690af0fd21fbc04184991ee220344c4813b09fe0394208916f19fa268231cc48f01890cce062833d067645943f48333018a13b4269833d0676459441984ff0f2a22244a688aa8b4b03949c8447183e20a621c9c41b01890dde11a8c2c853b1a4c34480ce818b25b406291fb13e509a619e833b129503164b68269137e03144e9829d0916279214ec8c7062603144e984f504d226fc46589ed0e6e0a744a288b712464a0c3c38f3d028637941c98906853b0a7446589ed0e6e03144e988c704d226fc99189230ca20afc370429d818a274c46384f5067a0ce4335869108e22512134c8cb13da09a44f2896d11260c2447782cf0e6e193c1688fff09c2316c49192a3018a274c46383130896251434886630a12241c1bb824313524c5414f8cec84d3231c46589ed12da09a406289d306260a7412a8944853b232c4f6829d03b6248a14ec8cb13da13842d2862912da09a417d863902060c9418980c513a613d419687e70fd23cf47b88de5028a241c050800f11de356c4d483770306228c38a88db0b8607947ac829d046a090a1bbc4e10e221c3416885c90b8607941bb8e01048518e606289d3062647122d2c96d119627b413485a5128a0c3c06289d304aa231a2d2c8cb13da09a417a80c513a613c446383132386238c23487e70fd63cf43ac8de50d8e241c2c284b1843e45ea1eec35307b3108c1dc4269854e0a9449181db1289095617a91c683c7136c0478313215d031646589ed09fa03140f1873713ca25b449e82f504d23fdc12a4269919627b4134862907ba196432d83d887bb09a41ee88cb13da078c4b682f50e6e279449e824304a90f7631488cb13da192432583d9937e248c26b897d10361e449414269918e09a42ee88cb13da078c4b682f50e6e279449e80c50626238c3f387e91e7a3dc41ec89bf09ae4a0c8578923010611341ee88ef19da26a419a85c9048620721eec8cb13da0f7440e444d8866467a1eec21d1ef649742e5826087b31fb442988cb13da078c39b89e509c21c542d7860d0c16162c4c69259082a26a2134c5dd119627b40f1896d0e6e279449e833906760c1c184892311de231c189855719da1f9c3f489a91f4e3dc494189bf24b2263427c841908110956483886f0fce3cf46f288c683c7031427e8731059e0c9c48381e3118e232c4f6871109c626a420a891283c7078c4df80c509fa1cc44b688c7064e241c4368945119627b43148695124619444f2893d22c1078e06284fd0e620b741678489119627b4379842d09c21c447d284c90cb219241b190d283271bcc3998933059e078c26485a51f49) (q (ReplayFast.packedGroup 6 0x233e18788ce89770c0c25d43c98e6e0f224f1c313238511ce18184728b1b0b742c64039860a00e24efc42117f1277618883131451276e1888315062628b24eccf2f1b09275e2098417177d275618381530e21274e6ad8ac893a316ec97c43c5837e07041e249cd8e6e02da4cac31d1329272e2dd8e7a8fbf0c143ef49c986224942154c2a910751c3e183865b0e1d271e0a88f6e8cab48ac32a80ce8fbf3d0c3ef49c5860631aa3efcfd90fbd264e26789929387134c2b149c1884214a24dec9bd0bf11d26425874903d10d6e26f835b08ad26fe2758f1c937b07048d7448589fa1c8424243fd8de60ff2241c42d090526e62a29288936f13f482249b583ba3dba4d9ce7521d61c5223ed05308f922ce0b088b293633ef44d845d183da26742e849b192a226be2b981ae92a306bc4a881a8935b06bc0d4854b204126ae0b281aa93530a7437049a79d560e746d047e38a9a1f8a25cc4ad09720fea4d1c511201d130626184c08fc71f8c0f549a182c2469c7b7499f86e60ed24cec1ed0aa2079a30ec61d2509130626092df05d9266e43186cf0aea4c442404999a47a4a0a4cbc3a7073636da228c30308a1265605789309327107c294499197c212545f9445188a22222443c8871e5918162708604931f13f42e285cb04c20b7c7fb498d895e3fea4c5c0fd24cd15f62be8571076d0ffe17a83fe92ff1c844bf4989885a11ec0329092930f0c541878a50930b138c008497f91ae0b7a4bed3ad250525e627583bd0826102a4bbd00919f925d67d08f2c92e7090c1cf496d8e8621b24b3d259223a499a4b1c4fd0e6e44aa4b0c5371481257e52b928314611e1623f847b023a1e124adcbe125062daa4a9cbc125062d724a8c54b0b392136419883b0fe221324a7cbe116d64b1c5fa494d86224e524a5c3090c9a2612433c8670bd607040f648758de606f443a494586264e5249ec2a504ed199e28886670dc524d60f681eb007e05f2498c4ef266924b6130807c80ff16a403f492396321254589491d854e29ca48dcb1915fe0a8c57c463d92362d9c5f8863d17b9246e8348b690c662d8248ad0db1f7a117a489c3151062474c41d45cd895e42122e3c5cd0b8e033a486c1bd0436079a483c6511031094e000825291fb02048aa83c3053923ee18a831f271916562c78595019d23de219847e853710b414d829d11df0d6c9d148e7856e06a246fc4330c4d235615d821b02c2452a45fc11d117d234617884ff20124ae243cc23310f123365ea8bcd069a2d7a465ca57092a2972463c42d09be31e245fc119004122e624a8bde916707747c88266915f05847b781eb0e06469a455c56f042522960c182b525b9205e95192ab0b8605fa05ec30901791d4e94c81a08d1b125456d462d83424e720e8c7b505e20c440da81d125e510a607487530a1e18b4214866d102d0b5e39b929905ae4bbc121868d2739228e39b82d691431a1c121489f8bd2418a44ec5cb0b8a033a44cc4ed0c7d21be2f4865290c320ec038c2f100e1217e1919128909b0bdc3cb88e2907f0bec09e483d8a2a395240ec5af23c1206e1ae845a90230a94437480f82ee09fa3efcf7120a91e4e7bb87931bc91f4e37a8fea8f7349dc5444005800a2472004c00500111ede00290008c5f0014317479d800a4a3a0bbc00502ed1d4e00287528e8b00143a24789800a20fa287c0050a1d1d2e002883c8e3300143a545ed8602427a2b4c5ed0e3215a4204477985fa31aa3afcf8710651d3e0c1820b014246e2395c82b1eba32da392c4f90bd202bc6f28fc10ca51c4e1a3845a8d5b0afc8e446a98fd20f6a349c30502c208b43bc463f862a3cc47384639837a4b643ba85dd0142194a301c6031fc5027e356809f0c1514de20d884c8a43106c8064505a3d20cba255c7e9068112260528337106511d602880a3066f3dc47a18336881b0c7420d80af08e9005e3f38877065a1b0c00b43938b7a0c0420d8c64867b0c4c9ae8de4867713743db4339905622044068520866f001418184dd245a04f47f680d1005a423a199c22d055e478a163c6030e9d09a62068cfc81ff001431a80511eee46f444080d101d61d740898c591ece1e02062c58b08323c9a003c787106221dc62c920b09fd00160038333018a134c19e833b11aa09a445f895f09d2123c24688cd01fe1f9c3f086e9000a234207fc007018a09a445f848d115e123c466895f11560bd419988d501fe229493582a1114247e432b8161271e3ec444c8737116644bc46840ff800e031413488bf091a22bc24788cd06662354348833701fd09a600388ab0666235406282c70672233413488b886730ccc00388d509fa1a3c199800711aa031426988110bba17a47fb889c866f001c45582f50666235419b83390dd20b2c468832d0e6e0a7c69d8d2907561b92163c935018909a61ed88e91149064e22680ce81ff031426984eb0c7101b62758c6a800f031427784d3067a0cec0c980070dd20c0c25587df0f22220465a8e6901fe2582003c19300da001c06284d31392125424389f7121a27720c9c06d000e09a4374819313ba0b1c4fb88e9129e1a4c41d87f107b625e2163c00713ba01b406284d31219064e13482c70dd2001c06284ef09a612344ca83930f2a3cf47b88831027a04ec27f808301ca10448b78192872709a43748007018a11844b982cb00da) (ReplayFast.packedGroup 6 0x278c7b88083011a021c0818109020a1f6c3a280e50f3e16344da8afc86ef1c945a3419786120c943928b4706ee0a7c1538afd044205846018981173e26f40e085c5098d01fe18981fb0612136c378849f064e06f410e870d107221649aa80830fd21fb47bd925d03ce26747b8880910a616bc38387030b8a21d43ed80e50fa613f449682df25be13247fb83bb0bba01fc1078197019a10441eb8609068e120c6ab8c448fa710543e94839843a06f495a91bf0fff23544e347d389f20ef410e81bd064e0c4c18482f509b621649aa89e301061f9c3f48f7b24ba267479e8fa71ee2202443a81450fb602840729113008a1774130862508122d4423389a08e1b08740de83270612003c05c80b5005e3dec4ce87d3113a090c0c78770893f0c4c0fd81c705ea136c24f84b709fa1c9427c8903168e2c241ed82a50fd221644f18f71011a021c0818109020a1f6c3a280e50f3e16342aa8afc8b1b2d1c1ed87eb0eb21fa43e382a505ea08ec62e84e1085a424c22c866b0c521b1c41c824e896f1c946288b3e893f07ec3928b4706ee0a7c1538afd0442311a1bbc4f905ea0dda13ec10304f90ba6216849e84cb0ad494d41fb84ca07ec2c384b7228e0ba22c3c01f142112de00f872515410ba60ea8a1115ca1c945508327048e2acc80f825505421e545548f7118b6463c3ed84ad01ca44ec8f9824283f7099417a82e903aa07ec50884f911d6118443684fd06260ef4392841515662a841ed82a5064e4c243f387e90fd621644f187310bba3e9c7b88759011a021c0818109020a19ac20487db0e3203943ff88210b0e447c2c642e9803e2bb20fdc1d514222bb45728725189a07ec55042658e6e0bd426d81d5142213e44758aed06261c9455082e909fa12dc55983db054a1f9c3f487eb10b2278c79e87cd1ee21d6404680870206042408281450fb61c6405080e5104216340f78aa90e1a0aec132470d89fa10547fb85dd08f5099618383270de219ac390869d0d322324927826505be091412b8703098d16362308add09c210b484984590cd618a4363858b093512de474892f15ba315c55442e983aa28443928aa10e6e2bb45728c4d03f712dc5548307045a0ac410f917b0a5633341749361023616340fd44b789f20bd41538377a6aa278c3f481031ee21f6c072827d856a04b2123d12b0d22198c15c84b7095a17cc2f88377019e193498a870c83730c0c374822501ce18c4123863b0e9a09f40dc817698c3137488049b5844226d262fc7550fd23dc43ed928301ca1b3460f49b582c20aec4da4c5d968e289c59b8afd18af0a9c9418f7326a9315680f93230f2a2e247b886510fb6039423c470b895e171444e870b0ea6189a629c2f508960a849628a7a98a32c245a38c4b144d313e6148a8f18962eea626caed1422312c55945558612088415d8554961b04245868e2e98970a9412a4c4991c60cb41888a26988f260411681c11f2931165c280ef1835310e23486c69883052c0a68782934330649418b82804b01dc11082b51b3600945868048920b13d40e543f18bca02fa15bc31507e23f820bfc32303060adc0bf92dc8b7f4b844824477860611da0eec1611ede268488e81dc80b30c44150822500b24a5a00fc4db0b7e023c6ad8d63003d30fe17d912c8aab22bc2aa88b2987b08747bd4775843e1dd261ac4db26c930ce1b3840898633bd41ce8dce92430c242e58920985f1c0c83f889c90f306f419188788af7100c2bd45798af23ef41094c2d877215cc1d94c038316442a2c3c5870b160dc2600c0d10011150631a82a724890a3627c920083f70a340fd424b8a82092a5ffc4d125f12fee74c8b1097cb3cfc94b4bb59ab62aea5d9d0d126952e961579224932b107c4ca8268973f0c245cf4b5189c216bc3818b5121712e7e11691d913012d461a3845c9547356c551416b82d6090a4cac5bf1c650f2618286f30e6e194463892990b8a0f22209c413132926061168325055e37e40a9869f03163f9241bc1c316a10bae50b89c914590ace17082d304c9086e10d863883ef07dc17582b2802f0bdc18a8837002e1fa44428f431302446a5c7c315062629da4ecc9d9089d2dde1878313148d2dbe5ea8339157903fe7bb88771e7a49cc07f9194893f13848b9849e83ab16fc0ea42c9a6d23cb20eac2f326420b240ea47fd9fee4a4410945f583061dd410981c50ffa1a8c2fa4b51864640ea586c7450ec52b6e0598ab9816a0082544c18313ff3d1c3ba49fd856e087c0c192a093f713b467e42b3856600e24fcc2cf1f0d263e19384fd227617c41f587310d3217cc184889d124124b61848327043a06f48df892d096a018492e85af012e3cd438a807d02de192c121492d864e08740de898f21063cd404b816f125927de2df8e6293eb34fc55c49f381420972003c303099e001a4f7c35708b527b62dd889683ab356c04781d4902b13ac40a49eb89d633f42f488311f4e097223dcfa71e7a0ef4204836708f6120421381030fc20b2c0a147e382c205441b287e31341279e0a8889d03da07ac0e0817d02e2033a23ec47d08f527962778268937f13ac67e49b3808226ca12ac31904a90fd626f83f48c8f0af4323425d882626fa129c25d04a51d4e39b8752914b0c8c452481b860a445207dc0fb1035261e189898686ef1a2c1bb452d8d9614b2295c3230a55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd41f883270e1a05bc10e8ba9182620e427c844f1896278c3f38c1102063cf43e6898f125a05145bc80a10c450fc61628b2c85d3007c5e88ad505e60c4c4d285570fce1fa43f58f3d1ee21d641f883270b0e13e40a28143014a18e45d4901f182223cc27e930918261cc42f882a50cd60fac29782e9181e135c941813d02762de4045911f000a1c3c2c5879f0fea15442a7815f205239aa31cc1030c6f0284132c21f04c9161e1f8801f17a22b542ab87e91ee21f9c3e68f3d05e60c4c39b8c130b0e2ea4152901f18221cdc60989a5043e13e40a28143014202ac0528103020a188c5bc82bb0c0a366c607819709ae022c09e462389fa07bc1128c0f115a1ff22c3c5570fce3cf4193821f056a13e43a743f1803e2f4456a833d16590096152831300b20894073879d0dda203c339850e803f161c52d8025003e161c5f683030b7613641f844b785760d0c079881a803f00942c38a5b0c46136c00f8637058212dc5b291110b1b22244478f710f361c042c6463786c62e5c184821f03e613ec190896b0e2e1d045f5867120de38546748be301422224445888f029a3dc43e8879b16ca4ad49398c3f044a07bc9c880e7107e01ec13f8bdb01ca00b4041800309062c344868f7b019a32246e6401f803e2b0a311c58714b61c9458b458da42a4e422c3d1fb0049155627d82f5127d131e18a8fc5039912de32888d5068612dc23c414d886a0d0a0a5c2f5029605344f089410e9a1aa225bc01b01790b5e17a863e84c321bc7df92c882cb165c0b281b082df1cdc16b407d861206f40f48f7b064e1bcc8df816f00fa17cc2f88261096a0042123c737048d127e15f8221093d0d8e10e818323da242415a8362893f191c77e43bb90a245020b5c2b90d224c5c10f9313030647b40d488a5113602cc0b5802086ef46ac5454363816a02cc31b8020868708740de87fe84df12042e683631f49080e34f895083f713e4057886e832f1c6413740bd81e603e40104025804a02f45f68a5b17de1c9400f841509f22c5c561821d032e2e5c18c83030b763fb443b887f1e7a214c0a280a11f56444a0cbcbed003e2b0c1818fed03f621da05ec025017a136c0cb8a8d151e16ec4e8887323ba21dc4408a2701063e9c3ae81bd043a497426290ed124a28ec9418a7b11d22a0c2788638832f136c1898725032e080c46e8c2a840713e41de820306860c4c17a8377236a0eec14f83270de608740de831309b60514050820f093e0c148df81850fc5127e189814302062e1c5ab85bb203e441c5c1842722890eee10e831305ea136c19688590fce1fa40418f3d1ee23d0c92e81450fb6274405080e5170e444c356826086ef0c4c26d8377053e0a845dc89d10f2e22043ca875d0286486c3ed437786260bd426d832d13c61f9c3f481031e7a3dc47a1928313a230745dc86c925b50d0e19386f3043a06f418982f509b61d0c41c832d10b21f9c3f480831e7a3d0c0a289d10142309c5dc9113041e312c2f88175184613f41f58731133a19ac18288c1170d080e18982f5065e087427c87e703f73e9c31c41978626136c46e8b48817b466426d85870626007c2628aee804b009452d8bef09b61c9400f84f9162e2b0c3868309172e02f45f587371126075c8a38bdb16ca4c8c5f140bd8de202f45b2892d17c6407c245879517b63dc42aa882e817b0c6410e81ef05022f6c5f1842d09fa263c03f87871e7a050c0a280b98206028423f8721222501fe27082fb06124e4409e80e5010611643818f7a804b009454784f90e4a007c5a58af100fe00bc5dd80b91712194415f8197253202f46388c1f0b8a31544d48c24832f007c57880b917120afc3928b4b043a065c6128435115e442c0c28150832f0afc1848c55183e03f445940b98542095462f8c24805f0c2410e81bd001e02e405a80b3005e079c43c8163004101fe00f8af106122a3c3928b4b043a06f420a89f1263a0bd426d8741185201fc5dd8c4f054a0f6c612885913c61fa4041808d010e04240828f710f8e20247bd81e70e8a1f6c2d781570eee039485c834721ce07bc1278c1f0c5213847d4407f843a1a0c007402583f60bd403f80250e6e02f453d81d714764a0c7b887e905ae075c51d8a27032e0c449738a4a83af1cdc6388651057e17143a986e0804b10541de830905ea136c3788a8b004a289c19381bd043a1c3441c90ed14960cb442c87e70fd2020c7d387cd1ee220247bd81e724ba1f6c0eb80e50446080c541892d098228ec941898f16a229ea101c21d037a0c9c2788675266605d43b88343041d009620a88c305ea17a4188832f0fce1fa43f687bb1ee2214c61a87db20c21834041808d010e162c2d7822106ca07b451d81b3054e039c10180ad004a1edc5258225265901fe0fd807f0e6e0ddc16bc32705ae12b489d87310be21d4a1bbc737017a136c0cb8377139a13f410b868f0bba0b64392841509f22cdc23d87870fb64a0c07288f115f90dde39b80bd0e4a2cfc5848b37203e4c8c3ca8afd1ee20f2415f87db05b2039427241978e6e44ac3488663057212b4451856f0dc901fe0fd86f100fe065c193821d0e1a20e427c81bd064e0c4c18486f110b24d5404187e71ef6079c4ce925d1e7a075c0a280a1008a188c4b48074832f0c4c0fd81c705ea065c1bb84b709fa1c9427c890316120f6c15287e910b2) (ReplayFast.packedGroup 6 0x32c47984fd06264ad419487e70fd23cf47b88159031e43820acc4fd085a08fc072813b094a050c0818158847f10b4271845906b619244b9418f86264ad419487e91ee2063c2388b84831f0c4c19487e71e7a1fa427c8143014a02ac050818f17022eb44dd8225039203ac11ac1050f9a0c9c10f8859161a36b43fe932d0e4206cc6d5820f0d72067c6d1418f86260ca405087e91ee24a0c26b813d0106087c0668423092e2dc20acd0930d3225cc083c65911dd032e18992510fce3cf487080a100b3047c132402580220c4c00f84e305ea063c012873718b61d3c10b869b059e0ca444987e9259a032a012c0250ea60164152877680b3181406584d7062649443f48f710276039427c89e3020645da012c3130d360ca43f38f3d21c20c4c34d83290fd61d643f487c71ee21f9c3e684fd09c61d4c083874f014a4a0c35480cb044a10b40e480e501d6499c22c8629049e08d40ac80a900b21bbc012423589f2278c08190930cd64acc59041c98f8e3dc409d8137049a094425381cf039208fa0c7c01112c624bc18992510fce1eec4db85dd0d4223a408f8c5d036a07fc0ba82b50531054e325827d04863f9429a818f02a5082e15a84e68317087c15a820b1d4d004600f84e305ea00440c5823518b60b9c14683e088734d740a243f1a6ba050a1bdc327060e336c1bd925687c313e418983290fce3cf48708143015602940a5c313043e0aec66e8e191b36052c0688027032d0b9e189857f24a108d600f82350d3618b495a42358626007c19487e70fd21fb479e8f7110a621bc9418439064e18b441c880f09f2438405580a513c6028410f823505a6083c10a81870bba17c40938f2107e2162c20c860e846b0dec316821f05ce08d21bdc8db09c61bc42f885f312ca090c1558127085e3804393833508ba0b8c1f042e791b60c9c27186f10a6a44dc10982e105ce061c12b82ab024e10bc700833508ba1c8c1f042358626337470c8d9b0296039c07581968317004400f82f5031608d4146c29f062604b408192510fce3cf41bd423586260ca43f38f3d06260a3411a437b89f2050a11ac307064a138c5d282af2032431c0cc819512ca1ffc1bd418b803e062c11a829f03cb060c10f9341035e06a42a582430a6a079444d44e7999a0b440c1821f228606bc0d4854b04f908d627c831305ea0ca48e0831303160bd419487e71e7a4384050823505a61dd211ac1030626007c0c582f506521f9c79e90e10142138c11a427d89c6259429a81e4846b060c10f867312ca084a0c5c313003e08d414f818b020609f439b869122561d3c95584e70a62032a13ec1030ea60c4c15392510d762e0a0c5c29f064a138c13e8691031509f63a782a70ea5062e952818a846b0c4c17a83290fce3cf4008823509ea09f40a141078a12240a008c313003e0bd400886690c5a041c92880e50fd23dc409d84d701fa203a083c01f05ea0044334862d256a041a316c3270e6e480c316828505a221a41218535019d21a639b86431ffd041e00882f5003e19a4072831306521f9c3f48f3d1ee247fc0a2814300a204dc042808b0256041c4e78868820f0434083894110b118b628d85f30c5921be98d8b5690d321a45d8810510b121a60838859843e065c6cd466981ca0c4c27186690d36316c07e880f09ae4c7c09d4839976e407c610480f98362eb46258c188d37142497d466986260ca42bfc7e708733cf411a901f0eed004618992510872004416980e506260bd43f387e91e7a3dc48ff814501421dd2238d283183510e600882d305a2007c1899251062608d427a87e71e7a050c081814501420c940958293052e1a443a9848b0196101e0c480f381ea055406a8f628197142459b40118626494400f80e506260bd43f387e91e7a3dc48ff81430206032c19284e301fa03cc1589225218e15fc34d89650ffe10e47d280110e460efc43442358a122cfa065c3130fce3cf417a80e50fd23dc48ff8143020605140508265003e138c18987e71e7a0bd407287e91ee247fc0a181030256062c0a287c70e9e1d4c15380ca83170c9439b86910cd2245c33184711f49032e19280e5003e032c14b8299044608d41288629066a170c2e4818b019d032e19280e509c625943ff87150c520944111829310d6032c75184071d39032e065819d27420edc87547ff8b8617240f247e39e662e223e9c2f319e91dde2848b088ea714245a3474f8a122bf2387c5c913091c1e1e3801e8e0306d44e4918724e91bb67ef8a8e8d53161c58446958b0e2cfa341c9650e6119ce1918a888c8f45240df80bc8c731a54941923d1611188e5a58999183d161e8f48c488a9f0b64263c2e1046201121f8cba1021a2ff20a6cbe51bc9007e00f82e914e22f4460a82f707e2131c60b84fb0a9e2ea42c38b79060a18fc8378b2d182208740a685be8b0f153c5d484fb038e161c5e8454f8a9e0d8c596454f89f62f4417b863e898f0fc4379854f16f2131c1938343a37e0d0a263c4c71829153e60a83f10a9e2ea40e38bd109f2161e11282a106260bdc37489a50eaa278c3f387e902123cf43c1833700f605122a7c363098f2f444548b2c87e32f441898c1518c22b52174c01f14e2007c5e882e9182e13ec17a863f165a3f7c56a84c7175241bc60883f1029b0a840a68b7887e313ec49f42e9803e0ba45e883130de2)) (q (ReplayFast.packedGroup 6 0x3dc40a280a501c62cdc26b9365027603b4002908a81c713f41439092805f038c008830905d2241c2e7859f200e1cdc5478b89005e188a071c0e305ea00446148a8b0e1a0c4c2828b4681c70044358815305d220642cf80110e821c344db892f11d2038a0a9c2e90022167c35887410e1a173c17a81531506289c188832f0fda214c062814b14ca42041a9828c82a700442cf86b10e821c3440c8629058a2cfc0a981db09162cda0a9cb3f09f20c4c04d82f515fa0a9c62489e30fce1fac79e875921c2310c050858b164208840bb40e38a3a3c6c2fc40998d4a2fba042c0b322bd007e11980f501c500460088ac3003e004452d401f8132054c00f84e300220aec0b986510c5a4e7c5f785c30b920ccc5cb906f010a2f8a0b9c21f0576007c271801117d605cc5f7874101960ccc2e18b9713aa19c40c38e15035e02844554173843e0aec18386f1064e063c5f1848b17b6197407e826b19b60dec17082e3016602d417240998022296c0bc815300222d9417c8011003e18b45f784e316ca02645cb817302fe210c16982cf044a087c160862d17de0c840d881a90b2e16440ba81c903a22f6c95592a30cd6170c14d8be3021a0a0c80f41d1844a13ec190928309ae1e1c2c68f3d0286465405082150bba1c7c335827525fe1b820e4c2d3059e0b443168bef0e0a1b3c837827917c61e1c46f9283019e2f6c29a86cd041a03ca0b9c011003e02645cb862d17de138c5b2817302ff055c6a5906f17c605fc5ed864f1ce505fe11280ef25061e1c3c58ca124f905ce10f82c1003e18b45f784e3229e06c42cb8591108e0a1438185c30d9e033c837823717c6237c21982d905c209e43c3928317b61b344a380b301e5026610f82c109c6060c8bd92d50352165c6a58173013205fc29a85a30b520fea0bfc17f019d05e60088a5b02a6004400f8b6517d605e45cb92b5050207bc5f18bdb020e087c0e44107885a041c27e839f12e61a64324802483932fac0f78bdb044a0c6417c84e317de1d043388f3b222241ac050888b059e1f447d2871104fe170c0ba8127042615dc768418b884644ca0bcc01f00220ad410f817917de478c17092931e7505e615a81e482ef108c06641538022142458b41138a12296a042c29d24561b8c2c880ce802300440428ab302261c1c56a84e305ea28440a98af109f641bc57285e524be0a7c15082a515522bb406586512456170c2e48159819e0a742c886e282a72844559830f0c5a2bb4626844f15ca1f9c3f4818f1e7a3dc45548159254d021600882f5010a3ccc57840858022044c3838ad502a60214554415380221c1c56a81130c5a2bb417a8a11054e13e44f181030415044e00880e995420c4417a85051421032e183939f0d5d022e20c8368810b138c158808526de1ffc2954085860e0c9c32d815280b3108c1a991568023016400886ec80b3004400f82f5010a18b454580590116063c16f8a82811718b454590ed24a21fa41bb8a4b147608940f781c914f60394045823f1505022e51d8a4b151619d4416849102062994211812d06a63c8449c8629119d016600f808500b2047c10540598022007c042862d15162a0c02c81db0519016604280111506007c3168a8b09c6122c53d808b016a082c19f81170196030402c40cb8b921ffc452821f056a090c44d408b8022007c042862d151628ec153818a810b004400f84e305ea044c4618a27062206d4065823b18b624bc3028a8b06ee292c53d844f0bd2135c85787e7010a1eec045889f00a607fa065c11303a21f94008801f05ea28ec525822505420ca43f487ed1ee20724429928301ca29ec36680ca81170c4492887e70f7606d40ff81790fda214c3f487b51ee2135c857813b011603a43a2879f05ce16cc2dc8177045210a2173d2750c1616240af41138022007c271811318b62a0c54582df892229948f5828d891629ea089c011003e0bd40e887e5022609345418a3b18a6292a126c7372406224c32792a305a20b3c7ff85c30342033c397856f0db9044e3f292b502260ca20e8c011003e138c1928a2714760c440da824d0e6e1a4433182b903a2177453d92830f0e1eec0ff8175052a0b447d2902f0dc909360088a2705ea007c4e481138fd21fb442980cb9ee2289c51d8a8b01964a0c2f48a7b0226052e20884231e4e162c53241138106044c2d781cf07ee0d141a9841914c9044e306860b083216141d28a6480b30fdc1fc835d07820082008c4f905ea3ccc189801100b249443f38f3d028a050c02881030fd23dc416f8461049a0bd44f88605183e135c09d813d01ca034407680850e321e04089814b057e04b20a5c26d062649443f38f3d028a050c0288c29054a052a02cc4f905ea3ccc16f824d00220c4c00f82f517120b9c5dd828d00b10b9e4f8831309c6089415083290fce1fa43f687eb1e7a3dc40e488530eb205140a1928301ca014460f86cd24ce10b46148c0908b210642c580a50c52183c308879d0d8e17842ef85b90cda143a16fc24d00220c4c17a82df24a21f9c79e8145028602840818f33184a407c1328bba85bf13ec956428d814210e213ec44b1775093600885090fa5074615c9203102d032e7b89389026e129c0e84025a4b21e12008c011003e0094065818f831e170c2e4897305be192c226418f89c64dbc21b89850cb617cc1cf40cb85ea) (ReplayFast.packedGroup 6 0x1be439f83ff050a0b1c59e43ff87fe2c144638c6b160504161aa81d700120f244ed83f9074a13bc17b84390852041221cc1d706aa098c00483c907f20bdc8ea8bff0b5e127a214cb3d18d6231c59943ff9162166c48a43f980120d540eb8263079228b421c82bf08a2121c249911b144a287c335843507fd0f261e48a1c80130d540eb826308520fe418982f709de134422e87d7001223e41f0d1d11e520f840a2400986aa075c131842907f21f5c004810586260afc8e88f29203e040c59a80fd025900261aa81d704c610a41fc87d7062613bc8e88f29028a040c08281090d9224041df800888bb0c4c26681031221113e8e8901e87f310a418184ef18d62c441fc8b1301fa195c4638f21162a123458743f987f2121c58a43f989de0c0c6358b1101361344915892f0d1e2bfc2498b0f08460fe4081844d88360b321fcd1550b9a12041fc83730b8d10a62148439944603f432b8478885310a42438a2488530afc21a868f0926287c1ffd1e505a7054416943c9963a134469f426383ae098c47683391531098e19c8a0083af0d5413181d716361fe451542fd85ea0c4c80541d7857e0ddc48384d303ae0bf429b87d916650dde328873718b60f246389299095a0b642e2870b03421b7c2b7872c85fb13bc4838b1119fa20c479e83690ca20afc39b88b711c24cf20ebc90709a6287451082f5083e075c9b58a2c84c70d5413180fd0cae45e4081837714562c6c79487951ee20bf479088c7164a12345a14377a2f2040c18388930c0a076c1bb937f0626113a1bbca1d08522802131c3550872098c3fc8b1a84c70ddc22683ff08e2117423a8651060e0afc116869708be098c0cc86e288eb0bd4277847515362a5c552891319f911d6189855703aa1f9c1bc8365166511763288307066a17242e1845c87ff0c4c2438b3d20de2c141ff850c88e30c4c5a28a9f0aae0de41b287e688bb0c4c15f922b053a1b8c06785730902040c227c7c51e51113632882bf0e6e148c470844d090e2a740ea8b28889b2a7c0ea8b2a86ef13bc26983770a460da221cc4d3143a28ac50081d51442148c219c537145910a651689db144a286c9298cbe880b01440a243fb9e7a1f3a1b0c41709fd0d6e40689be86ab0d6c268835509de0d844858b1906260bdc8e88f29028a0e941f0c051077f3dc425543a585ee1f52028c051180204ea1b0c35b06aa13bc268848f093212541d2831305ee47440a1814518d6040c1b080fd077e0ac409643bf87c20efc1718b1e87c3014417b8b0311fe113c08287e91ee200221dfc42d01fa262c8668b010c5224f21d2c923073e2c3c181896718d62c421c7c077066d0d562688a1d1452005c5168355091e12645128a1f125e259c50d8a21054a0c3c4e5435586aa28a21b2c4ef1e7a2214202435b86b60d941c78b4d091e2d0a1c7c4ef074a123c246848716462ce48f581db165e0e3c58543a5873e2d0424c8495163e2cd48f581db16562014583439f9632123c58a438f899e0d1620f834486cb28a42478a2486b70d6c2778365169a2c6c24c8495164a2cec4c58b3119fa20c479e8f29020645e21bdc2b1023e1a8c14c858109010dde588826915310da669f8b1c86cb18141b0c41b06c20de458c4361892a0de4589435b945228ac3028355892a288a1a2c10d0599080617f851682f705ec10042398c4a08e2199cc592326020c40e4329a6a2123c2468bc685fb2a8c59840f79fa603dc06f90cc85d3105c9be42e7857a0b4a171c42310a90b7e179924885a708840ee429b89a60bd4149c41b0ef90a36188828785ea24da142c2bf0cae22d486786e70dc208c4940402589fa140c347820700490a0e122821084ff1374374827302664ac4857427989be251a0e8c221043e074213ac2fd0dd21bea0e8c1d1022508fe1928691057208ce08b92be83a308840e8422989ea07be1898fe30fce1fa479e814508ea050a0e8c1d100222e1c51d833b155107460e88011151a004410f8b49044207ba113c2b90259082e80b8353077e0fdc93183f483df0cf457741d18442087c17891b1065e1fa43cb91b103930cc43f487e71e7a1ba417882270e56284427c8143028a07060528051066d0036006800b024505fe0bf8997186105fe1ca83a1074636e20bccdcf071e370a0b9c04106c1044e5618113162d054e4288ee482970b6c0e083ea81db1bc410e800f0e1202d428540e3896a12f43418932818b0b6c17082b5052500be08d811702a1004601780c505d2004440c864d0c860c2404d85cf187a1c5c2fd88d7019e167c36a86d7200e241c11081af25aa05d4008822110f606cc40c86290612026c2e78c3d09ee23ec2f2871d111222347b887bf01c607fc5138afd0c722cda071cbdb25062d92062c02f0e2e004432082e8805f0ba401780110612173c04d8c3d162e296c062887b03664e4a062c221002100be01780110612031417489070136173c40c859f200e30f43148737183e2a3c31c8b88818b00bc17480110612026c2e78c3d0b3e2064271874105ea038c5258a8b144e20443f68853018a052c532908107f2154c1aa8353078229ec2458a8312fe22fc8aa40e385ea0044184809b0b9e30f40718bb7168e161c1b292b681c70bd4008859f0e820c2404d85cf187a0f1c87681c7058a240c5848c5109f20a941ed869513c61f9c3f481031e7a))) (q (q (ReplayFast.packedGroup 6 0x61c21c82591e523cf441882c7024603dc269853909fe166c2089116858f195c07e8605118e161c29c873f271d096626980cb038645e40b3821f23f205a415f80fd04b20b1c1a2826b89de09ac2fb4439843e0afc07e8657056602d40c28843041e0b6445a4365882211d413492d117a90d1693884e505b208bc88684c6858f45e408184ef0c0a106c16384fe84b3032c8bc810302ce1134556414590ee220479e875d028901463f387e91ee201420a2c14300a33cf43748145188201420e1c0cb01fa0aec1a2808502ce10e40e1831304b249420e1c31306ca1f3a0b3c21f057608b40c191ed1d42059c01080b303861dd221cc4ef053a04b40818377034a21dc79e814306322e542478b9886ef2f9c2478bf084d720cc1638f43034a2f9c0868b9a810b087c15d80fd0cba20bc9388cdb04d647dc159874105b208c41178169048601140428ab8868b0aec06580fd07c204b4081834486cb3cf43f391d115e60f6c55b43458196181416384ef0bfd0b1e277883110663cf47a18f2902860c645cd882b155907365ce818fa0de121c5f04159955a2af41a28ac08197063c0658159142e0b1c21c837682b3032c0c78a0d09a60b1c0e682bf06ca28142438a0f02b2282c20f84e6839b032c1bb818f858e063c21c80cb09a6073469f82fc8807121c8378ab085fb2b8c2438aea842b0c4c15f84ef106220cc79e8f710286486c7954201957e121c56041cd89a60b1c0c7836509de032c2d482fd040227d417a83130399080615f815919fa2b620c7c4ef01960b1c10a8201125e063c28b84fb080612ae3ec8ad6880712541ed897715a508060658201042b1474346852a84030b1c18386f104020ac410a837b823e04b2100c4d30196145c1bd82011e590dee06584fa853b2b142478ac084030bd441d87f107b6244c57a40cb8402134c16380cb08720a741bd938106ca261c17f852086f70afc0ac81d51fbe29da14ec0cb057e0804163837b053a4dda1bdc2c70402032c21c915304d2295214ec29d14ae124c52940cb8402134c163840314f20754992818f09c61d0406585c313aa0dec3f98190880708044654365857e0c1c37882150a1907360e6833589de134c48984ff06260d92100c7f9040212ac2698d3f17c10a769158651060e100c19a85c3053a12b62ca86e289570b1c10084ad0926121c26984ef04d234fc2554159a45619441838403066a170c0ac44ab8ca20c1c5eb8be91796100c19a922b0b86033c2ca84aa895b080424a84d31a7e2fca1f0c3230a6108063fc82c7087208041f04439864e1cdc15f865118b618b425a84ad21621cca1f0c4ef17b209a40c78bcc8403134c19384ef058e0f8439b82bf0ca2316c25a918f095a106c39984ff048620cc2a88f710402099a1f0c2c709de12545ec8269031e2f4a163c4d30af60b1c5068a151e5a164c41942c787c210e42bd85b90fae0b1c57145b987c215ec2d9c4d30b5334fc564458d8b2e3d521f0c43909de15ec269823b0606163418987d711ca0f822c9c3031ee23d0c907813a8b1b15ec27d8abf057e121c2498ac10a6a2aea21cc57b09a62b1c21c853715ed10e62bd8ae108720afc243849315d214d456744398af610e22c3c2bf24561a3c28185f30be2090c32a92690dc515ee2bd8339267229fc15f84870926297c5438a690a6a3f7c54a457b89a60ce42bd85870ff2162669f8bf48b0f0ce415f8563090e124c3fc8be70a6a2f222bfc8b917e115ee19c8563092a1fe45f845638ff22f7a2abc2e7105514fe4c3832e8a6b48ac347850322e2090a298c183069d14ae28e8ae68a4f20342fb435b86b6220228ec487091e2b7a28bcab1092a2ad210ccb9920de2fca10ac22d1d4202f40988836832b08540ca81a3043222843714215842a083c2f8819903421b8a287c53b09a61d5a122c1a303320912282c9d317ad13ee55f8495158901a603480bc897b1bcc19391bf060a087404d84bd24ba21d225ec305037a087404d8095094a07b44ce84bd0041139e2f28558891302ac24444d189fe20cc7b893708323261c9284069832201a204ac1c301660f0404a8080899f108c80b44bd816a131a201c5110a261c3a1d8c30711250dfe2bd840307620dfa25ac73718e1061e0c38591035d0916109820f0ade0912255c373234512a617f84d30275129e2c98599019d08461218210894b08740de83050a4d127e8d3820e88fb069450644798b3606c223ac421179111ce9068be088e301440a14405952a2704534427385ea13bc18889c904e61fa42398f3d1ee21014794445d90c611f2228cbcb09322fca21ccae1092a2bca1fdcbf109322f221bbca13092a283212cc3fb0fcd075e082828d020a075c1d2825885cf21dc4408f3d0eba050c90d922c84b30ddc52f830305ce295420f85bb18d612a415683470882096452b42e786ee297c275841b0a0e281c04d82e686ef134c21c8a55057e107c29f8529140e0ddc530443989a6148c2b18a608853026c0f543ff867607ba1fcc3a50209075e08283a503ad0f265da8bbe874b134c44341d7820a075c1468a5883af04140eb828d14ba297c18188cb093203f42168a5324ca0d560368a5483af041414681d6850b0bd444c426395021f0416b41d78c0a232a082c00915f200243fc8a1880130d540eb826300120f244ed83f9020a0e9427782f7060a) (ReplayFast.packedGroup 6 0x1dec19882a705920acc795936514ce0394041897a8593064453589fd1525007641d87f11066002450187550a6e281450b82c9003a284a164cf431ee2137c1268691142a080423b835d06650ace126816b149d09ce18e80af082e24c2131cde5162908ce11982b309a609cc1318a5684e7002416484d312fa0942131c88716250946443810484670acc119825114ae2afc4f28bcc84a3134c00482630f1a3dc44058833011e13bc2fb408f940e29540478994846b0be4112831905460b34084823504a1098e131827284670acc269831b157e00245b08a5706723cb469f856310662f847b8862d107e4cbc041823286370acc2698009059200249d58307892a3dc42c9928316d22d9c31682ff9a7e2daa17ec4d3275a254a164c4d3275a257a07bc2f5044a03da159c7f90566134c004825905920bf43e08a0d04d229b217ed2831ee21fa441982e9141627ec50b42e983aa2e3c92842df89a60b24163c4d313b613ac20d937485670acc26982c7059308bc79642c792fa28347ef8a808567002451b8a03092a28f410a8339051a28fc316810484ff0a34082427784c62afc139d283154d098e6ad84a9179a03bc5af42599406075451a42338846087c066422f906620ec7b887f125061d545248a0d13920cc451182a702d629f210aca031fbe2902100c2b9262e0c8c119802083b7137c26483c104f1074e153818e8397106c63f418f89a60b220c5cb11011e27da07bc2a104fd032e327818b06a6108c61685c907e5027e15a9142810b0c6c2f287ae8013134c0c7823b010a075c00481cb013e121c0e9823b010a075c246809f0012072c0da818f019613a407e865723f24dcc0ab81db06220bcc806870101ee10442d7808307a23fa48808a7483b7297c52985c11e4229520e9ca7f0f86295a04fc09f039608ec06582bf010a075c0048487091a074a04fc23b010a075c004818f0396080424680cb057e1cfc04f86570dc24e3c3358a5303b61012100c23b010a075c24381cb031e032c15f84e9001208048fc927119b6055c2d782230e021584530420184c6295a0edd13914d5027e2438a8114fe11f42de85e7063e0c0404f41cb831e032c11d808503ae13a40048a070396285417b81db141a03f432b8c6b0efa282c2108f211411076e11d8085090e075a0e5c23b010a063c06581cb03ae0c1c44984871419072e0c78a1704760214004818f03ae13a416b8a06831f134c0e5823b010a075c243818f00120c7406582bf09d2118498581db22f2040c0a187951e7a3d0c3f38831139213fc415836483b70c7413b831d26f2272442487e701ca3cf498041cb84760214004831d0196075c27484610396076c26686910206050c2468f3d0fce4b3c15f820123362aea0edc18f0476021400480cb03ae13a4230848d057e1cfc0ed82f5042a195c8d08acf0c062b4210ac63f05f9076e1008abb0cae4e3a0e5c18f04760214004831d0196075c2748461091a076c07e8657042a0bd48bc8103039508560ac8f211575076e243846104022b842278ab0831f134c11d808503ae00240658215090e123415f81d3031e076c28680e526e21e1c7b888850fd2272423941d38ca20ec439b85230dce166c5e0840f17ed063e10a82ff047602140eb80090196121c0da831d09d2063c8fc927122f2055c2d7810302861e543da81d2831f0cf40c78b92842b08ec04281d7019613a42308009042a076c45b820105ae0bf210ac23b010a075c24680cb042a148c12c91eb155e41bc5684215847602140eb8487019611840ac821507621f645694215819608ec15f808503ae13a4230821509fe104412c8cdb22f214e411781230b3601941db425988c2100c17e40cb8196096411d80850012134c13982b315221f0c52e42b38476021414ec48f03ad032e065865d04b208ec07e808503ae13a4139848f091a116c533835304d229ca139c23b04b202140eb846108990966269823b010a075c247825900120c740658461053a0b1c374830104e60aca163c48f067a2fc2139c9c90fce310413942b3865244bc1718bd2853b08ec04281d7091a123c12c8009063a032c07e843b09d20a7456686291e42104c56b429d95e60c0c0a28cb484ef0514415425984760214004831d0196075c32e927103b616bc247848d04b209dc4e487010fce055c79e91f7203e0a7c5d18ced23d62eaa13bc48f03b611841948b9923d62ecc80f4259847602140eb848d091e032c230829d159a47ac25540f79392461c16f40cb847602140eb846114f208ec042800903ae1184065833d17b1032e11d80850a3a075a042c0cb010a47e40b480fd0cae4dcc15f82b304b20b1c8bc81670872048c07b85390b364e3c7f3873f0bae068434382430b59096615f80fd03b61814272917908724d62042c1670109070e2478a86810b09dc042825909a6070c1748345149a2a441879100868b123c19c8a8685d309dc04284d30386032c07e842d068a2a448978a7309be499c23b84eb05d2299a1a2c277010a09640e187430576087c8e78339149d09de04282590196070c07e8a15142609dc1f0834484ef13ac17a84d326622814226926b04ee10b43f78629219a203467e8a0a810b0214065444d94260d162478a0e84b3070c0658a0704b20ce452f425994ba181499341c3819613bc0e182bf0cae45e410f81670206)) (q (ReplayFast.packedGroup 6 0x27c0048107031e031400f818109d6134c00e80a11262141c18c8235173602d4474805902d60ca20c7c4d312f9041e553833916d103165ef8339157d027e20d801f0302000c27584d3003a028449884ff0ec20c341618319063a20cc0818f71027a04ec04180e5013e25ec07d810725062e4c10f8183056a45ec9a080c50b320842083c4d3003a0284498800309d613fc4198f71063a03ec004830716c103ee08292831625027e0c084d3003a02844988003063a007c04f824d043209340838328813f0604269801d014224c400184eb09fe20cc7b8876102060c7418c801f0012254c07d928316262e4c316821f03060ad4101809e81f7124c5b0401f8302007c00184eb09a6007405085890836141c49883211591007e20d8181000613ac269801d0142002449884ff0ec20c8418c831d106220cc0818ac9173a2c747b880b3016a4e244ad81550106007c07d897b00421d041ae848309a60284498832117960c7458e80b51f9603048434181800613ac2698009140e106c13484ff14aa20cc7b8837512bd000e17a801d014221040c0801d0012096400182f9003a0604004825906ca000e26980a103e63cb4418883310763e9c7b88f430fe23cac9b2875501d6039c0c78a0b112a28144e8897904ba021c29b8a150bba285c12389b71426283c153836b0006065c15a81831b29063e2698f2d10761fc43aa88331ee2356c523818f05d205ac48e419183220cc208bc117003d06467b88797250629fa0c0c01d03020be40c0827f03221c5c0d282de83a70cc419782a713b9069626981a48323134c4ed83448303134c0048181140614dc7968a17107608bc3f88755140a05ac175418189a61fcc2698f2d001202cc0c0819103a602d42698833045e3dc40aa9365010625ec3aa818f053e0a9c526821f030626b44a8869f1135074e26987f3001206443aa84d306723cb4159822e83230bd42698339031e13ac20d8a3f053e403418781e5145d060600482150302064420d826a8323074c549418189d6002410a84d30302149c3f741818d62134c92893ab03220cc418a8f710f2e0b249418a95043e2a048bd818103b50c6e42689be81ef0c3c07b426b89a61dea119cbd508262c6a0e2cb1b04e62f220acc505102a2f5a065cb1d04e62f2a047c9bf146900760ac80cb011e00740e28abd0e4a2a620e2c4ef04d2142458841598196023c00e8159074a2a620acc0cb011e007411981c502b2093419c82358a122c6a0acc23501ea056211ac50904332c3c24c8b18838b134c284836882b314241cf40cb89a6023c277801d0466002406581c504322af45538cfd0ef20bec4188833158e1f347b884e102b204ec9a580e5091e126456083c9085a13f4474848308b24e0c1ab8649063208941518243043e1ff210cc1c509de09a41328bcf085a13f44748b91063225640048b5f09a613bc20d8b6f043213fc49884e117a620c441980a51ee21f1c254938901ca00b411a845884cb13bc13484d3091e2f4c10cc4ef08362dbc27f8fb90761071626985a909a613bc1348d3f17ad032e269808f003a08cc00480cb154e0bec2d98f2d10663dc409e813b010603944bd8abb091a126456080251589032e04784ef003a08cc065821904ca09ac0e2833917cd071624681c506722f22135c4d304d5099607a80250836141c1fd421989a60934083832906a6108c79688331ee212a418d93888197134c06584ef0836141c2c440cb812a134c06583c10652086410f8265067e05da1e0c2c70b06114210cc2191a7e2fa210cc48f0431032e26984ef0196193c1e883c1091a34fc5e543d189be134c7a4841b01ca13421e0c58317d10566479824702b10ec64798247179e407c5c842358c5208d207dc8851e7a193c36680fb219a10c4010811b0726021480f8be882370ae408d812c872734fc5ce41c5843e1dd40c182b522f607149a084a6811f00741198a0709a60dd452a8c6d011d0dd61d88a1d1386298426984eb07263cb452f8833049a3dc452e84a9091e1264072837487630ec4275839314be18b4083932887630254530915309a6106c1c98f2d0bca156452f88311066290c4428f711f0212a433580e503b62974247849906eb29649338a5283b7080432780fa81eb108c1a983b30de610b427e9267058e0dd407a81318262076a00ec7f9003900962168024858f0d4c211926707660dd40aa401d8466007417c82c706cb07541468a20858f134c13f82c70e2e069417cc28d140106960d28f2c850f0a34514401d8466002400e825909a60a1c50582f9062a0c3c50b8a0511d2283c274848f0ef2284c1238a1485f3282c17c8a1509d61de217ccf2d0a6e20ec50b87f10eaa4e54502824714250a1e0ea8345171e2ddc4748a6f091e29cc123833914e90076119801d06ca0f04187828707620be424683d1093210b4474802514990f4627587a5150d0be626982f88783007414384d30762093408383c103a62a121e0c48d05f33cb420d82f88763007414384d3130e3cb40c7841b10620be414f8885091a1ee410f85f4803b134c04a801d1e590d9626983458fe64942143c00914060a1c18a830f148228bc4748a390672123c51f824d14790bae474844c834b20cc41d8f430fe206944e482eb066228ac153824d14510c6e07280831ef10be641d87f10eaa20cc7a18f71034a) (q (ReplayFast.packedGroup 6 0x1d0c0ac806d14fe25bc524406d80120164083874302b2000c07f806d03f2070c10dc21d013602540c5817683f301b400480590e86000c10e841f1d8501b602c81070e86056407f842300da070e5bb854114e901b60048059020e1d0c0ac832700060bec0de821d0182083c0ba81c309fa1cc433588c100da293a0e1c2fb091e070a0e6d3090be20faa0e1c4eb18d62a1a0acc86d1276070a083c059000600241b1810682ab0334107818d02a1041e17d89870a822a544ec8a4e816702d40598155022e2b6c1ac915708b60ee408f916311b2173202cc003001206f410e84d310f60164386841b020e13ac5bb88d0820f12544df80ad8012000c20d870d0612134c419883b1ee220243f893651e560f6c04180e5149230f41de8d0b0b5e17141eb81270e2501660018009037a087443d84d300b214dc53b405989d633f4418883b1f4e1fc49ca821b130d002602c84d3110e016400487f9163101660048059051a297202cca29001300241fc8058814f125451b4059801209fc0ac400980b20e9407f8059092a13bc053827300122c6c589877905c62c42053c22100050026001830901fe002402c849505f608ec269827316263cb427088331ee21f1c41f93910106039492e897b091e2c5421688e907fa116457f891b078a18a4763824e80b3002407f838109a6000c24a848f020e0a3452c841b114e13ac52b84fd01ea23a42f48f2d14aa01645218831106627ac1de830905463e9c7b880ad014e102441f939106ce020c04680e71e721ec43db8221025207346d8410789a628743f9810680b3016452f8a5506b63dda02cc31100b215044df8a7483af28944748a228013134c00181db0e8207e40048105091e075c17f84ef09a60bd4352892b0efa07bc20f8b8d0b3e2dfa004c1f90012134c1268259050b221c58e425983f20024126800909a6094620d8ee30bde0da2126c003044209620fcc1f9020a0a745188285148107e60fc89db14c20c7c50e41f989a607e4275841b09fe20c44428a610e3a17bc50e41f989a61fcc9ca41d3947e005c52041599462123c0eb40ff89a6000c07f8159049a07e453384eb03a6302c1818f2d18d62fe425e8b73109a2f1a0e9c003049a05640fc8a6701fe0c9c0de821d09a60c2438680611746106c18c82cd1262040c0e98f6483f3056412680ff03f2094213ccf87275509461288003043a134c13c87f917922d7479683050ebd09e612884d304f22f244ba8f7684f3000c10e82738626096615386a683f303fc0ac824d04a213bc00181bd043a134c184870d00c221ec3a4841b09fe20cc41d8f710fe2134c0fc935505fa2d749c8848f01ca120c5e14251800608742698f2d106620ec7a187f104a229a47bb8f87060a28ca128c70d148a0f6c529424d82b2134c1268251110e2c8a128c24d09a60944126815909a6221c2698b0f0fe62512126c15914a60a3450f4159849a12640ed827302b2176413584d312e22fc45cc84211e5a0b34244893082b31264126827304d6000c0ac80ff09d606f410e84d300c221ec12c842506c224c441980a11ee209e40419365107e2d9a13cc21d019909ce001836302b109ae18c8313173109763908784849b03fc00181590932105c275821d09a613fc419824d147a0184123424d82b2126400184eb09a6105c27f883b0fe229743aa83631499074e050898f0982444c1078fbd090905660ac849909a6074c1398b1883a717640acc49914ba1264143410785ea074a02cc83b0fe220cc7a18f7700b24e5207fc00301fe087412e810717963034535831306c61a9c1528ba6820f09742698d3f09a614dc52940ff84ba03fc5e5828d164d03fe12e84ed01fe2c8c16b8bc681ff09743a0800302b2123c0eb81070b3e09344aa8b5d01fe2f22126c4ed09a60bd400b863f1649041e269848f03ae13b408382fb049a14a431f89d6849b2c3c153855482b31d0412e84d3000605642cf824c84bb09ac12e427789da134c2ad426b89da134c24c842109fe20c4442911104d3134c29b8a5c84cb138422c89b308a9097624c8bf308420de45494259883a277a126ca53002e29a2125c003037a4b4c7e282cf1f0e2fc45de82f50669091e54891db1479091654a91db148108e65fd8bd6817b0aec05e881a846b0ac401c407d85763bf2030c6f3043a0c9c10191bf00fa2b6c2d785cb0a9e01847b0422f8de613f421686c902320474098c13104f108662c7899e842b152c12241ff862207fa045c4f10115084615d910a80130c4c0044203812e1292071c2d501c507960828afc83b7071c00141d78476075a070c0e1047107362bb8866834b13dc2b440758dea01d2019c033049503fe41480fe83170d4c16383b30c020ee20c0cfbd06fd05665318a6b1326287a083cb6d020a264c5ba40c58a9a198204fc1cd17d101661888a2a803f2d9c2478b62803b28c452b92c714bd0026190831d1639000e2698003003a028400484eb0302007c20d893109fe1d841658321063220c441981591f4e3dc413b8059157a2ab41de897911d21f742368ac080b30024001801f0302134c00e80a1083624c427584ff10663dc413b88090642056418e83190316356c5c888e904ca2f3a00fc09f003e060400184eb09a600740508009020e106c49884ff00b20c6418e8833158e2ab454c8f431eee05ac56240598006) (ReplayFast.packedGroup 6 0xb8c419806d003900f601e849314ad01b615f87de807b08bc2468a58803f002400b84eb14aa007c01cc9c514bd007e00480170836001c00183090e6e224c94c8a57003e121c52c868f139a052c8f281f5007a09bc10c811913cd007e52b8a55084a294c1af8348802f13ac14d8003002e026c2698105083613fc419883b1ee21fc479592830eaa03945118a1b12f6075c2468a1e802f13ac17a800709a6000c14984d3020a106c51084ff0ef220cc5158f7106124a0c4498a228013134c004841b143a14a4530400989a60a342194007802e00e40018009043a03fc003801f0136108c25e821b019a028403f401f803e005c01c84ef0006002410e84d3083613fc419806d060a3e1c1bc8bf080db005c01c8007083601d4135801f09de000c004821d00da2f4c5b38779011901b626984ef083613fc4198f4300da2dec2298b8a80eb007c00b803909de0024001808f00ea2f4c5b3877917e101d61bc8038800f005c01c80030012087407f84d3000e026c21180950436033405080b500fe080c010843500ea2f6203fc4d300ea2d9c0c78bdc80eb106c99b400780721fe400f8017007213bc0018009043a2f4c5f88bf3000e26fc125883280db1a9c1508bab06362ef200fc003001206f410e887b002e00e427784d3003e09ac03a832700c2106c27f8931106220cc41d80a11e7a3dc440487f12226050c2f885f3020601fc053806d16cd029e9418baf0eaa2f7203fc309037a138415581270e2a16bc2e58c2f008a0d1c217807f21722dea03ac01f002e00e413584ef09a6106c27f8831110a01d48168bf280eb00e44188f3d09de050c08188331ee2000c004821d00db1a9c1778f2a803f000c00481bd043a005c01c84d30e1a0c8c007841b014209dc99b8bf2802f000c00484b7003e1d0c03a806d002e00e407f808d014e108c42a85db0c7a106c78b40a789de134c20d84ff10663d0c7bb91930b762d7a046c74300120c9c01c84ef01fe134c5cd83770afe3cb420d84fd261a03d441882cd0bba2f547d38103077a30cc79c407580da00240018017003e00e410e80ff011e1d0c43680750846086c2ed863d1d9d01d6277841b00ea2da44f68b5e80eb134c277841b09fe20cc7a18f77091e2f9a036c01f0006002403684b701fe00e40018009043a0c4c35382a504e60bd42778b59092a31ac5aa82e316a501665fa89c517ad005e0018075060a007c036801700120874269805904f22fd203ac01f00da005c01c84ef01fe123c02c8b6b17ea253c5f482fb18d6259c5eb40598072134c036801f002e0e4c18c86710395005e01c800300120874269831304e61a9c15284b716b2005c5ad4023864606f410e81170166055200fc039000600240de84d30612016419380610e1a008c20d8075169e007c18c82cd09fa263c26080b9126101d601c84d309de00240018059043a06f443d8023083613fc41a8853106620243e38f7110621f343868061064e0c2417d8495107e4e4404180e524ba079c61e887502ae16bc11180e100ea0c64151912712620284889820f0bba05d4359860880eb2e445c990b909c20d1c22b40238006002402c870d01fe087403083270e2e06f443d8309007213bc1c084d3062609cc35382a5121e2d4c796841b077a24844188833106a4cdc79e8fa71ee2202442980a10156029479493651e56444c041808d01a21774121925d187a00143db84090c264b5c43a85af0fea1a1498390ff217218240118dda80b3000c004805900da12dc03a401b803602f203ac0390006002410e84d305fe0c4c35382a51a7e2d6a036c00306c6002202cc0030012087401c84d304e6016469f899080b3000c004821d007209cc0de830909c21d04388862906c60bec27784d3083613fc4198f710f8e04f404181e702ae449c1c940398006002410e84d300720164036823b048e4eaa036c03900b22a442758a5d05ea03fc51e92c714fa0b8c6358a7280b300e4001800900b2297426980610e1a28f479688611499016601c8a9304d200e6001800900b201b4518807514be0c0c01c84bd06a900e6001800900da01d452f805914620c1410e873d14c200e45218d851f0e222201cc21d0562340c01c40758006002402c806d1462018433b810680db01640018009043a01b403a80a7060a023c07183db0fd23e1c99c40e3892a2922047c305037a08741588039000221c409a407580b2000c00481bd043a21ec03a870d00c2023c1548a2e80eb01b417a80590006002403a82f509a602b44ec8495150102b629b8a5080eb03b47998a4080db0164001800901fe01b405686f3064e01d41a18a3f145e0b8c1ed9009011d01d6056800311d201d42478a38815b000c10e84d303a60c1403a80ad07b6294400b8a4e815b1f9c3f488851f0e09146c28a4e80eb080c10e811705622b6c09a803880db10ec02c8003001206f410e84d310f601b4030808f015a28d2036c741105e258202cc23b00b201b400e805900da297c7bb8881101a03fc17189bf14a901b602c823b000600240de821d09a60c2443d8a5500da1c34275849514ae138403a8cfd10663dc403f84c3252a21d203ac70d064e0c240de80e31f4a1c4443a80750b96187c45e8770820f125452b406d8006002402c8a6122a606f410e887b14aa33f441888851b0a0d8c521405989a60a9c24a8059020e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c26e82f526aa01444f14075800601b403a8085184201b403a8085011e02660018c26811f000c2798a8b15da2784046c44b03de2edc1b18b46810b000c7a892bb184501d603a807f80062e1203ac00300da0c545c1891f170e19bc2798fe1056e22244478f710f3628ec18184dd062a11c470a406d80060042034c0030bb6054a02cc003178a2dc41538c04808b000c965403980060eea00fc003162e026452d401d80062e5c5f5828114b5006634786e4802f49fc9c840098532245c14b81f105a20b847e381e8800f108c96840038836002400c80170006001c00f821d003a06f443d809b008a108c06680a1007212f402c84ef09a613fc3b0883302063dc491680e5058204b202ccbdf031e2da201cc41b00710116001801f037a087400e887b000e025400b8019001213bc26981db083613fc4198f711e8600e425e82fd008a36047c38cb5087a0b440f08629066610dc02c836d09de134c27f88331e8632d47b8922d06061ba4418895d16c22e4c1208319059a04243c1893100f60cda02cc2b90d2208043138171033500e627784d309fe20cc2c4803923b6253a01cc1bd09de134c27f827713f220ca00ec0170006007c10e8019001213bc00384d3083613fc41888331e7a3d0c01c8069003a01d40018bdf031e2da40fb82bf0a6a4d2200ec06900320024277801d00b101a60038039001213bc2698019083613fc4198f71002e000c00f81bd043a0c240b7801d12b6080c0fb82bf0726027c166922b086a040c56d812d01ca04e4041899d187a23f444e837300d100e600484ef09a6006420d84ff10663d0c00b8003003e0874003803902de01b403acf87060a2314466406d97be124c5e440398032005c00e8bcb09262f8200ec00909de134c00c841b09fe20c44428003003a007a00bc0070006005c01c803d8136003a01cc017000e000c00f81bd043a006400484ef09a600e437c841b09fe20cc7b88f431f0e36049168cb5059e0784072862904ee4dcc22d805906ae0b042cd92a1032a1b8c10685ad034100e600b801f00320024277800709a6000c20d84ff106220cc79e8f710072162469f806d007a4d22036c21d057207dc3488b6900464e44072812d0182444c14485f1040e1ea42564039801213bc2698019083613fc41988091ee2007c0038003061205bc803864f0b5e00e45eb90b9068e110422d85a516d500e60038003003e05bc00484ef09a613fc4188885003200767e280850725005e001801f043a002427784d3002e007402181e2803b000c00f81bd043a005c43d8007003200242698bc90b1208bc01c40178006007c10e8019001213bc26989d709fe20cc7b88f43002e002427784d30032275c27f88331ee2001c001801f043a007469f806d122a00f2036cbc9007312345f3401d8a7206f4269816f003a03949c882fe803f00e4001801f0136001c0078003000e002400f929f09be006427784d3038a14ec418806d00ea3cf480f808c80eb137c04d883110663cf47b88f4308ee48b425f833301ca0d7403f406d906220cc79e84bb04c5007e00f80398836006400484ef09a613fc41888331e7a3dc401c401f803e0064004800709a6000c03680750466106c0038019001213bc269800309fe20c44198f3d1ee23d0c9168c59196a0394041862926e6116c1ac828500fe0234166901f02061b24131408d881a2bfa03fc117044e046c081802102fa0504050808080eb0c24449828480db006400484d306421c5c128404589262f7a01ecbf5173614cc36440179b02005c916401f8032002427784d313ae13fc41888331e7a3dc400f80399bca03ea00fc00909de134c00c89d709fe20cc7a18f71000e000c00f81c5060632d437f922d18b218a42d780e50106116c425822103d5007e27784d313ae13fc418888510660c24327889304ca032c11c8427085500663fc800980060884004400f88460d4c1fa84cf07ee30b432280188013134c0018009037a007c20d84eb001e026c43d8a5f09fe225c41985af1ee2420c021895e801f007c2758a550072007c001800914aa13ac20d800709a605bc53085e509fe15644188a431f4e27cc007401f8012007c0228003037a21ec01e84eb0006134c20d84ff10663e1c182806d06da28da036c83b0fe206444194045800606f443d803d09a6106c1f4804389be02547b88f431f0e360423b84310666210c7ee403d8006134c29b8f2d152a20ec25e87f1008628fa00fc009000e007c01e82f509a613ac796883306da31ac536403d89a600f49d586f9000606f47b88f431f0e36047958cb503c20394314845b26e60d5c160859b271e1b8c39f81a10e4216b201ec4d32756000c7b88f431b02005c795401f85ea000c01e801f14fe143c07784b7147d007e003800302de134c796801f10663dc494184b712c100f617a8003000e134c01e8f2d0a6e143c419883b152a03947b887f10de60c9c9b28083008628fc1828203116a1ab484191bf15b6153a021c0030eaa0d8c527403d800e000c18490070b5e13844a5864f02de06f42698f2d106620ec7b888090fe24d94795808301ca079c22d845900860d1c218842f15b6011400780cd05b202b420888b50eaa42e451a401f8a6e2a0200ec3090c9e1d2422d4017996a212c82c4009800e134c0018009002e106c275801f0a4a297c01e8a5309fe) (ReplayFast.packedGroup 6 0x220c8c985af10563fb47f180f3029a078404d861682c7058c03680cd245a1e444418f710fd2137409e82f5068e1bf43148219027208740a092c70eaa06440a5842d08aa047c34b9084843b0d1c03680cd027a0bd426e922d0f22220c37e8219027218a47b887e9057e0874092822308be1a5c11682970dc606649b6422385ea088a10ec06d019a04f417a84dd245a1e4444186fd043204e47b887e9043a088e0f7832e843b0afc1bd42198c5218d431981411eae0642103c39b0f1e3e640ea4003800646c20e8c00303a101be001806e840b000c98e420180064bd20fcc003233107d600192b483e3000c97d41ef800643b20f6c0031ced07a600188ea83c7000c55041e18006289a0edc003169107660018c1483af000c60941d58006126a0e9c0030939072e00184a08393000c25141c580062c220e1c00316ad07060018ba88377000c5d041b980062e5a0dbc003176d066e0018bb8832b000c5dd4191800629ea0c7c003175905f60018bda82f7000c59b4171800630720b7c00315c9058e0018a8282b3000c5f141558006308a0a9c00314c905360018a708297000c5254141800628ea09ec00314b504e60018a8a826b000c5e8413380062f12093c00317d5046e001891e822f000c554411380062de2084c0031701041e0018b64820b000c5c340ff80062aca07dc00315dd03ce0018a1081df000c56a40ed80062b0a075c00315b903a60018aec81cf000c59640e380062c5a070c003168d03360018a8c8197000c60340bd80062fba05cc003151d02ce0018c2a815b000c60240ab80062dc2054c003164102960018aca81471ecc028c4f900a1028615e8efc81231a748fa408b80062fb2042c6f50dee033a03ac161060a3dbc3239018807b0b3c82b4011800600140898003162e296c01e800316ca00445f6879317d500f60018b1717c6296c5b280030bd202bc3928de517a21e543cc8f710eb64a0c0458bdb007a2f1200fc01f000b000c002801100ea005c5c38c23151a02142258bb8810b000c00880850122000c0088b87000600442f480af0e4a379460a87950f32026c7b8875b2506022c60e800f180d02160018011010a02460b58b48810b000c008850915dd005e001807503a200140428017123e2e0c51d8b5709ea0cec12a81ef203e2aa414f81e50f2a342c0b28f431f0e36044628cb503c2210c0b18b790c5210dc04a80cf034208dc0104017800601d400b8327010a43b40e88091037a028c14f82a114962ec427c92c70f2e2eb43ca904902860b9c0508103118a083c0968ba9030a03ca051c0030122071c26e90ed05ee01e45258225224229ec19681330fd216ec0218a708123000c87680910542292c19d8ab28123000c0e4407989ba0bdc3749355215e491409987e70fd218c431d85b10b761eec6208f71245a039c07582410f0601e4048876d0e8a06ec3a580a90bc605ea00bc003014a071c04290ed03a2001400b84f901460a8497d894103dd028e00184f905ee1ba49aa87e7188207bc0518b3e802f000c26e90ed05ee1ba45138a4b1fc60a841128747079a1f9c3f490af02ae1f3418b8079002e039407581b9058246ca042c003010a247c5c18a3b09ea0c4c19d83410fce1fa479e9049014f07040a140a5800646c426e910114222b9455088eb04510216002807502d601d400280850006071c8d883250d220ae413682f70dd21c5c0e886b109ba02947f184c5206a1f9c3f485af0b6216ec2db863118823dc43cb8c59245a3a9404180e701d609043c181b3036e07b404882d10eda0a540ec87450e9621ac33f836f1d39029600191b10572289c59f890309ea4b1c59b80a30f2e1e54824814305ce028408188c5052e0a640968b2d05c2101a051c4f505ee278c9aa810b0fce1fa419b8f3d014a4122042c0032362137488080e880eb000c0e88011000a01d45c38c2318560bc418a84f3151a18fc0428b49057208143f3925106c62bba03ac0030146029c03a8b88814f000c98e8f4f011e40b4001827d1849028e00182f703a21f8c00180110e7e0234001931d09ba3d3c8808363000640b4578408f800640b4547408d80064b04766408580062e1c022885b177101d60018b83147641bc5ab40058006001403a8011184e0cec5454075800601d40088b8318460a9c0474075800a000c0088075010a023400190ed0a810216001801100ea0214153893b151a13d418982f326aa278c3f381031e7a18dc824409f8e863982046ca8d05022ee2042c003054e00440428a8d029a2d22042c0032362150203ac00314760cec5c34023867607545be4005800600146108003000a02140368c2715da278454584f501190016001808500da0a9c002808f18450016001808500da008c0e889e915de1d0c5468c4b177200141b18b48800b0c4c15393550fce3cf482484f505e2278c08580a31d4e04ac7108dad092203ac00291908047021403a806d00060a9c26e8f7710ee220c7d387f1091612444a6935514ca28445478a2709e2008c208842314e216ec1de910708c6102c20480a11285008e00182a71eee220c3f89355129a289c5088a6514f621f43e4863505e2008c10d8a4b14e2449c2dd83bd082a357c156408f9eee220c3f89355150502160018b85000601b45c380031706000c51d80031552247c27a8c4b03de2d5c1b181e480a3)) (q (ReplayFast.packedGroup 6 0x2aac0e884fd0d1e09b404882a1012e05041178022812f0b04036809710c6117497b848121a612bc261811d04063eec4cd8666812f0b0403681d10352042413c81571dfd02463588ea51b3601bc74e886303524a846a58017073a3a6a003c00100da076c00381f103c62aac00184dd0b7a0caa003c00703c9000615f809100da022c000858701c604f421a812d023a0b4c28480ec812300042c3892f049a01b40df82f70dd2318419780ab00331f9c3f48f3d18820292000c06d0d1e03940008535125e10d48f2824d003247340df401980da04f404580e3015e174c10e80ed0f2a0c1411081511e863f6449a400189fa000404885030be2195491582430d1e00647de82090dc6005c2a482408033000427e80910a0617c432a922b04861a3c193821f086a03e43718adb0a96127a000c00101f203f400c868f012e1b54497899b002e01b427e868f0b2e084486c80b70e6a4db40d18419134d02de00b84fd08c20974817898d083209cc0fc8f1101123a5435b8dd0812f1b8c87580ce8003005c34780010dc6097c87581810359000600c8425082224bc27e868f13361b5405b873505b60b749b680010b0a005c0368591012e068c86482410b5e184485e885704e21fc40cd81c51fc606e205bc92f0032266c21280f901fa13f4394825d21aa15bc81785f9098643642d5825323c203240d4401989fa1a3c05b914701ae0064817842511c21e1487580c723c1035e10b80b7002e01b434786e50dc215bc875865501ae168c85e81330b9a3c941224119885a262484981190261061e34488f682ff119c2328e3e826f38e42348ebe819f05fc1dc801680030004425843d00c30f7c7ed402181e601b439f822b03ee0b0410f81870b1a1374189823b00da13e40308095041e32d497c86290b5e40fc21b81a1019e48ac1188237026e00843ca884319c9083e16082e680c31374189828703f203bc030919283ef07a411581e309f20ffa0ddc0a9068105e636a819904cd054e110806d03b603340499393013606cc7b7413382c2088416c82db1926475c14040cb845614240ed40ad876e05e400b40338c2a00ca055c0f3027a0afc05582f500da088401e80cd03ee08e429f40ab81e604f415f81e100da088406682391fc5005e00b813281530c4c63087e70fd23cf405240a78f2e01e2052c4f90626029c8204059855e1a4a00bc03500da032c0a98313115202ac05481bb18c202941108059046a005a055c15300da032c45480a902a60c4c03680cb18c2029405582a1041d02ae03680cb02a60c4c63080a5044201e42df83050155016603680ad01960164054815306261504107c4b70155016603680ad01960bdc1888059041e06ec152822c80b30c4403680cb05ee0164116cf5302a5083e03680cb05620c141168ce5253a054a101c6e10c3a1b920a1c6d308fd042e27a831305ee1ba48f8832f0fce1fa479e8c411ee2050c62c810b071d06f603681db044205ee07181e306760782003c003000e14640734007800e4b1c0bd4007847602040708007002f245400b40819276038a030c259028900f610186f3064e46fc56d81bd0442083c03084bd060a02040c2850b0079064e0c9808a850f0bdc18080ec850b0bec17a8106850704340aa42818ed2026c7b7427f864e090c1414257a036395a042c08504ad09f62de80e884f316f40824277864627fa0b8d28302e109ce2eb81f91db109be2b390f484d71bac37480b2840f111c1034269826a044c15081c084cb041c0be92c70115098e39f808c84b31364229887f101616ec20a90b9077a22043ae87db087e441a0bcc17907460e841c58dc482f305e41d383911e09024e036809284a321cc0a6424f90ee3cf410e41bf837e0332126c1ef01c60c7409e41bf858a076a049c0cd03b21c940ed4081837e024c04083c30ba1092e91381b8848f3b249878ec4848b07e42eb842508323c52120d3a7073a0e4475442398fbe1fa2119d123105508ae03680fa821304142f681088453144491842278b7a3d1441542238d162292017c02f00e9086e110809b03b907fe3a8822a832704d489780ec82db1f9c3dd81fe82d301b43a1409782d2064a01ec30505da0b940b680970079082e066813d029a13742dd8003098901a63a181f500d1058e2dd80e682771b4c7e7403d85a24862007c163001e00f209bc167096e05bc80f80fe80cf41dc1be89ae807b00f4033831300da076417a91b70fb500f6036808b026a48b43c888831189003e0b1834700da003c3a1803d0116026417a82c508de076c09d81370996135c04181710446082c0658227043e16bc8f0884513620f8a105c4230436082a113c06d01321d0c1a380cb0832087c1138e2b1afe389c2a28389018216742bc8e2484470d1c03683d90196162c111403d868e058c007803c844f04ac1f185730b3a151c2a28f1f0d863b7a111c39d1ba900f601e8067877e48b201ec127237a0d2c88c86290c6a16bc2de817d020e03b407e809b24dd003e1a3800f044648b41a587870b5e16f479e93a101da026c8408429007a0304211821d026606f4310820f0332019c1bf422386260d1c8e6800f80da022c17a84f908de04ec09b84d7010605c4220800f000a08bc48a80b3008a24fa10ecde501c508660ac901f0371058e0b1846100da033409e82f5000a48b47b887910fd2) (q (ReplayFast.packedGroup 6 0xeac728802b03be465c72e87670a8e0192013c0230d8a393c087800f004e0ea47288207030d009e01186bf1cba1ae472f86c51c9e186c2c2800f0d62362406781150aa6384c01391970ece019641181490289008e07e81b11b120194716804b0046397c7bf806f1ca6044c09983ab104a39443b5802b232d044e6c480231cbe01bc72980fd1f7a06a2087c1611b11008e07e8d8903520494709810f0226008a087c0fd08f216646c480651c5a012c04f8e5307563944015810f232e39743b388230262052621d8180824b03f40329214822736244698cad021203e400b80731ca639441f283df1e960df207ecd8900ca38b402580fd1ca604ac709802701a2044c0538109002e395c0398e5121e243746f18dff00ee067c0cb81491c95044e0328e2d0256384c6c4802701fa394c02581130756394422381250261044e6c4812b1c26009c07e8e5300ca38b40258e5703da39441d48073029a3dfc8cb8767104604c4224860704ae39740898e58829b36240958e13004e0194716804b026604960a6882480cb36240b08d89029e39440328017024a395c1d691890ece208c099846122ad053e0928e571b12053c6c481251cae0eac0b0c09f1ca5053e07c90bd1ca504a67fc8e5e824b161409481b081fb027c6c440ad888e0512007c00f1cbe3dfc35e818b1c59003e07e80ad1b12027c72983ab1ca2118409280e5001d02b672b86b91cbe02b471684671ca6118443581aa815b02b46c44125815a38b4025809f1ca60eac7288573025a0ad40ef90791cb902b604f8e53015a32c204fc09f01f102b604f8ff91ca5027e04f8e2d08ce063204fc09f024a013c7098027232e1d9c411814f015a397422481310d86062a0a7ce13004e0d9c716812d213605dc72540ad82c215f41b380ad009e053a0c5c1291c9d053e30d86cb0ec6409c0398e61029e063a04fc09f1ca20ebc0c581b0831b058404f8e51009e062c7278191075e395c362818c832339841b38073015a1524367818f1006208c09981450d8610ec0c08e5c831f04842b2856d0802396c7258dff0e421fda0c5c18b1cc106362af81331fea04820c5c1610da205a20c3c12b1c25060603687ca82c3013c72f8465051e01bc40188070d621af435a88230ed6393c72e8145087601b48cb85db004e096c709410f888a043c7cc8130829f118423386ab1c5a0ad414881a8813f00ac027809f0ff605363b59196813f0d9c1a383b5021e397404f86b10d9601bc72f41138b46053a011c0a7002e395c0118e50813f01b404f40ef81de06040a681c102260a9418782f7065a1fa411081611b01044e1878112829b06040a6818702271504089418781de01640c0414d862605320c0c06d03b105de0cf80ac82e722a409c40a983d202a20b8c28702e21bfc2de80ed115203ca0b8c8830fe221dc79e81f302db3f8c0484009843e01b4004821f037a08840b68171027a20ac43b87bb130505c610f8003044231840b6c1e901da08ac07982f5000602a4197416581da03fc0b7825501e50546076816f23e203ca0a7c577029d05161c081d482670e040e5413187020722090c38106e1005e1ce8016823b106400b411b892e005a08cc399002d04261d1801681fb124400b40f98722005a07bc38d002d035e1c5801681ab0e2400b40c9870e005a05bc385002d02d61c18016814f0e9c00b40a58b16005a03ac2bb00e90276000896c80a7014c1374071844210a200dc0150035011626e8476804b108c0c540238a9205ca003c395002d0006003802500da00044748264800f1a3c00081d1000e009402282850046140c2ee807107da053422f823f122a0354106817680e30c4c000802300e20a1419783130fd2318405340718282046c0dd4025800e01b40008071004a099404e800700e2009401180a5258e0a840c7409d83de001c038809500020a14011850303a213f40a081c302360cec27c8117015249ac14f82e702ca464c12185af030e027445f407180020a1401180070a06177427e868f09ba02d421d87b106ce02dc0f780710282044c22984f9028901c60f784dd00e207040a6826901ee01e2038c45310ee220c03880c8816f04f4083813509f210541de92c91f7e102205ac02300020a1400385030bba02d41f68134816b008c26e80070a06177400084fd0d1e02d4134845310ee032415080b7028103260a580b789f2105423d40b583de008c00080b5014b07bc011872b00f2029205ac92902250296052814a812f041c0dc873b02f9011609080b5031a09da011c06d019a13e40458001020a0bc4011804511c6278c3f481031ee21b240b8402382d6001e0368007001306fc04540078002074400380b700da00240118003038e025c0f281f100f102de00081d100da001c004802303c2052c052822f04a10296000814105420894890819080131a3c19289b7023e0ae4474891500121ce204bc8a90047000427e868f0de6008c09e4091843a04f2011c10701c613e40578261026a04640be824f0699001e00380e301da06d409e831d0002041c036808b0b7a09d43de8982800f001c001806d012203ec0da80230336117c4db81750bba05b49284091858200040e8868f012e045c0528091054203fa052c8e9258e03aa04bc0030002008c04b833b028213540c8409791d20cec0a54023800e06d4160800100da) (ReplayFast.packedGroup 6 0x6742a48547002e3ac4036854b0a92001c07d800f039e031c6f640078b2e015c003854b0a8e16f431a863301d647dc08b405784fa026200bc54b0b3210941e380531f7a001c2a485470a5e005a029c0070b32165c288800912a10136014876e802f005c02680b7088a36347ce8dae809b01346df80b71b91013607c80171ddd001e0d3854b0b32001a024cda101aa3ada021c599023900be01780b501ee3702017cdcd02323bca016cdd91e1a03547804025854a375a00dc16704c5000e136802f004a0124036804d0036000c17a8043065e00b43f38f3d1bca039c99081e28037013402482b500a6084400d809303120b4a029c06d004a0274002404d804a01b40264049804a01b4024804d813a059c0024049801201b401280490136027403a800480930094036802f04da010c01681f7004a01b419e833b03b500b6066893b0059010e0708173013100b600181e1019a03cc4e481b5005a1fa2012c06d005e010c04e8011004a0d8c076402580da02740ac81270116122c0be8009064a44bc09a8183056a45ec04a801d268206a401282148087059c021402d86061ba47b88f430e9a48b462c8cb51c5200b406980f10c5607fa021c13d01c60c74497815900da022c05780430ba603b2021c2b10012487c824403780da022c46288771f4e07ea017c037008604f40b580e3099a00040ac84f500da022c15c813d063a0024017855701d9010e000816b0021010600484dd06063d0c7f6882b026a010c076403782d601b400082b900221334081803300060044004803518c202aa01ac2f5269a0cec3f4810b0fbe05ba019c00305ea033448281548063175c0fc8ec880570a2c0ee40279ba603547844023826a03bc0eb401d856a060c8bd89510ae215bc44d4015803a041a009c08101c1002e05e86790371001e013939b08c2009c00390dd006615cc011800f028e3f2485e800b008e004c9af802b1b3a30e46d28d7b1b0600dc2a180151afa111c06881d31042207c4098fd50e321dfc1a890e700ee01ec85b811107a608f4124883f063219f200ac02b0ae63f24005935f1b3a150c01b8fbd1b2642f46c18da5002a051c01a80311b5601246d4825b020100d601585731f92002c9af8d9d217a151c6d48445006a0102024c44504f615ac30a851f10ca204c42e878921ae0d42020cda51b3a26e46bc83d5039e2b4c56f84b923c2050a015c5731f92002c9af8fbd217a118486e80171d5a38dc702802b0062151c758805d1c3600d46f6815d0f42012201ac5731f92005415d90ca805700a47568e371d023acc29e827b0ad6015c3d587ad1fa2209c0af851f0d0208ec75886130a8e1b643324013804e15cc7e480471f7a42f400390dd0066008c2168041002e004c2e6803521e238dc7028e811d66115413d86d9005500d62e6843b08c207ac01a804d01d21b640958f48809b003c01481cf1d0a022471d806b206e015a01acde91be200d46ef40138046009c0198007008215cc7e4800b0026003c09d8017005210ec2308ead0a7a014c0e988211fa205748118c9f1bd901067de90bd21ba30dc61d80410f4e013421280538da610b49d185471f19013603080ba8083364c6c18d7b1b5609ec020802b827206dc057827701c1001e0038549004e15cc01586db0b3900d60e980570cf62092003c0350212001c6ce40359b42005c7554033804e15142b983ce804f00d401380f9016e36742a4803307ce01342ce806d1345013607c80408067009c07c8035001e369401980418db636b2019c0f9016e36748788d790a9224646d385650b3a15d46c9815d00b61e7c2fe90de804f00d46cf80171d52152401380318da63e32013c0171d521524011800f1d7e009c42780310876010470e8ec10db6167428d806500663af2013c0171d5243c40f583cb1d821b6c0744023801e051c3588023033e00d4026805301f2005c75f80271d063aa42a3856b21e224647608def1d76427428d80651d720f2c29e815d0b42110c3cf866d0e95014e01a811b0d62364c6cf8dab0baa1ad46ce8dad1b5215248788919213a35e46d3851b00a63694032c3e71001014e2b6805b028e14f40ae85a10f3e17f4061866d21e5013601a86b10ae201346cf80b720da3672026c6b10ae203e400b906d1d5100d601a8da101f23ada01ac0d70212367a015cdad02123b0a013cebd0d6a3afa011c5730d62003c0cf80231b26009c6ce8007006e150c6d090dd1af6167428985450a8e36946d486b51b5636b401580351b4d00ae0a3856700a616843d5867b0c5e1e8a011c19f0d62005c0118fcf1d01008e01180170212003c0a3802700563aaa01ac7210a0100ae2b9909d1d621ad475986b10b3a1514756851521ba33840cf811b0056381435882bb056a413475782130ace014c0fe85a10cf618bc57d402b8ae6167428a909d006a4e9415a86ab0c323d2a013c6b11f9d008e00b86b11f9e3ad2007cd8900461ac400780a7021203e400b8e5700e6394c728857320d9003e00780231b12012c026804f1c5a392c72980271c9e067c72b86b90251009e6c4804d1c96013c7298581009638b401186b10d861af472e8fcd1cbd003e0138e571b12027c72983ab1ca200ac01180651cbe1ad472e86bd1c9e003c358806d232e1d9c4118145015a10ec7858e1280cb36240b080271cae008c00786b11b12)))) (q (q (ReplayFast.packedGroup 5 0x2c0368017000216d4034801502a5005e0088033002b00243ef802b04361e543f4816d02c5004e00a8013001201b415c845f00061cfc2cd88e70032019c131832302ce088c6a582150182005a00ac013002a0066001806100da01641b1805b003d0056009800900da005400382b50352006c00880051a9644f400e8019032600ec1f7401b8026000c004806d00350056004806d00b60c8c1a7811f056a00fc096401380a605a4010824d001601b400a84fd0092071c108804303ea004c03780f50416024c0118929006d01be0b4800900da00e2024c021009213740b8817a809301b402480cc802b014c0108015042201bc02b803380e200ca029c021049a002c004800100220afc0298071060601743ef87950fd20cbc048407180da0334141819a80bb01b49858053001600040088057015605440f180ed03d204fc1ff40538016000400882bf049a00cc02b80ab00a6078c07681e902de13d41ff405380121f7c27c9220806701b4019808a8043002c010805d007a014c02a805700df059407480ed054a03fa029c169064e002427e80251176014a02ec02102d2002c00a80070049005600280148043002c036800100aa015c0108005027a06e4020c15904ca407c020879480af20ac43b8f3d00ae086409e405783de3182010c00b007a0c9c00480ed000e1644010918f04fd0156005806d019a022c0cd8155000a13d4086803d00ae08aa024c06d0195009619381cc803301b4114800900da492c92d883d0b4e09fc42f800b80c2002c17b804900aa006405c808f09ee009444881390fe21d540a082330155006617b806d04d60cec00c934c80ab018400582f71e660652022c4b7000900be036802e801706e409e804502b204340248ffd008a056400580bd09ee012438d4045817a0184022817d00c21374181813d017a06e4004806d0e7e01742f2823300aa222405f80ed026a3d0c2d7809b069a041c841808c808b10b403784df00ba0114444406f80aa04d2032c00900da3a9c15d803880c301b404591fb0165005600a815880bb49dc125403f835206bc01f913c80b7027439f886d005f00241314017805e005a02ac3031fda21fc429880b10ee3e9c44285bb0dd2136c1de9111082a179427b88f51f02069474c865321721f843048409010e0324235805501621dcc090405786260fc2021c053000e0c9c7c680430e59014e003894880930804102813c8027076c00981e4808715bc86a859c805b05fc09b4027872e1e8406c4007808615242cc800700a606747de80491d55005e0138efa800f15242a285990b2e014c7de800702d200b2003c5450a961664212807100a6) (ReplayFast.packedGroup 4 0x3ca006c2c1001a0154036800f000a0102009c0830136005a007c0550012001c050801b0012001c0508303067602a49a6400d80aa00240a581b9006a0012000c0010015001e0038003005e001c0c18012800f004c00f818500160c9c00e8015001200840068123025e036c06e80df000e21ac7608dad00aa00247108013033e3a9c0cc800f0052013c8c28027009a1d940128fd100463b22012c3270026002403685d71f2620f439788bd0b361b2c75890cd2211001e009819f000e15d403681690daa1b3c0bc862706160212010c01303320024007800b003e0c9c00e819f002a01b40108dad1d4e3904025802900d6013403887651d9e3f440118ec91f2620f439786cb1179008e2db85bd2045008600f801d0026005400481690d9e166c7de802d0042015200fc01d0026066400a85750b0a002403688631f76011c031805f001e004411d801f02d21b3c01681550043015c0b7401f801236b47608e411c1200a403580710eca3f440ad8401044d00760098199033e001c0058575001201b400084fd003216740b488631f7647946d68ea7008e018c0078f390a5a0134767401b80ae03b200ac013033e0054005803d0026002400381990032001402a813d037205646c08956803300040b48024802f23d409a4015802615d44318fbb00c6)) (q (ReplayFast.packedGroup 3 0xc00681f5001e07bc002800b80da026409c807900fd0016001800b00020034007800509fa05a419387310cd60064003800900da00440cd8105118205d44d5401183de00040fa81c7002215040a0401180f2028a007c00d03ea0a140058169001201b4045813d0372049c0838013012e1ba426e83190c6a3ddc112909510ee21f43c180e50f9a1f243ac81b30aba449c0ac815709fa07ac0f382cf0e621ccc335869d0d3217ac3638243018a27bc052400d800e002403e40038006001c004806d00190006003800900da0004001800d8962098a000c001001a0024003801101420174019400d80aa003409e804500ae) (q (ReplayFast.packedGroup 1 0x2941ee84230072019412382bb1eaa1b0441e865f1d9d000e001800100da071c00681f5001e07bc0058005037e137449384b300a20502002c001038e) (ReplayFast.packedGroup 0 0x40368003000a026409c8127067603a2002c169000e002403680311d8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32829 : (runProg 6 (evenMask 217) (s32829,get4 s32829 0) p32829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1171 u24 24),(R Z5208 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1984 39),Z5777,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2841 56),Z7087,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨Z1383,(R Z5297 u79 79),Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R Z6188 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3023,(R Z7568 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R Z510 u78 78),Z4393,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3183,(R Z7762 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z960 u20 20),(R Z4552 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R Z5633 u112 112),Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z6766 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z5226 u79 79),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u56 Z2047 56),(R Z5854 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R Z4203 u79 79),Z300,Z300⟩,⟨Z1414,(R Z5426 u112 112),Z1414,Z1414⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6278,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3044,(R Z7638 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z558,(R Z4450 u112 112),Z558,Z558⟩,⟨(R u29 Z1569 29),(R Z5546 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3242,(R Z7848 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1026 84),Z4599,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u44 Z1835 44),(R Z5667 u112 112),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R (R Z6821 u24 24) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,(R Z5246 u79 79),Z1317,Z1317⟩,⟨Z2146,(R Z5996 u68 68),Z2146,Z2146⟩,⟨Z2970,(R (R Z7342 u24 24) u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4232 u79 79),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5458 u96 96),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2323 109),(R Z6404 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R (R Z7659 u24 24) u64 64),Z3067,Z3067⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4493 u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5574,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6612,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u93 Z1077 93),(R Z4656 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z5710 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z6847 u64 64) u68 68),Z2754,Z2754⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,(R (R Z5267 u79 79) u96 96),Z1354,Z1354⟩,⟨Z2189,(R Z6056 u24 24),Z2189,Z2189⟩,⟨Z2994,(R (R Z7511 u24 24) u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),Z4334,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1493 93),Z5492,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R Z6454 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3101 u108 108),(R Z7729 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4527 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1761,(R Z5601 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6683,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3341⟩,⟨⟨Z1139,(R Z4697 u112 112),Z1139,Z1139⟩,⟨Z1956,(R Z5737 u96 96),Z1956,Z1956⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6931 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R Z5212 u79 79),Z1181,Z1181⟩,⟨(R u39 Z1998 39),(R Z5782 u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7117 u24 24) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z257,Z3882,Z257,Z257⟩,⟨Z1400,(R Z5302 u79 79),Z1400,Z1400⟩,⟨(R u44 Z2244 44),Z6214,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3028,(R Z7576 u24 24),Z3028,Z3028⟩⟩,⟨⟨Z529,(R Z4404 u112 112),Z529,Z529⟩,⟨(R u93 Z1535 93),(R Z5527 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6512,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3200,(R Z7775 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u84 Z970 84),Z4567,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,(R Z5646 u112 112),Z1822,Z1822⟩,⟨(R u56 Z2639 56),(R (R Z6794 u24 24) u68 68),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1267 29),(R Z5232 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),(R Z5867 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2946,Z7285,Z2946,Z2946⟩⟩,⟨⟨Z317,(R (R Z4210 u79 79) u96 96),Z317,Z317⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5438 u112 112),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2303 45),(R Z6290 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3048,(R Z7643 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4462,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5552,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2518 113),(R Z6567 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3246⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),(R Z4603 u112 112),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1845,(R Z5675 u112 112),Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R (R Z6826 u24 24) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1324,(R Z5251 u79 79),Z1324,Z1324⟩,⟨(R u44 Z2152 44),(R Z6012 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z7390,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4236 u79 79) u112 112),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1474 29),(R Z5463 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3079,(R (R Z7681 u24 24) u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4502,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5579 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z6628 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3319⟩,⟨⟨Z1101,Z4667,Z1101,Z1101⟩,⟨Z1928,(R Z5715 u96 96),Z1928,Z1928⟩,⟨Z2777,(R Z6853 u68 68),Z2777,Z2777⟩,Z3566⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3855,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1358,(R Z5275 u79 79),Z1358,Z1358⟩,⟨(R u44 Z2199 44),Z6092,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2998,Z7523,Z2998,Z2998⟩⟩,⟨⟨(R u14 Z466 14),Z4346,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1497 93),Z5497,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6462 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7735,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4532 u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1770 39),(R Z5606 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3357⟩,⟨⟨Z1143,(R Z4701 u112 112),Z1143,Z1143⟩,⟨Z1963,(R Z5742 u96 96),Z1963,Z1963⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6959 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1196,(R (R Z5217 u79 79) u112 112),Z1196,Z1196⟩,⟨Z2030,(R Z5802 u112 112),Z2030,Z2030⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7176 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1406,(R Z5310 u79 79),Z1406,Z1406⟩,⟨(R u44 Z2250 44),Z6244,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3032,(R Z7596 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R Z534 u12 12),Z4422,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1555 29),(R Z5533 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6524,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3207,Z7809,Z3207,Z3207⟩⟩,⟨⟨Z981,Z4579,Z981,Z981⟩,⟨(R u44 Z1827 44),(R Z5654 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u84 Z2663 84),(R (R Z6805 u64 64) u68 68),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5964 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,(R Z7320 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R Z321 u8 8),(R Z4216 u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u76 Z1442 76),Z5447,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),Z6370,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R Z7649 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4471 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5557,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3260⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),Z4614,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1865 u108 108),(R Z5693 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2736 56),(R Z6835 u68 68),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1330,(R Z5257 u79 79),Z1330,Z1330⟩,⟨Z2180,(R (R Z6026 u64 64) u68 68),Z2180,Z2180⟩,⟨Z2985,(R Z7502 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u1 Z408 1),(R Z4247 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5472,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3085,(R (R Z7687 u24 24) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4508,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5588,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3326⟩,⟨⟨(R Z1116 u24 24),(R Z4674 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,(R (R Z5720 u96 96) u112 112),Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z6858 u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3861,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1368,(R (R Z5280 u79 79) u112 112),Z1368,Z1368⟩,⟨Z2215,(R Z6122 u24 24),Z2215,Z2215⟩,⟨Z3006,Z7540,Z3006,Z3006⟩⟩,⟨⟨(R Z483 u12 12),(R Z4352 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1501 29),(R Z5502 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6474 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7739,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z928,(R Z4541 u96 96),Z928,Z928⟩,⟨Z1789,(R Z5612 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z6706 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3382⟩,⟨⟨Z1147,(R Z4705 u112 112),Z1147,Z1147⟩,⟨Z1969,(R Z5750 u96 96),Z1969,Z1969⟩,⟨Z2828,(R Z6980 u24 24),Z2828,Z2828⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R Z5222 u79 79),Z1200,Z1200⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5838 u112 112),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2916,(R Z7227 u24 24),Z2916,Z2916⟩⟩,⟨⟨(R u72 Z286 72),(R Z4195 u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1410,(R Z5420 u96 96),Z1410,Z1410⟩,⟨(R u44 Z2259 44),Z6256,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3037,Z7625,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),Z4442,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),(R Z5539 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),Z7835,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4587,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,(R Z5660 u96 96),Z1831,Z1831⟩,⟨(R u84 Z2670 84),(R (R Z6817 u64 64) u68 68),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,(R Z5241 u79 79),Z1304,Z1304⟩,⟨Z2133,(R (R Z5983 u24 24) u68 68),Z2133,Z2133⟩,⟨Z2962,(R Z7334 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4227 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u76 Z1449 76),Z5453,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2319 109),(R Z6398 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3060 44),(R Z7655 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4486,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5569,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6596,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u29 Z1057 29),Z4652,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5700 u112 112),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2747 56),(R Z6842 u68 68),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,(R (R Z5262 u79 79) u96 96),Z1348,Z1348⟩,⟨(R Z2185 u108 108),Z6038,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,(R Z7507 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z429 u13 13),Z4314,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1489 93),Z5480,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3093,Z7707,Z3093,Z3093⟩⟩,⟨⟨Z901,(R Z4517 u96 96),Z901,Z901⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨Z2575,Z6676,Z2575,Z2575⟩,Z3333⟩,⟨⟨Z1131,Z4684,Z1131,Z1131⟩,⟨Z1946,(R Z5732 u96 96),Z1946,Z1946⟩,⟨Z2785,(R (R Z6877 u64 64) u68 68),Z2785,Z2785⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1376,(R Z5292 u79 79),Z1376,Z1376⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨Z3018,Z7544,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4373,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1505 29),(R Z5510 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6482 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3158,Z7746,Z3158,Z3158⟩⟩,⟨⟨Z954,(R Z4547 u96 96),Z954,Z954⟩,⟨(R Z1813 u103 103),(R Z5620 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3413⟩,⟨⟨Z1165,Z4724,Z1165,Z1165⟩,⟨Z1974,Z5758,Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),Z7029,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1172 u24 24),(R Z5209 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1986 39),Z5778,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2843 56),(R Z7095 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1386,(R (R Z5298 u79 79) u112 112),Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z6192,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3024,(R Z7569 u24 24),Z3024,Z3024⟩⟩,⟨⟨Z512,(R Z4401 u112 112),Z512,Z512⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5523,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2492 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3195,(R Z7767 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z967 84),Z4556,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1819,(R Z5638 u112 112),Z1819,Z1819⟩,⟨Z2626,(R (R Z6767 u24 24) u68 68),Z2626,Z2626⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z1254,(R Z5228 u79 79),Z1254,Z1254⟩,⟨(R u72 Z2069 72),(R Z5855 u112 112),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2934 113),(R Z7247 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,(R Z4206 u79 79),Z314,Z314⟩,⟨Z1417,Z5429,Z1417,Z1417⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6280,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3045,(R Z7639 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R Z564 u79 79),(R Z4451 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1590 93),Z5548,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3243⟩,⟨⟨(R u84 Z1028 84),Z4600,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u44 Z1836 44),Z5669,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),(R (R Z6823 u24 24) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,(R (R Z5247 u79 79) u96 96),Z1321,Z1321⟩,⟨(R u44 Z2147 44),(R Z6000 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2973,(R Z7352 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4233 u79 79) u112 112),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u29 Z1468 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6408,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3068 44),(R (R Z7666 u24 24) u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4494 u112 112),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6620,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u93 Z1082 93),Z4663,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z5711 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R Z6848 u68 68),Z2768,Z2768⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z5268 u79 79),Z1355,Z1355⟩,⟨(R u44 Z2191 44),Z6080,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2995,Z7514,Z2995,Z2995⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R u93 Z1494 93),Z5493,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),(R Z6456 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u108 108),Z7730,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4528 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1762,(R Z5602 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z6684,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3351⟩,⟨⟨Z1140,(R Z4698 u112 112),Z1140,Z1140⟩,⟨Z1957,(R (R Z5738 u96 96) u112 112),Z1957,Z1957⟩,⟨(R u56 Z2794 56),(R Z6947 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1187,(R Z5213 u79 79),Z1187,Z1187⟩,⟨(R u39 Z1999 39),Z5786,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7127 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z3883,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1401,(R (R Z5304 u79 79) u112 112),Z1401,Z1401⟩,⟨(R u44 Z2245 44),Z6220,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3029,(R (R Z7577 u24 24) u64 64),Z3029,Z3029⟩⟩,⟨⟨Z530,Z4409,Z530,Z530⟩,⟨(R (R Z1552 u78 78) u96 96),Z5529,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2497 49),Z6514,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3201,Z7789,Z3201,Z3201⟩⟩,⟨⟨(R u84 Z971 84),Z4568,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1823 44),Z5650,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2645 56),(R Z6796 u68 68),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1278,(R Z5233 u79 79),Z1278,Z1278⟩,⟨Z2107,(R Z5868 u112 112),Z2107,Z2107⟩,⟨Z2947,(R Z7286 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4211 u79 79) u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5441,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6292 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3049,(R Z7644 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4465,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5553,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3255⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),(R Z4604 u112 112),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1847,Z5677,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R Z6827 u24 24) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,(R (R Z5253 u79 79) u112 112),Z1327,Z1327⟩,⟨Z2156,(R Z6016 u68 68),Z2156,Z2156⟩,⟨Z2979,(R Z7489 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4242 u79 79),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u29 Z1476 29),(R Z5468 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨Z3080,(R Z7683 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4503,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,(R Z5580 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3320⟩,⟨⟨Z1105,Z4668,Z1105,Z1105⟩,⟨Z1934,(R Z5716 u96 96),Z1934,Z1934⟩,⟨Z2778,(R Z6854 u68 68),Z2778,Z2778⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3856,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1359,(R Z5276 u79 79),Z1359,Z1359⟩,⟨Z2203,(R Z6098 u64 64),Z2203,Z2203⟩,⟨Z2999,(R Z7530 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z476 14),(R Z4349 u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1498 93),Z5498,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6464 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7736,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4533 u96 96) u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u39 Z1783 39),(R Z5607 u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2590 49),Z6696,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3359⟩,⟨⟨Z1144,(R Z4702 u112 112),Z1144,Z1144⟩,⟨Z1966,(R (R Z5744 u96 96) u112 112),Z1966,Z1966⟩,⟨(R u39 Z2803 39),(R Z6970 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1197,(R Z5219 u79 79),Z1197,Z1197⟩,⟨(R u39 Z2032 39),(R Z5808 u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2893,(R Z7203 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z276 72),Z3946,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1407,(R Z5311 u79 79),Z1407,Z1407⟩,⟨(R u44 Z2253 44),(R Z6246 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3033,(R Z7604 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z536 u12 12),(R Z4426 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),(R Z5535 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3208,Z7810,Z3208,Z3208⟩⟩,⟨⟨Z988,Z4580,Z988,Z988⟩,⟨Z1828,(R Z5656 u96 96),Z1828,Z1828⟩,⟨(R u84 Z2664 84),(R (R Z6806 u24 24) u68 68),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R Z5237 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5968 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2958,Z7323,Z2958,Z2958⟩⟩,⟨⟨(R u72 Z329 72),(R Z4219 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1443,(R Z5449 u112 112),Z1443,Z1443⟩,⟨(R u109 Z2316 109),Z6371,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,(R Z7650 u24 24),Z3054,Z3054⟩⟩,⟨⟨(R u14 Z688 14),(R Z4472 u96 96),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5558,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3261⟩,⟨⟨Z1042,Z4615,Z1042,Z1042⟩,⟨(R (R Z1866 u68 68) u108 108),Z5695,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2738 56),(R (R Z6838 u64 64) u68 68),(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,(R (R Z5258 u79 79) u96 96),Z1341,Z1341⟩,⟨Z2182,(R (R Z6027 u64 64) u68 68),Z2182,Z2182⟩,⟨Z2986,(R Z7503 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R Z4248 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1486 93),Z5474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6440,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3087,Z7688,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5589,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3327⟩,⟨⟨(R Z1117 u24 24),(R Z4675 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1941,(R Z5722 u96 96),Z1941,Z1941⟩,⟨(R Z2782 u120 120),(R (R Z6862 u64 64) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3581⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3866,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1369,(R Z5282 u79 79),Z1369,Z1369⟩,⟨Z2229,(R Z6124 u24 24),Z2229,Z2229⟩,⟨Z3008,Z7541,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z488 76),Z4358,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1502 29),Z5506,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),(R Z6476 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,(R Z4542 u96 96),Z934,Z934⟩,⟨Z1799,Z5614,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z6707 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3385⟩,⟨⟨Z1148,(R Z4707 u112 112),Z1148,Z1148⟩,⟨Z1971,(R Z5751 u96 96),Z1971,Z1971⟩,⟨Z2831,(R Z6991 u64 64),Z2831,Z2831⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1228 84),(R Z5223 u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5844 u112 112),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2921 113),(R Z7228 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4198 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1411,Z5422,Z1411,Z1411⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6260,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3038,(R Z7633 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z546 76),Z4447,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1566 29),(R Z5540 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6538,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),Z7844,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),Z4588,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u44 Z1832 44),(R Z5661 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2674 84),(R (R Z6818 u24 24) u68 68),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R (R Z5242 u79 79) u112 112),Z1307,Z1307⟩,⟨Z2136,(R (R Z5984 u24 24) u68 68),Z2136,Z2136⟩,⟨Z2964,(R Z7338 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z382 72),(R Z4228 u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5454 u96 96),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2320 109),(R Z6399 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R Z7656 u24 24),Z3061,Z3061⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4488,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6599 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z1065,(R Z4653 u112 112),Z1065,Z1065⟩,⟨Z1871,(R Z5701 u112 112),Z1871,Z1871⟩,⟨(R u56 Z2748 56),(R Z6843 u68 68),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z6046,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,(R Z7508 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6450 u24 24),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3096,(R Z7711 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z904 u20 20),(R Z4520 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1755,Z5597,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6678,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3335⟩,⟨⟨Z1133,Z4686,Z1133,Z1133⟩,⟨Z1948,(R (R Z5733 u96 96) u112 112),Z1948,Z1948⟩,⟨(R Z2786 u120 120),(R Z6881 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1380,(R (R Z5293 u79 79) u112 112),Z1380,Z1380⟩,⟨(R Z2236 u108 108),(R Z6168 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3020,(R Z7545 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u76 Z500 76),(R Z4378 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5514,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2398 45),(R Z6484 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),(R Z7747 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z955,(R Z4548 u96 96),Z955,Z955⟩,⟨(R Z1814 u103 103),Z5622,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6736 u24 24) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3417⟩,⟨⟨Z1166,Z4727,Z1166,Z1166⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7035 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1173 u24 24),(R Z5210 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1987 39),(R Z5780 u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),(R Z7108 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u14 Z255 14),Z3880,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1395,(R Z5300 u79 79),Z1395,Z1395⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨Z3025,(R Z7573 u24 24),Z3025,Z3025⟩⟩,⟨⟨Z524,(R Z4402 u112 112),Z524,Z524⟩,⟨(R u93 Z1531 93),Z5525,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6496,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3197,Z7770,Z3197,Z3197⟩⟩,⟨⟨(R u84 Z968 84),Z4564,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1820 44),(R Z5644 u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,(R Z6770 u68 68),Z2628,Z2628⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),(R Z5229 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5856 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u113 Z2939 113),(R Z7264 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4207 u79 79),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1420,Z5430,Z1420,Z1420⟩,⟨(R u45 Z2297 45),Z6284,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3046,(R Z7641 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4452 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1592 93),Z5549,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3244⟩,⟨⟨(R u84 Z1030 84),(R Z4601 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1837,Z5670,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z6824 u24 24) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3793,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1322,(R Z5248 u79 79),Z1322,Z1322⟩,⟨(R u44 Z2150 44),(R Z6008 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2975,(R Z7361 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4234 u79 79) u112 112),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1470 29),(R Z5461 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3072 44),(R (R Z7677 u24 24) u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4495 u112 112),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6626 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3317⟩,⟨⟨(R u93 Z1083 93),Z4664,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R (R Z5712 u96 96) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z6850 u68 68),Z2769,Z2769⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3852,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R (R Z5272 u79 79) u112 112),Z1356,Z1356⟩,⟨(R u44 Z2197 44),Z6082,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2996,(R Z7521 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z459,Z4341,Z459,Z459⟩,⟨(R u93 Z1495 93),(R Z5494 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6458 u24 24),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3103 u108 108),(R Z7731 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4530 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1763,(R (R Z5603 u96 96) u112 112),Z1763,Z1763⟩,⟨(R u49 Z2587 49),(R Z6686 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3352⟩,⟨⟨Z1141,(R Z4699 u112 112),Z1141,Z1141⟩,⟨Z1961,(R Z5740 u96 96),Z1961,Z1961⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6951,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R Z5215 u79 79),Z1193,Z1193⟩,⟨(R u39 Z2001 39),Z5787,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7132,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z3884,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1402,(R (R Z5305 u79 79) u112 112),Z1402,Z1402⟩,⟨(R u44 Z2247 44),Z6228,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3030,(R Z7587 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z531,Z4415,Z531,Z531⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u49 Z2502 49),Z6516,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3205,(R Z7790 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z979,(R Z4571 u112 112),Z979,Z979⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨(R Z2652 u20 20),(R Z6797 u68 68),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R Z5234 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z5907 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2949,(R Z7308 u24 24),Z2949,Z2949⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4212 u79 79) u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5443 u96 96),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2313 109),(R Z6354 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3050,(R Z7647 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4467,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5554 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3258⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4611,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1850,(R Z5688 u112 112),Z1850,Z1850⟩,⟨Z2731,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2731,Z2731⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1328,(R Z5255 u79 79),Z1328,Z1328⟩,⟨Z2161,(R Z6020 u68 68),Z2161,Z2161⟩,⟨Z2983,Z7493,Z2983,Z2983⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R Z4243 u79 79),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5470,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),Z6430,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3082,(R (R Z7684 u24 24) u64 64),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4504,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5584,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3323⟩,⟨⟨Z1112,Z4671,Z1112,Z1112⟩,⟨Z1937,(R Z5718 u96 96),Z1937,Z1937⟩,⟨Z2779,(R (R Z6855 u64 64) u68 68),Z2779,Z2779⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3857,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1360,(R Z5278 u79 79),Z1360,Z1360⟩,⟨Z2204,(R Z6100 u64 64),Z2204,Z2204⟩,⟨Z3003,Z7531,Z3003,Z3003⟩⟩,⟨⟨(R u14 Z477 14),(R Z4350 u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1499 93),(R Z5500 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R Z6470 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7737,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z926,(R (R Z4535 u96 96) u112 112),Z926,Z926⟩,⟨(R u39 Z1784 39),Z5608,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2591 49),(R Z6700 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3372⟩,⟨⟨Z1145,(R Z4703 u112 112),Z1145,Z1145⟩,⟨Z1967,(R (R Z5745 u96 96) u112 112),Z1967,Z1967⟩,⟨(R u39 Z2804 39),(R Z6972 u24 24),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1198,(R Z5220 u79 79),Z1198,Z1198⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5809 u112 112),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2895 49),Z7207,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4193 u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1408,(R Z5312 u79 79),Z1408,Z1408⟩,⟨(R u44 Z2254 44),(R Z6248 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3034,Z7607,Z3034,Z3034⟩⟩,⟨⟨(R Z537 u12 12),(R Z4427 u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1557 29),(R Z5536 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z6530 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,(R Z7811 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1016 84),Z4583,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1829 44),(R Z5657 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2668,(R Z6807 u68 68),Z2668,Z2668⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R Z5238 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5980 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2959,(R Z7332 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z332 72),(R Z4220 u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5451,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2317 109),Z6372,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3055 44),(R (R Z7651 u24 24) u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u14 Z689 14),Z4474,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1659,Z5566,Z1659,Z1659⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3263⟩,⟨⟨(R u29 Z1044 29),Z4619,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5697,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2742,(R Z6839 u68 68),Z2742,Z2742⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1342,(R (R Z5259 u79 79) u96 96),Z1342,Z1342⟩,⟨(R Z2183 u108 108),(R (R Z6028 u64 64) u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2987,(R Z7504 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z415 1),(R Z4251 u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1487 93),(R Z5476 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3089,(R Z7696 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4513 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z5591,Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R Z6672 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3328⟩,⟨⟨(R Z1119 u24 24),(R Z4676 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R Z5723 u96 96),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z6873 u64 64) u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3582⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3868,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1370,(R Z5283 u79 79),Z1370,Z1370⟩,⟨Z2232,Z6132,Z2232,Z2232⟩,⟨Z3009,Z7542,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z489 76),Z4362,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5507,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2395 45),(R Z6478 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7742,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,(R Z4543 u96 96),Z936,Z936⟩,⟨Z1800,Z5616,Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z6708 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3405⟩,⟨⟨Z1160,(R Z4708 u112 112),Z1160,Z1160⟩,⟨Z1972,(R Z5752 u96 96),Z1972,Z1972⟩,⟨(R (R Z2834 u103 103) u120 120),Z6996,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u72 Z1230 72),(R (R Z5224 u79 79) u96 96),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2041,(R Z5845 u112 112),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R Z7229 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,(R Z4199 u79 79),Z292,Z292⟩,⟨Z1412,Z5424,Z1412,Z1412⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6272,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3042,(R Z7634 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z547 76),Z4448,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1567 29),(R Z5541 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),Z7846,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4596,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u44 Z1833 44),(R Z5662 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2675 u120 120),(R (R Z6819 u24 24) u68 68),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,(R Z5244 u79 79),Z1315,Z1315⟩,⟨(R u44 Z2138 44),(R Z5988 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2965,(R Z7339 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z383 72),(R Z4230 u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u84 Z1454 84),(R Z5455 u96 96),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2321 109),(R Z6400 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3062 44),(R Z7657 u24 24),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4491,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5571,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6600 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u93 Z1070 93),(R Z4654 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5705,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),(R Z6844 u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,(R (R Z5265 u79 79) u96 96),Z1350,Z1350⟩,⟨Z2187,Z6052,Z2187,Z2187⟩,⟨Z2991,(R Z7509 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4326 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),(R Z5489 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6451 u24 24),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3099 u108 108),Z7725,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4525 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1756,(R Z5598 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6680,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3337⟩,⟨⟨Z1134,Z4687,Z1134,Z1134⟩,⟨Z1949,(R Z5735 u96 96),Z1949,Z1949⟩,⟨Z2787,(R (R Z6882 u64 64) u68 68),Z2787,Z2787⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,(R Z5295 u79 79),Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z6184,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3021,Z7559,Z3021,Z3021⟩⟩,⟨⟨(R u76 Z501 76),(R Z4379 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1507 29),(R Z5516 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R Z6486 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),Z7760,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4550 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,Z5623,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R (R Z6752 u24 24) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3418⟩,⟨⟨Z1167,Z4728,Z1167,Z1167⟩,⟨Z1976,(R Z5774 u112 112),Z1976,Z1976⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7056 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,(R (R Z5211 u79 79) u96 96),Z1180,Z1180⟩,⟨(R u39 Z1996 39),(R Z5781 u112 112),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),(R Z7116 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 Z256 14),Z3881,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1396,(R Z5301 u79 79),Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6212,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3026,(R Z7575 u24 24),Z3026,Z3026⟩⟩,⟨⟨Z525,(R Z4403 u112 112),Z525,Z525⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z6500,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3198,Z7771,Z3198,Z3198⟩⟩,⟨⟨(R u84 Z969 84),Z4566,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,(R Z5645 u112 112),Z1821,Z1821⟩,⟨(R u56 Z2633 56),(R (R Z6778 u64 64) u68 68),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1266 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R Z5866 u112 112),Z2083,Z2083⟩,⟨Z2942,(R Z7271 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4209 u79 79) u96 96),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1426,(R Z5432 u96 96),Z1426,Z1426⟩,⟨(R u45 Z2300 45),Z6288,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3047,(R (R Z7642 u24 24) u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z594 76),Z4458,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1594 93),Z5550,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3245⟩,⟨⟨(R u84 Z1033 84),(R Z4602 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u44 Z1838 44),Z5671,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2714 113),(R (R Z6825 u24 24) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1323,(R Z5249 u79 79),Z1323,Z1323⟩,⟨(R u44 Z2151 44),(R Z6010 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2976,(R Z7376 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4235 u79 79) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1472 29),(R Z5462 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3074 u64 64),(R Z7680 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4496 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5578 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6627 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3318⟩,⟨⟨Z1095,Z4666,Z1095,Z1095⟩,⟨Z1924,(R Z5714 u96 96),Z1924,Z1924⟩,⟨Z2770,(R Z6851 u68 68),Z2770,Z2770⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R Z5274 u79 79),Z1357,Z1357⟩,⟨(R u44 Z2198 44),Z6084,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2997,Z7522,Z2997,Z2997⟩⟩,⟨⟨(R u14 Z465 14),Z4343,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1496 93),Z5496,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6460 u24 24),Z2382,Z2382⟩,⟨(R Z3104 u108 108),Z7733,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4531 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,(R Z5605 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6687 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3355⟩,⟨⟨Z1142,(R Z4700 u112 112),Z1142,Z1142⟩,⟨Z1962,(R Z5741 u96 96),Z1962,Z1962⟩,⟨(R u56 Z2796 56),(R Z6958 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1195,(R Z5216 u79 79),Z1195,Z1195⟩,⟨(R u39 Z2002 39),(R Z5797 u112 112),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7165,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3885,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1404,(R (R Z5306 u79 79) u112 112),Z1404,Z1404⟩,⟨(R u44 Z2248 44),(R Z6232 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3031,Z7588,Z3031,Z3031⟩⟩,⟨⟨(R Z533 u12 12),Z4421,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1554 29),(R Z5532 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6520,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3206,(R Z7795 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z980,(R Z4572 u112 112),Z980,Z980⟩,⟨(R u44 Z1826 44),(R Z5653 u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2662,(R Z6798 u68 68),Z2662,Z2662⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R Z5235 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z5960 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2950,Z7312,Z2950,Z2950⟩⟩,⟨⟨(R u39 Z320 39),(R Z4215 u79 79),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u84 Z1441 84),Z5444,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),(R Z6356 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R Z7648 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5556,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6582,Z2522,Z2522⟩,Z3259⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),Z4612,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1856,Z5690,Z1856,Z1856⟩,⟨Z2734,(R Z6830 u68 68),Z2734,Z2734⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,(R Z5256 u79 79),Z1329,Z1329⟩,⟨Z2171,(R Z6024 u68 68),Z2171,Z2171⟩,⟨Z2984,(R Z7501 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z406,(R Z4244 u79 79),Z406,Z406⟩,⟨(R u93 Z1484 93),Z5471,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3083,(R (R Z7686 u24 24) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4507,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5587 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3325⟩,⟨⟨Z1114,(R Z4673 u112 112),Z1114,Z1114⟩,⟨Z1939,(R Z5719 u96 96),Z1939,Z1939⟩,⟨Z2780,(R Z6857 u68 68),Z2780,Z2780⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3860,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1362,(R Z5279 u79 79),Z1362,Z1362⟩,⟨Z2209,Z6118,Z2209,Z2209⟩,⟨Z3005,(R Z7538 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u14 Z478 14),(R Z4351 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1500,(R Z5501 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z6472 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7738,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z927,(R (R Z4536 u96 96) u112 112),Z927,Z927⟩,⟨Z1785,Z5611,Z1785,Z1785⟩,⟨(R u113 Z2602 113),Z6704,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3373⟩,⟨⟨Z1146,(R Z4704 u112 112),Z1146,Z1146⟩,⟨Z1968,(R (R Z5746 u96 96) u112 112),Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R Z6973 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1199,(R Z5221 u79 79),Z1199,Z1199⟩,⟨(R u39 Z2035 39),(R Z5810 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2901 49),(R Z7215 u24 24),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4194 u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1409,Z5419,Z1409,Z1409⟩,⟨(R u44 Z2256 44),Z6252,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3035,(R Z7611 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z541 76),Z4430,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R Z7816 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1017 84),Z4584,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,(R (R Z5658 u96 96) u112 112),Z1830,Z1830⟩,⟨(R u84 Z2669 84),(R Z6809 u68 68),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),(R Z5240 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z5982 u24 24) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2961,(R Z7333 u24 24),Z2961,Z2961⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4226 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1448 84),Z5452,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3056,(R Z7652 u24 24),Z3056,Z3056⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4476,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5567 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6595,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3291⟩,⟨⟨(R u29 Z1056 29),Z4651,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5699 u112 112),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2745 56),(R Z6840 u68 68),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,(R (R Z5261 u79 79) u96 96),Z1347,Z1347⟩,⟨(R Z2184 u108 108),Z6036,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2988,(R Z7506 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z420 1),(R Z4252 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),Z5478,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6446 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3091,(R Z7704 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z883,(R Z4516 u96 96),Z883,Z883⟩,⟨Z1752,(R Z5593 u112 112),Z1752,Z1752⟩,⟨(R u113 Z2558 113),Z6674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3331⟩,⟨⟨Z1128,Z4683,Z1128,Z1128⟩,⟨Z1945,(R Z5724 u96 96),Z1945,Z1945⟩,⟨(R Z2784 u120 120),(R Z6876 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R Z5284 u79 79),Z1374,Z1374⟩,⟨Z2233,Z6148,Z2233,Z2233⟩,⟨Z3015,Z7543,Z3015,Z3015⟩⟩,⟨⟨Z495,Z4367,Z495,Z495⟩,⟨(R u29 Z1504 29),Z5508,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6480 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7744,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z953,(R Z4544 u96 96),Z953,Z953⟩,⟨(R Z1812 u103 103),Z5618,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6712 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3412⟩,⟨⟨Z1161,Z4723,Z1161,Z1161⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨(R Z2835 u120 120),(R Z7008 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z5225 u79 79),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u56 Z2044 56),(R Z5846 u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2928 113),(R Z7236 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4202 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6274,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3043,(R Z7637 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z548 76),(R Z4449 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1568 29),Z5545,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R Z7847 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1024 84),Z4598,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨Z2681,(R (R Z6820 u24 24) u68 68),Z2681,Z2681⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,(R Z5245 u79 79),Z1316,Z1316⟩,⟨Z2145,(R Z5992 u68 68),Z2145,Z2145⟩,⟨Z2967,(R Z7341 u24 24),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4231 u79 79),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u76 Z1455 76),(R Z5457 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2322 109),(R Z6402 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3066 44),(R Z7658 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z742,Z4492,Z742,Z742⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5572 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6610,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R Z4655 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5708 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R Z6845 u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R (R Z5266 u79 79) u96 96),Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R Z6054 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2993,(R Z7510 u24 24),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z447 65),Z4331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z5491,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R Z6452 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3100,(R Z7726 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z907 u20 20),(R Z4526 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1759,(R Z5599 u96 96),Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z6682,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3339⟩,⟨⟨Z1137,Z4688,Z1137,Z1137⟩,⟨Z1951,(R Z5736 u96 96),Z1951,Z1951⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6920 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3877,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,(R Z5296 u79 79),Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z6186 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3022,(R Z7567 u24 24),Z3022,Z3022⟩⟩,⟨⟨Z505,Z4385,Z505,Z505⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5521 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6488 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7761,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4551 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z5624,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3422⟩,⟨⟨(R Z1170 u24 24),Z4731,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1983 39),Z5776,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2839 u103 103),(R Z7083 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32829 ok32829)
