import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s37343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 131951059927056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1008911876090298432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 9298167906335885885470) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929188018558074372242) (lf 9298240000213807661152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 8781397854696597929998) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 864786796906020910) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967398977690) (lf 747682760361295894) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 8121131065) (lf 11006312484) (lf 8121131065) (lf 8121131065))) (node (node (lf 10134659209) (lf 16644333688) (lf 10134659209) (lf 10134659209)) (node (lf 1024061) (lf 8855446057362144362542) (lf 1024061) (lf 1024061)) (node (lf 7852564517) (lf 2097403) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 114362497499206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 7895981169550786134046) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513093) (lf 9150593972437638709312) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 8560226073697495678984) (lf 16175177901) (lf 16175177901))) (node (node (lf 756683911430455428) (lf 79169669586960) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 6715398561528040243240) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098995421161226388) (lf 1130494775062216712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320629) (lf 7305649324896429572116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422740499) (lf 1008906383028650038) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 140754333909014) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 140748494667812) (lf 2072701) (lf 2072701))) (node (node (lf 1288081174635470862) (lf 7822194185559232315408) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 1044942876092203076) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 135255500439656) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 8264952079822667284510) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966988943) (lf 1135024762163740744) (lf 14966988943) (lf 14966988943)) (node (lf 16040943791) (lf 7231862344203410636812) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743115) (lf 10940039198) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 1108003719927611542) (lf 1130538755527983112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618382004) (lf 738672806019235862) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925139) (lf 136347495497763) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 9298167914032467279916) (lf 499763) (lf 499763)) (node (lf 1153045214564942032) (lf 1130511269750145062) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9335178535360133824700) (lf 127554489745446) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 98965710602256) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9150593965840568942644) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 140750777180230) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 140753058463800) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 954849988058873886) (lf 15771984011) (lf 15771984011)) (node (lf 1513271053890756624) (lf 8855446078252865290324) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507057856721) (lf 82472901722126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731956875) (lf 13087604776) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 8855401018067335692328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1549304248285167688) (lf 140754333843470) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 135805189939383) (lf 1153029266813255702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159251) (lf 1135024762163740707) (lf 12282159251) (lf 12282159251)) (node (lf 1466523) (lf 9298023799943902789678) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 16845946950) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1153055656166457382) (lf 3187075) (lf 3187075))) (node (node (lf 125905692598437) (lf 1116971880478736400) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 1116992771199664182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 140754334679156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277107) (lf 1153051260267364422) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 6641584558137745408030) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436416069) (lf 12885491776) (lf 5436416069) (lf 5436416069)) (node (lf 13429788191944845590572) (lf 135249057988616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9740061023700435124228) (lf 3473789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763674252) (lf 131951999451166) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704818709) (lf 138553498501216) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867093) (lf 108861181181966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225023080250851336) (lf 819754099167117364) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93694038668630720082395158) (lf 8264952087519248678956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794717) (lf 85222217941014) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 127554355527716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302683) (lf 7084261372214724771856) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 131953073193006) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 138001997414456) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 134153707094086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 9297933719155262193694) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513037) (lf 9298239982621621616704) (lf 15906513037) (lf 15906513037)) (node (lf 16980484269) (lf 1153049057083326472) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033287691) (lf 1080953530431176720) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260774) (lf 9150368779262130241576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7986667591) (lf 137997836550152) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028069) (lf 9932570644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 963864884029227052) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 137999715598372) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675347516) (lf 8560181053094384680996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095695) (lf 9297933711458680799248) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 1008905279020531764) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 17181802604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 98966650126366) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040845455) (lf 1135030259721961544) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 91268860657676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940485) (lf 810740302842593320) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579237) (lf 954855485617012776) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167561) (lf 10403020812) (lf 5839167561) (lf 5839167561)) (node (lf 2023543) (lf 8707601875600417259542) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 589891) (lf 14295408773) (lf 14295408773)) (node (lf 417835) (lf 9298276000423524368428) (lf 417835) (lf 417835)) (node (lf 942183) (lf 1130517866820010022) (lf 942183) (lf 942183)) (node (lf 141304224686305) (lf 17181229094) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351843) (lf 9150404794865009737744) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 131953475846196) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 1098992668690514000) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 140753863868472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79187223900077411688054791) (lf 3457393) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 59926403964965) (lf 1134993975838048286) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079633) (lf 9150666041026793046100) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837160) (lf 7231862345302922264590) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 864785697394393132) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460773) (lf 9298167911833444024360) (lf 134702859460773) (lf 134702859460773)) (node (lf 778323) (lf 1130494775867523092) (lf 778323) (lf 778323)) (node (lf 9150697582724241866934) (lf 9076734915458884042774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429708439) (lf 1117015863829921888) (lf 14429708439) (lf 14429708439)) (node (lf 2056347) (lf 1080959575597318190) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 16846225512) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 15570108472) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 8855391997673941401616) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 9150548930943806783542) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150666052579048063144) (lf 6124994647185017716744) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506485) (lf 1153049061915164752) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 8264898036627138740254) (lf 127005338427527) (lf 127005338427527)) (node (lf 4899512329) (lf 9150539929242110165056) (lf 4899512329) (lf 4899512329)) (node (lf 16980484331) (lf 140746615619592) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205152083120300038) (lf 94568939282476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 61026049810447) (lf 6641602578033813061672) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704470319301) (lf 138555109113976) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 17181032462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956873) (lf 1008905283517022260) (lf 9731956873) (lf 9731956873)) (node (lf 105015642742935) (lf 98967589650476) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 891797948437413910) (lf 15101305045) (lf 15101305045)) (node (lf 140754200477940) (lf 135250937036836) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 156136825651220) (lf 9297870661063897497616) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564735) (lf 7896026217641687826484) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 138004547862584) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 129756331606096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 7822203200455068467230) (lf 57728185999369) (lf 57728185999369)) (node (lf 129757137731780) (lf 138551351017536) (lf 129757137731780) (lf 129757137731780)) (node (lf 1648379043718709350) (lf 78074720927756) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 765696608578928779) (lf 10939924496) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8781505959233624260750) (lf 810740296735686696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 1130512367248523272) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 135249863294996) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 1008913531800387648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 7896161321232462676012) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338129) (lf 1130538757407031332) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719085) (lf 9076843009546522525732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 7822203192758487072784) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 12080185396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 936857584546742342) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1098986069003108408) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 864777994706092062) (lf 3154485291) (lf 3154485291)) (node (lf 130856783577230) (lf 16107044936) (lf 130856783577230) (lf 130856783577230)) (node (lf 1657386792662171728) (lf 127552744914956) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1171471) (lf 107213658587176) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1116985074618269736) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120885321) (lf 738668412469018638) (lf 8120885321) (lf 8120885321)) (node (lf 113038991888536552793096246) (lf 7305658333195195957270) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 9297969756748374245422) (lf 1548459) (lf 1548459)) (node (lf 876579) (lf 140748629696550) (lf 876579) (lf 876579)) (node (lf 141303956250817) (lf 1153029267886997542) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1351717) (lf 7822284257551779889168) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266882) (lf 8265006136212335362102) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807456308923179341512744) (lf 140754334384208) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309867) (lf 8560226106682844512324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 9150539910550412492830) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586640) (lf 9076536752677232869390) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 96217938911367) (lf 963864889196724268) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574676) (lf 138549740404776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810643) (lf 137998641856532) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 91270471270436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100615985488019) (lf 15033172003) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 7896161322331974303790) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 16846274670) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 16509747256) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 9298122862643030704144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 123157516910646) (lf 15503909063) (lf 15503909063)) (node (lf 1117024664621449384) (lf 1153011673687425032) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3211577) (lf 1153055660864077932) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 6420241643651337650206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 9150548936441364922432) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177957) (lf 1153029265873731592) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731907717) (lf 810737552788455440) (lf 9731907717) (lf 9731907717)) (node (lf 11142328842320922066958) (lf 9150359772062875484200) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704470204565) (lf 1130484879457419272) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 6051207677487115059220) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14026940553) (lf 12080144436) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 9297978762848117375020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353237) (lf 1130537656955863062) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 1044925280483213348) (lf 1024123) (lf 1024123))) (node (node (lf 52228882882575) (lf 8264898028930557345808) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 7822284277342989189172) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 891820488761327684) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 17181573200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 9297942726354516951070) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 129757137633420) (lf 1135023662652096584) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192090799) (lf 82472767504396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957189) (lf 774708756708950046) (lf 1140957189) (lf 1140957189)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 1130531058946473992) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 9076734914359372414996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556941829) (lf 12885450816) (lf 3556941829) (lf 3556941829)) (node (lf 11511308765289750364200) (lf 116559775957036) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17248821471) (lf 16845684774) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131228) (lf 11140530214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843345) (lf 8264952072126085890064) (lf 1843345) (lf 1843345)) (node (lf 175926223011896) (lf 116560312827956) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 1107999865461932088) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 8855301933377975222302) (lf 11611234443) (lf 11611234443)) (node (lf 53331750363153) (lf 8855401042256591503444) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 140746884055052) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81604190059559036492267526) (lf 1008898686447255592) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93089501971846011145191444) (lf 8265096200508301541416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8120967241) (lf 16845488142) (lf 8120967241) (lf 8120967241)) (node (lf 136905775440087) (lf 127553416003606) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447049751) (lf 14227767331) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 2056248) (lf 1990885) (lf 1990885)) (node (lf 1157563658807279808) (lf 1153035864956862502) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88255274414891845003001860) (lf 9298023783451228373008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 105565330604086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 140754334613612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 8560226107782356140102) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 9150548917749667250206) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 9298276023513268551766) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 7231871352502177021966) (lf 16443662547) (lf 16443662547))) (node (node (lf 6420178585566483398790) (lf 1135001672419213347) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 1130533258775068692) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 8560036937906308562980) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118209782210711) (lf 16107462768) (lf 118209782210711) (lf 118209782210711)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 16510050422) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 56628003266567) (lf 9298167898639304491024) (lf 56628003266567) (lf 56628003266567)) (node (lf 4899528773) (lf 136351656640566) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 9127264264) (lf 16040960235) (lf 16040960235)) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 9298275985030361579536) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028807) (lf 1080969471201968192) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930667) (lf 129751499767816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 22541129293831) (lf 3391869) (lf 22541129293831) (lf 22541129293831)) (node (lf 846771849111306380) (lf 123155906297886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 131956428636256) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 9076545759876487626766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 95668450951214) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508503) (lf 7084360466799689891884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 8121032761) (lf 107763145932836) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237129) (lf 16643981379) (lf 1237129) (lf 1237129)) (node (lf 12953559221) (lf 9150593962542034059310) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 107762541953080) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 8264916051025648255006) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027366541) (lf 9298167925027583557696) (lf 14027366541) (lf 14027366541)) (node (lf 16980484325) (lf 9002947931467330224136) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 107212047974416) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 783718698971414568) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653250196) (lf 10402988040) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576213) (lf 8560027921910960783380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570224147) (lf 1080963977066709046) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 9150449846254446313516) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 68727329366109) (lf 7305793448880598712356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671546511) (lf 7895981161854204739600) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 1130531062973005892) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 17181769832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 8855247890182446678046) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040730767) (lf 14362001480) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 8560027917512914272268) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940491) (lf 10603749406) (lf 9731940491) (lf 9731940491)) (node (lf 16308920467) (lf 8265006128515753967656) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553853078) (lf 140747891343368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150688575524852891828) (lf 7231862349700968775702) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408787) (lf 136350381572168) (lf 14295408787) (lf 14295408787)) (node (lf 499755) (lf 123156845821996) (lf 499755) (lf 499755)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877)) (node (lf 141304224751857) (lf 129753513033766) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 319523) (lf 819734301850910736) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 140753326932024) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 963857187447832606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843409) (lf 9150593983432754987092) (lf 1843409) (lf 1843409)) (node (lf 141303419347153) (lf 6125057700878335901710) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96216999387271) (lf 783720904101576748) (lf 96216999387271) (lf 96216999387271)) (node (lf 99517816152213) (lf 117659019165736) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248956272712) (lf 1130485979774369812) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1117028513516142806) (lf 7674737329858134196246) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 14429642899) (lf 14362632278) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 105564793733166) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 13959913552) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 13153894456) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 1134986279256653840) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 12214403126) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 76974940848136) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375413) (lf 9076897071433748742214) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 6715371534432717832222) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 7896161332227578953792) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 17180983304) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 9298275992726942973982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433429) (lf 9298276037806919712880) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867061) (lf 114358739402766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1225023080250834952) (lf 864790095440904244) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407855638) (lf 8855247897879028072492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 137998776074262) (lf 8389369941) (lf 8389369941)) (node (lf 141303956300009) (lf 129753378816036) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269907) (lf 711647910793822224) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 9298276001523035996206) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 114359611818040) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 135253218738246) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611397) (lf 131954281152576) (lf 15906611397) (lf 15906611397)) (node (lf 9298240007368016167084) (lf 1153051256106614792) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 1116982327450206224) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 9297942731852075089960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839052823) (lf 882790748243132424) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028053) (lf 108861583835156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1008900880974020652) (lf 66524816023607) (lf 66524816023607)) (node (lf 14967038111) (lf 891802896575283236) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050675216444) (lf 8707755005684329529380) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966841503) (lf 94567664025616) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 1080962874132201524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 135256305746036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 127554691580040) (lf 7896026205547059920926) (lf 127554691580040) (lf 127554691580040)) (node (lf 130856783577286) (lf 15033172040) (lf 130856783577286) (lf 130856783577286)) (node (lf 62129856946257) (lf 9395699724) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11611021453) (lf 819747502097350696) (lf 11611021453) (lf 11611021453)) (node (lf 64325255864371) (lf 963862685005971496) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120885333) (lf 16845471756) (lf 8120885333) (lf 8120885333)) (node (lf 66528440148023) (lf 9076536757075279380502) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295670933) (lf 1597512) (lf 14295670933) (lf 14295670933)) (node (lf 11585104751533025017898) (lf 136350985551916) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843)) (node (lf 141304224686273) (lf 936839987327336486) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1368227) (lf 9297978747454954586128) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9298276004821570879540) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 1130537660848177232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408169) (lf 7674737355146901635140) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 10603790366) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948497) (lf 131955623329876) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 7305649321597894688782) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96217938911371) (lf 94568939323436) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 123156577386536) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007711) (lf 10403086356) (lf 1007711) (lf 1007711)) (node (lf 1117028512710705334) (lf 1153035863883120662) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12282159239) (lf 1117015865977405536) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 1116988373153153070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 15838961772) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 15838576696) (lf 3285391) (lf 3285391))) (node (node (lf 6641602578041397330052) (lf 9150539902853831098384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 117659958689846) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461608) (lf 7305586267904576503816) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 9076897076931306881104) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 9150341752166807830558) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 9298113881832055013440) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 7305793433487435923464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9740205152083120300036) (lf 734173610343907344) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 774711499716657192) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 698134917183275016) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 140747018272782) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697059465) (lf 1116991674574110772) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 7084369473998944649260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843421) (lf 1130512368188047382) (lf 1843421) (lf 1843421)) (node (lf 136905708437736) (lf 17181212708) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 156136825651212) (lf 86871082516496) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 138005084799032) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 130855843250256) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 7895990176750040891422) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 120960239304844) (lf 963886874261880904) (lf 120960239304844) (lf 120960239304844)) (node (lf 13503521126143666995246) (lf 6051198665889813790732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155085) (lf 9664225296) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7896017203845363302440) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 936833943771676680) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641074869) (lf 17181081620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220629) (lf 1116998271643877440) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 8265096202707324796972) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321745) (lf 140748495478820) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719069) (lf 1153051257985663012) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1843359) (lf 95667175669776) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 8265096207105371308084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 1130517868967493702) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 140750642249784) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 7822284265248361283614) (lf 7181033515) (lf 7181033515)) (node (lf 130856783495310) (lf 1135043453861691464) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792662138960) (lf 134149814779916) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 25840603766799) (lf 954855490918711336) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 1134999473396187176) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256201) (lf 747682759824424974) (lf 6510256201) (lf 6510256201)) (node (lf 13798705064517816729654) (lf 10066788374) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 30238650327059) (lf 1117009266760155220) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 140754334040102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281824) (lf 1153030367398641702) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 29140078370853) (lf 8265006115321614434320) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 8855301946572114755638) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807751456828358694338600) (lf 1130533264412213352) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326251) (lf 1153035866970128452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 9298113863140357341214) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 9150666042126304673878) (lf 5839151123) (lf 5839151123)) (node (lf 7986913395) (lf 1153011674090078222) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480967) (lf 1008900885470511148) (lf 10671480967) (lf 10671480967)) (node (lf 1098977826827436180) (lf 6641611587432091074604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 747687701855387684) (lf 8121147509) (lf 8121147509))) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 8265096203806836424750) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 16375832692) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 2097208) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 117657408552976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 9150666024534118629430) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7084324430306089467934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 9298122889031309770816) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823917) (lf 7674737322161552801800) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92918464454789) (lf 819744752043212816) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594852366) (lf 9297933724652820332584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269653364932) (lf 1130485978969063432) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187076642734132) (lf 6125057704176870785044) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 936828446616682632) (lf 864791194952532022) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 100067101294636) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2072797) (lf 1107970730551590934) (lf 2072797) (lf 2072797)) (node (lf 2072827) (lf 1062939679261130788) (lf 2072827) (lf 2072827))) (node (node (lf 1288063580368977934) (lf 92368640737296) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309023) (lf 7896071253637961613364) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167)) (node (lf 3162391) (lf 129757942218856) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 95668115193886) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966988999) (lf 14227767368) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 6125057699778824273932) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 810737553727979550) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 819747495990444072) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 1130533257969762312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134705544077493) (lf 1153055654958497812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704425477) (lf 116553870278691) (lf 5704425477) (lf 5704425477)) (node (lf 11511308769138242404392) (lf 9298122878036193493036) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101305041) (lf 91269867438118) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345131196) (lf 107763280150566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843393) (lf 8855247882485865283600) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 9150548929844295155764) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 1130534361642156102) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 140751447654456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 9150449838557864919070) (lf 15772000427) (lf 15772000427)) (node (lf 62127843385361) (lf 9150548947436481200212) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 6051198666989325418510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9961448974183116652550) (lf 1080956280485314600) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 8855392010868080934952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449786155080) (lf 85221681070094) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440055) (lf 135249997512726) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777031044682629126) (lf 14228414548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163)) (node (lf 1157561459784024256) (lf 9076843010646034153510) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88255274414894044026257412) (lf 105562780467216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674949) (lf 963870381587365942) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 1130537662861443182) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 9076734941847163109446) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 9298122870339612098590) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 136353804124246) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 7674593210272011567118) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 1135001675037114412) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 8264925065921484406828) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826971) (lf 1130537656821645332) (lf 1826971) (lf 1826971)) (node (lf 8121147449) (lf 9002758795676143108132) (lf 8121147449) (lf 8121147449))) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 8855401021365870575662) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 16846340214) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 129755526299716) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 123154966773776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 138550679928886) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059)) (lf 3473723))))) (node (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 96218610196615) (lf 136349106503696) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528713) (lf 1116998268757803072) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 130851011411976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062952877763674276) (lf 9150666011339979096094) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5704933397) (lf 9298276029010826690656) (lf 5704933397) (lf 5704933397)) (node (lf 2007157) (lf 9529917454) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 1135002771930857507) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 30239992635415) (lf 810742495758942252) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 10403102742) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164280) (lf 108862657576996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220745) (lf 16912769148) (lf 1220745) (lf 1220745)) (node (lf 12953559213) (lf 9298167915131978907694) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 138001863180344) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 8855211861385427648542) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611409) (lf 123158187999296) (lf 15906611409) (lf 15906611409)) (node (lf 139104127590573) (lf 1153035862943596552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885787659) (lf 963859940119330832) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 7822203205952626606120) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 16845438984) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 91269397528596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 1116992774085738550) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 9298023798844391161900) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431)) (node (lf 68727329366077) (lf 8560172045895129923620) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12819095703) (lf 8264916043329066860560) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 954862082686779444) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 1130533261996294212) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 130857722298476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 127554691580068) (lf 9150395795362336374814) (lf 127554691580068) (lf 127554691580068)) (node (lf 14966907023) (lf 1080987063388209224) (lf 14966907023) (lf 14966907023)) (node (lf 1080995317913796782) (lf 9076536751577721241612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988683) (lf 774711505823563816) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 8855301938875533361192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 140754333794312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 7305649325995941199894) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 138546787188771) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 9150666019036560490540) (lf 516147) (lf 516147)) (node (lf 942181) (lf 1130512369261789222) (lf 942181) (lf 942181)) (node (lf 141304224751841) (lf 134151559610406) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 352291) (lf 7896026197850478526480) (lf 352291) (lf 352291)) (node (lf 614467) (lf 123157382692916) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 1044949473161969744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 140753461166136) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 1080950779504295966) (lf 1417261) (lf 1417261)) (node (lf 1974481) (lf 9298167936022699835476) (lf 1974481) (lf 1974481)) (node (lf 141303419314385) (lf 90169483231246) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956871) (lf 878297596391964716) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 8855446054063609479208) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 1117028513516142774) (lf 9002902903167637831702) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10671546503) (lf 14362001475) (lf 10671546503) (lf 10671546503)) (node (lf 1400987) (lf 954858784151896110) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 16846028880) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 13288128568) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 9664266256) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883271) (lf 8265096208204882935862) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803241) (lf 78074452492296) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 1153055658313941062) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 756691603649003550) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 936823494652919816) (lf 16175177963) (lf 16175177963))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763625100) (lf 136350046027806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 136355548954736) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 127552879132686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 98966985834548) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 9150395803058917769260) (lf 100617327796375) (lf 100617327796375)) (node (lf 761941) (lf 882790749182656534) (lf 761941) (lf 761941)) (node (lf 141303956283625) (lf 130852890460196) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269899) (lf 7822131135164449013776) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 136351119769646) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 127553751547960) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 17181491270) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 6641611579735509680158) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832672909) (lf 9298276011418640646208) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 1153055654153191432) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 1134996725959720976) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 95668786282536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667543) (lf 1130511267736879112) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028021) (lf 114359142055956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 954868685058244672) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 1116987273641525292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826975) (lf 1130512369127571492) (lf 1826975) (lf 1826975)) (node (lf 14020088513050138345532) (lf 9076689887159191650340) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 6641611572038928285712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1116991671688036404) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 140750642962500) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 17181868148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 127554691563656) (lf 8264961087021922041886) (lf 127554691563656) (lf 127554691563656)) (node (lf 122059750949006) (lf 1117024657037197384) (lf 122059750949006) (lf 122059750949006)) (node (lf 62129856913489) (lf 107761535320076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 864783498371137576) (lf 11610988677) (lf 11610988677)) (node (lf 29140480991253) (lf 1008898681950765096) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272585) (lf 85221546852364) (lf 6510272585) (lf 6510272585)) (node (lf 13798705064518622167126) (lf 1153011674626949142) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 117110136283269) (lf 963886874261880867) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 138550008840236) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 1107976778201088038) (lf 843811) (lf 843811)) (node (lf 141304224555201) (lf 140748628885542) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 136351522422836) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 1107999867945271376) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457321) (lf 8560181070686570725444) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7896161313535881281566) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079633) (lf 136353669906516) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837136) (lf 8560027918612425900046) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10671480971) (lf 107213927022636) (lf 10671480971) (lf 10671480971)) (node (lf 846776247694688404) (lf 131952670539816) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12765696389844770111562) (lf 16845537300) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1112522164304265398) (lf 9076843001849941131286) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429642887) (lf 1135030262339436640) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1135002771931070510) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 16846258284) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 15972810808) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113757855906) (lf 9298113855443775946768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 9150593966940080570422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 1153003977105915912) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424567) (lf 1153055658985029712) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 9297915704756752678942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047094345) (lf 116561118134336) (lf 7047094345) (lf 7047094345)) (node (lf 15906726061) (lf 7674728314962298044424) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907719) (lf 756694357259911184) (lf 9731907719) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 7822194198753371848744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134705007206597) (lf 1130480481410842632) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582389300) (lf 1153049057485979662) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731940489) (lf 1135006073083625524) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 936833944711200790) (lf 16980386013) (lf 16980386013)) (node (lf 140754200477928) (lf 882795691481956388) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1279072875734794252) (lf 6715371526736136437776) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592303) (lf 9297978767246163886132) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 135250333057080) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 134154378182736) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 8264925058224903012382) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129756332327052) (lf 1008922871206674504) (lf 129756332327052) (lf 129756332327052)) (node (lf 13503521126143666995246) (lf 81373255860236) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140957195) (lf 13087408144) (lf 1140957195) (lf 1140957195)) (node (lf 3691421747) (lf 8264952085320225423400) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 1130517864806744072) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461525) (lf 140747420925972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3556941843) (lf 1135012670153392192) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023593) (lf 8855392013067104190508) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585320401457348688) (lf 140754334023716) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719037) (lf 1153052357497307172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15100797073) (lf 810727102596153360) (lf 15100797073) (lf 15100797073)) (node (lf 175926223028284) (lf 8855392017465150701620) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 1044943975603830854) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 1098987168514752568) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 7896071241543333707806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 16643981384) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 135249326424076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603750411) (lf 963862690173468712) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 11274879016) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967253) (lf 1130494775464869902) (lf 8120967253) (lf 8120967253)) (node (lf 136905775538391) (lf 108861718052886) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47830836371475) (lf 1135023662652096547) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 819750794525327406) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1269816) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 9002947947960004640806) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 24741763391493) (lf 8855301925681393827856) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940559313576148996) (lf 9150449851752004452406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487591464) (lf 1130537662458789992) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375405) (lf 1153051260133146692) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 116558836432926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 9298239994716249522262) (lf 14430150867) (lf 14430150867)) (node (lf 7852679219) (lf 91268994875406) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 1116987273641295907) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 783720897994670124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 1130512368053829652) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 7231871364596804927524) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 9150539919346505515054) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 16375570548) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 8855446040869469945872) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 131953610063926) (lf 15503777927) (lf 15503777927)) (node (lf 7315742795) (lf 7305658325498614562824) (lf 7315742795) (lf 7315742795)) (lf 3309881)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 774706002158518302) (lf 1384489) (lf 1384489)) (node (lf 1486246156182241290) (lf 117660629778496) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16980517101) (lf 8560181037701221892104) (lf 16980517101) (lf 16980517101))) (node (node (lf 11342520453) (lf 864780748316999696) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594819598) (lf 94569274638376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990909030104334484) (lf 1130493675550572552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 90169885884436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1543675923) (lf 100066497462326) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 864785691287486508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1130538756467507222) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 1098968476816965668) (lf 2056435) (lf 2056435))) (node (node (lf 1288081172555022350) (lf 6641602564839673528336) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 936856485035114564) (lf 7986815079) (lf 7986815079)) (node (lf 3211543) (lf 130857453863016) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 7084360459103108497438) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730823) (lf 1080981565829988424) (lf 16040730823) (lf 16040730823)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3020005381) (lf 819744752982736926) (lf 3020005381) (lf 3020005381)) (node (lf 16308936883) (lf 8264961092519480180776) (lf 16308936883) (lf 16308936883)) (node (lf 999917328870719638) (lf 1130534357481406472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513108) (lf 6125057705276382412822) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704687637) (lf 116559171977288) (lf 5704687637) (lf 5704687637)) (node (lf 11511308769138242388008) (lf 117659287601196) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 17248821469) (lf 137999849816102) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345000124) (lf 108862791794726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188507280) (lf 9150395787665754980368) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559293) (lf 9298122882434240004148) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 1130537660177088582) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1099005860212703288) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 9298023791147809767454) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 9298122900026426048596) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 81373390077966) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9961448981879698046982) (lf 1134999476013858856) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 116559507521576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549291054145634376) (lf 1130512367651176462) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775308983) (lf 17181098006) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044238822162438) (lf 14227767363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 1153049059096592422) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 99517413531813) (lf 954842291477479440) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295801989) (lf 1008906378532159542) (lf 14295801989) (lf 14295801989)) (node (lf 136904835915945) (lf 140754334629998) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 1153035867104346182) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 117658348077086) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 138552827412566) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8560036925811680657422) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930775) (lf 9150368781461153497132) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 8121131113) (lf 9076545771971115532324) (lf 8121131113) (lf 8121131113))) (node (node (lf 7896026205551422750854) (lf 16107724912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499757) (lf 9150548926545760272430) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 2097307) (lf 7315693605) (lf 7315693605)) (node (lf 3490055) (lf 134153572876356) (lf 3490055) (lf 3490055))) (node (node (lf 88859811084653856798556166) (lf 9150666003643397701648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 954868679756546112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787)) (lf 3506491))))) (node (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 138548129792016) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 1135012667535720512) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749317144620) (lf 134149546344456) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 9298239963929923944478) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852433477) (lf 136354475212896) (lf 7852433477) (lf 7852433477)) (node (lf 68727329415221) (lf 107761669537806) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023080250851340) (lf 11678277678) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 16845553686) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300021) (lf 114360215797796) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10067542152) (lf 16912449603) (lf 10067542152) (lf 10067542152)) (node (lf 16980123837) (lf 123156980039726) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 108862053597240) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 130855172161606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 9150359766565317345310) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832771213) (lf 9150666030031676768320) (lf 14832771213) (lf 14832771213)) (node (lf 15906676909) (lf 9003056017858387312648) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033271307) (lf 1008895936393117712) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 8264925063722461151272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151127) (lf 85221278416904) (lf 5839151127) (lf 5839151127)) (node (lf 134706483601589) (lf 7674593213570546450452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 1135007172595253302) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 105564659515436) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 16845668388) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 1153029267752779812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966579351) (lf 9150359758868735950864) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 963869282075738164) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 1130534361507938372) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 135255768875116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 9297969747952281223198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040648847) (lf 1117015860944044104) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 1153011673955860492) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743109) (lf 783718705078321192) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 698136016963354636) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040562678857908) (lf 8560027923010472411158) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12147925125) (lf 138549404860488) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 827427) (lf 936839992360697894) (lf 827427) (lf 827427)) (node (lf 141304224751809) (lf 135251071254566) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 417827) (lf 8855256889685120040976) (lf 417827) (lf 417827)) (node (lf 680003) (lf 9150666023434607001652) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1130531063778312272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 1108019656671526968) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 1116979577060130846) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712273) (lf 123159530176596) (lf 1712273) (lf 1712273)) (node (lf 9445818464107210014928) (lf 738668407972724750) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671497359) (lf 810742501865848876) (lf 10671497359) (lf 10671497359)) (node (lf 134702322573461) (lf 9150593959243499175976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 747682760227078164) (lf 1007709) (lf 1007709)) (node (lf 1117028513516011702) (lf 8560226081394077073430) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12282224791) (lf 1080987068958376032) (lf 12282224791) (lf 12282224791)) (node (lf 2056363) (lf 963865983540854830) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 15570526312) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 13959299128) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 8265096187314162008080) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 116560447045686) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1117024664621465828) (lf 1152999579059339272) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424565) (lf 9003056057440805912656) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7822176178857304195102) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028805) (lf 8855392024062220468288) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873069) (lf 1098953083654176776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 138554572243056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300533) (lf 135249460641806) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956877) (lf 954862087988478004) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 9297969755648862617644) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024093) (lf 1130511268676403222) (lf 1024093) (lf 1024093)) (node (lf 1153058410315284712) (lf 134151425392676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 156134677839884) (lf 9150296708473952649232) (lf 156134677839884) (lf 156134677839884)) (node (lf 1135012671898681516) (lf 138550143057966) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676933) (lf 138004279394360) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 127557308317776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 783713201413275678) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906414733) (lf 136352327729216) (lf 15906414733) (lf 15906414733)) (node (lf 62129856897071) (lf 6051171644292049518604) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11476787339) (lf 9663963152) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 6715425583125804515368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205973) (lf 134150351650836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161436819) (lf 1008911880586788928) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 11543314476) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 1130537657895387172) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 1153030367264423972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302673) (lf 783705504831881232) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 1135006070465953844) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 140754334285892) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 17181884534) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 130855843971214) (lf 1135039055815114824) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129722695761) (lf 114358605185036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774698310208405636) (lf 92369916067880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412501) (lf 1080956277062434856) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967255) (lf 936833944040112140) (lf 8120967255) (lf 8120967255)) (node (lf 13798705064518622036022) (lf 91269531746326) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 954862087049461892) (lf 963886881576763476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 8264952088618760306734) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 1130538757541249062) (lf 942187) (lf 942187)) (node (lf 141303956250849) (lf 7674728331454972461094) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1466531) (lf 864770298124697616) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 138550545711156) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 140751448268880) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 1153030369411907652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 8855392005370522796062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16174948497) (lf 138552693194836) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 9002749776382260445198) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222795) (lf 954857689941966892) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574692) (lf 136350717116456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 85222083723284) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 9076897045045469675542) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1135030264486920288) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 11677532206) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 15973179502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 16375513144) (lf 3326211) (lf 3326211))) (node (node (lf 8412490009117514285188) (lf 116557896908816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 9298167919530025418806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465768) (lf 90169080578056) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178809) (lf 9076897090125446414440) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 92369580261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416009) (lf 8855401031261475225664) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091621) (lf 8560172030501967134728) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342520455) (lf 774708755769425936) (lf 11342520455) (lf 11342520455)) (node (lf 11142328850567594852390) (lf 8264916056523206393896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510330671253) (lf 698136016694919176) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582258228) (lf 1153055654555844622) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 114908697043081) (lf 12080930868) (lf 114908697043081) (lf 114908697043081)) (node (lf 855784546461073558) (lf 9150404810258172526636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810645) (lf 1130531059885998102) (lf 1810645) (lf 1810645)) (node (lf 140754200461544) (lf 891802890870915108) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 34636696838159) (lf 7822176171160722800656) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 138005219033144) (lf 15369543845) (lf 15369543845)) (node (lf 3227925) (lf 135253889826896) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 8855220868584682405918) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129757137731724) (lf 1080980466318344264) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194347) (lf 6051207673089068548108) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020005387) (lf 756694358199435294) (lf 3020005387) (lf 3020005387)) (node (lf 92487031301390908245950482) (lf 9150395800859894513704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122609976533143) (lf 1044920334828765192) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 8560226080294565445652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425491) (lf 12886237248) (lf 5704425491) (lf 5704425491)) (node (lf 94300641436780481776877608) (lf 9298113870836938735660) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15101321425) (lf 11141341222) (lf 15101321425) (lf 15101321425)) (node (lf 141304224653501) (lf 1153055656032239652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1581201) (lf 7822230214356251344912) (lf 1581201) (lf 1581201)) (node (lf 175926223028280) (lf 9150539922645040398388) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577847527) (lf 1130531063107223622) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 140750776483896) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 16912449608) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 17181016076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 25840603750407) (lf 963877533915988008) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 7896161319033439420456) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120868937) (lf 10403037198) (lf 8120868937) (lf 8120868937)) (node (lf 136905775538359) (lf 114359276273686) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836371463) (lf 1135023665269669972) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1007672) (lf 1925349) (lf 1925349)) (node (lf 1157563659344150720) (lf 9076734924254977064998) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 88255274378863047984037892) (lf 9150449830861283524624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9298023804341949300790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 1130537662727225452) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391789) (lf 1153055658179723332) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3309943) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 8855401012569777553438) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309199059) (lf 131955757547606) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 747675607227482126) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745353871) (lf 1116987276527599660) (lf 11745353871) (lf 11745353871)) (node (lf 1098981675319459988) (lf 7822203208151649861676) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 7305658340891777351716) (lf 8121147497) (lf 8121147497))) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 16846323828) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 114362363281476) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 9150593946049359642640) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 9298276005921082507318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 1153012773199069192) (lf 7315742763) (lf 7315742763)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 7822194193255813709854) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832771269) (lf 8855446067257749012544) (lf 14832771269) (lf 14832771269)) (node (lf 139104396091565) (lf 1153030365385375752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11342585993) (lf 89619861930000) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 6641611585233067819048) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 747682759421771784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 738671706507608084) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 7896071249239915102252) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338135) (lf 140747891458070) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 1107975676205924388) (lf 2056427) (lf 2056427))) (node (node (lf 1288081174635470870) (lf 7084324422609508073488) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575607) (lf 9150449850652492824628) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 1130517868833275972) (lf 7047274567) (lf 7047274567)) (node (lf 3277079) (lf 134155988795496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 7822230222052832739358) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027382927) (lf 1117010363385823304) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 738667308461096972) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 1008913529518686238) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 8855256902879259574312) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1130537656016338952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513076) (lf 90170020102166) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981059645083369476) (lf 117653516124195) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 9150593961442522431532) (lf 516157) (lf 516157)) (node (lf 17248821457) (lf 882796796832153638) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513899808129212) (lf 114360350015526) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 9297969740255699828752) (lf 1335331) (lf 1335331)) (node (lf 140750441922748) (lf 117659824472116) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1108013059601662008) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 105563719991326) (lf 15772016811) (lf 15772016811)) (node (lf 1513271052884049936) (lf 117661971955796) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419347177) (lf 6051207674188580175886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387275) (lf 11275624488) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 8265105207707556298792) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549304248956272724) (lf 936833944174329870) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 135805995245751) (lf 140747555143702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546515) (lf 1008923977362178134) (lf 10671546515) (lf 10671546515)) (node (lf 1466539) (lf 9150449847353957941294) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 13288824902) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1153051258119880742) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 963849490866438160) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369543813) (lf 1080963973643829302) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803301) (lf 140753864188020) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195187) (lf 1153049061244076102) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 9150593953745941037086) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 9150666047623862812768) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 8707610878401625505806) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 810743601377476654) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 1130493676490096662) (lf 1728667) (lf 1728667)) (node (lf 66528306077753) (lf 1153012775078117412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237141) (lf 1135043456478969976) (lf 1237141) (lf 1237141)) (node (lf 8389107757) (lf 117659421818926) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 2097275) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 17181474884) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 9298239956233342550032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 963875879145504832) (lf 5436416071) (lf 5436416071)) (node (lf 1126030764565946538) (lf 114358336749576) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p37343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec0d1829f02fa0074095812d01f20a8c66a408581f61d8404281bc800b0014377800700b63d9438187011f063e347c485b50cca161c2f3429f815e0a7c07c40858a7e3e32002c4a5000e020c04280fb00b605fc0b78eab20a23dd473b82a5053e110407780049d070b041b54e818a2e10da73fc6b30e2533661e585b307ed20de15c8318800f001c081805900aa39d421f8f3e8c670dd41da45a38f761fc2003c5c11cfe336408180071eee015474585c103960f2c2d18083010a0204029906704320a940bf8ead1ece18cc11e83f71e0e129425c82d11f2e1bec5f0879509163e643868f948c673d9c7c9828f1ac635941e586331f1d1dae3b5883709c1001e2e080071cff0f2c029816f07ed001e66c8103010602140bf800699b317041e5805500a610fc66c8cd71cfe42247434e7f82fe3a3a3f9c8670fe5168e08185a300ae3b5c3e0c05700b6015483c45a38206016c2d187c11f0139f61e483e08f83016402d85a30f823cf273dc3c90392013c0124e7988ea14026a4c2e505d20daa3e0c5a30f820be407d805b00aa35247448e778396014c10d85bf034603e4220800d003a05f425d84751eea158c2aa83e09a93168c02d80551d12016c2d18d611abe1f047ba82a505460a7c0d182f90106021407d8053088203bc002817d025604b466ac36b0a0214ec0de8761877a3e32002cf6502fe3aac1e48f871ac2357c0e5805302c600940278f0505a200147c185890b6a107c280847b0ade10842ff4005800a00042cd87030af2423a2d1c7c105f2040c041808501f6016402a808100a60f2c2d190670ec23d3c6a38e7b1a92068c07c844502fe003400e8ea71e9605f425284b909663d5c28086fb1cfa0f842c985890b2e1c4c1248ad08ec30be4833843f1cf23354669843b079639dc3b083f70ac216f42d98e830df6107c280812d090212443898c548b47422c3e0810300b2168c79f4e7d890612543ca82d51ea9168e14783cb0106021402c805500a610fc73c8e77087a10ec740876107ee16f42d98e831cfa1bec2d184211cfd1d866698cd50ec1424e28b8500a1171f040818083010a0154040817f21163a2c17c80530396170410c83cb01660a7c1528f771d5a3d9c6b28d6321263e3c2c4823d07ee3c1c22284a5097212cc1688f970a021bec3ca848b1f2a10ac7c885ff050e09b42b78b2d0d422c123cac00300021e52849c2a51f26358c6b28f6705f2014c0e585c104320a3c1e585c30c671c0c2cd824d009e11140778025025a140421586331f21218e43e886290e30e0c0de476d8eda21c2848c43b09661402845c7c12115423e2e981d9211b1eec429508b80a617041e58055087e3a1c66c8cd721130fdc21d87618966107c28045a38b4618ce2b986490be6174c428876110c618ca843c843102d414624490508f2b04fc3ca84e08f7721fc3dd5065824e0daa3e0c2f920c91dc63b887c0a10b0634058507b81f606f2832c10300ae016c02a907b0206020c042817f210e001e02c805b00aa014c003800300023a2c7c08f3f1d5a3d9c22381cb0b8212247c98219210a3e3c11e90651e0d421e0bf8083010a016402d805500a6001c00180011d1e3a2479e8f651d56110c0e584891f0e42147c185b5043208f478290658b060b4483283d6a10b001c00085770b361c0c8434e8f810a016402a8053079610fc73a8e851cba170424483f7094a12e48428e8ea10f174c82383d6a10b1bec828505990ce20da3d6d0590f59420e2dc85c1055142062898463086541fe17285950cf61b1283ec1df004941de21f9076a0db41b43d6477b8f5a1dec4228534a0f73b5c83cced5087e398283bc43d055941d62df8218a0e7072c10d507184ae0ab2837c0f7055941b64478844a0d7050c0a48024a0d3145c24e505ba0b614d2833c1cb0b82086a3c4c8730f11419609f88150f33219c3cc485d90e62172826c6770d79412e82684dc8f2b412c3ca50638e361cfa830c87f1021417e2e08218a0bb1e8c42347d7910a1f5a82dc883108d41664478880a0af205c42187bea0ab146c21c5053870a40c2828c00700020f4c827c4e1209b2044825c87f106941263f3887b0f49411e408887f10a54116345837b0e55410e2fc862aa0831f9c43d8886a07f095c154503d8b62179a81dc2570c4e078414245f18aaa1b922f7c5ef0aaa17c281cc777111540de0598601206140d62db86e490d305341ee84a28eeb1dd4434501786fa405a815c37920550c86190835f056140ce0e681cf06d540c612b8288a05f1f0c43e880ea05b1c6c1c686290e81403638c900ca0571c64287868b0e5540a63ba8791020d409e40187a3910a1e8a812d00f07611f3e3b087cf04a9408e0ee83890505408640187e5910a1f9280fc3cd0a01228e451889f0049407606681e70515406e0998685093d40663028274a02f143c302872ca02b0ae4809c25707120daa808c50f0321403e4418802a01b143c395500b8b260f82427c87d0f85202e1d887798ef2202a2a9c761109e154a3edc88f0fb504960928024a01311d424f500783c60922441c885110540161cb83b520070684800c8011fff223c3d647b590961ed27fec38905093fee1ca8ff986e60ed405d8ff79012064c3bbc7770f510ee605d8193020e0ede3d188850f1d0cfe1dc833f076d3fd6284837303213fce2908397033d) (ReplayFast.packedGroup 6 0x429a87fc35f06b20c621f3c59f078643fc1f3515d82be0092853c40f22b90a363ad86ab0eb107fe2d081c3214e07fa143c28706a20a328b7c5930546130a8b6c63f0cd5459e32485cca1cb13b41a59167107d1e7e03181c322521e7c87250f5881e43d28b5c52908a145a601c90f4a02b0e9480a47a98f520d2c8b3c84b0ff91f263ff87c8a25f089c897516589e212ea8b1c5b70dc545862fc844aa2bf17e42b7515d80723d5482390f48f87089c3e1515b844e1be404890a7a14e174a83ac1cb062a41d28acc7631039455e29484bea2ab14b422550f5878215dc87a5153a04e0eba8a8c4ab159544d61e19134a29f3e84280812d090104a60948500a29b146c3ac50d7a20a1b8a24bc49721ad0f5e1e083d6a297070c0ff512f83861684897514987160daa8a3c0fd0119431603c81cb062a43128a2c59f07d5450e015808ea28303bc012513f8b3e4402892c4b522491116222850089730f2c03d84b907ed1f1603187c487c3145c24f4219873e0c6a058c3c90b12010c1f08517039608fc10b8219014217ac058913f22821c4424f865f08f210dc0618024a2831c3434f856f0c721834336513f8396145c36b856f022a183421b51398afe123434c478b90fa1e2a3fbc88f0fee0d2a890c5e30add44762448039027d417e33b86e2903f207c8904877895621da4e1c673223921de1e182250b5a44e417f91128da30f0436845ab80c616ac3e248358396417a408c09f1385128e36e831c8943128427884a28da3122401c84e1106a20e443f8843102221dc1eb85450da144b6033912ca27b0e14141513b8dba1302058c3c90b120f840a180b0a27344241f6481f81b61e3440f513786be0a9a89ac4ab07d944ce2da823f21791e6e01c8489023a0f5c0ae880f10fa1e6a898c045029d151e2a38543225f0bfc0ff511d904644743684635851e18d2896d10f221202460e18090a25717cc3035129823a05721eac3c107aa1e02893c5630aca0092884d109104544962588500a24714a428051218b4a0faa88fc87f102243ea189c05b221d0c3e187831306d544764218876902f072c10c476d8eda205a88dc5b3217b16242f6409383860164048c5ab217900060488001012544661e0802f07ad445e3d187aea153097c1b546d3a1522042367c6d30a921b3a88ac02f21f5444e0e185ad03fd44461e181c30b5a07fc1f682f9094a1ba2887c3c30b5212a41f650e7809a061a42cc8590f911f0e17f86ff05aa1f0c873510d8b420bfc38190e7214e440a885d0611039442642187c69037206c40743d590fe20441ea51078b6e40d4882c5670c89440e2b985d2a1ff43fc2e9510187d643fe8448850a1fb18ac2b386bca1f70f042bf848707ad426e3c287ff104a0faa1f4c3c307d1130e1e5909a8983130427b84c2a1f311d425f40b181d2009412e80c3016143de33b85930add43d624483d6a0170f2480550f3805e023a878c30721cd21663ff88590b9d43be1e183ed02b643b617b8820a1d7437402d8857011e1e0e4218782863f16f403883f6863b0c741ab831e9f0f07047c350e98d7a0af436050e783864392439c1c30602089c0ff90a70ba91e36439878ca1cb168403181fe8f8b070c08e82ff03fe05743cfc7c505ef219c3cf414d83c60534179c2f7069e0bca82fc07d20bd438e0b4852b097d43862c485e6960743845d0837f160543861ba836f06e22c3a363c1c9008e07aa360c6c70ab21b023ecc86b0fb1437e345868d182543762cf85d2a1b7094414d50d98b2e07ca86bc4930a01435605580cea1a719dc35f421b874e0ea410d50d185a63d3a867c3a5062d43362aa85570c89432e2c79042903721f440d83ea83af0704019826d03ad432633b90349f2702ac07c46eb8e361d5a373c6e70ac21baa7c8cf911f2619247c750c7839643162df821aa1870e8483847ed90f61fb2860c6e50dc60c5425e4cd588ee1a0a436c87f10d91f063e08cd4a17f073412c8024a14b016c85250bd860207fa85dc0190add42e62d683eb87860faa85bc6fd0e063f1a85ac7bd10df219c43750b385720daa858c1cb0b7615ba857c84f0efd42b6293844ca15701ac7a550a990fe1e02853c84f10a142961e183eb21470234850c81b10fa1dfa84fc257054d42766c982d119f520ce43d8832a137010c1f050998ade1c7433e8500a12f16bc2f450958382415c0ed43b1872a0ec243cc37307651dce3b988788e4f141c393508f87820f52845c3c307cd422643e881aa0f313d421950518382075a394c7190e511c9e38c87269f431c747d0440b878215dc20583d49f4319e42804f8785a215e401b81d89eab15dc20785d29e9f070c03182ff03fa1f0e19c87c310fa1fba7a5c257015e03e2756c6b90e793aae0b4852b035918ce1ca86329d4f1ad4351856e9d1f0dd4283851f1d1314d41da884910962022743c71b0a321aac3a04e778916064239fc51b0e7d1d9623e843f09791d8e00487650ec533567b486fb1f411f0638186f71ee11d862c5823d0bd5001e2bc81d6800b00140818057000e3b5a24ac73120a9110618d84bf057211d40a740078f820016081805b000e3e04003805900b6001479e42a389221254280412b8a5e06f2042c77b03390016003805b00aa3a2402d80071ac2357c002805301f6068c14f812b06220c34042836a825711046b08d5f00a6)) (q (ReplayFast.packedGroup 6 0x60c7838115014208747828ebf00c212ac4ef83e9104242247848f0120b2214438185d508ba138a3cfc4a91d951e363cd848500be060c0c281150f1a397c72d8e671cda398c3cf8e6a8f1b3c1c227878d1d823c5c74f8f191de642e42d684ab023a20744ef887320c2034c4068b671e2a18fc2178c3d0c9e3c6a3c6c7c900ba204477b8ef91d3612ac2cf811d0e060fa44ef882105ee416489484e305f2117461e887301a618fc3c6481180ba0bfc40882271e523a8c85c84ab10420bdc894481185fe43ac7948ea10e06210c79591708f933b1474c8ec71d7a1c0c11385a12172429c8448ec310a210bc8818ec88f6f0bfc875479b80e221fc66c805f007a045412280a08f1b2d540ac8b6689bb19642f34485890a13723b3c23f00de0282299c5b10e12417a298c35f062d13768b98f06890b017c08a803d1e0e01c466c888501410bf615f81308163406478040a78f1a1d9a02fc0a703063c1c058805f1cd2397c5ed8e6b0956061472d84891866145c219405f80be43bc0538e770865017e7838183014e017c227911101620bf402e81851e0a12ac4ef809f012a1f242dd881705f238ca17ece371d8e3b14761859f00c200d440d840a82b712ac2568f2c80bf3c1c05380b1030601c418f887f030a0c7402f805d090a0bf407f8e411c7e39140ad8e3a890b3cc477c83071c850bf617e8f151d3e3c7c77983c10aee0c1c24242fd85fa3bd474d8efd078215dc1818485895a1e6a17ec2ff044e204455d405f9d8e3b047618ecb1d7a15dc02f886682b715dc43340b19d5a01c466c8f24814f060c4128e2f0162010c1e48f07014e39b42c490ef105e39f2053ce5f19a2010c5ed8e6b07860194255859f127e0fb440e882105ee416426e85310a66061472d8e67023a00c4894870302b61d8c17e84e1014e068424287b709d9137627184dd0dfa120c7374bdb9cbe01c418f887f1ce2398c18384ad063a2f6a412c043104a162473e90ef079220be0c2882e9c8712b45ed482f8a2e113c2d7843722b619542ebc23f0bd517562eb85430ba920960c2882f0162060c783844f1e0a01843e4806f0b76209404f881705f23afc719c4ab07d2208417b91291d39209688889e48f93061471980ff13ca027c3e48ebd1df23bcc80b91508f93018485c88250f923afc780912f1e1138ce71b8e431c7638cc71f879f844e0bfc255879ea2ef163c21b51758932402a417c07121ee010c1fb855508a2149c29684f71cfa145c43f831f0162060c7838185093e091418e80a101f606dc4178ebf0f82299c8b4cc3f02b22f82417c31d048a120c3778715051a191c22f882f20b23afc2709175095a45a45065175848a13840ac84ad157645a680c8f1e90d71be443550ef80e23362058c0b100e2025c02190ef0b1239f428b844f0b5e17ac32a8436a267061424f40b1808643bc1e49169039616d489980b1031a062c012517387fe3c128b4d0ef19b2010c2c48e7d079206148adc517089e43042d7849f086e19542fc85e70c8a1a7c355856f0c560734141834d054d43be8778f069a5734ac696850086430e94190514f8b0a19542f5511181fe38f2792c41508123c92795c42f1e5544362bb85d0a1ef16e41fb50ef882a3c22875d0b92212436286bc7170cee1c52860c4f708992216122887f110939be73e85931cdd411617c86eca0333c2480bc2271de13c8e2dd82169d5b10241ff8f229cef13bc226488f8f320022442c41507fe3ca243fc5c107ed21f6033911090f7142473b4877a03e453a43ac5bf218121ce03290ee90d716844394869880e43aa1dcc37d0771219e2d0915a909716dc86b484980ce21da421c227221921061bf90188a8f018c2a3483f879243da003c1c1000d20f638d8eac9077145c434472f8e321cba0edc1c103b507660e081d887a30f041e843d387820f4a1ecc3c107b108060e1820083f7070c0fd43ed87860fb20fec1c303f920e638c901690531c64822472b8e321caa1f7c3c307dd1cb638c872c901b103c8b447b7901a1eda3d5c80d0f551fe642587f880d3212c03447ff909621223b4c7ff0ed11dbe3ff876e8f0b1ffc3c247df90861f7a413c8431071208e42188228f9b21ac3e6479190d61e423f3c87b0fcd1f8644287e08fa722143e947fb911e1fea3f5c88f0fd51df6433877c8ffb219c43a42b790fe0ada20ec87d08391f4643e87d08ebf21f43af44ed908213b23fdc83b09d91fe641f84ec8fc320f4276441d904e10723efc82908390d2e3fe834a8fbb1fec1a547d38ff20d2a15bc7df056d1f463ee82b68efb1f8415b42558fa209523b4c7d304a901a63be806880131da400447678ece00223afc75f00111dbe3b78008a1fb1cc42c690fca227159c31550d980ce444a18fc3cb063d0c4e20283128437072c10d4cd5839243622bec71d19a9075e2be81d6a173019c85c4eab83123aaa39fc71b0e7d3e1e1168f868ec316d43b0429f80ea0a7a098c18b02611a0e38e868284c7073413142178396085a10ac1cb042907ce0e481f283e307240f841ed839207b20f7c1c903dd084e0e582128bff1c7c2ff473d8e361cf239dc71b0e751ce638d873887ef0f2c1fb42c5839e0b12240c3cd090107ae0e481ea835b06240d647418e361d02806c381201941d603c9074897316f425c506780fa419a816c51b205945c677b8f230b42) (q (ReplayFast.packedGroup 6 0x9b421b8439079200940e582a91a6e23941498cd722a3119c07c48b986a60d94144818b09ea06346b58cc924763494136843708720f2401281cb1a6e48f410e915103ae357c3dc85ad00ce213c0fe81891172110c2338cd701a6225a91ec1cb1a6e15942ae88c504461b4c6b3523b831613d40c68e7b087148e60c5818d03de072491bc55b004948d61cb83b2a2a313d48a85233822603e2472c18b031a23944718024a4630824125483d8a320e2c41e476b89521dac887522f8406092a916c14b030d48ae26984d513c148a62f2818700960932913c60d0c3215ba912c3cd079612f2911c39306120ecc3f68804a4431c7c280521f839a072c153521d84ba0ab290dc3c90861182e30b860b0add486635286b70add485e28f8c1ca42b15842aa86c2a427080c867824b06be196415452118a12482a1a1c509241609de82e853484e709dc1a18272a41f14a4229520d88ca1142905c37d0176064a904c52114bd481e1d1875aa40b3d8c2088df8a407080c155520181ca0fcc22751ff87e600928e5c09f239547f61b891d0a3470d441a68205234547ee2ca81f2a3f3082412142af8a520fcc22942ab855e0d6415551f78a5247d60b184bea3e703a48f8c63f055947be101831ca3db1b047d651eb8b7e08528f4c5071051479e23e8130a3cb0fcc22651e3870e418a8f0c0750425477e41a844ea3bb171c7d151db85921fda8ecc141028e0092170c37703a60ccc17051d78b2207ba8c9c133232544162b0910483db16440f651d586920b6a8e9c2b5064e0b6a8e8c25104e941063489040a39f081401251cd88d618fc0748450a397179412651c987ea113a8e3c745238b1ab439e51c381c242128e0c20d219d46fe30d860f0add46f6342900ca37722348be484b862e0c640b7884aa3730dec348872aa36f077415d82ec818f031c0608024a36b0ae417851b38b8e3da28d8c58f1cf946be807872ca35b052c24f504186f6410439551ab8fda1ec28d4c5bb042946060e89180a34f11e409851a584423d028d1c0e3054d4686141919f8b2207c28cec3810a1e1804396519b83ba465c8ccc7310509465e0ee82eea32b11d425e51938d0a0bc28c8c0750049463e1f9816d0981463631080cb0511462e05981d105051fa61bd8691027a0b743f487e70eee221c0ca872f231302cc3008288a083410416e518786be0a128c2c4750935460e1ac8284a30302cc143517f8a161a24395517d8d1240328bdc15906153b462da82149beb16540f64deb84060a9a6f4c58b03d9015e02b8deb00ce01946f44deb80ae37d40318dea80af015c02c805b1da1428602c84050b5a023c85083eca09f122401c904f07ad45e62c59175808207ba8b9c5890bd545c679882d30b4543d62c390f4a2b700ec798905721f504960398124a2931b0c35e82b92291396e03a8e5a800b001404750f58b5e196438685e88da7196c2f5402b8056450c36990f49a9300340578d4903e1391603a8e44a2b316843818f54a2a310f421b514b808e07ba823c597208d451e00581f0a26b08f40f8512f8cf60b1274fc597009e3a7a885c783011143b6025859505d607c2875c803076517f601490a484c717f413145678ace155c36150af805201548a34005800a0002823c04f1cf939ae73581d8a03301348ba4f3185a63cc280bc5870e1a179a78cc5a7005203f478c4f318b020762796c583211d3cae2d2802902064292794c14b05e13c962d985ea9e3f0ae418d45a38b460ce2735ce6b027d3c6e2d3805902023c66149808d215e07f2750c0791d413c5e2e0821681170fac850808a9e2b1d7c3c380be9dfb0fac885908e9df300e416881d89def018c17f914a9de716540f84ecb85720e9418d4ec989de12fa763c38920613b1606584349d87052c8044ec182c604c275ec58b03dd3ab623a91229d4700ec2c18ea305a220643b881d89d4712241eb433d8b460cf226ec5af09b93a862da858b1d3f205c10b81f1202a07ba74ec59703e13a6e2cb81ee9d333904255876b8ed620821e1c11d014600c41e191591c8139c602081ea9cdf14a425d4e6d80e20282735c7990f7939a602180a08da312ac2d483030da1399e310866a9cc710cc72fc4ef0895396e15285bb20e539161528f228f3f12ac3cf4e4388fe19fc098487390e6422a720c06522691b4637d86d09c7f0e7c1df4e3b85720bb271bc5bf042d38ce160857c9c5f097c2b74cd189ee114210dc21b16a92f6e27d844c96ab14b40d64abb8bfa02b4131415b82b63b122e6d0470b9924fe3858f12910b16bc2c286550bd10f4e830803909120f4a439d0591041138e88784a909c5219e28a873890871e8c7fa44e390424164271482f80c644ba412c5110939206e0aa8762902319dc38391628f37144c21841ff8aee1c0c0ff478d828a04c2242c5750dfe174a1f4c0350815029e29683a70359018605380da80bf1e6c242805f007a060c3c680611cbe39ac2558065030a045472d87671cce398c17f85ad225243b41f640618f1a1e6c242805f007a060c0c281150ece3c1475f806109560fa441082f71e023bc474e82ff22511f2601c90fa8f1b1e6c242805f007a060c783878d00de1f2472f8e6d1cd6167c255806507da2084844905910a2204408a80a113be399c10e845d0e061752408c4e30e06399a3e4c78d00de1e6c242805f007a) (ReplayFast.packedGroup 6 0x1d843309232811716941e1821d193e27146518cc9005200140298b570115183e30783c3043a327c4e28ca3000a01e4653460f8c1e0f0c65185b5194d183e10e8585193e2714002800b03e2006c1e18ca303920d941ad836109fe0c6c3078ca700ea085415685f90ade1a843414ca79a6e08946aa460f86c213fc64f821d138a00140058ebd0b0a006c1e181c90bd2183c2b7868321da061a4e2c0471389327e1e18ca3247e3492525ca4b196e327c1138ca699b71db489c4a4b949636341148d3a949708c41128d4a938b164414081ee8787060c0c2925b043a498c1e18c330ece028403580711a6e341427d84ff097a0d841ad831706ca0bfc1538d5f19ae12ac52589c487870f0c3b3806f022a00121e1cd3b078630ce08a809500090f0e6848063038633bc27d84ff014201ac0388cdb097a361c25585ad186610842178d8b199a0ffc1e14c3399de13d427f849d1b0612241fc8c32a4b7496c931c00b007a001292dcd67043a496c69b82271aa9496e0378005022a0282872c621019d066627d806b24b5065e0cb819921c9498637d876a9cd7160416b8e6aa4bf045c91cc03d01413c5e0c5818d039601f4012454b89ea06340678049086107ee118800081b3070c3c5884f03fa07ec06c854b02a61d7a66fc04b2471333e2b982290ba1331e28783810e59325e03e8f169927325c64980fd01fe32ca649cc930202333a64bcc97198e040c66f525d831206f292dc071089949661d681bca4af1004795488f911e04fa850c5850bd5212620288489b6b12ac8504b57800a0d9427d835b09fe33246da8cd701fa328c036806f00e234141538d5f097a12ac525cd371a0a0d6c1b081891aaa0c5c17f8a4b01a62d5a6dac06b00ee01d40398ca31abe34dc6828405109235526d0cda1081e36d26d0cd99080636826dac3f91b6949561e5844ca4a70f2c225525182de1b7418d524f831606341e480430049493631f82a8a4970d941ad818d031203e422382a8a49303a408d52478a820efc0de52458972061a920c16f030d48ee27d8452a2bf10142088d98a147016c8518312a1f7053c0c348b988860a9a3c2c4fb08950fb602d83ec87a717e48584005917233241e98d671aaa1c0c91d8ca3005208c420d80050f021e0c83087bb10ae1e141e483cb1ab6357c2cf8f548f0b1c0c3c28d5b0aee43ec8ac8f55114635cc69b85990b3635e42c686770396457c6b747858316063473d87851a4a00942bc81cb0ba6168469b523b87a6359c6aa88b9247649040e481cb1a4a091411688cea4830f4c6b38d55117248ec92087030316063401283c90796356c6af8577030a060c6758d050956413a920c043008200fc6ad8d2519d608b4751523b881e1054885cd5b0842358a476c3dd0939228e2ce86f70ba5207e2bb85791ab6013c6924785809e01346928f8719d50f4e0c584f5031a0f4c40f8025079210cc664818d03160f4c40f80250792356c01a83cb1abe175c45c858506ca0d4c33083f922160a0c6928583211e20643c288a3194645446aa48a38316063447680bb0232228a8a8c05b0456023a885c3cb1abe0f246ad80352215449e112808ea2170fe42f585e70ec208741208d371946019c77c808e903f0f4c2eb88b9039634dc0e48d2506a60d94141856b0b0a062c1ad84f506c2207c330862b0bce1084885873d0e121aac3568d55063235e40a7830119d60b44484510b9ab60724692835309ea0d8427f90171ae6126c6aa82ef090e0b4c487481f839634dc0e48d2506a60d94141856b0b0a0d6c27a8361221618ac2f390791cfa1aac6b9873d0e16355418c82ef1af20b4c18089088baf062c0c6912687a722e4664923b07a608742eb92451946356c208881e9df310443c0877f20c2422488a83131ae61c246bc481f8cc216142f5836506b616bc2da85b31ade34dc1548d5f00b249044728cd701460a4c40f45d7917248ec1e9821d1ab600fc67584f509fe122424e90790b0a13ec27f86610bd616cc2d88d5f1af212ec1fc84a918650f4e91d8d5b004e0f4c6518041007e3494675858309120f6440c87711df235521e9c3d30b5e22e42c28011002617e42b7923b1ab6009c664841120f210f46af800507ab016c20887810efe41848449115221e35cc33b8d7887a748ec6ad85d7194610440138cc907a6012c692858307aa00121e9d23b1ab6175c6518411004e3324675800507a61e022ebd23b1ab622e42c28cc906ca0d4c27a84ff008200fc1418ceb093a1224922866122a216d42eb51519ade0d941ad8d370552454466b8293154a2bdc04d80bb1361491683c923b9172332402780431a4a328c91f923aa4871f1c41183eea48306340c480fb01fa03e466b523d86022aba91dc0431946009c91d85b50b6616c469b8d5f1af212a4850523b8086328c0278d250842009c6b18103082e00043c087bb1afa197c80b8d731e623552885c65f1af922e645c8d6b199248f46ad80431946013c692802706ca0d6c91d8405082e106c6af8d631ace10fc2d9907719ae015407e910b043a088410b8d36a477010c651804f1a4a009c91f923b03ad48fe1158d54a47b13d41e78438a217075c88587bea4771efc3c18004a467101420b8db0a2a306340c49232917348ec45c48e5831a06248a848b991720d4c1b2828903160d6c27a818d031235ac6648d6f1a4a)))) (q (q (ReplayFast.packedGroup 6 0x22862968d7285cf1644450412785ce049a74dc3cb1e2d39e60278e9a9bd709048bc487f80fa21fa66ac04f19a937368ea826e9b9322343bc86329b630e0428787a3110606448c9900c9b330e2c0a586b905e1365610190ce9b1b118c2284d8b8a2633226c3c371075d360e286920a9ae70ea407b81ac9adf16f425883f69ad71acc24f4d63a2ee10ca6afc2bb1a21356e103863d207d029e0bc80a699cf144c6734d4d86520cfa447c0a30062223a6a3d02d0c5241541438593009e39f435c81f09a870e946f54d3f89de13dc69dc6b32359348e0b383a7062d346e356873a9a2b0d7c1a781dd0509344615482ad01564642686c389230e0bba684c37522fd341628781929a0318841444ceb88c610da673c4630a81334e0c98ccd8f5622343964cc988d21502653c075218d248e49184509867013424b91b093bf18a439f498b8ef606824bec465086d248e7c98077089522d6350856e9143011c14081f290fb140420f8450903f10ac280481d8b1a0f4a047c02f0aee167c04788690f021dfc830908907ae132c1f64127824e44ba2e6c577222a1bf42e6481b8ae6459a3c2d0ef0a52162426186e98a2e39e2368c58900fa39f466c85fd8a2e3ab22d4c5b5047e1d9c23785ea83ff089c0ff402b8316063401545a58b82112a20cc85320c233ba1f5c6ab0e79023601d85fc800300040468ca2833306646d884091b3106661fc83ff1b3902366198d6b09f613fc0cc800516ae01c403684bd011a359c6af8d0507d612ac4ef43eb9b42108420a8d62811b066400280711ad6023403884188333498c6b5842f0332175c038806b07d636842d7923a87d71b446b541999ad6498c21786e907d6066405085a507963c5c12245a59ad61ba46d085a4833335ac214819887d7498c6b5818d019e18541f58429103616a404687848b5335ac931842907d60634067861510361d9c0c585a9004a35ac1f5881d12fa22d422d8d62903b35ac21786d18dd216922d4c35309f60d6c27a8189248e35ac0c680cf0c4e0fac2f386ef085e1ba41e1818b06a613ec1ad84f506c213fc0c4870d0e16126c17784bb0632053c0be8bdb1f260a3c2d4881f0da234446868d011a3634241fc912c8da32074368481f923a226c22d8922903b0bfc1838d948da3350c69f8d3b1a9a339c1ff86d09037498c3b3836509f60d6c038924b054e19142284771830612fa374c18d0502033a2d2cd251ab600ec2d245a99a8e3c1c6e68d8b1a2a36c46e485a921a1160e01d858320a1106627d806b08a50fae0c690e487d301dc92543d580ea03e20fec01b217502362c2836506b617e432a85af0bd619140038443040a0a9a003c4fb07aa1912000c0071ad6000404683eb1ade07f4374800483fb35ac1f484190002357c0fe808d09f610bc6ad85a5021e11322d2c3c31ad606340678265050234942c1877087d735ac1f4808d1ac610640008d5f03fa016c1e1818d0b4a3cac85283eb199203ec40e842f019e41846ad82811e5a34921f4c02907d233223b8d08f20ae4142374c5af1afa13ec65383d581ea1132046cd6b0002357c0fe80070b0a0f0c33084211ab610a40178d5f00b613ec27f800516ae0234851877f1df20f546bc884f211216c443e85e91a6e082403c84bd0dd107f61fe8401221500066b58001082e104488540018ee201dc66b83cb08323c5c03d8d051a6e01640e18081078606240fe8b571992000401480a31e321e046b7843d02360fcc4ef898b1142206a0fec77106b60f2c20c8f1706ca01dc1538d3700b2001c2d98d6b07860fa4047877f109e07f46b785f91033195432247718796106478b8d3700b20f0c6b5818b031a001401283e9085e07246ad8d250822023c3c085fda0c23cb220cc00b000a01246ad8411001600140228ceb008e34940248d5b07863a8c6aa41fb819a18aa003cd6b03f6001c2178418800f001c6b3402b8392011c0124007800e07ec6b184291ad5001e0fd85fd1ae6001c02480450786356c675877119ae01540154771878635ac2238d6f0b361934886881910a5001e6b985fd079607ec1e18d6b1e2e001c3b88ccd031606340298059004a0724691477183f635cc00385fd07963c5c04083c303a2091c40f808d00aa334a003cd6b031a03ec067800720ae1dc2669ccd30119207e40f8d6a99a7062c0c6805300b20094669810f112935ce0fd83e91ad517f62fe81fa9a97440424245fd878635ac6af805b0bfa0fa4666c08d103f1e0440cd0610ee310a42178d630816356a003c3c31ad6099414080071a4917f602d8d6b07d203ec1e18d6b031a17f421480cf085e358c13282811ab6102c69288190ee2001a2fec0491ab6207c2cf8efc87d300bc2178d5a83f70fa46af800500a62d5c1e18d67080e167c2fe859f080e426c0fd8ccc99df15dc8474ca78bf2195c32244199ace104c6ad41fd8b4e07f41498cd687d3001403b807d00a60f0c6b583e9087a10846b78d5b1a6e335c6b38cc908263c621f4c35b000a01dc1b2807d054e01ec00c83c31ad634dc66b8d67199234146b185a10052106478d90af1ade1e043bf87830bf216e4830884f10ae0fa48788d5b1af220fc6b985750ba2191c3224c9fa0b61cb21e1cd6b193e0f0c6514c9f8116183e6b382311aa9022e10e860f0b62453c6b783c3043a327c4e28ca3000a329c03e8d5f0116) (ReplayFast.packedGroup 6 0x4012430c861154d4cc6399901f24314ca699485f726224c6c3ad8c89107a2fc45a18c6707260dcc1d790271b054cbe0f182eca65b078c179532b8266052c0c8818f0a1a02ec599532997e20cac64350f18e820bcc30090f0a6374c442fb838919121d6c4ef53118bee4c4498d5327a23610d2992c71b19114c7e2fb8c88a6234c4415c85f70dd6321c1b9931f0e5232246cc8b4318ce360c3d18803076a0cfc1cb833515062bac991c2031a451ca607d8728a63f17dc15c931f19123664990cb871686319c2868ffaa63f17dc1b982b901f60e246448d99170e319c1ca850d076a200c3d18191026640b417686a50d6e07740de818902ce348c1d3836b063616fc12d81fd042d4c760a382eca63732241c593198c3a1cfa98bc62105094c466438bf10bee0cac988833f10061e8c6448b43071618746c1851b18ce1ae43a053158c3e1cfa989cae903ee2e12988c5f706560cfc40187a306e6322430f902d0a36119435c843718ce02cc987c50d03251da6682862108ca1da2986d05b00494c2e0be8186a61344e46415303830648ba6afc35706be357a97ec52d0c7e4bf2978d0471a9b13c421c45f78bee03ec6a692f10572080c69181bca5e34bc41ba8bf1260645da983c5e50cd14b460a582bb25a14c160e882f2a6070e4c9574d4da5e217dc1ba8d4d22ee1e8c40183b5072e4ab45415301872e4aba97fc803076935365758bf122ee409c6a652fd81ee483297dc1cf24f14be61c99152a5ef341405986211d8d4bd61948920a5e705a445052f18bee03ec1ba92b117e20e4c1da92df10054b9e0598cd2a5bf220c3d1850f1a0a1cb405986011d8d4a7e2778436a5330d5c1764729a4ba40522fbc5f70e524a7c94c8b80a53f18cc40187a30e5245da8c4c8830f460e242878db11a0a1cb41af91888e532e1c319880311061e8c1c48375253e143c6d890111a0a1cb41af81330166180496f87288bef17dc5c392e70c6517de5c3929f0bed4bbe38f825b06d54bb61c481e90d620bba94fc395253d49d67ff87db24ea1fda975c529241917de93385f706ea0ed4973c8030f4645da967c0d3150545761ba92aaa20305948ae47298c66201c3e6880311064b9a2fbd2670c8e0dd439483b50a1e0e241328803259e1e8c4418d05201a1cb4052857b0bed1ca61ba863310061e8c8808633100e1f34401888306ea1ca4973d1bd05e6074497352e58a5a4b92974c06b01414b9e5f88c4b15d60ca40fb808704651ca61c481dd0e514b9694e8450a5c718141288270a5c34abc80852df83ba0a2a96ec18505e54b6e1c4836b05da079c85f52d98d62177c38b502983d21ac417947b3a0521eca96bd17314454b568b98afaa5a745cc58a52d182be469a94ec0f325391ca617682f30e52345256fc3af2002067a430ca11257e2b7a3b4c0b31d0117de2fb876910c2181a967c80310021c646d882b30fed4b361ce81a0a28303d48a052cb83160aec80952c985da1a14963c13301e3143c1c092bd032103ae07880eaa58b079c0a382f2a5873d6477582ff1f754b0674291e11e714afe069839d23f14af681c900ca5771f643d347298c021ca2959d2bb25662b9a95dc33506522fb294fc2b906ea4a7a95ccdb10f5d4ade03c8216a56b1af417852b386562af2958d2ad03794abe81383b4a55b059c45052aba0020ed2954c803067d4a9e1798e7909414a962ff856e946b0e541cb8a34a54705a40de52a187120d7c1718282a53f0ed440183891b614a760768024a5371ac43895299a2722bea94bd293252b0d7c6d85293a4660a22948d1bd0e254a3e15c8db0a51b093c1b5528b98fe44e459f528986be0d441b28e2ea50f0d7c1a882ee81d703ac01252858aba156c1af835104ba0bc4177804b02820092941d27106be0d449404cdb857a1a0a3e4ccdb0f914a0617782f1009607ba93fc393076949f639691d5a3aa223293dc0f720e149e615d8024a4ef0e248099033057a15ba93ac295060a066a666c37f0a1e33348b9527386d6093c13a5271855249ac156526f89ea152c21b4e2fa06638bc1b54a4d872e0e4c526526d808e4352933c39524cd49ae03a8816a4d3409c19f47298d0a1ca2933c39316b1499615e836aa4c70dac819825b0add496e33e856ea49701bc10952479e2e3e8a91fc0cd004948ee1c99024a46702cc68251f98a4606828fbc397034147563bc83b4a3730e9c1b551ad84b617fa8cbc2b91a45464e0ac91918a46067a8c3c14b094145fe0f2824ca2f3128c6385177968645ce287920aa2cf18e43345159857245460b3831aa27320e42879039241544d6287872ca24f18cc5c351158ade43941078318a2170d7c145510182664042878c1d104e5439636b86db0add434622a8081021542ee31b863b0add42de0ee824ca15f0e240f48d4984ae0a1231cc6390c7a15ba1fdc18d1a91023e1fd808e8b9b106c2e64ccf8b42333a851c059224d426e20291509d4308f475041ff881e07fa40dc59b10351b4674d86d0a0b711f48fb5051812e47e2796c22722b13cae1c491968fa3071c3e8477d838e1df215bc1c7056d09560e282548ed307143b447cf838a1f3a3efc3c50fbd10761e2841c9b1b149c6c64ce78a4e339a68dc38b1a3534161c08d0499d7144c6754f1b80e2497a78cc50b23713c5e2d991729dfb104488a4ef98b1644d26b9c6f7216d)) (q (ReplayFast.packedGroup 6 0xe240fd831b02fe0bc4350919792ee15ba0fdc97726fd001e0418389077e1d4445a8257106a07ec15685bb000e205a45fc4ff09f612f2003c25725ce006c32081fd0e3a1a8493b84ff16ae001c66d84230e16368462541fb916a020c1c483bf0ea2095c93581fb24d616d42b181cb22820aec0a092cb09fa04c40c193a315d507ee2af8555071207ea45ac389077e22fc1c48083077e465c81f8c89116a46f2973c38903d2189c14251bd8c7e1d4a45ac257054e40fc8de8aeb12ee25cc69b92cb2282190432181e7028e22d28dec257054e034481f8183030a40a495c8a8312ee25cc5f8839b237a3ffc0d085230c82190c2238c710ade1b5426052df87024b7a95cc2b9062d465e041825726f145467a5836a99a70e042878cd29d1722343974861a692382a041d36901f6020c745915110c2082c0de8389057206249778f2b03ba4da449789312572059c12692e70635218604180fb037a4da40418e8b22a2077495c8860a2a303ec9c49197037a4e0415c82170b7e45428cbcb5d1586085410991e10b6a01e465180d316aa295a745d36901063a2c8cb8bd0a74b060c121519781f6465c0de4e8b9d16077412192b983ba32241c4818525720bb2745c08301f606f49b4808315862d740fb8e8b1e914e0e94e8b549d1732249b48ac303ee3ce41c0832d18420e6438c91bd27063b3c17d83030fee3d1c1278e8aa707060c6f9808718013a2e9b48ac31e7224bc49883890e161c1c7a092c504624e0c6f9408399124b6c0414861849a16d49c090728107020c64481b110c137966f28e3102063a2a9c9c4ef08a521864308b869d1b4e642f4486187120efc9c4939305724e9418d8aeb0b7e085c03a801b192e072c4308e8d273217a49d3c6650cb2113a9ccc38927313a369678ca39bca3a34742486185720e249bf86dd0e164bbc430860f8c1e328a9d2c2b927120e2403c817f02de058410b82ed10c2158c2da81e7217e175c1b593a3994a4e866ac82311ad14e4e0fa821523c216d45c38aeb259e4d829c4d24b00de0ae49c4538180ea4e029c7cde51bc603fc6ff536d8d7a0bba9b0cde525823a361188e8c81070e241df8083117f077412188bf04894b9e33b85870add4b6e0ee838907024ae479582ed0d0a04cc806903920214ae6287838106be3454811860125cd22fe9b081dd0712025c0c282ed05e6073c1af82bb1a2a1c342c390230cbe179c2b1936c81072e1c04188bf191134de95c8d58917f06c407d82b9062e060c18c8389077e05ac0bf816f02c20bb4178881110c20fec6ac8f391eda0a4c9ba43fb83d203ec95c83fb271e34dc73a92db01a622fa9c7c2251bca0a4c70243fb87f603e295ccd39044a3292430d2b910c1020e9c78083170d46f6287838107121e8444090111a0a46f4396813301660bc4300835f0511020e1c483bf17e20b1c0418aeb271707dc9c98f38a70f3d2c7c982888f9305449c340838dde1d44575938b1be63ce4041808704623d04385870d1e8e3d1418184e30ce63b3c79e817f1e2e3a943e48f3aa71f06c49c7806b27422e1a9c7cb8703624e3c9d0caeb27164b3c73a538f81f606c49c7539f85da4e761af8282a6c307741c4803f007a4d829cdc52908954e660f4858705dd4dfe15c937e9d2b16fc03a82169bcf2e1c9678de71d2a08c4749539782660bb29cac5b10dc94e4e1968c86a3770e0480887ab23754e46035938f8142003407c538d8bfa05f21dbc4810a01041668283b702094e2e0fb8bf0a713085c2df818306354e1e0998186a70b3d346fb822b1dfd4e0e0c48183030a2d5494e82bb026213f41b5538180f22d529bfd2ed21c946261c09188a6fb4da4612537b807a0a0a9bcc0f7054d4dde0f485e8a47f4054965818d247e2d5a1eac18d07aa335a9bacd5526ea3a1296dc38906d64b6c0a390bea6eb0dac0398f4a83f7079c14281fb050547c606891f0a6e73d248f08e90a6e301bc40b50f1a1e238429b7c18505d94db60628024a6d70934122806f218d4da61d685f6a6cf121c7d9506f84ae41ba857c61b215d41be1d4906ea6cb1b740bc831aa6c707441195361a0460d7c1765359a3524d629afd0c109794d768f5906704264d6e03c84c0a6b3419c8f0844ea22b0ae497690150e3a44529abc51720114d564018632a6274c4c5f7535386ea1caa9a8c151033d41be31f906ea69f08ec0c3534d8c3e1d0c68d534b82fe22829a4ce5701fa3a429a3c62905094d16172902ca687409c1d85115857240541d2871f22294d06294887ea2cf18048b3533f840e0aa299ec6b3254d4cee359931f82960bca93fc5b70dd922d681488b505e5442e1c4910b05d943c69258f4c8bef17dc98f933b16860dc41c586ad017643c4401927f17e20ae417882ef265607443d387d904de0d1c1da527f8d5a2d0c878880306e249fa878c0bb06e20e2c3d187d70a364cac878533b8bee4ce498f52af86e60e5428692af03214ce6356902ca66f146c39e53298d62079417953258c420a1a990d047087147f68fe83710fae4bfa8e4c643004a45048e4531b8e824864988c25f0bfd1ca67ff80d324ea13ac0d045f78bee4c9407d932905724c6c1d28c890716366498887291686319c1b980bb1b0649743d3836b0fb2093c13a873f8c021cfa988d3110eb54c6e99482b9263e366498d9320a66b1ebc95f53338a46) (q (ReplayFast.packedGroup 6 0x4a3422a82bd0cd6176c3728e550dea321a995c38305360e849b093770c7e45cc66687a70c021e4405d829b26560d7c15482ad24e203442da810708aa19aa995c29b000e4cac940824f0aaa49c29e9d379055505c60bb817100494f4607b88a11c9e01e415353cf8b6a1c4a4b7c38305360e844b783bea4270aac90e820d004925be3a882b905360e841c192bd0d0a0bc40bf81850296484c9e7496b87060e8490f82ad055648741af82f10266051c0a0814b12d625bc8e78ae892d74f3c102802512d646ec4a853cf95b21a2457353cda76e1cb2932c71d24c94e3e022804705e54cbe1af825d019e01149974e4f855a0a9c2dd881684c702bc1314de5a71e379407e81011c9d4f2e33b85f10d794f2623e8500a78f0dc41da53c59ffe1f6c0cd829502a24f0e0fa8316a78307240e782eea6cb0e9c9b253bf88ca11328a5d3bb22960bb29dec42912454eee176859505e1069e0d38876a36711942288637236546e615c91b8a7670bbc2c89280a6e70914126806f20e51ca628d861d0e810a6e394838b05362e1c9b0837d017609449d9937305660ae49ba87f709ce482c3d387d927724742946d28d26e54ee630093698a361d0295dd2bb04e94cb60a3932c8e534da439453b78c024ed62328e80a7670df43d087d5031e4eae9d5826ea6e70df417782f103a204cc9b953b181764ebe128826ea75b16d48395373a6e6063a9d5c1332609359e21b89318862012486a47298536001c3948c2316ba2c8438c837f22e602ec12887a10f4e1f6413781d105e6051c0a093ab05de0d34497893101f6359a9d5c2b305721fdc1cc8bd08e530e0c5c381b10536001c973936106fa094499582b90e514cae05d837d000e0bbc17881d126e64caa394cc8922ee2a0c39487a085370a6c9be53a99f26002c86a5397a01e40329c5c51708614e2635886a121754e06296920ca6ff16f4372429b83620a6a9bac39917e10a6e9ba9361170e1ae41c192e7262e2a0c069825106fa02ec6418c670a1a360c1dc87a10f4e1f6c3ec829b0c9609d2394c72917e1086615c8218a6f316fc37253778d0a4af2420cb4304a202ec8b987a70fb2210464153758d0a4d8464492bda57a45ca9b9d2bb04dd4d860038b42a68f05fc1765345845a3d02745c7ab1d154c3e05d8104a5cf0e7454146678b1a161c33352d781762d0291fc0bb168546ce23284510c7615bc91391a58b2610c28cdc4fd09e612728cbcb8515f64b5405d87a70fb209ca511c0d315024b5c51183810f4e02ec12887d904dd359e6b381bca3070dcc98745d78bae3c248d28e008baf175c114822f1de1425e8428643004a08441584e8d83a24e5a6b3c17f27053456035806f054d328e0b591c085cb0d7c172828483f703f46fc4007a6fa001c1c481fb03ba328c12b934699470e2400381fb03ba328c1df8d1505723cac176919b0d4a1adc0e6825b02fe4ae410591969a2b001c0fd862903ba0e2468a82851a1a0bb412d86a50d6e0614121824d0b6a07f48394ca387120d5c1ac919b13bd292e0c2824292cf460c1df48859c163d241108f128baf37bc1118df283f72bac00381fb04ae0e241d083bf212e1d2c3a3871b2596175c15c90150002180414281c903d22214651820d247e25ac4b385c71acd22167468a4a8baf001c0fd825707120e841df90970e961d1c38d92cb0bae22140e782bd236616ec40b801b25ce0f4c9a28284a367095c1d090c324e2158c8a050978712079c8cc92c4910b095c81f9315110a321c8d98c82910b0e2484b888503d20a1298acc87065a2fc22ebd2cb04ae0e241b5800116ae180414280cd039207a42eb8a4b1946183a525d03f212e292a2ebce8d00de175c40b4e8d8002180427a818d04ae40fc153844300d6486c0124e058b7619120fdc1b103f5328e2da8e8c909716d42f441fb83f62a0a1fdc2152352492c2da8e051eda08c47ce41fb95d64c540fd80070e360e244ef874707762fc415c8b8712e625dc6438c8301a6171c1fd938926e6085c9b0807505de4ddc65143fb85720e2407d92b9109605fc0c1937502d6058417683fb05e14dce2df85b50f814d8635b8389243217a46b392ee83f707ec0035315a62a2baa98bc74b26314c5617c931503ea08548f0924b0b6a4d840698b86a62b4c549c58b86a62b4ce400341fb87121d2c98a4007800e07ec1d083a920f546f61c0901083f74da46128007073e0d641ab8389237a4c5c0fd81dd1e560a14176858d03ba18540c2824d0b6a41cc2f386a103f94c5e003835907124dcc0ee9316a6e7001c1cf91bd042a46a42da83bb0c4219a20fdc007073e07ec5f8536f8c424d26232866ca5ef11ec36a86a119b54b7e8df92a4a5b734140598d0083f7001c1d183bb15d607ec74892cf170d07ee00383bb073e03440fd8b86a37b001c1ab91bd071207749b78242a4d71c343a951bd800e0e7c5758bf107763dcc7a4822505fe382c45ac1831db907ee0fb9372800f4df464492db000d020e1798585030a0932003c8b5010607ec107820d0396001c8578977247e1c7438f856e800f001c1c485698ea60efa0fdc8b50106001c0d88389077e095c64487530c7e430c93880d10b7e321c5418bf107364b7c97b87af0f56066c0d0888d02a2056428e917d18e243e46334007810622d40e58007041a083c0fd871f0ad248fa0fdc2b925da) (ReplayFast.packedGroup 6 0xa1a5acc7ad1051288e0fd839f000e499c5ac8bc3170a2d0496a837903a609449a483330faa32143a881b1077e2a04511834f073a4f125acc1b124ce2d647b98751281a4f8a9d8c6850e212d6693381fb27621d445ac53b1873e0efc1a78b8725ce2d0c8bb8a8304a21e8406993c4a693074c9d85267a4ce3222989c16f252314a487c5267a7c60e140fd839f077e1d445ac81b1073e0e141df8751000e321c345902b1ede222c3bb8d050166188407d8289050e0964779800b008203e44b54b59a7c61fa61998c8683f72bac3f48b5901f606f40fd8351069a4f425f7c5870d890a4631f934883f71fa41b6800716b20fec0fd8bc3170a2fbc9898c2307320ebc1488800a3d714b487c41fb8fd2001c5ac838f06da07ec9fa4be5875e403c81541fb8a1e001c1fd81fb23d62f4493383af10061e8c4418d0525ae1cb40598be50c024f849f98286a3d7001c1fd81fb0eae2e1c0fb8f39052247ac10a88810b6a4a420fdc00703f62e4a9facb5927e94be68088f2125a70b5c8064b598fd20ef49ff8f728fd32bac00387e907f64b4c96a87e916b203eca0481bca5af0de4286813d03214b4e00387e907f62d6496b8b9317a20dec287833f10061e8c44192d31a0a3c64396825701662f94300940aa083143c09e9040a5af1fa407d81bd16b2502400383fb070245dc97c8c24a06f0e0428787a3110640da3f4c7e919114b565e18b4125ae379e0e98e4b0d8e3c023f4cbf11bce2d649f181b125aa4d842878325056a095c96787e91ffe35546ac8a8318ce464c2fe8c70a3270e6c8c952d587421d4419292d5281b2d0c64392db8d164af296acd591aaa001c12b836b190e1a2c31f8f6f24e219ec2aa86bea59f0e0428787a1110240de68290370e592d665ac8c8885230e646ab92c101a20a425acd2cf0e32001c1fd92d517262d645e8837b0a1e499c1d98ffb1002200c58a87a311064044682900d0e5a0b3c05986010fee093c14452d5800e0fec94281fb056a0dec00383fb0e324b541cc81f725823ce4068924b052237e440080870c66300296ac71916ba499c1d9880110061fdc3d1824f25b64b520fdc00707f62e745a7926706ea0ecc0fb880325823ce43d180d1249607ec68252cf97e206c49ff8b8703ee4b3c960540ba7c20a2c9f9c3dd07b607c26f3caeb000e379c9f9540984ae501e1d493d09bcf4fbc6f353fd8b621bb28cbc007232e2d3a6f3c0071bce4fca8d5c04f1d39465e57d81d3232d379e6f38bf0a1e31e8c441901105aa40326f3c1b127fa379a185c1590a460c2c8d5819e9bcf2e1c0fb90f11e9a020410a91e11bcd50161d7902105b5500e15a940184a20dfc8b983990e321ea29ffcbf127fb001c1928bc4a7f7161c35f53f9816610d29fbc375272f4e5c1d753f5800e4fce7b983fb87f62e4c1978bd087f70c941948b9c852307dc19282b51d0a3ce41fd82910fed4fc61978f72a7df0e841df53e5a0920b729f1c00717894df6357856e9bcf16d46f34e8b8a1e0e047458d04a65f188498dc289050a0334779528d879a0f2424d5273808e0114176469b97e21a5e64386cb18e1151634d85450d2d38e61b8827092d7392c0fdc1fb1d09001e003937c8deb0e2c9d987408bef013417643c38716004c90c829b85e2012c17740839c920bfc71c40078bee0a6c1d0838b07860efc38d800701f649cc300873100024cb4819808312d62d0c4bb923f0dea4a324b5c60100020e844b5932f263a435493283d3054d020e0f28082a4e717dc14d800701f6146c93981cf06be4c6c1e49055263b008400980cea6370e2c3a086b70d4a4f541548207263549ce2fb838b0a361d0435b93ed0e360a6c00380fb1ca249cc98ace7d20a949ce99780cf031a0daa728c1e326390f0e14d83a10bee0e2c38d800701f64f9498a82b91b324f9c9f78b4315d648fc633837d1b061e9c3ec8e510c020f0c9394e51800e48fc57593e30bee0e2c28d87410d6e392c7288de2a7df0ae48a5814702fe033c867831b031a09741875315a7ca4f8c6418aeb190e171c98a85ef1ed1394611282311c92212c72853ed87161ae49f5c5190e814fa60438c4aa7cf06149ef53e58bee4cde1c586ad0e8e4cda9f1c29b074217dc3a5838b077d4f8628b8438a7bf07bc02082eca7bb18fc90653db844e37da9ecc4b908a54f5e1c983aea6ef37ac1795361a6122d0a9afc52926bd4a2e07b863f0555477e8ef82aaa50b1d647b952138b1a18aa8e7c25d210942a60e681cb05513af68a092128deb0d7c15d86f499bf3dac780826d1c9531861178df883df0bb49dd81ee8deb45041539085239d17de37a800701f617dc5908c23053606f489c92fd183d25be38f90a88deb322475e896f0dea0ae49b08383000e4a2c66f86850d120bc40a5913918c1337e95e936092df1bd415c936105360e841c1800712de08749bb82f105de4a040bf81850b1647049d18cdf250a0daa75ec6f505724d8414d83a107060efc003875126ee0bc4177814702fe06148e08d95219e0c6c9d9928119be3af4942830f274635b43028ae4a7ab1904321856ea6570d8c2fe496ba71e25aa72ad38f21a91bd637a9361261232224b5c3a10706435499782ac8deb322414d9361265618fc1c1829b07420efc3a892bd0d0a4cb410e800701f625ac06890d516ae1a1405d850f199a392c66583b90c02))))) (q (q (q (ReplayFast.packedGroup 6 0x4d54942542383be0274126480ba1e2202aa10c1c903960912a0fc6dd0e2950768788802a6ab43c49aa43eb8a320faaa0dc747077d4f9609e93e4a833077c0668286a82b062438d852d0a36140480f902d0c5211e4248941520a9505e3a883bea82b033406281712705504e2aa8644a6570afc18d41fb86620eca093cb43024e03ec0fd81bca4470c8c1958bc09c6b0cc45f641fb800e2f1471a9413265602ec1be9167076a200c3d1818f02660ea40c4852d114203dc0a881faa2cf0e4c5f841fb86fa07ec38d83b510061e8c8b38d830a36093c1a4901f282a4d249115415a65607ec15886430c8225cc6338ea70942127c1ed84770add488e1be81f524462fc2a09c1271849504613587f6a81f139c3e9533f8cee1b9481a933ea817177423b86eca807146ca0153f5a1aa068c9b14aa7848a2a9c12553e9984a0cc464353758a4631c271ac12701f606f4956932a85bf1a149ba412795d607ec995940b000e2f1405d8747000e03ec16f8127092b2fc41938c86824f03ec00380bb05be1d1c38d8e4b024e3aa409e8d5517e2319c2fe86e70d2e3dc2093cd5507420e1c28d871b01f606140228df921aa033c742825d02020dac7b3812708521d0216fc74727d2392c24a820305be321a24ac2d105aa38f47298cd509290b7e1be818f1c6a1e9c3d281850fb21f9c12182c90e02074416f53e984064fa46a193f521a94fa6101835f04ba3654067818327d1503633b86e4a8174cac0fd838727dd4ffe9f2818ea6572d0c99580fb27fe06f2a04c87f1ced500e31186a90e714ffe0fd8387262e001c5e293ff170d50062d9856ea7ff094405d932b25ce459c3c78a831906034c083845b18954cae9958b42a7eb02749f4c04704854f8e28d861d12f9359e28d861d1acd4f463558738a78b200c9e353758c021ce28b3c0bb0f46459c273920aa6c700f49b0c045030d4cae0038bc503622e1c05d837704a24c3c9b0920b09ce459c9955361a61e1e8c995c803076a3092987c39518494c262d8831ca3b74dd45c3516786fa1e8c3eb87d3031e0b36166826e94ff40048c941fb83f63222150d30f1a8509d6342900883f72d0c15081fb04d303ec92c41fb854207ec13a80fb261206f49959167000e45cc3d5888d14fe1e943f380bb07024f8c5f88c87056a0e6c345832723b63a2c13482daa2cf45cc3d5888d01761d449f1897312ee459c78c8c66a2cf179438a87170d0a19dc35791671d154cae9f18bf1056a50045c3430987361fac7ff8309033607d406882a6a61f0d7c6ca427584ea3092901c63f240509d68b993610f4e1f643c880bb070209d48b993038a1e21049f1427583f60e7c2f2875104ea0efc1a78b87162b4c0c6ca42a1991206c40fd9361000e2f14a068007178a0a84987932b162a0c8c590532ba6924bf4995534986462fc2995cbd128062d72987c2a1261e200c19f8b4326564bf45ae532b87024dd412883af23b60ad45e850f1870243c2150c5e505424c3e1c0850f0f46220c8b98d0525ae1cb459980b3276d449e15f8d948543200c150930f16850a868938c2484c70a84131530f840645cc3d387d901760dfc122824b03a20204137930f049e47c60688d42954f01048fd42c986920b24137427584a209bc5538274a3b70dfc38c87a922e5465e3f587f7049e228407b8151054e43460fa83088edf04d409c876e954f18040e8867121a209320fdc0fb03f604140de41fb83f62ba42878a9724161e8c40187a70fb21e8405d8719000e2ad41bc81b115864ab4553839504a20ebc8ed826e820b04145755177841a0a9a57dc30d054d288e15f836a820b041464448b9850a011c3f4c58b03e11f2e16087b58d3e15f214ec0cd018a009483582bf02c2469a082c10526c21ed414e83bd020a07ec3a9839f04ae001c1c0897312ee2f143e5888b0eee404468292d7026602cc6338b5720620a0c30a862703e20f7402084a12336061c34f836b061a15bc321903e8f972f144bb89730702143c12b872d201a3c64300868518ce40c41428517019a03140f883db0942050c8358d11041a22e4218429d853a322230dce570d8e3c4a14ec10503f60e7c1df838526c104160828c8884670d84995410583f61ed43f4800715f61d440828233010e288c11bc7ab111a2e02119c1fb0f6a1fa457d81050ea20e7c6fc818503063aa4119835f053908ce00390cf03ea45dc3d387ab0f9a22341198237201a1bf416b8bc0820b1d441de8007020a2e0444587771a0a02cc08190310cc63d9a082c3bd206e1f2c12b839f000e37e48f880d1020a02cc81882830c36465a8f8c25721860a9c32b81f526c60a128cbc04103e129fe520902b14fd2e065e2902b190d2bee0fd8afb0f691fa60038afb0ea21fa45e24afb873e0efc1a8838527d20a72511d17316550a768f8930f16850a6614e8347053121063d5888d1052321a3eec6dd02de128c64b84c08f6b06c451181fb073e001c3da884117862e145a08a8106f24d2412880d3073a1f543ec93c51ffe0acc0d084eb0fb921064208afb232e18145c047b5991207ec1cf8385077e288c9f18b8707024b9c3a993f32022341496b80b327a20d2e1c0850f0e321ebc3da88830e5a403430082cf0512093c1a553f3a5ce1e843d58fff111a3c649e8ca8325ab034c95f81a1033631c428e815118ce1b7487c52678b16) (ReplayFast.packedGroup 6 0xc2a3d8c58d0d89186e1688f1285bf058489342738d663ca2082d3c315d60b7c5418105184a0e5c30d93b7000e2f141978b4303a609ca30dc105024f4f0c30d8aea820b04149db8007178a049c5a14105a786041216fd3c315d606c416f93b70c37001c5e28c25065e0dbc6418c89067e200c40387a311061f343d88c4b0b92021c11c42df800e2f149e18aeb1686074c91f861a84e748fc0038bc516860ddc43c88030fae1f9428d827305be37329f5c3f109814f860f686c719aa4f826fac6891765049e9e18127000e074c08283871e2637d40f6873aa7d30e1c1cf941aa7cb0ad41f443eb870e0faa9e1c21d024d0b761b782dca67f20049e3530f80960a0a986d2930d894c0e1f9807ea5ab0dbc1da52d386ea1cb2967c47b0a014a4e36a847b09754a2e36a86d9237d42662de9098a447080c945519787362fc28c5c25106ee1f4a8bcc5550b224dca810d0430bf2504a5f2c33117c908de0ef8236970340049eb4977871a0daa3f1c443086d1ec696990108d2f078412244958bca092a1f4c37927ca4b5a1eac01f003203e214ac34905664f0c14a434b82ce0c72184c385077d0b6e3468c64853b18041434237819a0a0a093c127000e0d2c5758bc506f208dc61282db071a0c249f483d517e20ad4314829d20424f5a1eac237000e2f14093834b15d60c249f482db071a30941bc897312ee095c6a1917b01a24ab45418397076620047ff81a10a3a1a5a184c2db184a001c5e283e90f423ffc1848bf122ce0c8c1ea4309984a095c1018d43255a0344541839706110fa61c68007178a4b5c9118c6687ab001c5e2837922a50b6e07d82db03790c260d0819b0a4605448bc42db800e2f146448c25255a2fc419182b522ce0ea438c837927ae465c40042378696049c57581b1046d0b66340847d05890a761bc8d4903a20b6416d813d0d0a4fac633423787420e1411b8a8307d22fc4a0d8007178a12541cd82b506f2095c314902d07aa3524342933f027a074416d8c670fc61a8c3f58309053a054494843e9846e0e144b9897722f6095c6a18629205a146c81d8d490f620a221eac3790c5240b4144868501664ffa11bc385000e2f141bc8257191206c454193ef259e3ffc11b8bf1056a464c63883d5190e2e0424a868b110e4c0c3f38d0523160b6a1eac007178a50a4633897312ee0e1481d83e8846f0e1400393ef1912095c8bd83d50ea608dc32b929287ab0e140038bc52852319c12b8d4322f625cc4bb83d4a5530e34314931b2059488e3148e868d2f03d434b4e359c6a2e749118b929c6b4aa49118e34a55330841938bd0a3ff0b0418c51db89de11428bdc203074a40fa4efc47f0d05210619192a88fdb1c74161836a8d2f40ec314902d0a364f5481886971a911ec607a844927aa1a5e0158fa087d3145c1f490c327aa1c7436a869f1d5a0d842be43e988ea145c07a80ef20d64024834870707ba4c321ead03b0a2e03d407793d520d61a7c23b849e86972bac8ed80fb037a049c8ed834b0ed2321c0038bc506f22e1c973838d0e3618a4816868507d24b5c63389df0f5e1f941ea8bf1092a0ad416d81d1050a093c6ab87d287ab03ec09391db06960e340038bc5170e4b9c3b48629205a1c6c64383e925ae319c35189df0f621fb414e8a8301a605bc29483d4853b25cc4bb8a8318e20a745f88495056a1a5c8bd429d873e21040b0816b053a0a2414381df217d277e5c38a8301a64b9c07d92bf0342066c638851d02a20f521f4cb871506034c97380fb0f423ffc95f81a1033631c428e815107aa319c26b8c4a87ab11d42fe8cd707aa0fa425e484193be0c7418d820906be21024efc5330dc6082c18b824b06be025c420c29d05111da61c6874713bd0d2e8ed81270696322400387690f5e220c5c047699912143c0038bc523fe50a4420876918cd47fe5418b87257e31c46448007178a1d4ca148d7d1b0217f4633434ba3b603ec92c91db024e30946448b871506034c1c292e7000e2f141bc92d517e247fc96b8d052022319c05981330a2e4c3c1a592bf0342066c638851d02a2402438390f8a61f34140598b57000e2f141bc92d718ce145c287901102660e145c38a83077e0d641ae82890c024c3c3d788830e5e1a14756849f0e22502c38b530f8a2e4afc7568c70a3ff001c5e282b50e32034c1bc87a10f563ffc3fb888d257e06840cd824f18e214740a8850f070a0de44b98977285240343968c670d0a180423a851720120a2425e8143029203148ff52d5870a4b9c1bc942927e64b54682901101660d2a942c6010d0a1cba8edc1b1024e001c942930f23b650bc1c68bf1178a30949f48373056a0ebc40187a30c5240b4342940503a20a1c14280b3049e503c0c9530f970e0e9c94281b1286a1bac0c481270eae0e348198007261e30945e293e906e60ebc40187a325ae50546335435824e4edca1754338ce2110c33454318e36146423a8445097950be94281b1170e001c9878bc5190e30949f48c8906e62f92a16c6ab205909d6808900d026609d2a02c2b506465012a15c7a325ad50a696b90391e314a160d88127000e4a145c38bc5184a4c3c1b9838d0c523a1c63383b5284f409c96b5425851a40b29dbc38d13bd4d560b38b54a50b06c40038c89170e2f14612850f07024a1431988030f46220c68292d70e5a02cc9db8c66a50b)) (q (ReplayFast.packedGroup 6 0x18dc2248051071239543758757037a06246b34e55839239526b3d3310e51014602880210c6e18ec31f865d0cae14bc6b3875128fe06f26b3d3ed04c614bc3ab8383077606c4937938b07b6359a175c6bb0d4e5012057d2fb05e1014629780510ea206f40288751004218fc32e86590cae1424936824d1c8a4fd4a3b8f41086a051c0a0946d07924a72028c02104c61124223863f0cba195c028838307760bac9d4926f086e499427884f3015e40d425d94969acf4994a0242eb83620146010865d0a5e359a010c46505d601440109399071214bc3ab94a104ae42bc1d082a90c4252c473354a180421884010805129420e249c3814b28b1530e27c844a80431194010548b8ea206f2a34c1cb28e12c561a6928085d71d44a50812a815f0ae4a3180f9031a02bc1b54021a9420144297948b004206f41c183bb029603d433586010002061c28b86190c1a2c5417582bb27190bae17882ed0d4e51a427b84f905d60dac14f824aa8d3494c22594690b820fc412594b9a97205f258ac2b9162a0bb48a58e79086500862978051291652840de83830776052c1ea9481003a19ac3008001030e516407c8021015e4994913938d03de0dac12585a589f216929c6c36305724e32a45c0510cbe145c4be948b271553061af82b924e152fe1c08b24a973003c15d814503dd5286a3f80508f1b11e43c6457d857a15f28dcc18923714e6630f93ec9acf359c3ab53278a120ee2028d3270ea214bc0de932700a214b423292531cce1c3432f8d0d03925282993c051297211943108e670e960e241dd932728e64e6412b903f29630a142da81dd0bd94e662328e670c4252049c394a700ee397a993c4651cce0e2429680f701da03cc0d1925308964c9c0ee85e1048652c483353279cce16cc3108389264e17b4a2e92fb273152ee57784d915a952e602883890a5e1d5c30f84650a361ca4a4784370d6e52ce0248e7ca9230e240f392c505ca0bb2a37c0b328d539560e6828480a3119402887430ea2395432f8601025614b4929844b0a5e52840e4947d29213956335926d0bbe1c341798e55028e51ba936d04724da10d2a57d047086951c61e585c110fe4bdc2b75283a08e10ca549c5d90bbe1c3432f9281039e0d7c95240518a5e2a4ca5b8757070606c4a5b8465077652bc0289471250619ac874c601000101460f18e51265a01442c990e8a507306423294710cd6092c8d8829f1cc649941e594ba9d8311f47604a95872a4f1a549c52f296e1d5c1c18465077606c4a5794b90c02197c30c80010a1203449418a95132e2a4c1dc5283a6da4e8c7a0807529660a7c932836b0d7a0ae494188350ac6398ca3394bda08e0bcaa5dc5c1244d2a4e22c8ad3199a2a4aa5cc465086e4c9c72f54b788ca359a4cbd22b132d52d60b792b8a967085c2b08075042e47842aa82b90d7a4a02a58c2b925720c6c11e904d05dd52bea2e90d4a95b3d9c6ff82251e7d52ae2ed9072a953161c2c582eea94f197c21894a58b1239f2a51c1a1200340049e354a1a8ea51daa4fd20b14555276a4e84cf09aa29b2a4eca71098e29e2172c38905c9526e03a9386a9330aec0be5497a92e133c26a8c5ea92f31ec2638c6ca92b00440099493871648643a05491879606f407b9477192e51d42eb889511ba3334462548f8a3610c21dbc2bb06c60af41db548d86e648d2a45c3dd21a951f60e481cb049130660e4947c810b14840424bff97fe136460c5169899a133c8b45489819200923c6c2bb0f19521e2c891749d830aec760548586e6520e1cb83b48afb1a9c2be42eb9cf21274175849aa903003400580f8a4c70e24931547f829651da993d3270cd524f6a3f84d909aa24f2a3fc94309a6254a7fbcff7076951f60e5824280a3051c028547b80e20104050506da0da067aa3cc04125d151de0d18186a8eb051c0a0929ca8e707a42c38d0ca8e3197c2f0946f9cfa10d2a36c8c5112a231c7fd88cca8d70dcc0c94f41a8d63ce47a082311be551aea358e01044e37e2a35c229044a3da2a34c56f21525012a33c141028e4502a32c2bb028204c2041c0831c954dde0c29376a8c701cc03a92b8a8c3141c9a95279a06649e41b5545fa01e0cfa4f5d22b13d613644ee545da4e64e3c874858d0b0e19aaa2dc5610aaa1af29b6c1c9039e4db2a2cc07300d6061aa2bc68523a9515654584d514e547561ba91d526a5514e0ee8242a6db15b42ae936ca8a334241ba9024a89f14848024bfd97fa30442698c04a89b287450f84d7144d512e1ca8633278e28a25fec4d909aa2ff254cc779067d2a565498a9509ae2a6295ac2f10cee4eec95a49a986e20dd44d45449a5ae511e88b9192a88b005c005814ea6fb1a7c9be54438196119c740544188a2140423b93d4a87f409c9e353d18a324f42a1ec397150550ee73c81ed28731b1c21a513588ce10ca14ec3810f46220c682913501660a72a1bc68d07d150d610180e9054d37d62c2904285b737d416d8bc29beb1a2c6fa4e979d261c0474b540587aa50142b7542f8b2207caa09c07920e522d617f88b4a81f33540f9859108610fee1fd8abd156a0c8c561401d803a005c07c525ba03e496c280540b865e0ccc610540583fa008407c53ff858a0daa9f9c6250d521cea9e1c1d31e0148fe2f38244a24f0b4c1688eae9b9b078c04e824290f319fc162430b8736) (q (ReplayFast.packedGroup 6 0x34ec73e843085d71d5c32b82ea8027008423580130196046a009c727004211ac08d91d70026196492980c315763d0480885291d82113492a83f311a60092808c7270cb22aec7a091d724a62b2a55dd1d70e860084393846b24a6046c31f8abb035e06dc31d8659039646a410b8c97256e1f7400d844d030e4e2427c84fb02661c4c187836d18ba40443d188032506520ca4552839812133460e4013802600449c4938ea4a7052c99e51d78e4e008423586570a5e06dc3ab82eba7da0baa8d2c521142d398e1a6831a962b0df4a5f4727a34a00842358a930e4e1794a3e84952396078c58a80e501c2043c731940923ad398e0128e7b0796398a8ebc0e920ce329c72f8e7f021e4a0a58ad399089d2a4e23580cb0c4210d41439443208d1c9e8d2802108d61c9c32f85d90bbe1c2c38691d701ce03a4072821715262c549664a938bb200842ef865f08d614a497b925315260d441a983550bfe17f42b780111cfa4c2e0878434a59b33649858e5f259a529a8ebd1db19a2046c2188d3b1b93032473e4727804211ac8d287510e8619aca3980e101ca03a4073810f0e4e3d042848dc90fba4e345654dc9804203a430091a50e861d4423591d70a524bdc929844b07e2489c46288dd119a231c1bf8dc90e59475e01080e501ce4c2c8eb933b15951c9e06886011d2a325c8f087131cfe398c22587dd0d0a406428e818702a231743938881111a3ffc3bc819d28fe522e3198a3a98bb317462084c71871317626684d318b951ce010846b234a113c8ed8cd122d64e6469d94a0a8bb079c1765409828205840c35399a2d621fa9c6c14b0d6648b499d84a102c239ea58ac2b9162a20da4a7c4cd09a6253a985c00f028e4c2a966cd3f08954a568a98192a34b14bc8d2875700424a54235861d291e146c4be80c9294a19aa760c1411d814a5629791a527321d5a79fcdff04423cfa90dc589296546960db8020a29737ec79d82251ec5399e290851f14f9359e94a828895af21fc227481181a64b320bbcc190bd90086232802080a3211c29a40238a5212f2010cd67102201440108ad70776399c32b914b1cee113421885290046052c80c90471a19008e32b8431086e012490d86370c76061c0bb8023234a39f28a5c8110712195c72a863f216e0f2c64b8f412296051c0a5814115960fcc85f8025018a0a228a5c3cb0712395431b863b030e05dca48807b263a0b9476093bb217e00942b7818d24c9399e6b38e67102139461c48e55271205da6b3c81107120144010852f0cb2197c22791db1caa0f2c2d981bd0ea251cc96f8d670bda1c7472894530da210c2408c4651021265e27b845290230144297948b132e14bc01080512812195c9f686370c7618fc32c814b030e1d5c1c183bb00463b040b6816f20e6092c28b926f086e4e348a54023a63a39dc860849f093a1aec3538811079207f4858856f106e008c0be54098296061c22791db19a201ec24f86b30d721d5c1c183bb281245ac25c807b10fe092c41b94b8a813113c8b58cd8932f0144297948b132d4c7603d83f6932f52c431d863f0cba195ca2e8051004214bc0de83830e960eec9b6926f263a14a422683cb07e6265c55d9265217645fc10b8f412975265e21a9047049a085c7a08de5132d4c7632b865d24de18ec31f802128124c7455d9265002a42ec8bf821729433d045654015802a002c0675409886e5024a5054b188ca52c2836d06d0a6952c6a2e8021089e45ac43f94a19e82092c56554958b8215baa3fca55098e294aa36c397278d517602880210a5e199432c865f23b606f41c1874b0ea225f4a2e94a69acf073c6b352a5a2d60fda6b3c35f057a4a9256bc0510255086e13085fe82ef0e2472a8d0d05e207a46b3405180a2197432c852d00422b5c0bb8e7f28da11320bbc02100a21974296844d00a21964010863f0c76086c85b81771e822b5c1c486571caa0f2c9c48d0d03d242ec97b8aca95af0144297821b0cae18ec31b852d031206c41c48e550dd61d5c28d80ae91a7233c26988d295972b5c56484c715952b5e26984cd15ad51de56a84d315b94b7e2b7825b25bd51b625c922ca80b15541fb53998c3a4fb210dc0210436195c296866308a123861c587408437119410d93990bca092c296802122da238422653f586e6210e1da884310054e662329398a79730242698c14a6ab0e9c9aa539984361d4401093990cd645b431d81771e8214244cd8ac7155a3fec54e53998a5a1964228526d86ae0d341774177a352085c1d3817716a9359e15e90ba91c3419c053887e84371194010852f1ace306447086590c7e18ec31b824b22fe06c429681890eae1bac99880af09e239dc1e5807d2162086c8628cda815f0e2c0574d678362238431b863b0cb214b429787570a3614bc3ab838b0dd6062480f87410d6e1a9499890b11e82237a470c52d00421142175c38b0c6e18ec28d8729291e4694a4a8e7c815f4cc43a04051a702008601086570c7e18ec31b8051071202bc47082eb1a1a07a4a0282bd1e512386a3f80af8042195c32e863f0c7618dc02880af0e961d441c48447077606c49c3807328c6238468693cb0982525a470c38903d2411ca028431086a13d413c9264815f359c010865900a242dc7228f410cae0e2472a852f037a03b407988e1271251d496280ae9acf14bc01086570c76) (ReplayFast.packedGroup 6 0x500c569454f8dde1c2c38485710b1616142c489a3158a0cbc7e48fb31f863c845da803b03a60f5c409881510ba21bc349854f0c112b165629403175d2b1668d8c569347268438587090b1616142c485e3067a268c6048bb127e22b524d1cc0905e604cc99d89a307260dd497049a399ce268c61d84c713e32f8c36e8c4293472f7461a82b9246e4bb43028b2a9343177c628870b0e12162c2ef85890bc626844f889a325ba4a945628ae109922b6a562c6dd157e38642028fcf097220d477082ff1ea1268e56287090b162684179870b0822121c4d14adba6762b6a562c58b0bbe268499d8c6a93e32b1438587090b12177c4f88c37176b4d9c7e44ac593421c242c582f30e1616242f181471f6610241fc84111f763edc70884671cd927c62c5933b1343177c4d08bc893971e8c8de49a18bbe314438587090b16177c2c285890bc60cf44d089cb13e22ed4385858b0b12178c5ef8ac50e16177c19e832505a62f4c36e89f497bf3ecc1698f26976b12845da832517a61b745ef818525492f7e2508411030a4cf25dacfb107f2104428b938b1f6a383c78d843893e3272c3858709065e3f2438585850b1616242f189cb065e3ecc9c789f0958b10244f8c3f9082227c24fac5890b163c9c797841121de37c24e5c5e30bbe2bb24d0c70b0bbe178c19e94031342272c5628adb0d222ed455f832313e92ed636e84c915c1272e38585df067a272c60784d319ce307a4e5c70b0e12177c2c4833d0b16178ca0189a113960cbc20483f9082227c44fac70b0e123f224f8ce111f763c847db82d700e23ad401f89ed88ce02824e5c9cb181e0cbc7d949cb8d223ec4264832f064a305c36e8bd29343177c6474999a84e0eba19ec9a10bbe1c242c2870b23b2323c19e8bdf0e161c242b8858b0b0a16242f189a113ea06dc8ec81bb13f2115c4cc8bb4867b2f7c38587090b16161419e89a113ea06dc8ec89cb037627e24e5c4d3099a27b44f8933b0dba26fc19289ca97bf06ec38585710b16177c2c285890bc62684384833d13ea021c22d8105176a476426984cd18de31f499d86dd179e0c945fd4bb59f8638447dd8fb31e42134c1fc803b1f6e0f6478d843d102639647e2885d04da17cc30449f5a3b2315a4d0c1b713ea1c2c2ef89a1176a134c91c49f58e161c242c585df0b0a162419e89a1176a46145ef89f525ba1a445d54bdf82324c424fac70b0e12162c2ef8589067a26845da918525ba2eac0dd89f5098e30f47e486dd064a2f7a8c2d2a5090e38b479b822b1f912ed64d0833d0b12177c2c587090e162ed40db9184a54b4a9470c518598d64614628538f88aa4e2a8c2d185010e28028c2d185267b4cf46f8821f1c214cf69c28e1910fe0fe470f5239837627d25dac1b713420cf42f185850bbe162c384870b25ba4cf45da896713d22cd491c81d30176391a9c6c52523294e2627b8540a46f48dc7f849f5820a27d299ec5890e124cc60c284a0a473005491c531784563c2a988c11508692686385858513423ea295bc03b043e4adc7b0930b8f7e121c84383d893431c2c2ef87090ae2162c2c285890bc60cf40db896713414ade0ed821f05a63d824d2cf2f1ea6087c7db49a3830a38b24d0c60503762cbc30289a5099a134c4d092b71672145c25081490872005405049a1934246144d149a5820a2692966c51709354ade30280871c3237c47088e2d212b00ec24382d321294a96793822b1f654a567838fd31fda495401d8487212b42541ec52559e0e3fb41698fba9ebf3f0c799821f1ebd48a643f905d8dba20d219ec70b19ce0cf24b3c38512cd26662088fb2867b1c2c384858b0bbe16142c485e32452495437783ad067a18144cc8507252a02cca3b85170942126c099847527161154571851f0a6a0e0482e8194a52b10e428b94769333041454b89992503032c14352558e12177c2c485e3159e4954572527b80763cc482bd05707b1495626984cd15b64614570433d9fe23f0c7998fd505a600ec19e8f30a46f121c7ea50b5a16a1512914c5e30e12161438591d915e1461628b91849e5f3cbc1fc8f26a3b30e1c39d51d78e9a1cf28e7c511201146be8de9117033d3ca615c8f289abf0af49ea8d5ea3530dd430291af278d45fe35688e0a2cb187489d5147870e4c5a1f5c74707d544ee3a193d0a19318442ff46b58c461ad43a041fb86de07ea84dd2a5089d085610a82130aaa451a808c3a924f5023e02d808e9d8b00b484d4b1586e62c5273bc38d27e5394638390c89a2303bc8e749df8586277a64fc64126212aee1b280010c020d4c144493da152344206cc05d01b11fb62838c9e8e4f0274914463786e64a52224c18b0fd90f0e1ca839316b50bae1778263a0320bb2057c37f0e5500861be819280271c9c32b802108d6004c07280e1015e475c13183c91d89098e1c48e5523b23942057c02108d61c9c32c801301c2039432b80af0496093472d94091cf64c2a073c16f227502be3938659002639140578f4124a651da057c0210026043c3938659002639147a082630042111c22480e101ca039c31b863b0c7e195c2978005036e1d5c37593ed015e0ae4a04893d07164cc41e19237250102be297875727da0e2c37583ab15964994819903522ca02ba009c7270c6e196432b802108d614bc0db801328fa092c8bf824d03c60baca388e772182)))) (q (q (ReplayFast.packedGroup 6 0x9c01984b90c1100ce38581d50822076c01982411c15076e38587091f5900ce377870b032e0754243821d127e0b4c0918edc804f0754385803303b6009c7cc83ff0a8e12e42a245478d3208fc7a945458a8a08fc6a887848a8b105c6fb90e70da1009e01981d5043a065c06e87090e16009c34c8043048239f42a292551fda120c377812303063baa2a2c0330e16009c34c83ff0a89009e0ed803303aa1c243858581004e151c6e78d33082e090466145478e1600cc2a384171f31151e0ed87850d25048e17f83390fde048c42785468b033fb46ef84170f0a38b2013c1970e1600cc0ed84b90bfe0bfc0ea821d01ba1bbc1698581004e39f4241833902471fc43f7886d109e048a2ffceeb1a3e105c3c28dec804f009c8b841db80660f240cb80dd0e1216c438583550e3a1c7c6f08dd10ade105c1ff81c903964f046628dc31a6a354c87784b905a61b7469082ff121100ce1e480dd0b621c2c2118033087e17fc0ed835d06aa1c741b3871f19c210f42b78ddd0392072c210828b1a6a354c1588dd904da0a4c47141db8e1635f40ed4725809a010c0c341db80661c9436881da8e4b00cc3c284b921cd17fe211870b1cad076e21d84b901ba1c242d88e7d0842107c24b900919b2006421e81da8067108c3858e5703aa1c2c2ff8f490e4a0754120870b0eda00cc789476d8e4a07543858709032e08743b68fad0dde22d48b8476d83aa090449f47258d261c2c39245ff847e1db20eac70b03aa17fc0268043248a1db67058725880a3e3234cc699080a105c7ee46999c4a0ffc70f4117822e3f742048fce8bff1c2c2ff92290c1117fe0ea86990082009c38585ff0c111c8e16882d31d7518263048f8c8bff065c384870b0dde12e47d68f491e263b7417f85fe8d331c2c34ac69308223dfa19ec4111f9d075619e8693082e0752349c70b1c1512d61fc84051c310cf6385833d096a18261fc8f7e822f0f8c1ff8116896b1c2c25a8f8d022a39b225ac70b1f1a39b406e833d022212d22c1c8d925ea24ba25ac5b10bd611ac87784b5241a195421a433d81ba1c2473e8517067a160c8778185201117fe10f91708b071c2c7c645499196233419188c88a8b3e346be8d810f090f0610f8f48867b0ffc0ea41db8a2e0f8480484f709fa11dc92d85ff06be0d6418b86ec83ab07543858f9883ab03742d884650bd5065e3858f72822f3f4c1fc8fdc81bb03742c485850b161c2438581970fe21eec0ea8fc31e663f5408b8ff083ab178c016870b0e1215c42c585890a9e03740cb87f10f76076c7bf840903a9076e7978f7f07f200ec7db8f311fc9065e0cb80dd0a9e16242c585710e121c2c7978f7f07f200ec7db8fe526163cc20eacf130076075c0ec8e571e3649520cbc5b10bc600b487786dd26e212e406e858b0e121c2c3778f491dba3dcc7898fad05fe0b4c19c41238d32152477b411780763cc2016c0dd0a9e26842f185890b0a162c2b887090e161bbc08b802d024638b46f88e110076121c16990b51e61048e38587090ae2162c2c485e31342153c06e8585022e3864016c40508223c9c7eb8fb30dde00b416981d922e21ee43de82f9109e21bc34a85491f9e12e441a8f511dee3b8208bc1171c5610447ea41178dde045c20284111f663f3c7eb8f27097200b4770917105f20bfc41a8f50822f18146f88e2d1c32121c2c1803b20ad03762a785e30b12162c2d8870b01ba045c952841107f24cf46f886dd043e4e1470f807d102d045e2c4870b1efe045c4d081230c0a03742a785e30b12162c2b887090b621c2c20483f9252a065c36e9371134a4adc77f84b91e3610fc21e885d1c8e39cc76680631e6a00d417f82930b4e0f648178200832f0fe42b890ef13ea42547f241238a9e178c2c485850b1616c43858fd51ebe0fe403788171fc21b7487740dd822e153c2c4870b1f661044708854f0e161c242c285891f660fe420483c10e3226842f1858b0ae22ed47dd8fb71e423f0c7e4843f097243bc78d81c10076180c30287250e463a4c76f843d0dba39641ec805d01463f1441a880f0ebe3d343c5841d0246048414980dd0f9e065a08bc70b1ee60754304854f067a16242c2858b0e12076c08b8b251a1a2e841928bd70dba306c2648c13266237bc1698e06822f162c2c4854f067a18240ea81db022e1db45d081d3064a3c0c5eb83f90dba43bc78241178b12162c3848def0d26045a0edc22b08223c0a0eac6090a9e162c38581d503b63dcc1978329161e2c6499d86dd166e132459d41db8a9e178c2c485850b161c2c143881303b648147b18f1b07f23d920edc5850e12162c68681d50c12153c2c485710e161bbc1978329172a1b745de8f131f5a3dfc115848707f2076c2668e0b0a8a1ef2409cf7f08123e623b6c58b0e124b720edc03b03b5151682c886f09be151425290ef1fc907562c5870b10263c4c08bc54f0bc616242c2858b0ae21c2438586ef022e3dec7b5931707f2087c7018f851e864174877411783aa074c13689a3022e1db42048f7e8edb3e543b68f76934748141158dfb1c0e1db61ec876d0a89045e4d18f631c9a087c08b803d0ece3cea4d1c3f907b2205443785451f123c6c729485d9e4e121c79b48138b121c243858fad090e3dfa349cdfb090e381a304c70b2805153e19e870b1346153ca018c068a9f268c2f1870b0a9e) (q (ReplayFast.packedGroup 6 0x12a462d406d8b5e1b4a00dc01b090a01b482387bc8127015c2798433138a10c2036c09300da015c025814b0fd1024e0368057132a17bc33080930846006c2428d61080a0ffc65a409380da015c4ca85ef0cc2271400d848509e610c433280928cc3015c27987b91cf210cc3308438932b006c2428057132a46ac3de499589e613f46b547b986ce0d54680406d80da006c2428cb9080a36da036c01b090a106c2018cb08037121402b804100361fa48d58ac5102636da00dc9a100d613e400d84850e3e1c740e48ac500da36dc2c58adb0add01b64d0806d090a344c0378d4500d6337404a82c700ae13e41ae83630f722b840d6822705fe0c5c4ca8a0b01a63d3c55084530b8a18fc55f4ac588062b12570c48510d92b164d0806b09f212145628d6915b716bc2294ac59342006c38f871d03921fbc2b7858b07f2368a4d0c0570082028408c805700820284242836706aa13cc27e88b51cf246ac823918d1a7617bc495c92b1b66100c6e3492b882a0ffc6db48b5916a10241fc8db2916b366c1ff8d9e890b24ac242805728f6119c45a840a9257106c2054485890a32b42038cb9082a32d42cec0571cf20d9c1aa842108460a22242c40f081735a4203c1c90b1624fa02bc48500ae08f4203892b0b821fbc205840f082232e2205ccad0836368a203c4071ac2167420589a100ae08f410e81c90f0216442ca8d69158a35b44fa8d64958b00bc37fcd591aee1bfc2ea911f10a527d63248869887a35c2424c43d1bb516766ae840700ae0724424440b9342015c11e821d03921674434892b0b821e043f785711ad2193c2e8885320c2102c6ae492b880e3582205c02f081521262cb884890d321a42c88d6c90d3101c02b81c9109335843c0c71f0e3a0f2ca4a459d880e015c11e871f0e3a07242cc87ef0f0216746db8dd3079616442b7459d8b321fbc3c0859d080e1c7c1b484f909e607246b08d7b1ada0f2c2c890988f03115427986010861101e24284071949104e254908a880f015c11e8d6900ae087438f871d0b3e101c20983c90b2e42c46ac892b0e06440c2ea84991ada10846b244998c9a35c2209c8491aba35dc2bb802f00b6087438e871b0b2a126443487810dde418435e848308250c5638e85bf062a1bb2424c4070b3e016c10e88491a9636124d2c71d0b7e1b8a4d1c71d26fd247e20a8cb490471bf46d444138aee104c88c43fd887a369a02bc485049626846ac835d06c6015c2ee85db0b620c641fe835506ba208c1df8c5517c60cac60448238e361f1e3a981bb0ea90ff60e4858b127e10146b04093923e370a02bc1c90b1624fc4d08d5900ae121438f871d0fde15bc1fe8d9b005e1ef410e871d0126268c3858dc2812735146df80930f8e1e0c85143fd90460ff44a549a38dc605bc3724823843a1c746a085ad104636ac4d186e30dca129417c87bd21b244241f649a38e1636ba411cd41043a024c3e38823062526862428ca4927f1c7c38e83cb280124ae203805b227d23361e5909890bb16cc1254849843a023a2e7c5b90fde2172257c43d1979126620990f287df21448448e40812315cc32485ce80af0d8c1ae8317090a087427c84fd0392092c2c58499119a16642d984c500ae33046cb8d4f1a3a21246df405780ae0d741b183171ab235840488d03060612bc5f5409181221f1c41183ef1a0d247e6d783fd198923360e4836306ba0c5c242824b0b16126438f871d0fde15bc1e5836306ba0c5c10e891f195234f46858d89119a361248fc4f909fa0f2c262892b1a0635146a784a90606247a495c3cb0f7a24ac68e912d1a2524ae17f892a919b00bc6da47bd8f7a32b42028d9a8f7b0fe42088cb089331c7c38e84f90b621bb4912856e890b12143de8499119a16f43f788e3881e3572466c4031ac121b62018d888933060c3de84850476090410e886d09f213f426287b906c60d7418b88130806411c6c48d451a2636fc42782ff095a1f145f48cf509321c4a436c23b03061ef42428041043a072443688b5882a3592437c40f082a367a436c07109f213f425f83f70b320f2c1b38363087e06140988025210a108c2078dab1a1e35046c28cf3095a1f1242ec43d1b3d213e37b87031b2d204e201840f1b351fc62108dd68f7b09046b44485848212146b446f98306345a242c6f9047608741ae83631a72356424283191af60c045f144859ab21214429906121121c7c1b484f909e6072485c8d61079616f484c87ef0b2216546ae8d6d0f7a35da242c1c909091be611d8241043a07244288d691a723564242c6f91af616842428d770e3e3cb43818d5d0baa440c41f8d6d0b6e10846b8864d1ac91be62d086f90baa174c88185771ada35743f784211aca44b43268d610b7235c23f7c71f0e3a07241e485970add1ef62bd83d1890e0f423dcc59f0b4235123b6cdb9084236ca2bac5770aea36a2368c38723ad1a56037804104760282349c75127dd091e2d785bb048d0fbe03284af07dd18262d786590bd517fe1af8afa8a8f117406985468b030e5c2908e888a9f0dfc30287ec8a8f1484283898a8a8b14843f644b58bde153c2d885ea867b0e2c28a91c683ab200c019c7a3110621ec8064027832e1c2438581d5043a009c019833d048208fc7a88f611dfe15fc243927a867b1c2c013869483b712d419e8e1e80671c2c0138f7f0e16) (ReplayFast.packedGroup 6 0x14ec65785368a77104c1e483cb0f7a457c29bc3cd0a6d1236290839b20d9066624683cb0792150c29d81990a7e0fe46e04543891a0f2c1e488b50a7e0fe46e1453b87960f241e68543022e14de29d85370a0112361e583c9079a123422a81170a7a14e445a81990a01104e20983cb0792171470983ff1c29171620483f91c35104e20884128a6714cc8de45a5836e1d622cec1c5038e1f4a2a3c39d0a8d15de1c186928aeb145c946448d8aea14fc29d848c8aeb0f247e98d9f1b3a150e29c853d203d14ce81c8cc6895f18040598cd28933121c24480f0891b0f246d68daf0a6e407a209c3cb0792105c2028fca87b312341ec440b8bf217ec156408981fa0222203c6b91e510f8e1bf86050a0e1cb2032c06515ce31fc2e48c4680cb019457285c5159901962e385cb1889016628a86d0803716f441f40038036000c6b240578db212ea001c59d000500d674c8d0a8037000c3f7801b0b7a11542db94c28037016401a85c30006015c8d5801b1cfe01944278ad080cb000c01a87ef00ca11542d2809286730e048128cc68127282c69c4065806a000c3f7801b0b7216ec032405980b21154001859707921c7c38e84c30672024a1e8cd61095235ea049c4550006165c02c84c32986000c2cb805909861fbc2db8035003601966b08d591a720f446bd4035881600d400187ef00ae46ac73c801b208e35840a58483058e0d5427c836309fa0bc43598d690b6217bc25d862100ca364467c86fb0df10166652809300061fbc02c85c11ac1016604980590816358202cc0931ac2000c3f785970792006c38f836909f213cc0e490990b7212646ac8d3900b221ac6bd409387c6115438f800307921c742cb8339194a024c01a80030fde166402b801b1ada27146658029080e4e8485244078b5e35c469b9256812700d402b81031ada271466540358126329402b80031cf218041b383550512115401a840700061fbc02b91ab009e0f2427c836309fa0724226864300d6043405580f91cf651d48808130806b015c0018e790c020d9c1aa8289006a101e02b80031cf2032ca3d43ef897a1b9a1e8c2272259024e300809308aa000c3f783d1080e16e433543d1800611543f783ef000611542cb83c90e3a072485d866a8127020400187ef07a2102c2578413012512be3258d690b5e35c2209c5af00690f4604085c30c9e024e00d805727462b3a01ac4552985000e0018455012500be0c18130800700d42038d6900060f440178d9b0b9e369a017c3d1012600bc01a8533095d00be017803580063582017c3cb07a2024c01a801b0e3e1c740e484130b3215bc2ca802e88331bf43818d92805f170c04093a3005e27d437f44138b8602049d180350ae6006c209906110a627d42e8441387961c7c38e81c91ae216e477e856f0b2a35da1e8c093006a15cc2e1801b0c92166c1e884191aba32946ac93a3005e150c2e8906110ae1e0c2e6880d214635dc02b81c90b2a43b420945438b3619242f985730036015c42988650ba2333c1188d3d0c6a325a20cc3d1006a000c6cd8cb1005e166c324801b1b1208c420c910c87a300d42b980030036015c2998d9b1b121c0c40d885320c2203467a90ed07a236f2299c0570a65104e3c08ce8806b000c6b084071ad210f402b836706ba00d420980571a7208a46528533823251ea01acd5d006a15dc1e5801b0e3e0da427c84f3039235c46b6859b0b22174c84c884e806b006c02b885320c235b44e28ccb006a33ba242c36706ba104e83b8c968007000c04943ef8b5e530a19cd0b1298501966e985331f4d000e00d80570006150c2cf833921da121437780651eaa429c42890891c82338c1f78cfd20ea42e467443ef8b3e104a032c3390b2a1c7402b90ed0a86167c00183e300361c7c27c84fd039233cc6c283ef097a343c03284ab1c821edc46b88211a8215bc17b85bf22520c0c6d543ef8672165402b90ed0392006c0018cf3030632b402d91430efe422446883131b550ce62a1859f0006006c02b871d09e61c6c27e81c9093615d41f788231b52174c428885521121fcc7208d0f0cc2122c6798181195a1ee418983ed058e36ac2528d8511a20ce42aa90448cc313f4279849b0cc10fbe2a18003011e167c00d86d3090e12246c98cbf19f61c0c0c08f5507de3462369c4fd09e6126c00186618036015c56445438006198400d805709e613f46d18543093637542438ac88a8719846d180030036015c876919b19ee122456444858b2a1b4a001c6612746015c24290ed1aba33b400d80570cc2010424290ed0b2a1b4c77982c70a8620344079089102a1e6488e80032289150e3778da319ee12240c18d1709563a642a1904e8df312a43ca9260890b198400d84851b46375437c8d8f0e0215fc255904f030a33da242cd77090a265400d859f0dfa2684505c2271ab126866a084871d31265624281831a06089c685448589fa13cc24d89950cc21c4c2428d7a932b015c27e83e309f241d425e89a11aba121c4ca49a180ae41d468349958956317a468d0890e3e1c74468856f0b7e42e46a047b995a62b243488ab0890b13f4279849b09f20f8c36484bb1aba12146bb46d380ae1c7438d90ed23361af2330c66100ae020400d86d30ec234dc56a46d38cca3602330cca50232015c652947909f20f8c02b858b00da114a242c4870de6))) (q (ReplayFast.packedGroup 6 0xec1168703094a15c438d82490d82120c1eb881520c2416442984db0baa14bc323875284931c1c27e84f90ee1075e001835509e60d8c27e868505a6456c177849b174a122c0c28cf2812305dc4718d8102ee024c2018d61082a02444348d648123072c3c0858f1ada166c20a841b1ab20924342841900060cdc48f8c9d045a024442987bb03ae108c64a43379ab209243428419066e3592124c1cb049221b46c9840f0f02164c6c242498396100c20a840f07a209241f783fd0f021db440943fd8b2616346d243ef9b961fc46d443d1881e105420181cb07a21e041f785931092372a1f7c3fd10dd0f460cc871f0e3a204c6de8dbb0b2642c2124c7030806000c2cd8249102636f46969019045a33d4048908d1f0d09263818415083609240e58781066e372c2c9886e866f000c1b3887f0b82166c2e1835d090a41dc10e9373012221543f98185066e0d7438d83630a7e49443a9433780060d8c1aa82ed05f208741ae83d1075a505c19b8adb195d0f461ae836324a22e02124c1cb197e100c2078cb115c232b2049c1770b86000c1b3835506c6024c1f782490a92247c25c87c507a2106c64e8cbf081e32b480c842108460bb464c8cbb192a0a2c168826d15211f1620d8ca88973106c65043d180060d8c1aa868505de170c124809306ba106c64e82d308060f4465884b9062e326c17f8aae8a9305dc2e1800307de09242a445a5807a43522a4c09315a90fbe0c1800302ee170c122809315aa15246c081770b4a0fbc3a7835d06c60c5c00185c3048a024c1aa818505da356469c8ced1a0e0fec26685a10f8916960bb85491b021d440c183ef8006170c122809306ba0d8c18b83ef109e2bba1f7c4f909fa0fba2a4c1770b8636040018093048a2bec56a804306ba0d8c0c183170006170c122809309f21c6c27e892b1346152425e8071014206e42d2454986c6010c1ae83170e3a13cc27e86ed0aaa1522495c5c300060d541b1884f12560bbc3898c47156d24ae27e84f9097e010c59585c30e3e13cc38d83632032484c0988bb5153a307c211892a976b01c41fb80a10aca119c505843695f705dc00185c3048a024c4718ad4934713e427e870707df268c1f74adb8e3a13cc38d84fd0d7e1b042c9849c956736f41698d888a9344cc73e43d19982000c64e8ca906ba0d8c6508319043e48f20bbcd6915b61c6c38e8d8115f632d427984fd02ee0f442c4849b1aee311c6528d5d090e10445d243d18e3a1c7c5da870b15f60d741b183d10396159418c85eb0ea2072c6ac8d370a910f460cc871d0e3e2ed4385871b15f632d427c84fd127e15bc25d85b5188e0f4469b8ab2976b066460c8bb482ef1c6c6c08177195617843e34cab89fa1c6c38e8afb196a13cc0bb8589093617bc3328d771aca311c6ae8ca5090e105c5d241778332000c38f871d02ed2bee0cc80030e3e1c741aa836305de52a4386817782ee24fc2b785b515f6090c2f74afb8bb62bea0bbc56502ed2e4627e84f9097e0d8c1ae831b17223562623c0031ab2349c1698d7695b735a46c080030e3a0d541ae871b06c6060c0c282ed188e00f408a8767062e2b6c6558caf196b1c349fd4cab89fa13e425f800306c60d541768d5906ba0d8c18b8b919a0e35ec18184ad1721311e00183551b021c7c1b384f30e3613f41418cab188d32be0018caf1a5234bc16a8ce4995f427416982d719e132ae2c28bbc988f10e421b8589008639f4332853f24d6127a60fc0031a4e332c1368d6c982f315c5d8942918752fa6a148a6097bf044484d4bdd8b6a08fc9b84bbd8cbe18aa5dac5dd22412e560018d3105a233f256dc70b15b5138e02d840509c52e0629f86ea966f462c401491f8836247a595c00306ce0d54141842f10d52bee2f786590cca530a572c5b10dc52b862c9878095b71c749ca4ad3872e2b461b985091fed2b2622e8e88958b06641448285015641f255fc199074a095c15c90152596063455d9273004a518c8bb4ab186be0d441764aa1809e39e47638e9c805b17bc2d8802d0bd5282e0cc80c3291127d60cc859107a526860cc802b0009265633b91fe92bf0cd419f4951870a4fba111cf091c0208ac7b440b18162088c10f9344929f0e1ca0d494b81d20aaa435c36710d5235e79f8f0684473ce41118f68821f043c00248d186e622d61ca83b490d7000c142486587164712411c32306de2e048c9481b87060efa2c0c50906e616023dec32b067d1ee69d283168f6f4a641df4795874e456237fc38d0c3e1cea37ec2b90bf51b4e28c874b0c3e478a368c61f1a9119863a5883c8c6b403c91a45fb8d5a0e2c17845d38eb60412185c2b5064e1b2c18545d186f6409478c45c78a3212722bac39f062d158e068819c899305447f944138d66461a1e6c24103e106660cc894a87971b1438b43c9856a41020edc525097906660cc83cb0992076c1e483cd030a41a21e5c3cb079a104c011455b8742427a29dc3a1207d14de28a85250a81104e0c181db87920f2c29d85cf0a6e158c2ad84130bce076c01390170b8e15d2209c3c9079614ec20985cf0cca076a2e7c405083610447e645cd87f2100c70b45758aea132229dc3cb0a760fe46fe44c9929e257c26489508b8f0f2c1e68e6e8a770f246fd453787920f2c3de84130a760fe42028cab0a6d150e2078e1c8a77104c1e483cb0f7a) (q (ReplayFast.packedGroup 6 0x251c48a81bb0366242c45d83730a1e0e5c5d38d05016633ac3008854974f4c0445d45758396073c2ba4ba5806a424a5cac52719912e061cb88c096571d3c664479f8bca50820adc79f02b52bee192832f12352b860b784a2956f1aac80449478e8a339a4a1c943121a1a2c4a345a385a2168c7c348ff9176034c47f4ab38eb6418a557c8f71523239c34588fa93eb1c2c2f449ed83960734a1086550551268e1a68316923f02ec4624485817623da1f6c32327c90b8e04e81df048507a635c8ec2805707a455d803507424b2c12b838306c249cc1f683bf05c60bc417681dd21ea00ac68a89a303922afc7288d790c1e0a041b081890706285c5608ae323261b2c3d78aef1b621d1c578428189f613fc25d4247855a0f4c15341e9923e0e8401a9013070640cc12b82471ffa07a402387c4848f247c1d082570706499401a82e325960a04179858d018a033421784290c2a1b241f684851a2a268c1e985af048e02c42e28ad4923f00d480a83a12026095c1c190230506079c48f878301de393a4e5c6290ea524f641a853a923f0e0c12b8283074200d4763859124ca40cc2bc90c300ea14ea171c257006a0e0c1d082e325422aec1b542e3806a0e84965825707060efc02283ed123e3ff40f481dd0c120e8412b891f1ffa0e0c01a82e306d600ac4d18d1503ba24f42118da10c1e2b524d1c07700fa0a9a49ec257123e3ff41c183a1006a0b8c1b584f5086207a4022814b1cf9247e313891e8b8b173c2e2892b8b9a384a111c223125608b4630492b9bde08c4780491f874200d4300800120260e0c81980450f89238e15690a901d5228e15c8abf0e3a000c43583e705dd223e1cb92ab102121d612f90c890e7119c21b486f8e3617f2436c587209905ce23e8173097d21a6290881090af02ec95d921090ab0dd493e48538a361ad438d81890a5a424c23b8451089a214c0ae84910e81214e228844d02ba4e2a427c257109d214612b9071109f0a9c81889f5050509d63d1888304e9212609989ca907f054440ecfff1fe509fe3d18883237a406c395427b84f609fc1b547df8b6219fc049430386060bfc7a3479d9db60c0476741258156011409242fb9cf2521c21a42b7a4d2482a12ac5af229d05762fc85b9012502267d082a30d89015602a80290111048609082fb056e1e740ae40a99ffe1fec3fb81a1015217d43ef8254902b0dd4a414813a37a223c68247f38f4222043f8cd05198e02cc3008cea833305840b58a0a824b066409247c58332357a3dfc19924c51eee0cc92de8f6f0664a49478383324bea3c0c19928e91db60cc94668d93066493c463983325102305c19926f905c60cc81708bab0664880459f83324a2a2cdc1991d7915e60cc93d48ae306648d9456f8332425a2a4c19925c913e60cc90ba89c306649c144db8332450225cc1992539126e0cc91c881d706640754485833249da20cc1991c5d0ff60cc928887df066488a43ed833224f2015c19900550f4e0cc83d287cf066440e43d7833246fa1e8c1990c710f360cc90e4866f066483543158332182a131c199244d09260cc9218818f06640634213833242fa0bbc1992161044e0cc8ea6812706642b7402583320092048c3830f6d023e08992e8811b01c41fb85fd098500ee02083cc806b05dc38f8093039600ec01a884f0832006c0474035811a087401d8091012605dc2e18213006a1c4c914821d09f2098c722844d274601bc1244263843a13e422980751d2a03a473493a2806b066410e81cb0b86000c38f871d06aa13e438d83630b2640643c090b10ade0bb42cc86c5090600d403c844b2746092602189ec806b000c27c84f309fa00d41168d2b1d3233fa01ac0351b11084e0488c5483b338dc18d8212811b00ec04981cb011a1e042c9800306c60d5417780911762072c3c08593188d02360cc803b0122024c0e581770b86000c38f871d09f213cc27e808f011a34ac2cf81d904920b1c13185bf0ade20fc2b88caf21ba21448448e4107da33fc0c08c9c84c713f400184f909e634ac0ec871d0e3612ec61f87130b261b14241887309c10926049808d09fa000c27c84f31a5607640bb808f007602442e1835506c6092436484bb187e2e9c131871284930664049808d09fa000c27c84f31a5607640bb808f0122072c38f871d1a6216fc2b7857107cd076600184a5095212ac698831519fd023601d809100060d541b1808d20320bb45d8819902ee15e4049808f01221c7438f81cb007602342c9856f203216fc0ec824909520f9a124cd8905a233d20eccb951b2d02360bb85790126023c048808d156632bc2cf90dd10a2215c84487831c8207640bf8d0a83b30b4c7628d19030232fa046c00306c60d541778091176100ee048809302ee360401d81d70af2023c0468d851b3608b42cf90dd10a6214442b87bb21121e0c7c38e411d8a33cc6878181195902360468d58811f1c7427c84fd0dde21d4427408d8af21c7427c84fd0e0608b48ad81d9066e023c6de808d04910cde2bc8cb121ba0234429424990a6228c6df870710e907661168ea3030a33b20ebc0031a4d00ee0018d271ab202440bb85c3000608b401d824d15a900ee0bb822d0126072c3c085710122357401d81d703b21efc843908e83af05dc11680910126072c3c081d71aba3a8c43f8d81058e09240c28cfa8493) (ReplayFast.packedGroup 6 0x232c0b786e30631232e0e581cf219d231619e88ba917b07340e4838705060bfa3d9c86901a61eca45bc1cf03920e2417648b186e60e5c384c1d5076918ae05990808b571a142d542f5a86e1e8c1a290ea836b0bd439181b5130a18ac1cb8c1e8c57143c2ae856d0d7e0dcc1da91d5100618ac3d187088e4726140e581b505ea23141a694b503661c8c0e488298a1e0dcc1da882923a922962868ff8912b0dcc955488587122212424d45f107120a6342880310920bca0dac1b505eb22ec4c281b317022e9c2878979235222141c488fc836b0bd42b685650dc626144c081b51302072c0e781c906620c6444a8916836b143c0e681c9036a23f445887a311063414663882901661804452891691630dcc4019235183d06d62878373056e22c445b8803246a06d446048b78a1e07243d18883237a403441481330d0a0bcc48b42f586e6073c0e4898512c624a44c088a707261ef49cb880110061a143458fff0f46245c8c991bd118204cc17a838911fa45cc0da88b0915702cc67548a792520cac4c048a587120a2a44fc37524761caa44ac34d116d18d61ba83310c6a20a23dcc3730e691e761498f0c8e6b148428483b30c6e200440480b31ffe1ffc0d0853501a2115408d4723872e0e4c45e4709a37a16ae09991ce890b141c8ea4267806a17f2041c5650aba072c0e781c9284230642d58185194248fc0c187090106348c3dc8d95069a0bb445889810032007c07c88c1120e245c06983311d09020e04188ab113e099c26c88a684cf22ac44d832b0306327444a8ed302b2229423685250a26362c32f84368107020c47b88eb09b223cc44a8ce70cbe33aa041c18304ce24940e58895090a020a133c371030606140e581c9112a1c8c1c9832b1da6361c6ab8f011e72392c182880104ce1fda391c1cf039202ec72583310e02242472992bd1cae0bb439a89268e130bfc49b45aba84216ac3858c190396060c18e8303125116aea108c19043a06140c18545839615143848f731dba3d247d78eb3095a16aa2a2c1c905e61c440e48197004e24343918f1285ff151417f879d069a073c0e482ef05da05fc35686851196072c1818709284202c496388dc8f3b232c17f8545073e0d342b2856d039e0724372934703960c0a183c18106072364181879d1da50c0e18383031e7123667b883031db5232e17f8545073e0d340e781c911b2232c1768185183123661a681cb039e072446c82ef01621c34473c1cb03923c4c46dc3c11ee5236646c839f124a15b42b286e503923c4437d8f0091b30e7c49288d9043e0eec7b948d98ada0e7c2b286e503963d1c37d8f3887470dfc30284570fd90bfe2a283a3118215141d0839f0746072c00c81c9003e245c47e8929120e236446f8c19194203e445880d31cca39d474282ff1cc20b440c08e5c91b3072c0e481f703a63bc22a2c0350a8923160e781c9116f0bb4449c14b26d922160e781c925920bba2a2c1cd039e15141c388928a8b22142a28601118a22dc47d850f0706239c1a981c9077a225446c88f7117623cca148c6111de211c28b84370bfa1154478851f0a69236647d83830aba15b43778a910d7e0e0c47381c9077a03c47e48f3702661c8a45bc885116e23160e68019039e0dac44a8004916f0ef44428545112a395c0e4826d1e252256008801f022a033a442c545121e24541c18c19110a231445b81bb112922de1c18c19110a2314008801f116d23162ae856d0d7e072c0e488c5155e22a2442cc190396072446c8885118923661c188bb1832004400f8895116f236445b81b7019d23660e581c904da254a463c8ff1bdd22de0e581c91c92378c1108e3c912b072c0e688dd11b206dc2878605112a482c46d87a11ffe06c445b8521102249344634915839a073c449490f839a073c1de889386d606dc4b6462b8c5625fc48a868d12ad18ae449890f0d12244a2a2c001206618ac2a248a99e1e3d141108e06912f1c2c18c45758ad615740e581c901622ef47b54545870615141de88a9196206dc0e488970306074c2ba889b19730c947904cb18706151445481c9039606dc44b81d312a737bc78088ff844a3bc2464cf011bf2088479c48a9836e2262449c68b0d22254a2a2c8ff11920e0c1b6855d0ada0ef444985450d7d224e2a2809f19623eb22a2c545013e22b22a2d4210bca22ec04f81b1114e22a444f889308ae151247fc1cb0392090c464c1b7112918ae00090330ad6157465c862b08ca32e4008801f01f6033c1c181cb039223fc60c8cbb1c7a3924725821f119223741698e8a997730640e581c9123e235c08189ed9bf237bc10f8df291ff23fc07d80110032028247fc56b0aba18ac008801f01f6033c1c180190ada0724a1089ed177a179435f81b1030a03e465d88ff197a3c1c8938f66997b444407f91271c9532ee008801f01f6033c7188e97090932e61de8fa892db004400c801f019e00124b4c1cd039e0e1472a90e906d524464b489110d1625b2658c8ab115a1a2c44c4cad8c520e3472a4cab870a188472a4ca9a122114a652c5650aba072c0e485eb0161328604f8c189657149c595494786460cfa45dc1bb128e22ec4c24c9d8366224a45dc8bb0366230449b839706f6326e1da8c99900632563d188830fe1318644187a306f643c497c4c1f836623025dac74f1b152e9e3a78ce69177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7a0cdc0830396072446488a905a6231a008c0110396020c0e480b1059608742b2855d0ada073c17682ef02961c3435e85e90e961d24496893309aa24ba008c1cb01060724058821d0aca15742f6834d06aa1cdc0cd81cb0106072405882cb0aba00440e7870b0e1a4cec18c82f3125a246c0da88a9090e39f48a541b583960c1a0cdc34d06aa1cdc0e58083039202c4165821d0aba07340e780cf0e160c64453891b0c120aa479c81f71201033e0e58083039202c410e85650aba17b200fc01f019e22744b9838501663954656860119a622b2067c2cb003e072c04181c9016208742b2855d039e033c1c28cab0bd21c2c38682ef07761cdc69b8c4703062e42067c01f033624d4442819b126a007c06782cb0396020c0e480b1039a15b44858cb505fe0a141a684af126625dc19981b51e3912be0e58083039202c4165821d002200640e7870b063202842a242ff895e24d2067c19b0596072c04181c9016207344b98283050e0e2432f8962803f020c008801f05fe23a4067889d017618aa2a2c8a711910b2e4738082836b020c0e58f45043e3dba01bc48b006e0b2a041c6eb11be020c0e581c9048632840c288b7036a066c30d8898836b072c0e488df048606140c186eb1126151446f8083039607241218185116e1bac0da855d0ada1afc7d6861b1222250c26c89128dd722ec0da88df01061bac1c6879f0ead224ea1088de8f3f22ec46f80830dd60e340da879e8dd722ec0da88df010607340e78e550c0200044499033118a1bac3cfc79f0eb1224e46f80831caa0e4430088bb036a237c2b2855d0396072412282431942197c0c1923f0e160c7418189211136066c44948bb91be020c2b2855d0396072460c8cab03060614122923f006a15141dd87368c3707247b9861b1d65224e48d8953124d06d646f8083195a22ec46f80830f3e06d445b8389112506d60dd81b5126a237c45d879f0aba072c2b681c90d7e245c4bb8f0f04863dbc0c291269177237c2b2855d0396072491f88df0106072c0e488bb149622da4bbc9330d16242a4b9c1cd039244f417f496d8a1e21524b4c1331085258e3aa88bb0eb1256e22e854e92af3ffc43449538a0e215249bc3a9118923260e581c9119124a623a90f920ba12f2492c4750a520fc402b490f840a03d415548a3a57a29a2428c66f0bf219c2188c24b00820912186c311061a0daa030c05d014601823f7c2bf23cd0f9e2d985fd26390c3e2fe887e85970474735427d8dae0b0418d424788ee424a013c711004e1c5a063c27d04f20c3a054c1af074a487c12b82a7041a031c1f380cb15760dac1c28d43158e21441d2921f04ae243c6a1892515e2095c6a18aef074a487c12b82a7041a031c83888a31a862ae4a148add24a22b8c2918397074a487c12b82a7041a031c1f380cb15760dac1b6820f1a860994147915d0152067c09981510a2e0c6c0c386d7023210cc3f783db048e0a1a054c5230a1e1c641cb80f1235e06443d087a30f56200c44683b3198e0b2c25380a8924b095c6a18a1690a3095c6a18851142e0e9490f8257054e083406383e701962aec1b5836d20e2228c4878d4315e22ae41cb8be4923f0a1c48ad1ab086921461d2921f04ae0a9c10680c707ce032c55d836b070a350c56343e790d61c7c1d2907104ae0a9c38e81770b0a0d5442883e7022a4e8a1f3c3a50e3a21ac8388257054e0f9c90f88a31a86311c55c40c7874a0d3c15f82c1018e2142487c3a504ae0a9c106871b071a243c063818b1445243e1c6871b074a095c55d8e8310a1228e1c488a28b371b7498943d9874a166a13dc00304f500e601c83d88b9b10142e645ff86ae17fa486c3a5286924260018ea08fbf073c3ef49078caa37d247fc519156d05ce2958172906f0e7c41b44078716101a35ac51b0d690ff61ac83fc8077162c01d486b86aa21aa47ec61523590d161cc9274852b0d1414a456f8aca15ba47dc4a522d123de294943091e70e9ca0a459ba152166a478c39523f91eee27c87ba876f0d841db48ef86ae53021a0c58522f10b261a082c88937159424d48eb86fe4b8a3f7c7ef1d3d0ff61b383fc91bb119c2fe8bdb031a062c1f98a0b004a0f7483c48d988ce45aa46ac2c10d05234e22c845d159d233e29493dc9197032c99248c58e3625da45ed0f708991cde4b482fe85bb0c8c15a82dc8da30dcc1cb85210b020ed407f90028baf0dcc09e88428ad70e34368419b995a066a29cc36f1591066e07d8011003e033c0cd41ab8026001a0cdc19b27c615942ae81cb0392020c2f580b10a7106962fe8e7c833722f407d93e30e36066c92e81a520661cdc46585650aba072c00880190392020c98a85fd0bd602842eb88cf099a23520d2c8cb117a4f8c462851b03361c6c1d481a5035606a407d80830ad61594322925d0aba072c00880190392114c2808d6f07ee17ac05091eb0bae234a465c19b12e5231645e819b20f523062848ffa914f2bec4858329121118ae0e581c91c7a392410f8e4a8a73247c72b43d5872a241a0cdcce70e9a24dc0d9874901f615ac2b2819b0c8a0f546c6419b83662e0429c853f118a15942ae80110ada2304a4283731002200c7ff87a311961b9449488a72326258c0cd90f912b6143473e862b0325066e0a88183033e066c272819301fe03f470648cb8aca072c2b681cf074a) (ReplayFast.packedGroup 6 0xea40c486210712095c8578ec724ca21ac06681bf2596238a49ad481236124ce6688479039d24be3198b7e925b0e545bf4929908e21348788a98924f179473f481b8ea2206a368c6d115a524865bf888f1839247681b88468a8f31f45bf854718ed246e0e98cb892331e8ca3580b30cf3146c81686290a0219e46a682a30b26245e73e800f0901244e3d18d0501660e246b349118d720e2c41d81cd0ab9242ea1293b692070e5474449018c3e14b438d8189205a4f8c232948f0b260a8c0668e7c91e750fc01048ed90062052474cc990c65237e02e80d50f46237a473c80111020ecc380946091bf043c1c0850f237a064c08e80311e29230e3a593ee916f15dc0de48b38ea238fa3b5c3dd0865186e0c485fc89db1a141f0410f8ed6239c087818904ce237a087c10f11850f1e45b801e878b027c08d410f821e1dac2908509078e0f144c38719070213b43fc861b0f56222c4238193201a1cb429a80b310f6180422a8e8112b9043e087876b11d222cc4c148e991d220f448c837911be1dac1f588ff127204cc1cb8842821f23a446f871b0ed6148428488ed11e6260c47f8743026625ec0c8810f04ed23ce3b588b389b22522087c76b08ba043c45948ed8a320de40f4891891d31dac473c95d09a6252246fc76b12ca13344a448dd8bb2033a466d2f71a361ab406786d90e21232636c86d5003d231e059860110e50b2e38d8189280611949f1851b0c3a1404218847b08fa012413182ca917702cc9f144a382de128c073934112511dae3b58974916f11ec66d4327856a0c9ca1b48ad8c4a1d02448c517112122a604e82df012e0062453c3f3004522763d79192913718a4818489981d2004244bd09308f207323e2c071280a130a3b5c76b0f8a25222d5c8830f4646f42d5900c8f8b149c3e28513006a225c44884d712b9225e3e284d112c9224e6b18e7c91233ab423a818d031622140b683f32329221608988ed0031214e01a810f8bfa0044072810e904319b434e81be88db11b4289861d0e924f8ca4787390ffb012480547f18a2a2caa3f6c7491b151f863a293b68f8b06cc4c187c5290a230a3e2c80311061e8c67387450fe2261a3ddd02b0662517a3dbc2b926c91e7e27880228f031a248ea476d993252123b5c1bb12711cde29591948e470e0c85946f983c2178412646eb85724eec0da8f1e8d9f16d400f41ad81d606b2366c78d04911afe7e08e29044a3d72339cc67191250a45e2463984ae06fc983931a8c5707749b5461b878a0f1c3f0460b88c642b20fec4a107c243dc1ed847703f917ce1c087ec8bab184400f45a780ee33622cfc5150e81166693692b885b70b6c5e08c630d2232120d2c0430b1206922c1c52114e915d629a852106272a3426a8a7484571884829421f88c611320c0d02d0eb1016e02d821f0e1a16c42da86ef04563d1c7a28f3903023a92115c05b043e1c342c185b10b321bbc1158eb11ee23eac24582251d3238240c18eda8457087c02d870d0dde08ac0338ea91ede122c3b5422b843e1bbc18080670952443c41087fd0d9d060624582d50df1016e10f870d0b0616c42da85990dde016c033859f045608941808be3063a06042ba8e068457167c10f870d0b321bbc1158df906263dba115c5b10b6a08aa2cfc05b0b0616c47b885b10b6a08941158e0880b716c42da8f47043e1c342c185b10b6a15543778f3900b608ae0c0831d06062f8a02dcdf300b608ac7a292610906121c823914a862712a4339831310421ff4366422b80b608ac3b58efb0906121c77a804d1cf9087e2d985b50b06087c2cf8dfc843f160c38685b10b6a16cc7b28f3d1f16087c1808f0517c600ec6f5831d05720e240c082f08b3f3d941128f3c8b07177456a45798a4e118c22545758952270c887457188ba0d0a2b6c4f1086d15962d8870b0bcd004600888dc824b0044092455d8022214a0ccc01103310576008815c8a93004455f454580222b1227cc0111415006e008801a89c300443e244db802224fa25cc0110f7512be00887b687df00443c043d780221db21eac0110c710f46008860a879b00444664171802205c21aac0110ba90cde008859e862b00444794307802215e217fc0110ae10b2e008854884c7004427c4249802213820e7c01109b5073600884b881d7004407541cb80220fba0e4c01107ad06fe00883d0836b00441e6419b8022493a089c011066d033e008831481270044131408380220922012c0110225007e008809280330094008c0110032033c00f838b0e460db41a682cb075a072c04181c9016208742b2855d039a073c30485ed05521c2c38683d506320bcc4b48582819f00641aa8353069a0b2c0e58083039202c410e85650aba07340e788c9194a3ce433286590bda3d9c154870b0632033c20483ff1ec602347b240cf8106240c0fb891c803f00641a68011075a072c04181c901620b2c0e78335065e229c44b891280330b2c0e58083039202c410e85650aba073c00c82ef0e1a17b200cc1cb01060724058821d0aca15742f681c9039a072c04180b10596006432f82850cb2191c00881bf0e161c343a18917065e15d47b78f011eda3ce47b8857b03a6169c2f986731122154c42d912a8033020c10e8ca48023007c0db8011003e072c04181c901620b2c10e85650aba006448580cf0e1a066c30485eb0cca)) (q (ReplayFast.packedGroup 6 0xd341ac8288957303342948a23097e2adc23d83df1416007c21b843d11f92abe29788ad03021d6a383c18b279106060c084c1130614a40c084bf08f6282c27f8a2320b60fcc01a870712ba073c21f84451f2610da383caaf037906063838180956f288c25f843908f6282a557c0cd0a5206243ac8629205a41548b790e6915b14bc95146a9871a1aa44564a9994d612345f143c986460f22548cbb1027a30ea4aec95d018a006252dc25b0511292e3328f40931714844c548c1918229c2522c17b02ea0062519ca33173e30b43488c109467437c5d086891731288e2788ec8931f276c5038a051a1227ba4c6c98d09aa263a505c6270c2a007a4aec95d003125de8cf89769387095c141496992d21afa4c3c433186610da3dfc2b90dc21efa222c1cd08fa1114011498387e21b6426041ad875206b24bfc47b097d25ee897871292cb11d41e888c907b64b324aec213210924be23d8682925b265c011492182de3b2a0b1c16d02c523c663584d318a1238e52984d514b5231623a85171a75230634886891489058e0b180188e9b126c9db85468c7306c40fe449b8a8e07f43a68c710936151c0fe89f30e9606c463b8e6708ba0d0c59e449b8a8e07f43a689f3093606c4638802b0e960e1c73385090c5240c4059897b0a12211c3d1819306f22efa24dc1fd0a8e1d2c3a689f3036231c42848c711cce29f424d884512f516e6558919905e5126e7ff886916fd0ee610191fe85eb18440da421f86620bd46c141fd93e60ee460e86390a8e126c47188c5021e149c53e8b3d06e63fe4a4288c109ca200c80287a301a2063c10f8d8d026616e4320802503f9238e05d8b3c8937043c23185270a2a1c6c816862919d610c405980cd018a164c46286a30546062c1b983b510061e8c4718c9f0936007a471ca7d12421394a3548c5821e0dcc1da880318be1e8c8c148c181760dcc4968b7f1ff24f1c47884e7100618043d193ed031e0b345df467b841e106200bc01707ed18e60d983b9877231c22b5c743071a187c37f8e770d3a18e217fcfa105fd0ee60de856b183a0ee44f992fd16fe230459e456b8772151c60e856b07da06f22b5c92d0c3a146c4be80b315a10fb6816856b0b2a0e3430e9031008e095c0c488e307523bcc4628d5b0cf606fc47e801e87730ee463842cd8fae0dbc1ca8251059a462a1dccc770a8e27cc22e892f07da2cf422e85090da20ee47fc8a7d01a24d544b243ed871a257428d93b70c5240b43ad8e8722fe1a1462f8bbf0da20fb453e92ad17d525761c6892d276e18a4816875b1d0e1ab45df836f076a200c3d192d718bd24be2a389f3242e14241a18535163e211c1c687a3276e18a4816875b1d0e1ab460592d71735244e06893548c4b1894309801e90871174284877a8ca716fc376456f86f2064a2a3cc7d0a8e06ec2b745c38ab2444a25ac711004e12d438b456f8a8e30741ba81b3021e326a2a3c56f075a151a2b7cc71037a307442189f30ade41bc49792ad12c915be60e884313e61d642b78b3d227231da2b7c2570b860ea41ba80f7255a22844b2817f02be254c24283b50c021a14401895d193e1e8c1f084a11a0a11dc1ee83db016615bc00f45c393e60dd49568965090a0ed434288070e2e1dd480885c30c5a31dc22e8652908731c42a38913037a27cc421892d125d210e496884306ea0ed440187a31a0a02cc4a98601276a317ca148bbe90870dd41da88030f46341405989530c02121442193b512b9210e4a9860106ea0ed440188430266121434283890f4634140599029258a36c415d82bd12fa098c0e6846523b5244e2a389f3122624bc1ca8b7b22722be2497c5071ff22cf2489c547125e244c5df87bb18f524be2a38759125e200c4418957a8c21a140138c4292272dfc31983951006254c3008912923b189c35e45478a8e3074638895713e624744c1845508b2270c4f9863f12fe261c336497f93e62ca495e8ccd0d0a1804335897f26ee004a4e1c98313e611643a88291130f18046668b28930727cc28381b1130d24764ab802b123a115412b83850c4208ac14280cd0c7e45b477c853a923b0e140d88e670a0e247429a495798e227cc4c181b112ae141c4c3ce670a6a211c3d191731679260e28383850362399c81b884712f714d44abc45d18ed151e2a38c1d12f606c463889f31306255c5be84d916cd255e2838e6712ad260e5bf83851cce18844f98983130e141c53e8bbf16b221a24c3ca79177621a4a1487af18b61e8c4c2c46524663a024c1c6210a0e26043d7884710d214d422c8a6293031e8c94b497f98f62cf496d8bbe92f731c44f981b112f6399c4bf8af9068611645b3497f8a0e255e4bf845912ad25fe53188690f5e1e8c9088b2892af14d41a1884512ae28824bdc5070ea20e1431083bf1cce0d6414480b31a0a1e843d18fff108e14d422c8a6310d22dba4bcc45906851bae1c481890572059c1d3935525de0fbc375454793e630740d8854692ef46ac21c4975902225ce88b921092d308c49ed477b8a421dec434454798e2151c53e496587262faa4b1c71d1d05043e1cb8a7c80c3043c0304813821e204a3b7c10f0edd002608780088ebf043c3af4553821e154a3b1c10f0ec5257663d868918bd25261cb83951465250e67591b1210124fe1c288b2926b33ac49a908092731a84358826291c7) (q (ReplayFast.packedGroup 6 0x2e0414f843f112214247a0870b177612ec26086ff02a210840428499a29614242618a39093228c2019c0330f5d0a7e3ee935d1e82235c14f858b1e4a4e6a4e1c8d312f5213e120801b0ea214a4427870b053e416c22982af0b6625742f590a1019a499a427c01b0ea21d1c12081b10fba213c22a80350a5222444bd935d070a3d040588081008251ec0508453252605b4866898303e2191450580b30d2f1a5c5b784d316f11a5e28486970ef6042c269878f130229a24bdc509142e1dec556484f80361d44120884f053e45aa427c01b0ea209043ee935d006a14a444884491e8251da304c16d26bd130e34b84d315311126294889122d61134866910500e2130c0ae8ad101410a7e86686088483006c1c2824104ae0e8414f903b109e03340628163039e11f42948449097e0c1c47e88c8909f0e1481d9053138618540ef88c920b6073a14fc3a104ae00d41c290c30ab616ec102829f019a03144ae8163132a11240c38a0b0d2a352214fc2571386213c84281df08920062120c01b006a0e1414f897b00d606c400e90ab270e03e47c9859120460a0c30a818d048208ec4648ae10e2644bc1dd836a92f70a7c04e809712ba006c0d887470ea23b0401a8529112225ec5c0c45d145b1164628497b8a121a0e34185210ef614d44238b7928562d4a186c98314150a7e00d80350e8e1d4418680d1036252042948891053e1c3438585e30bba2eec73e8bbf156e07fe0a8897b08ba11640ff8c3692f71424042868389f628e45189429145913ee2848697149250a4547429f8362520400e8385216e0934125814f00ea0a7c0c389a1077625ec1b5430d80361d441c2830d0e1613ec06680c502c6130482d83f312b913ee2ee85e30e161c3432288fd20b6007c157847b0d060b044ae8b8105c50c3601a8385216e0934125942303c20c34062827902c6061c1dd899512ba053c104807d232a130427d8b9a932b062c832430d849a078412590b7006a1d1c3a8838516ae0eec2fe830d0a52419c4ca84530db219125dfc1dd250e408a5ded067218e13024bdc16f218a25ea1e5d0d707952eae38887150b0e2eaa5ddcf9300e60fcc2604bab8a521c5425d83f10bd51646144859105052e867d08bee94b7258c5054645a20a19145058a5a85b313f416c836a932b1c4c2ca8b90861b14a436e871317221b141f98995061a09f25cfc47b05b24bbc00f4b9b919221e4977430d82ea084c1864b99a90237925c8d30d0e252e06833870b0b6a504c26046978b0614d44228fff10d229d20bcc5e10d2d018e20d840f1c29006e0bc80630a5e006a5bdc45d185505e60bc93ca83d314640f44b67871240725acc707039d1efe278843082f705ec0ba895c82ef0d641b2825b0f7e05dc87f4b298a5212e458fc26307e20602557d2d925ee2abc57dc6d909712abe38887150d62176425c4737955e27920bcc0630a5e05e400dc51708ea06f40c4852b244211d40a5816921c641a41f0801b0e6d05e62978179037924761c98a4e82f32474837806315f62c7c05383ef02f12c7e1b983c3076905e61c482b9074e05e48f3945d04912bee40187a31fea04cc284946b01662474031862108ca10d4823910a923b4bcc57d8063123a0f0c1b983b50a5e1d6c9db8b29163d247648e80a69653200c3d18ff511061354245946119212c7e63684d918752bee03187b707860dcc1da88030f463fd4099850928d602cc03192f7071205a481489831416296c00f491d81da03cc1c48ec107de00640f380cd258a0bb488582bd0c52247257cc51b095d2bc6066895c95c747ac4b2c6d912c92b4e1ee8ad1819a10d2562cc1525ae2e8a4ebcbcf25ae31ba49bcbcd25ae31b2456c743276d1bfe97882868d3b1f742f2941e8d33162c2f3461b84ae24da08bc6990086045a031c52f00c606f20c0c465089504067cc8e910202382a031c18100c50b564eb84d9139d018e09582d500c6240445642d58a52186c16a46698c3e44ea16ac52f037a2b14031866913ba018c562866908ca18848378abf05aa134c60b46698c3e39dc37f869d0972098c2ec8668958b04ac0c0852f037a018c3a189dd00c61d0c5628abf957e3052562c743182e1194310906f09a60b5660b84590a122ee45bc8c6f072a4fd48ea82d505ae18dc78380b3295d2afe5d19429186127764ee89ee923f0334a0c891e957314a430dc0351121018e031852f037a060601a861a80c7018c0c089ea93bb2704a148a06830306049db806313ba2abe26989ee830314bc0c081bc93bb27744da942913c506060b4852f03010f7e066838d0c5240b428d905526420f7c14586c306ca3e82031c063155e4edc456cc1709b2134c63647e3886a411c1434063915a2abc2978063037a14a425e84ff09fa13c49498983276e4bcc3f1844515a6114a3f1c4f11416033455f8d4d0fc62b12031c52f00c606f20ffcc4f28522eaa031c52f155e22b455c803507e6260c9db852925e62b3c0b987070dba1b548638ad1084e10b457193b7088e23f400f80dd182e11647758f5925863eec7e98fe900c607fa571c1730daa4bcc8ed8ad3a19a1b140138c1695a3260c1f98acf02e61b545058ad1086a10fc55f4ad1a01639f406e8716959f07344ae4ab99306033455c86d514162b3c0de8abf957e3aaa567ca0b019a10fc2238435158b23f41ef801e957f) (ReplayFast.packedGroup 6 0x2852118ca9f0ef62822063c281006a02346f2823108b22b5416c85290c1e3d041118c9726ba43040b780c7098908c6140808d1ece08eca568231192e4e9c7c7423b850208ec16cc65925d508ee04685091ece00ec11d8f8e8503006c1dd8529006a023401d852f0ea6351c816851b019a0314448870702c6096c4ae8c9726ba0abc88290cd0d8605dc45f872284b70334062895d02c64c0a118c2311bfd08ee0428703024907fe0d8939083bf2a8c3bd8a0c824b2aa43bd8a12811b006c01d83850a5e0eec046812500d606c40c1801d21564e1c7c9803516ae408c141823b03be258c18e86e10a8a18943a941df85b2077a0bdc6e10639049655c808d00360eec01d83850a5e06c429481250c424e1c03b829d0cb20602092c12502de096c2614125888204940ff828111ca329c0bd829c83ff00d4221807503fe514c90a8498888700742218f931e96158481193fe8987272c9c3449d9cb6092a212c47b0dc9096e03a829d261207fa092c5290882096c03a81250895096e2208443089616ec09241df8a5212fc453887922a105ee2d881fe811b00d40bd808d013a025c4ae818b0bf900fe021803f093905ee046801b077600ec1c2852f03be109431086f9283205ec26186df0dc2096c00f828911fa031432c81872462044a212c7530e36084e294889083bf14bc01d808d04261194297803b011a084c0ef84751bca03140b1830d830e229c089421384262d5c1334213819a03140b1818702261104260807f0b7e503424c41df8016077c12694ab04850236109808d02de0274186408d8426023400d83bb007614bc0b784250c42199432e86f92832092c47e84c30416162a212c0350a5205bc0c387530a3618a4383941912ba053c0ee905084271654046801b07760e1401a809d012e060c0c2895d031611f429480230a020fc42128427042516560468465007611042948453024a441c2dd935b0885096e1af825b0636162e36f801e866f11ec19b44c3863a0c6c15f820912b911068338440811b006c1dd803b070a02343a5862128321f8c06281630986162c186c0970619162e297801b0c4250643f180c502c61d2c01d86f9030e06ac59486c1029e1b7c4ef44c38c42506406281630986025c0c2895d177a479c0bc82c31651130ea0c80c502c6061c261944503ba42dca298d0d20ce21b4260454582f20c5c16084b8898703344ae8bbd0486000c13c899482eb05d43f74499a05a1d4a109c287051207740f0835f04262e7c0984443a0e607fa220c85d03fd023600d83bb00760e14297852908820fc41f98451088602340b7809d061b06143f7895c811b441c046803d12ba11f48fa408da20e00d45ab830d068202340c18ab6888700d46f280cd12ba1c1c28d8752888314a422643378dbe2352186cb57050e0a240ee81df03c2084c5cf91f483ff092c34c8242824b092c121858b09b9015e10985448077006c1c2805727de00ea048c22911a500ee02b93b700ae006c1c2803b012217942ec85df077e0d641ab8aaf09721b54997892e8123015c00d803b0e2a1c5c86b83370db2259c2ca84b8808f22e4144403b8a52015c00d8385077e0e441ae835b036238fc09284550bfa00ec9ae804709862eac38884f108f6161c03685eb0d8a260c0a8818302fe32a404880d1208e14244bd898b0931011e1c283bf06b206c438a871721ae1b64505896705124c6c02390ed016603140b1818701021a5a01dc385077e0d741ad85fd0a520d6471f823703fe178c2ee8441061a00ec94981dd14163ff2220c529088610fc47e9293003d00ee1c283bf06ba0d6c2fe8529061a114c949864514160314213896702c61c1c01d90fa861b0fcc21e895d11fa232482d41ff8e2a18ac35f412580ae006c1c283bf06ba14a4448805700360e141df8359024a110438a871721ae1b64505896705124c6c823804721da0314760843102c60064278818700e2008a092c05700360e141df835906ae1bfc0ff92f703ba408c7fe82ed024a0c320ffc01b00ae0e140d886ff003a03441df8359046e14a471f86bf029e178c2ee94591cfa3e4c9c38433141613c436a81ff097d1bfe00d838500ae14a471f916b089a4334882815d12ce077435f803b02011afe38a8717079616549b546098e3a282c43544418882130e36c80dd0bd5110638885870bd60a7e1f885af273508a635f89691c2208a47a6429d80ea01ac125424184ae0e148d09052810b06c400d405780360e1401a8241053e095c01583a109861104304829d010a110c294927100ae13fc16c460984ae1b740b7905b030e073c022930e810b006c120829f0ea200d41c283a10986110414e80850a522e049498609054a4e6a304c53b11ae3d042c58306853b111c49e408580361d4401a8241053e0e141d084c30882234c04240ef8ac217aa042c7470a1206c48d28535108e0e840158257070a14a4042853b24e220d42aa86d9124a16d45c8408581de14a40688257088e190c3209293003e16440428187232a265489840858a1205440b18085008e0a7450a44c384ae3454050804126f5110686183a10056095c220843d0a52039c4488e4f288a05b40c344418ab60e846f284c30dba039c0b7905b2682061c02284408987156c1d082571c9e20d4304429f848200d400d87470ea2213c06881b10fba4e449ae85291386)))) (q (q (ReplayFast.packedGroup 6 0x1ea6294846711b211340bb83f3117d1b3e1098c66859b31c43d48bf106e631c41cb851b059a0e2c20382b90d9e1ab437e917f05de04cc30081d1278e200c3d187d7032238e4286825116e51b3e64384cb18cd0b361b98c710a460e5c5e288d311aa4f1c5c384670d560e5c28d880110063ffc0cf8151031e02cc21b8d6305ea184418e8e330d9e1c4a0c7c7a30042063c27382cc85eb146c21b8d6305e923561cb8c67287e4b5a469cc87178a0eb43ad83311ee51d361d6874c919b40040cf484f859e462a3a6c84f0e9a2f0245fc4f9086d22e63118af891230b1c6f3487984ba0d52436c09f0bca48ba435c09f0929218607280188ab705042ad47618ec249b2381c3730e05217616d91ec90af025400c484fa8160cc457342dd827a0b7240cc141028e006216ec68d05b9204e9a48bc48fdf1eb48c947e98a1e46a23f1c25923851ece9a192d68f5329fca36474d866a2ad2382c4ad0e0907fe0ff813e838f07140e387f683cf079c00c41c98efa0022023c5d90392011a391c5a708a109fe1c0827e8e074b5c197915285130a243d746ff89de473237cc39506460ad459b81de8d8712f4260847b206a4f4a35fc30723bd0b96172931a8d633f442088e208d33190c2e0843f05551a5e2e7892a8d07038400c4663823a204a32ec68b06624fda322c25d003118ae40087db21b50a263d18883051117e612e85f88c1f2c6c54a8b5a884f0d7c1a882f086d3095c48641cb83960da421345ffa1a20ac22b1c0bd00c1078e0f1824c8633080c8f7831902a2158c2ff45f9874a42ca2e3c0e90b8d17c607492028b8f11ac8ef45bb8a6a11542d1c0e90c7e477a144c381235e341409980b305e24a1414445958f52482a2c5d2d904c515fe173866a8ad7020c66d4177a20a05da1dcc3a50771156e1c491b68a931d0c4664545873e1c8a123c71d048d08b6381822c89f70e5c48e44c3a69a15aa24cc01b0e9900e62bf80388113164c0444275870209d2224c39715bd07561c081d4845b08b42d1444386fa215a213c3890a910efe1c6861f0e810ec631d83f127350abe1ca839714750a061ca8397146d096e1ca89b2845f0e2c041873c8453098c8b541ff8f3200220efc371076105e697b86b1003d05de866815c82030de45814091962a064a02bc88300ad02362d984ba80372ae400d40858fba4d7200dc01b0e6d01be1178f1280af46744c0403b88ae262a00ec06f03062ef200dc01b011a254400e801b010a07fc042801d011a006c01d86210a521194226947b12cd00ee00d808d003a021401a844908aa14a4448803b0bde0e1471f924b03624edc0c18057016251ec1408452810b0074046803b00360e1404280910c420404a19938708ca4dbc31d8e3f00ee01cc2f685290ab2162481a81770861024604281010a5200d4448803b003a17bc00d8385011a38fc8f093b7012217bc8f0822900ad040600e808d00360e1443081011b02109c71f852926ba1c1c12d40578a1215d44238883142e2bbc3bd81de803b006c0468385077e14a41ac81b1003a015c0ee9023277a259a02bc08d003600749b78385077e0d6c294835d0dd20e440d882af01a24edc5c08509131613ec221401d803602341c282af03620074a408e3f1cb6126431081791652015c23d816d82da229a24cc01b011a4edc1c283bf06b614a41ae86e906ae06c401d8b810a890abe294801b070a023471f803b09864dbc22982af20ce0efc22082e306ae1262261c085006a006c0468529070a4edc01d8891077e0d5c1ac82370986115423285458a12433488286bd1e561a0a261c529089a04041f98499830606148f3895c8887262c51d4425884a13021efc5e1003d0b662fc85af10310a1e73684c08503441c260408d80360e14046825700560a041158621019a0a14143853b1df211948b64287811a18fc140c52f003600ec04682810056095c1c287530e36146c95482370a522d62140d0c30ab616ec304802b04ae14a431f88910ea60f7c28d92a90e0e08144ae417b841e05ea11dc621139508c63468a7283bf2aac8be8aa4835711d42e3417789e21312063c47b103d023600d808d018e07fc01a803b0a5205dc22a81ab0e9617bc6a3851b0156033438381cd003201d47a0897a8357031c0bb8455003602340ff803b070a14bc3a981ab0cc606c49c3823100ea292a0bbc529011a00d40bb86291a8e40b428d8431019a2244805417782ee1164297801b011a031c0ff803b0ea606ac29483850362520456a81df04463d048cf949a83bf197c32c87e912460a1a0bbc52f0036023406381ff00761d4c0d58529036208c4a568c971c8a112a092c5590be1031e04680c7030604940bb86630cba24b478d947b050d05de09280c7011a060c00d83bb0a5200d401d852f0bde22440bb8753205a351c92f8f1b00de0abc45384c10162441486684ff220e09e48a44177811a031c2948035024a224401d85ef08aa060c00d83bb036214bc3a9902d1a8e02cc92f8f1b084608ec15784c11b42441486691070d8605dc8a44125811a031c00d8183036200ec9af8c9700e251ec050803d050e18842f780b111a6142409284d903bd08c68d28509046108ee55187b31419031e046803b003614bc140874b0356031c22a865d0476292c64b920e847714240d891a50463049429a8847110608c48f48aab0ef6) (ReplayFast.packedGroup 6 0xe5446985091ff22c42469c6ad07160e541d688fd27ea147c09981fd05e60bc4760816906ae234a472c8e50172240c4dd8743075a14b4165916503fa131c4db490394020eb43a18549107a237c0fe48e5817223945a988c71711239605c88e5117714241b98ffb116a2c2c40187a3117651aa221c251088523961ca83ad0a120dcc9fa8ffb026617ec15d88e503fa147c2638e8908aa231c4888b3491cb17ec15d83570d5a0bcc0b488d3830e010412440b98172234c481849911ca13344da48e591ca2d4a481c0b911a6240c4ce89bf135a0f8c8078a94920702e4469890316a244e45794903872a240c28391a91621240e1d68b03116a200c3d19211161d234e469849900360e24375890291cb147c47248fd8a1223f2481c51f0c8e0eb4297875907861e64284890306ea2b2446f4903940e23f61b98ac891cb117446cc3730a12240a469c18911a62e3c58091391365234e1b9852f0c8e0eb43ac8d81072a0ed440187a30f6e141c8d4848513564fd422e848b1d1e2ce42fe81fc8f6f2d349088a06817302e45a987b710bf1fe424c47b793662e3c3db85470ff313345b747b78a0e1edc1e18ff9160102e6469849901721fe44e047cb8dae1f2a3fcc395179e3a3c22c8bb08f331acc1398f290e2e1c4415e93fc817302e4469849908e713344f240b991a612641c4826511b218cc40187a30a0e0e5428f8375098e47544a9857b1012200438c93f51b6251ac15980b9016a1fdc129860710b6217c20e87990ff211cc09f48d9899a315a25cc4650a5a06240a5933b25a21acc28b883b093e091c8148003159e225c86083f50971234e46989c111a6236450048df898e27ba46cca07072a254c300850913520ed440187a308ca51ac41480b3276a52ba469c8d3075a2c0c45a88030f46484458848d391a60dcc45a88030f46323c8b98b4691a7234c2a385091ff623562668b2e91a70dcc45a88030f460e5446285091ff651ac5a680b312a620a42328601295d231e3a188658a36219244cc46f0196188448a88ca9123143c38c933f0672504431b48858a2e2212439c46f287520cea2182471415170e2e18480904705849954821872e18cc40088031ffe068446f819e900b0e5c3f447a5a83a0ed23b9d19d1309113e03a844e82630d3c098400f801e002c0be46b1871e0daa031c77300c61ac23b9c409082a105c70b474d9c42100c70d473985b63f220ecc1d9062d14c61ac8530898b14a40b184c481930324382c0cb0c52146c43940c981922d0a381c46f27c6098c90084f882b7421400c40c9835e03240ad861d27da319c2869147184a146c8bf8c87287a1c0c5f8832b117618da381c0c902b618749f68c670a1a451c612851b22fe321c15c84cb18e23b040b793e3016613e4a3591c10f462e1c257c80315290b8631f894a8193056c06481df8c3a1d0c28d9165280611bc9f18dc9086103265a18bc5036e0b84064815b08de12bc30e8e350e06077c9e18aea8e07187438d846f0c7e03a4109890f089e33648b644af990e12bc5c340c9835e032464341df99aa50e20ccc0df24390326064815b05c20ddc28c8c25170e50f419883a50c3a066457581d3075e200c3eb91f3049e08d20ccc46f013e080c16f922f048622fc2f0800b03e503260ad82e106ee14642578c2108de4f8c05980c90332503c0c784e9100613e40ef90510e991b3e1a789a289d30afc0a191a6895f0ddc0ad8c250662077c257880285c306dc5e282e1190e2fc41938c6685c32f1427482e1184917a626b8c0085c3321c6338b8706621a3426582e107d231c457582b302de3652274c1af09d1147638384f889d34b9c1bb8c25190e319c1988998895f22ec0c7448f8e86146c30e846f2806208439c43cf99aa10d2190c2b9295217a442585b1106d0b86346813d25ae4124170415b836e30940ad8b42859b0e2c8bf8ab2846b38e4463826e82b7056c0d78a8282bb4c1471c415b859a0e5c1d6851b06e6056c11a93c710061e8c190851d09ca119c07488d9032611343208643016608bc2578d630eb64bdc0ae4321872e08d49e388011ffe06840cf88030f46056c166828f06e603ec4b881e918ce14340c881930543047409d8060846b056c16683970a361c6c11a851d178a119c07488990e0e113463383f30e0613e41e28aea846b056c166839706e62f141508bf1046a0344a5142a1872e1c6c19183af11a6200a11acbc50e3608d4367415b859a0e5c28d937502b64f1c4008fff0342067c068815118e2464c5f883a505723b2c15092b90dea083c356905e846b0e5c96b87030f422bac7ff93510541056e1cb94a301a20b340ad8c71178a07d64118bf082b707d41cb93c710023ffc0cf8151178a0a845758c71074a09f4233851b03a608d421b8d6305ea07b4183832110fe056a11ac32f016622420fac397075a1d6c9e38801100e20147ff87cd0ee6067c0a882a10e9a2f140a882a1074a01940a8851b18e2321c575870503a61a1411a873d03ea0d3c18b43458e0e1ea2166c2cd072e146c1b9871b08ce14a438387a901a20384072801909f210dc2198601079e0f74026848f009e2f141c593c710023ffc0d08b8709d609441a28e3b17e1123e1cb88d509ca13a45c38c6704a24b5c09e87a70f4a1e8c3ec8833100638e424782d3075d23561cb81a10f5e234e3d192d70d9d)) (q (ReplayFast.packedGroup 6 0x47401881170906146409f87930f2e1d7c3c481c5038208d405f4117822e135461f4117929a07fa008c2a10c5625a408b885f00222ae41b9839d1276322c3848c689277135426c8c3680230e7429080fb06e616041da845710023ffc0d080d1006a24ec0088914927713540ea8c52922b30e449d88051041217e4298bfc822f18ac4b4885f07161c6c150839d0a4214bc28d8529068a119c1e180d101ca03843ad82cd0e0e068400c873d0c223ffc041880107e22a5408b8b2e868b14a438d851b0689217e29785b917f918ae05c8a7d01720a843158a5f157214241ca87a986e60ed4401888327ea51548ea848b14e213645348d0914c118ae05c82a112d2217c382839503d23b04297851b08ce1d6c16687a90c22034411783f1273618b4a26862b1529217e05c8a5e903714a423391e48b17145c13f42a196a60a2648a80b905420e0c42f858b036e4d3449f881b003612641ab83590722399c2848b8f14762d6c8c981590511162e2c5885f14762e240db85210a0e12644d9845d0a6a21144b18fff23262d6a493c1b7093124161c1896704e5217e5808a3b0a4206dc4ca89b28b174cdc5c7441388ca4bdc2c5916a8543245405c82a108260e245b182af130a217c5ad82b904e62de242fc915054202e42098b63055e252c42f8985120a23145bc4905872e14848ae8ff30342464c0a880d116e21e340a586b3107626040c344138542141c48a80b90a5e252c5b1839713164cec20986b31cf226744938905025526763908759004e2bd48d48b689317252c1508b6311622de24a5c0b914752416435809f218a48b244ac1d5278d0a8648a82a126722e3a150c969122a02e41508413267639e404f922d02a228ec5b1839711290a8605c8915147625a44c58b770a1203ec5b08397120a14844a5880110063ffc3d193f51fe60684150946a93172d8c4cc8b7f0d5a0e2c9b486230c22262a4ccc4c716f1262e1cb92f711921c4c00f85b30982054444ac8951fe525ee02d8712922b2e344c581b7122a02e44bd899909b22bd24ccca3b13321c8426784d90a8e11d44d7814b09da4af24ccc99909aa2bda4ccc52109aa26c44cac34308b22dba4c7c6630341262e05c8a3b13162d7c4bd88b116ea00d45b584cd04262df24c5c4d916dd23b63d188ec930b0dd4384466380ba198c0c84981812a25724bdc97b171613645b6497b92f62e342678b7e92f72e340f484d516f125a605c812a8dc305bc370831d0b8213024b3c357282d258e4238383251d254e018806092972d84a368afe927b115c51743ef93662c045c4895b171d02e61f780b9125f06c45b1491da4222bf214cc1f9053124660d88ba29227133c5e346818d020b121f7c1b107de02e45d14245848a0c44a17490388ba4c9a1f7c1af07dd232e5ff88bb899e133460243ef81720fbc0d888ba8d971b2c4e648bb93b630bc48a8c2f164e48443d387910176133c0fe81690972042c04084d5245a305225cc45918110fbe0d880b907de276c615845d0a1212e4593801b242e14d44239189267230c225cd139088630c4300838b0d5a4da21f7c0b907de126425c8549898e30521f7c9db164e0df4128921101761e9c3ec826f03a24cec60a89db098e07f42a48c31257a1a14179926d07de3aaa3ccc465090a06023c0c6cb17f5169e2328485241a06042d3866a817306bc05c46cd81961884a5788ca8b730e2c3c0414587121e62096c78d028a04b41f044858c76091c131809307b64e2a1e1c51b0c520b320aec7d702b90bfe1b893ae84b309648424279806a004205cc48516a612144d9848501720f0c13c852d0312240c22e82ff17110f0e24285b9122a14245808b8f1ff20adc95e839107860cd4342868902ce2ab499686cd16f116e605c8b8d090b16e424289c08b7316e405c8485122624540c4871b072a0eb42848ffb117623f428f81fd0bfa13545834913831214b44de871b0a120dcc7fd88b5161a200c00d89188b7312144e08485017216e424c84cf072a2f2c7478459175916e624285091ff62c42242c5b9090a02e41d68a05099e13540fe81e913dd16e64898485017209e6480852f003614b41c5871b0312146c314902d276e19e49f686a5240e14041db848106d6050413c85b8922702e42428913123a24b626c84d5187524ae7fd8b46923b0eb40f484cf03f9244e1b988b510061e8c48e891285ff146c1c5931927c61ca400985a505fd24761c583ad0a5e1e0635c883d0e521d6a242c0b90f02121424c8911899e13344f04485940e0dd41d68395076a121440186851106247426781fd1222263a48ec3ad06ea0ed440188830f46254c3008509134e51ac8d480b313fa4ed44c74915899e12623c0c0b90f02126400d88e5072a141c31988030f463a3c22a89530c0251ac0598e81292d239626784cd18a51e0605c88e50a0e1e042a384cf1ff62d2a3c0c39511ca1214342850706e60ed440187a31222244c3c091731671244e6368d83169524460a59356921b48445a448e5872a0dcc1da880311a71e8c3db40b98172234c47293391381239646980b911ca4ce45a948e58932147c1ca88fd267222b45e448d38172234c4d989c10d5a0e2c1ca837327ea0ed4099880305e61f5c0e889ab04a24ee471c48d391ca02e4469890c921f147c1a1490d88ba240e2848b011ff24c9c48983c291a7) (q (ReplayFast.packedGroup 6 0x44da12fd4a90bd9078e0c685f8802700342978871034e004c9f741a78a5e00340de4083921a280a006d2ad010606c41d481890a5e003407b88a126964bf40c1875903c64ca40d383070d42435c1798427265a242415341e3914205940af92fd26964bcc29680f70752062492994070c8a0d7c1a8836704ba097c558842724e64eec73d921303c621dc21a86430d324e4a006c00d11424bcc9a581830dce069c20582f303ca0c1c2be949688174bcc3539496834f22840b292f30a5a03dc1d4845310fe33648038879056100361d4800d01ee22840af8165280e0d44394400d81060ea407b88a125e64d2c97e815f02ca102c3228e4f001a0d7c1a88ab124e639e46a68885292d020e38d838b034e0ae40b38ca32372433c12e820f1032020a0d3c1a70d5a1cfc99688a126960d542fd932909c2344239fc1a70d5a0e2c1d480f71142057c0b28728834f4bf40d8852f0eb64bcc41e838b0e36069a381cedd095a3eba2e3c63f0b8d1b26a4f89928d2f117422b89e28b9f13ec9e345cd84ba037c06190848b7f16fc260456b8496093410289a10136092c00c87830d92081c4b783fd08fe15aa2abc4f90869150e2aa855711710ba634b85cf0b9a150a0f1c6a105d21c0a037cfa300de382a04dc09b03c51ca6727864506be0a6a381d07f083119163228e4e834f146c39e81a711411a9e35d86a7060d069e0c481a681070ea40c4896f01060bc2212c42509791ade1c193ee855711bc1c5861d0e521adc35281bf10ea0aac33585b50105102e2059212888715642aa86ec8827145c07280e109f21dac00c418194de0f8c50f4117980e115c6144011822e00cc00891470825045e008892701720a8400880330302045c209c1b70a8d045e99b8117036e27cc24d8789107a316208bc509022e06dc4f9419186fa09441ce871910722204444888b0fee1f643bb82b311d63a340c84181870606dc4f9854709361264510873f088500ce00881b70066004405c8ab9003606043d44033802206dc01942ff89aa134c626403385420bfc3818ab90036148401984130a121f22019c5091052280429088110066323a414c11709a62792381c01105fe0a8499b81e90a12006c290870308261f2608b89ee8e07006c3818a010f13148440887af09aa1e8c9088b448e07045c4f5441393d225d459a412184c6048217fc011054202e417f81b708251a0e04c88568827006c34181818ea24b6446292f70a521194209826329024ea40c08e7d07e2024c21a4683a66e006c5478a89132644e451542ff836e0bfa315c4f923850bfe17f801b07061a0c38c8ab9131a18ac95e9211017609441bf86850f421e9c3ec826f03a20bbc15982b90fee0e645274683a28e2a3a225ca8509aa29ba17fc01b1512264c515845d0a1244e49088a8f0f4607a40ffc8470ae90486336866f0bb2024a02bc3730a420e5454a933f100607547ff87a3131e3fca008c0110542015c0908789183a07f423781ff0d66145c41d812d1a7e34ec27f84850896483403b868283ff1f2423787030a420e7423782ff002607fc4ab42ff86ea027c1da8829100607540e882fb0fae0bfc59847c9918e31f23b9c7a311061dca019c38100651e260908c7b09b2310a24ec49d0cdd048600887c90542015c43d850906e61e24232870302420c1659784d316710486463878911a21c641ce852104a22a544008e8923aa3ffc3ed87f70d0a06847f9867501a2035c9758413024218b432c8f69052e1c4c20a830513e1234662b84d318dd21ee00887c927961e2623292f710a6099c492801b0f111f2655c87a9925a31b42698c548f2f02ac00c415d985a1364603405780220a8405c805702ba29544638a7b06ea141c1ca863310aa475440186010f4651ac05993b510f629b20aec0b90542004402b88c502b91e26049926e82bb004405c82a100ae297c2328703118e512c3e488030f46220c5478ff528d6331ca3081330166180434294bd0869015e02b8a55072a14bca4e850906e60ed440187a3110651ac05985b9279a29ea02bcab902ba0e5402b87c90f511c0e36684988c57289c26a8a1e82bb2ae4471405794be1424760838b0e521a9435b870300361e5a008c62b18ee18ac0fe8011054202e453e839d183a05743c4838906e616041da84571006015c62047898a1214841b983b51d124fd4400880308aa115c0998fff0f463fcc0c981510166061c04f82fb105231020aec39d07161ab499c93690c020dcc9fa83b502662cf4401825102b91c267ff84c98992061a315c0b9054200443848c2b0c5623144688c8f03aa31aa17fc0b305fd1c2600882a101721e2449d85210c5623142848117122a0e5426983730e12315a48ac9151297115c2c0493b918a29d442fc4d314d518ae297862b03791f26283850514e51e5e4c98ffb14551e264b48853279518ae76084670d5a146c1a280e501c2206427c801905e6013c21941ff9102222c7ff8777033e1f248de411788ba1dea008c011022e31cc26c8c3c822f0a844b4862b002230741ce852101f6045c1b983b51002200c7ff87a30fae06847f980d501ae14249fa946b023a00c40ff813f0f261e5c3af87890382258447580be83ff13540ea8c78822f0a844b4862b002230741ce852101f614241b9858127ea0ed422b880110063ffc3d187d703423fcca3580d501ae) (ReplayFast.packedGroup 6 0x61c0a88117072e3fcc7ff933f033b3ffc400915d023b2d243de8b18822f003c0db802103d2047423a85210296142429a814d022e0dfc1f086850e5622047ff819f03030e6c5ec414d9646136458e411d8a4221144238fff11063fcc0cf839b17a62f5c41c8b12801f14bc0068021001e494c0de8083a67607940a586b3084e05341c183a104e60af415d811c801f00342979259001a14bc0de850903fe0e841c18181055a151c1eb82cd001e1484010814b0a6a133c22a819d0f42220404180af06fe1a14396931f05e2109c30081e5057a06fc335823d055106767ff819d23262fe21ebc2cd001e06042908845108e3ffc3d1888307ae151c8c9819d0816133c5ea440b8302102c0c0802107061edc05786851e5248444e643d7908e1e8c166818107ae102e28387b687af008423a884711061e8c0c0814b0f6e0bfe27680ae859b060415685470563133c2668b2c855b2ae4010419d85720e9410182df19460c5c6e6801902a209748f8819c8557133c5a4422f8a6a133c5a2845d134d07fe0c0800d0a5e1d4c35b81bc83030084006852f0302069e1f581bc8303008435c814b001e05346cc931f084e0d5c15e82bb03ca047209fcbf50ae2273208ec307039e0ab206dca1b14ba262452c920912b5016e15c8d948043008402d8b39098e2cf202dc18100b6008459c84d30aed016e0108b3909aa2d2a010c05b004214240c0838b01b61ab43a1813f0e761c5c2d885e50caa23bc9d940db801a036ca4e8ec1023a13ec7fc898d0c3a146c23782ab01c622fa08ec38b0e360d9c8da86a505724eec71d8ca3074a05bc0bd89a10831036e06d8a5e80b70034010850903020df40d3811d03fe13ec117857707161ab49b486110a86219408e84fb1ff24fd409985fb084e0d5c15e801f00b61c4c93f8653056203a44c9422f89a629bc2c184571d1107fe0d380210302003499b8a5e834f00340108509030214bc0d383ad293a112c28d875b059a184411786e10b9e20243ff857508ae29d426a8a66834f00840068a89001a142452f81b70d92264c3d1845d03fd00860108181118e1ea209fc38b0e861ab439e84f10e761c3c66d88dc81b70e2c461402187ae060414782c701b602f4356828f004104761c5871b06ce1bf2010c6d10a120e5c1b88521278e4fd44008803027604dc2458fff0f463fcc0d0802100c235d42ce40db87ae0a3c16381a7017b1b4428483970a424f1c9fa880110063ffc3d18ff30342008402e811d017a02dc09f80db0f161e4a0d3c3d705fe0a3c2c0845709aa069a1ebc18108160f5c2469337181d12362908571091a4cdc4e843d798d614842b883d713dd12360db8c148817060420584d309c215a424681b7180515a62908343266e2dea270c1810816134c29085710ad213822bbd2f70d5a0e2c432854326d2184400f88c912f515a60db8c0889c34cdc4e7448da66e2752205c4d5191a14842b8922b07af06dc5fe41ef874a07ba0d3c6d1072e142429093c727ea2004401813b026e3ffc3d18ff3034200844a080608303069c1eb840b034e06044588b388303069c2468181034e26aa246c1b7164d102e5a681a7834e003453a800d10be069e0d387a9081631bc0d387a90816134c62b440b8a421424205848d072e4cfc7ff8ff303420df41638959287e198a246c5771829102e26981d528da15dc60441a78a420604284828f034e102c2468c1312aa0e5ca36880110064fd47ff87a31fe60684010811d0ac51236290828f09a6301c1cb946d1002200c9fa8fff0f4604ec09b8ff3034200844a280608817102c63588051829102e26988f1100a30220d3c181036e1cda0c0c7a9030214240d3840b169a14845a3845d0a6a211c3d18883237a40342458b3888171b442bb8b26834f06040d38577042314841a1845d11e1069e290834308b21b446044181801a28ac0068a8f0a12482c3d5888d0422069c2bb800d22720604189c4d314c9069e07d81a685ab13ec1da42338dba2482108c00d062507be10194b4801f003c0f787a902964fb435c948705e507be00787a9029607bc108840b0a8e0b541c1823327bd102e48882118f52052c007848d09c2069c1c18211254e4f7c34283630816133c95e890d288e2fda270c48d0f52052c00692a70d0a138426c88a289c34af4545448d8f52052c007848d034e0e0c10892a727be1a141b084e104ce151a270c4cf16922c5c3f7900c891b003451384d9143908461c18211001d102e109854687af0034515432191a6211a108c2b927cd07be1d681a680f31a14953401382b21122007c52f001a003c0f7871b10e20d9c0bf83d700260c8403c85ef1e8101e641a8079042213042129379281a13bc15e86f48643003c0a59496801f14bc006887103de004c1eb81bd0642061c00781e90f510c861d0871b0572328c8da8e3b06424eec3528f41134219ea1ebc1ef0a5e0034438840a802707bc38d852f001a21c4009814b06ce525c29781bd074205fc0a3814107ae14a436183f30c89004e006850903de004c0c384e10ad207a42be8151091a2bb422e899a891b1234560457d941e135450945698a5e0034438800e89c3061c203816f1595102e46181bc83df069c1d0852f001a21c4009856880f320d42df8816801f003c0f78357057601e21b3c2b91946078c40c4079801e05f40f7945900f2))))) (q (q (q (ReplayFast.packedGroup 6 0x57c16280f71382244c2b88b1081ef06c409f838f0eb2228407b83a9031214b4123803506d609741aa811d0d5e0c1c22993d902a5056e76b84ab1f01053677484ab1fb504fe0c4852d048e1c6c3559093023a225c0a68b55069a0d6435a8e870aba04fc30884290942007c842818502260fd44cb83d300fd053638d852d03121aac08e889702ca05fc1aa84a1027e0d448428423117a114209fce8708421572096c1890a5a091c0d883a901ee22849a5815f058a04fc3ac838f029a1abc096830707ba114c9ec919b02a70f9c38a414d894232bc38b84b507b6177420c413fa696228407b852d0a2e062438d86ab023a12841aa83db1a22108c1ea412da3f60ea40c481a302ca057c0c18355225e09744b78e4f07a21774126411d82920f7425040e387a21c5a06fc3231121020e1b78847109a1e8c3bc833f116a0cc448e400f801e020c0d88c148107142400780df01062ce47fd8b7881bf003c041850916723fe41c992ad17cd020e00781af13dd003e0d7800f001a01e43d38791098e020c06f86390362029c4ed8b2701a202ec25c810681bf003403c84c7123250a41bc87a10c7214ac0d88b6313b62c9c6188bd904a20c9c15a8399185e1fdc275857100ae30aa041d2f3098e18e2007c1af001e0eb405c92d70f46131c0fe852b1006251ca14813d06e6183c05380d1010622d45808b8f1206087c5c480571719020e12d93f4801f06bc1d684c7001d01e696b89c11b062c4202bc7430595003e97981fc801b0b1c00680110172003c010c4cd14d5003e28480df001e0b1c0068011098e13341448057162a01e40108c0880f30b1c0068011099a015c62b4021952a409c194400f81be0b1c007800d00220a2403c84c7036e0e0c15c8273004101e606f800f058e00340088289098e01e448281b7004300844f74079858e003400884c70706037c02b800f051201e499d827303a20acc0db8251073a020c38c837f0fa61fdc3d787d523264afc47589c6810700845034079870631bc0108191036e27a202bc0df06fa0b1c00680110512003c02b825100f21ab41ce851f01064cec92993ed02a607443008151033e1ebc3eb827081070df4128839d0a922a549fa880302661f5c179851b0105037e163800d11aa004203cc2c7001a25a402bd337001f003c163800d002202e403c400f8a120b1c006801101be003c144839d094a038c472871906fe232c54a8801038e015a06fc1b7058e003400880df0511045e3d692be81bf133c26682b100422782007c2c7001a0a240078011080e037c26784cd01c622ec54a88011ffe464c5f040e3858e0034158801081bf06dc163800f080e0034144839d0022147c26784cd11f6067c3d78fff0f462114284800f0cc20b1c00680110a3e08bc90889e081b704fc58d408383a208d2010c973257d003e163800d00221294a4b400d8042047492986b3001a2314007815301be038c08b400f801a14bc92c800d0a5e047445b852f001a008408e812d24a6003c04180da825b494c0a5840703d2069c2fd815301c6526208ec00f001a0ab408e807914f104762678a7c80f3133c2668a66801f0084007807924a6038c0a980df0d6600344628117825a05f2071c14b0d66109c071820523460a9c1ab827280f301e40a6800f00420e5c9e38199100220fc3c64079823a0534010811700f2003c0db80210a5e16e208bc11d029a0dcc2848397001e045c290802109060b1c04f815d0e6a07fc0c0872b0e022d2a08ec14d001e0084760815b023a066628483970a424f1c400880310123ffc3d187ff034251ac29a80d10166115408d8099012a173400c415b83de056a08ec117001e0b1c010814d0a4211d40f4811d1fe605440a98509090606742dd4153813e48b208ec5090f5e3ffc400858b02390536010800f036e05340a9815b1195053600781b7029a232a0c0c88111163ffc3bb82ba82a7003c0db81531195057606f809f0e360e2c41e93ed1b32195c32f86170dce0d5c0cc856a82a71424010800f036e027c06f8521029611d40f4818702a205740c0819f0b161eba08bc021058e045c15e82cd02a6101c03c8483051e02f203cc50906e60e5c29082c70296120c953868503fe1cac03c82ff110107fe1558b3a833b14241b983970a422114423884d1ffe1e8c3bc8ff303420e6ca468b49066a2a6a0a9c2cd058e0084241828f017a0b341638021001e07fc1b98397022e03ec2908483051e14240a9819d1fe6068403c839b872e148411e866311ce23d20ffc021001e06dc29781fe859b003c0db88cb057b045c1638021001e03ec14781e902b6053416682bc8653141c1cb8521267e0bfe11e881c80f3052c3d5888d00f25182166c48301790af61b983970a1206747f981530a420e5c241881502f7200440187a30479054e2908397033a06847f98509163223e454d832902a618dc4a993f482b73b040a582b9194605bc490817b254e061c36f86bb022a026408883fd02b50536010800f036e07a428484750296120c0a6815d06fe0bfc440888b0eee0b1c0db85090a423ffc0c082bb833e08f67ff87190342071c33141178042003c0db814b0a5e027c08b823d01be232c15d8397278e1c2440042bb872e067426440df8572080c16f8ca31b9a006406f825d1a8508f60db81ff8eb620f208bc00f013e00840a581e903de) (ReplayFast.packedGroup 6 0xa445b740db8a4215c462840af81b6279402ec00f01b604b402e8721001e142406d8521017a00ec0878751004e1a14057888b0ffe14d426684550a8e054c2f2885112ca1c520a9c03b00ba1c8406d800f017a00340878751099a151c290897927c2128c4e0899b12362732087c521074625e4500405d801e14844bc80db140e043c02e800f01b604b626c852112f2281202ec00f0a4225e405e803b07d6003c284852101b627fc34b83210a69003e0078a6b01b604b401d914700b904b605e84cd1572151a02ec0db001e29ac544815300ba04b490883a3132101763d5888d00b9054e01d800f017a29ac1f584d9151904b627286c8817b02f41824079807606dc05e81530a4226ac282800d168e01e422e8276817b02f4096803b001a05740b0914724221eac4468bb918da40ac63740bd825a036c01d800f001a05f44ee80bd0a4205dc90883430f4211647ff886918de1d44666860105222d9205ec509147e48443d188470b0614d422c80bc82fb00ec8a38161825a0574007816102ef14842b88c6a82c329bc2c1857082bb04b406d89ee825b134c0068c170076003c06d914709a627941088a6a821f451c01d40db836e00ea05ecbe914d1018624289331245017654483e3151d00ee007812b0076036c03080d101d205dc290805d157202f40b081a10f5e043c3b98c1a80bb003455f81df17f900ee06d8c2b00ba036c03080d102ee148401d812d164a267c22e815c825b240c096403b82ee018406d850901a203a40b0803b181105de00780db14bd059651e8a532852297202ec0db1856036c593806101a2240c02e80db13b602f638d821301ca03842338113082611e405e88ca80bb036c59380db00c20344481805d13b505861ce8b6282bb153c59340db801e14bc0de837300c20344a2780da8293058427440db80c203a4007800d1492052401a821302ed0186007852f037a0574030805d02ca05f401a8ab901b6060409484d918f5060626684cf18a9036e55c91650302133463e80db1679060659780db18ad05f655c8b6f099a2dfa0bbc02114f90596030846f05c218fc4678ad682bf33440bb90c080c301840aec05d10a64a0a09dc2132505043e2668c08817b1aac1f0406180ba018405e827918ed02f62668c5080c3043c030894b165d018602e810f0a1251b440187a328d602cc4008fff0fae0e5c9fa858108ae11544028373001a018401a80bd0253084c62140bd9fe6133c8c984ad04a2145c5d88c5517c6315c11a86ab05ea0b4416b8fc680c30dcc2848517072e148424180fb017a51b49fa8801100604e409a8fff0f461f5c7f981a128d601840e281c10469043e02e800f001a043c09d8a43144a0a0451b836f0a120ed49fa8803026604a45438719109e4752094c12914ee23fc53284d9150904ee00785170276057450c8a292896200c50e8275099a28820aec509055e46a4547413b801e0d1453e800f0041043e02e800f021e00d4094821314ed04a62668a64821f0174007813b0252214c010810e8277003c515412986e614248d493f502662a3c38d81290426399c744845714c6133c53341298a2e1c6c35588ff07c2128473384f709fe0f6c744845507a9037e09483c480bb017460a805d09a6302202ec15302ba01740b2800d160e134c582405d80ba057c1b983970a4203ec09d8b79152a2004401858127ea3ffc0c78ff3034202cc05b80d7026a04e432389590ede00249f1883105ee31bc22f80df099a44a209dc397001a1ea42478c6f01be2f9c436887315ba04de19793c281bf0dcc15a80de80bb00345dc8647072e148407d84d302fa2a5412888010b024fd422f8fff0fb604dc09d882d10563fcc0d0886300ba03543b181c30aa21534318829682fb13541cb82a1001a2f342478895179d004e191801282cb057c59c415d82a605740af8c6b02a60e5c006858127ea115c548415f872e175a0aec00d17720e5c00684d315224fd20a9c00f14ea003c42f4149855e4fd409e8a74827f0e542eb4129a39617942bf4101829e062c0944083895a3b5a007c083035e003c0c482670c7103de28b81890a5605a423a84bd21f22b8c38f9124810703dc09f808308b22cba041c1b10a12147c29a884d0ef204fc006810116220de404184a5164e2d2c3de895f116a07ec58d8a9d16020e440b39323040647bc298867f0dc618f415441018a12147c07b8535108e220c3d18845027e003c28b80830c8e00348b28101012202d45a68719198e1cac13f857b08e21fec2fa8607083a216a09fc1b1010603dc0a4813f08b2003c267815322ca31520a9cc0924221e9c3ec80bb0a120ddc7fc82b7068e09bc16882d301e2315a0a4c90f01ed04fe97e80b881ef06bc23940db952a1dcc40140838a3e03dc0d8813f029214240d780db255a02e40418b89125630aa041c50908ba15c429a8083164d05260d78910827f06c407b851f094a06bc007852f027e1d6406d800f094a059c1d39355255a13a412480f301723dcc0a487031dba061c75986db0956010416883f71e0904b64ec83a3139d03de28f81af036203dc488812d099e309c2b88b22825b142428f83931ff223f42678b4481ef03dc0d781b1001e0be4252800d0a5e04fc09684cd0a5e1d646bf851f07de302437c8b2e81ef06240d7852d001e091c17c851f094a003429780b91142)) (q (ReplayFast.packedGroup 6 0x270405a8bc880bb02e428f80af001e00ec12b801b0a12017400889c117922f3c22e83eb0a6a21147ff81b11492464c5cb902d25521a8c03440af8076017400880af179d02d65d186d111fa29241c992ad172d01760088bb9098e02e2008c0330a1202e4266851f0076004c0078011020601741c290370d26211c29a845d18a1017608180110172133428f800f0076302436880b514d641bc6284011817213340088c568027060405c4011806600441c3800f0742506c05c84cf0a3e004401d9147070e003c6468a050a12117429a88470f4615bc059889a802300cc05c8011099e131c00984c7099e147c0088509001e00ec0c884c3037e04bc094805d0a321aac9a5849e80bb147c46f805d182a31ac1c98538832314245468bf9185e28141c9853907da3232009c509001e064401d84c3285a237c0098c148023070400884c70342003c01d92ad037f50b453a41a1899e004400792ad15190046007803b0172131c0d086d1002227ba0d0c00f002230520c8cc2f0da22812008c38d0a3240b405786b50d4606fc0084069874a0c648b1917a80bb131c5f34013872e147c1b7853900262fd2008c61f077e095c8bd931a801f003c02e80110a5a0624034803a801f02e40078998817300cc0e0405d801e2e2400780110a1214b405c8189007600cc24c801b1366147c22e8535108e1e8c2b780b300ba2e3c05a892e804310c41ee8020815f14bc485406988ca18840c88ad32702008601a80ae801f00440d88033007612640078011017200840d080690066040a0d0c0330076006c9414021802202e401d8033093200840e284cd18ae0eb4008852f034107161b783950932147c00d82c70a12237c45a853910061e8c03c9497115a275a010c011004206c401d80110a5e30c40d0d3b7205a24041464021a79606c4008c03300761264010803b09321fe4081803b0932068400881c510d213343d7877318ad068601d8011038a1264369866912221b4445d401183a2068400881d50a121dec22c8c3a83ab131c0e0401183a200444ee41d1838a14bc0e5d147037907160e081c50041004646f8010838b071408185211712072c24c85711601072e0e287f881f3063407c41c5820607142848a2d0ef501e66358079098e12620e2c843020711cc0e040ff8712078c1b382b91c76328c0f340b58a0e1174494853480d3147c1bd85070e320e543198ac91002200c404885523aa3a3c3d1868f0d0e4fd40c981c7027204d416780b5020603fc3e982530c0e216c20e85530ebe1fec1f281f9094e01a20e1c257070a414c55d8a5a8383126401d41a78b6a0c720d1c0b30455067e9b5871483333354232843105ce10ca0bbc6cb140905961288594827f0dbc9eb405f8222017a09dc0e9119d04c61a78e6281df4dcc122834103e6002c83940df8bbe19c2019c1b7033e00ec297803304ae04ec07480df026100ce019803b02761c14077413b806600d409d40ef982a05dc55f4033833e00ec297803301d2037c0d380cb0e0a119c08d8759013e02640cc84b5201603bc31384348067069c01d8705027e0e5c1b98521001e03ec0e080330e32068c01985210a120a840b294290a6a115c5b24033872e252c9fa8c3918ba04f40198bae8383069c01d8a9311e1069e01d8a930e0a04fc1cb8509288618044298581034e115c42a8c56834f0e5c2848855189e133463a41a3904218cc2ce880283430a845bc9429171d059642387a31fea0a840b2813d16ed03be1e580ef0d89059642387a31fea21147ff8ff311060e5c1b985210a12068c806848b047904fe01d819f027e037c07482570a5e0594098c0cb0e0a119c3ac811b0332027c04a80990306061425a895d20163bcc219828309e204c20b2c03b033e04fc06f80e90a5e032c38284670a2e046c3ac8d63013e025404c84b512ba1a7c0a486be81bf03a412b846b23e618fc06f413f807606bc382813f0342294c0bb8164834300ec0d7813f01962aec1338a51099a29520bbc4c7002104fe01d81c102ee1c140d781a70a3e00440d08a3914e604fc52341a7834e070c46c81c50c66115c0ea8a60838b0c4c53741c3854250a451841c18076032c55d8705035e1424a218267152618040e0851f14f6252442a41c18a12069c969888b111a1ffc3bc85350c6624f451b41a7947229a4543845711b1068628f8011034250a42c141a386f2211c405884c834306bc524419f836e00ec0d181af0342067c297875b181231545358397034e027c1b487b906562f8a0d3cc5118aa17bc8ee8ad4834706dc0d0803518122dbc62a839527ea133c0088c4304262a420d0c1b7033e13646178c8d08ae16040d78a8c833f2a4c01d40df874a168c8e581dd01bd067606088608333072c12b8389019606642c89023060e1a8425a419981d2095c06584672046477a0c8c465090905f61af82e4815f14b4057417788de1b320b0c89910e500ce252803282bb039440d41538a424dd2097c1890c3504b61508b4e801f09940074011858e0042094c12f0d01043e0628258818303043f140db8086402c24880710336424a05ec1890889015e2948056815f062444b405d8e3619e201dc03b001e2cba01dc4cd006a02f400782131679003e05e805d001e00d462a84cf0251003e02e800f007602f41f58c57015e484466687a10c023ffc43480db0ea2) (q (ReplayFast.packedGroup 6 0x9c20dfd2db04b906760f18147028a0cc40874147800e07420a1c1e5078d04ae049855681d316242c7867081cb0ba41258f410419032e23a830c81830af4196828880cb17bc0328fa2802300443738fae805f079c09581be801b030400680990d0600bc16180cb02c606148f340cb8182003401780cb1526026404f80e50ab207c407480950ac2119c1fb814681d31a0c04a809f0ac215642f5809909de44d473e8149102e0146058821e805f032c233802f14164a7c028402f81820034341809f01320394065855503e203a489a8e7d028611e4017834f273903a60068099012a119c06084f101d2067487b811123b50676233800d09de051e088844c81d30fc426285b72735003607280cb08ce032408d81b701d202a4294800d00a206740a3405181962aec2338833141601420cec4670aaa249436c83f10d8a01449cd82d90e25051e54980c90eba214c019405181960d1421a400d81ca032c0db80a90a522a4c55d80c9048e00343ae8032801b039423380cb036e046c07480a90e3a2aec23d91230a06158429481af03c6003454980c101921b5425d8a23088e05bc0b18051123e0b8c30090a11e820d2a072c0cb08ce051c1c4835101ca013c9cf40e5836e0304065819d01ca03a4233814707122aec3c1801905da06bc823944302920eac13d43518182032c0ce80e908ce0d440db8a93035e078c00680c9086a10cc30085030eb23dfc7058f9910aa10340f343518182032c088819d88ce046c0c186831d8251943c684f121821f1489a41478182051c0a08683033a046a1a5c85504550d1e04a86831d8243da1a2d04725010d0e04a809f042d0d0647691bc867305bc5708233269e1f7219ac0431cf900360068a34865f003440940c9801a0322093c00d024d0b6e00682da865300343394321801a138a189c00d0ba501960068064820b0034082430f801a0fea182c00d28790bfe006919685ef00348b342f5801a38d2173c00d14990b9600692b285c300345c242d7801a25c2167c00d19090b3600689d28597003426f42c5801a2e4a15ec00d17a10aee0068bec856f00345f842b3801a279a158c00d18190ab60068b728557003463142a7801a3192150c00d18cd0a660068c70852f00345204291801a295a145c00d18450a260068c20850300345844279801a26e213bc00d176509d60068b9c84e700345e04271801a2f0a137c00d168109760068b2084b700345994259801a2cfa129c00d156908f60068a96846b00345084231801a2af2117c00d158508ae0068ae8843f00345754211801a2b62106c00d15990816006846083ff00344fb41fb801a27e20fcc00d16b907d60068b8283e7003463f41ef801a2a020f3c00d1891078e0068c2483bf003464141d5801a32220e8c00d13f507160068b428383003462541bf801a2ea20d0c4250c764e6a0cad3ab032906660268942832f00340dc8c22832314543a2854082f71c7438f801e8273065c9d89352826f06d41a54135801a32245f88bc50792319a06bc00d170d02fe1879046815300340138c24814b143c1ba8719291a18dc9fb83391002200c343868f0c061f6c0e387a3237a04d409c82cf0fee029405f87870ebe1f3c2a980d70c5e0a62013c00d03720324644800d03722f140dc8027035e02a409b81608153003432380c90eb20034a1e850f235205ec0748b4327e202a20bdc00d287a143c8d480fb02c2054c4b88821170d05860068a82826f00340fa8c70804f00340dc8027019219ca095c00d285230d2013c00d037203240958027190205ec00680c917862ba444c8161026e2d02013c00d037206bca1e812b019206443ac850f188a515c0134191835e00340dc943d06ea06063b992fe82f7472c28b8a93033104ae09581b9028b0034643412f801a293432e412b837206bc00680c9021e0034a1e865d1911043e0068bc482070e5c2878373291a05ec22440eb81d628fc3448a4681d71a2c11840b9817235cc7de86fb1fdd02e634286f31ae61c047df40b5801a30842f48c0c815f00345848b410ba22cca03cc00d18422e743468c0c80d30034360873880bb3da47b1840f001a3da47b18ea9101a12248254051a0ce113c839403b91822a2a019c00d10b900ae28591a880370e9410691371945004e2938500800f00340034011801a1a6a007c09704121252006c00f00220034009906f002202e428f800d0066006c007802b0a5e017439085070eb201a41ba80af00760e4c56484cf00f20514646403b80ba14bc008800d001e00ac3908759015e141c12b80330036004c1d4803b0172147c1c4805117e902be008800d0066006c05c84c7099e27bc0a28a0480d301742838011001a003c12b803300260ea405c851f00560e244ed8c2b08ba17cc29a8601108e2d9c3d18d0501660a2c00192cb01d6043c1aa88a080bb02e428f80330a1201741b980af072601a4008800d001e00ac29783c2815f0044006800f04ae00cc00d8013075200ec015852f07862fea034ca071592323a02ec011001a003c015852f078630c201dc3890dd646e40b38795134a4ae2009c01100660034007802b02550046019801100ba003c01d83850d26004a008c05d001e00ec00889c117461b448378a4880bb02e428f8069001e00ec1c2805d0a0e00444e08bc900a340dc22e805080d302e428f8011001e) (ReplayFast.packedGroup 6 0x99c3d78153102101ce07c8073053a01d4385830280ff011c0908207021e0de40d180d7036205840db81d107760e140fa817d029208540ea850f00fe03e40b5820920a20a7418b831d000616c4160870b04261b8a07cd38701f21804133872d022e126a03fc07f12b908560be8047036e0eec38d894f0426051424d84d1038105f61c28047024207d410381a3036205840db818f021e0eec19482a10e36253c816813d028a159c265817d053239742948707029d081e28d8517065107d6a0c823705c6508c11d86290c4e18541af820b0e160ca43da801e80ff05ac04b820920a20c7418b824b00fe000c33f83610e1616c489286e28347095c0d18d4305be080c17181ce834706dc0d8819f03461da40a241a3836204840b0838506520adc0ea90370f5e464c14c81a30c12084a0d1c643040e14ea090c1b7028d011e13c810501f6011c1c28e3f0362067c0fa869301ad01be0d18d04808f0e1471f82b701f606c41c28e3f033e0514003830900de043c1ac8357070a38fc14786470396143c1c08007036217940b08121053251248c982a10f5e011c38b888321ae1a14397927f0c024c1a037c21f070a38fc1478007050e08549258ed100dd0a1e0fb8f4883eb25440fa4279836e0742023c7150f6a17940234249833e074412481b1000e0b143778313057a191c17b865d0395092637781d1000e09241898647039609e4345810e84f31bbc12481d10626191c0e5819d0a1e227c0f142498362067e0b0819f056d078623a821315b60f820cfc1d1000e043c185832705322ae415041218bca435c38a81e1033d037e06f84650241064e3a485368077064c01d8a33072e31b496b87a310064b5201dc03b032706ec16d403b85b6064c0d9803a83272f2c5db850b14660dd416d8397076a215440186010f4622ac0c9422186f20dcc13a41cb83aa07ec0ef81cb01f62404296801d27c652dc9df920d002a43da108c0d702f207120e5c1fb01f6077c0e581d483ff1e8c42041e183c22bea0fdc1d503f303240e8418f83a2034c06b417986de063a0a1c17902860bba0c7c0bb031d07ce00e81bc8357001c12941a984b218140f941739f36192c7ce41718a2a0322009c513002505a61c9894706460ad431b880109ce1fda09fc01d03f903de2ed83de81e714fc9cd40ed83c60e5406b40b58e420b6c07840858c322c7c04940798e320752017c12d25ae0ab200ec1b301e601e40c281b1003a06bc04282cd062602f4079802f02d214ac07680b4810b0214079c0bd021e03cc7558391017a06c400e81af033a4bcc0c4814501ee197443781d481e73aac1ae93550362007405e852b03121ba402b407982d201e40c3408580f24bcc04280d681974b5c1554085872a0dcc05e81b1003a06bc0ce802f02d214ac0c483b310061e8c44180cb03fe09e481592d70109032e1ca83730766200c3d1831301da119406580b30c6e3414281850d0862187415340cb872a0dcc1d9880301964f8c0f240eda1f246540d584a121a610fc22387570ccd032e9f18465086a18840574079835203cc07681b1003a02f408980790196015a03cc1b1003a02f40d7819d01da03cc08980d125e605a406581f904ea01e415883e925ae1e843ed829481ef0dcc06b810f0f660a82065c13301da03cc08992f301ae4abc15040bd835e051a042c1fb11ee0aca02bc275057a0ac41938288805f06c400e81af036606740b48725005e3aac1ab834d06ba084c8059047061a0bbc02b402f836200740d781b3033a05a4392852b01da0734760847d02e61d940118447005e032c02b871b0691015e3ab8068805f05a439281cd08fa008c1f88173003a061417e8e430dc9007697981b1031206cc1088007005e049c38d805710de0074042830f027e3ce405e91ab1e0202c411081a51bf102f60d881af003a015c0d98211000e06240b4802f024e21bc187871b020a14ac25280f7017a04040c3805d0e160a1a07bc51b024d02f60d8802f003a06cc108818902d2260c093871b0a56140423d800b014e1efc82a925f26c1029e31185d4803b05a402b92f3003a002c04e8bbd030e012c121401d82d208440d881b3005e049c0c4886f25e6001c02b871b0a56146c38380a72246041405e81010492061c1a68359003a025c00c8acf210a03dc21487410e1a2a9a07bc15f291d029e392830d069a092202bc211036206cc01781270e3605a4979852b03120e9c05386dd0fba039c07680f3087e288c0b8809d030e01144c3402f83660844003816925e6015c1d380a70dba1a743ee859b01ce03b4079843f0e8617940b8802f0e4a0274031405781ee015a129c275056250a414540578366084400381b100ae04d40f14231835e0742108c1af0366074209fc22f0462094c10892d7204e04fa1a4c1890a3644948aa4345868a105c20a83ff1c390d163a6841b080a3f62196d0470bee0c3218dc1b900190c368d8900b26d104e609c871682e305c49958018858709640e98272849f093c1a485fe850b0e1c9b4427b88c6144c4988cea84bb005487b860a81f3062407c40eb81d600ea106c00513420d941a980010c020a142a541f1927e078a0f3c6d7077105f6314839f070a4e1c039820920a20a740be831703c21f7a0bec629205a208c18d831d06be05f41018209046e4e1c4ae41e58f460dcc05d9173031e)))) (q (q (ReplayFast.packedGroup 6 0x21e043829d04710246287837104ca0e5ca418855100618043d18091016609b421a8aa100510806191830b063105360a684ad09523b8a0fbc06b0329075e0e78013040e15e20dfc42f0cbe018a0bec03d25d105ee71482cd1c3d03f614484cb056101063a5804081b30514087868b03a9028e125824d10fe05f2047c62102f501b60df828880cf0414193405580aa0bac1208dfa80ab37fc0058f76805b382c1758f988053011c6f780290dde0ad417582d100163c247838f051e0616cc17290e08053011c6f78029056a3c22014c0471bde00a478883211e0a0bac0058f071e06108c21f8e3d1cca03f4211842119d60c9a014cf01008e37bc014821d044a3bc4168800b1e0a3c0c914911a8053019c75f806d008e37bc17582d1001600b47838f051e06196c211843f22363c3471e8e65245200a405180fd00aa3bc43bf829301b101b60238243008e37bc0eb8d2505d60b440058f071e0a3c0c20f912510fd019e0238def00ce002c781406780ce3c240238def03ae349417582d11e0e3c1421f807b087610f466c84b310f9019e02382b51bdd011e0238f0505863c1c2328f01008e3c141668f0905823c0c2c48f130aca3c441618f07008616a477885ad00ce0c040fb90d904020874047806d0f3a39920fbc0471e0a0b3478482c11e06162478985651e2212a41618f07008616a477885ad03ed011e1958f0708c60cac783843d00e2075c692804707ee10fc1968f090f0a3c0c97585fd1e26405c787848705410cb61958f07087a3c341858f0308423c2c324846503bd011e1958f07087a3c342d985bd0b823c247888ef10616060c37b8f031d7e108478585730c92011c780432b83ae349412082b31e061e14784432788ce0742192c1b70eb90b963328f1280b30c9402c423da75224d211ac337014d08be0648756845708f4115822f100a08d2060c2e5018208ba0e4c0310391030617280c0864b12ac2548eee86473de41608f8286330b347ba413d827a0c24139400b8822002a18bc5c900150c2e207800a810f021c005430989ae002a17ec45b00150bbe206800a85d7105c00542e989a2002a168c40500150b36201800a858b100400542c387fe002a160c3f900150ad620d800a85671054005429d8b96002a010c5170041011e2d0804682330e2c19640858a520212013c3ad004d017e08c805e852b04342d24197832e2762143c58906690a0e0b888e084ff0cf40e1427b809a39f42498ba484cf0e9418c425d8a1e09fa120c409001505f6823817c8477126c0fe91e30a8d08de08281d084671b544bf422784ca0f3c66f4215895612a476d40599fc63b9426084ad03fa01642a340bf8b6227d2027ced5095a3e2a001c003009e3a6c05f420788fe0c1a0b9cf91040e05ca104c4b3096e207a103cf910c9a193c7d241f780ce490a031c063001507d600585ef00c5074e0af830719a1070e064814682e305c428a8146838308cc3ee41a3801a07420bdc189003a14b42d340938c32024c0bd92ce818f031c049419f88864a6a0cac3450015063e0748e7c82fb1714005416b85d2002a094c00d028d045e3eb87a3032903fe00380ff00360a0407ac0f5043d03fe10f82c703a60ccc16882d300360b0c3a380f104dd03d60e9810e8017002c07a8c0881cb14943f6400b838206e40728b6f0382002c4748c56801727940728b6f0016070400e8a6b06e65214447880309ca1e8c3eb946b115618044f280e516de18a459783710176474207cc8051401039608b8c570e36002c1098c3b01ca279407f8397114a03e208bc0ff072e03e40e0850f1ff205aa07fc1c1036629aa07ccb2f01f207040058a6b01fe2ec4094838d290a4edc31488030a7e1e8c96b8c3b15a6045a094cbb1072e002c0e08c57182e19742d58c551006251c2cd8be281ff03e453583970382002c12b80351d8203fc5f1812918ae0cf40f48c5518760cac28693b70c52150c31b853f16ce39f49fc416b83722792094c76d03810486231827b086e09746c641178a2610c455c830c81f306cc0e040e583720702012c71117421c52005c1c1036603d46048c43038229ac29181b906e627942898035111e4014a428b6f01a2200c3d1852708c632542268d8d18ae190432190f70016009461d80e5128500962268071004a40b400a8d6319260f5207ac1bb03810396286946e81a713c49c4407f821e04f415040758e42191c3f881ca80e704a4358406fa08e0baa023c82f044e2162020c3871c7d006e00d81b100e60874090838500820e8412b816125520adc08781d5040e0c9481b8d551ab21ebc1b591930252448c14c404180360adc06b8073036e074409081b1003605840fb821d01a64b04192810e803701cc10e812100ea095c00d92a903a9006e09080750e420ca40a48041019a031400c80f50035010602381210e420ca403a810f00de0e7c12b8073043a0e1412081c30506010408e83dd041e420c93580e480df1d440a2902b11161ddc03740758362058403981b703a206c4090818f040e01d47429481043a0e1403f90ab00d63e4c4bb828280eb035c0908075021d01fe6fc8087038101d6039821d036e07440238333028a1d1c3ee81d5093643c499a4073843e048408783790346035c0d88161036e063c0e88047070a01fc0cf82b7028a1d1c19481d50a1e01cc7428cd721e2) (q (ReplayFast.packedGroup 6 0x5bc0948475114e04ac01a8187041a125c02a4129825204ae0db822e8253061c0de8147077a015480c8725061a0b6c7ca82eb1c0d012e022816f0b361b7482d81870096051c0a7872500a9012e0b786dd01ce0fcc4c18ae10b36011429481b701921d648e682170bca1c9c389900b00c5011600e852902de04ac2cd80e70dba416c119843f144601140db846b01921d62022c187026607440de814727d2053c392804b008a10e44b586010f6204a42998270825705bc09580350a52050c09f8ab9030e04d480c814700361b0423290fd0e6610e40228100828705bc09585290046465423e8187028e11940a781390e4a05aa09fc33707e204d41de84650ea6029c9b4412b88d604aa09cc5ef00ce049c0d385e6826b008409a413785d60b0c1208e1281d700dc783403b807603aa07bc0530cbe086c07b41358eae03240de41278bde019c81e41098212371415a8cb282130bac1598cb68207010c18640cf8192418c067823681fb029c14140f9837206148da82f3069a1a54a5a4039857200d407c806f0dc205bc92091b51c7606e429f83390d2a4ae418e835b256a064c80b8039224a080207cc0390a4a05bc0a58475093e465492080db104903b61cb88cc814b0dcc05280ed0f4a2702076c37303a206cc4c980ed13560e249478803290503b60e881b3132620145d38a00814b143c1ba81d107664fdc05288030d0a1a4444189c1251e06cc09c838913261d3c07c89aa814b07444f785110a1e0dd41d993f710061a1444185ab04ba27cc27b80ed04ca06cc4c981390a461d3c08180a5140103b60e889ab10922ed450040d7939a1c6c3de88030fca035c4e081e9061227ba06bc2dd042627ba043c2ff060a0a4203cc07904820c2c7c740799eee0acc7bc4021836206bc010819d03a20c4c0f18145028e0cfc40188070f9a01e40969223043e03d40434079835e078c07e8021028a051c08787bb062a0752010c1b100f2042403a802103e101e695681af028e08840e8810900ea01e407680d701760712076d2ad035e07440a3810900ea09bc14582e103ca12ba06bcd050f46200c3d387d90a1e03b408781e301ae07141d782c902c9042695680fd0f9606bc0e88127046e0a3428c810903c6051c11080ed076a200c096c211021d0426354838d0e82184c3128137036a4f3a07ec135025a0e9c07e81df035e07440b381b1028e0c4c956935501a208dc09f81090a5a1d6438d827d030e0bf408380b3014e10e439281008213020417e8108827f03b41108791100e0ed40f14135836203f40d7914d046d04b607e81af046e007424d81b103a20c4c0b385550abe1b6c09b85c1009d03f611880fb036200be0e8864703961c840d58647005e072c3908147026900be0de812d005e03f409f402f837a051c0e88221256204b4087819d01da0ebc40187a3005e4b5c0bc81531202096a096d2b1028e074403a81530a1a050c13a812d1ff600841404153854e0ac4156850f1ff6008412d4143a56203b40a3822125ae1e8c40183b503a201d40d5412f84ee360c14040578a1e050c02b812f14ea18d4155412f825e0f2415d414385ea09d4139827705ce5142095c0c90ea5014e029806709b9013e10a804e823f0dbc1bd828a81eb03d40e24117885a147206ac66b02e6077a033c0d50bc2045c231806680173dfc0058e0a81ab045c06a8f98822f045c29f811e825300a41698e0700163df208fc5850b121e6c08bc5850b0e17842f18753050a1d6a074c0e91c2a0b447e540e980160b0470d40d58b0a162422a85e101aa1e6c0ef40d588aa16242c285870bc2178c07480d5086a0c6c059811719a6115430281a90862145c12d86891efa0bbc04f8e06822f06e406ac2fd01aa0742074c2fd08aa16242c280e90f360742074c1b705fa11542c4858501aa074406481af032e07bc21a831b08620e5c059826f0a0623ca06ac4550b1216143cd40bd8e16065205bc53f00c5026e7388deb033e45d2048c0911fa60bac70c40918482002c712407f9db20acc76b40538cb217ba01cc513028e05bc01c86dd144500e603f8ec1007211ac1f9805322d6038434188192481014e03f83f3007211ac0b881b70eae014c0b78ec1088e024418e8c9709f20f12048c3f307e211ac76086df04c603a4095407f82de1e7a029c6ff007300e4029809f00cb119c0164053807205c415c84f509e6014c36e8759043220dc1c185450416050c1308a450536405c04d405382e20c9201cc17100720704192403983820192018c021017a075400481470a1e0c14163807906e60be416b81c502c20a6499f81531ffe47dc8c8815702aa00c406b8a9504a203548ea834110061fdc34281170cea0722018c46b0be20242004c147000e075405e8305058e01e41b980310fd24cfc0ef8009278900c601081c4801311ac0e3850f05f21e8c44191bd1a0a40343968133006202dc136826b0d0a05d401487f7066e047c33a87d10efa203c4158009007208140298f771cf6165c0708228804301fc05e81af03a2049c232862126aa0084194407f834604a411c8305024e07541b983b50682200c3b9807e84730c141b981ef052e50a40068a7503a2060409342258f760962103c295037d079e0ca800300c5037e04280de839f079c1018d430552073c18380dd062105ee0ca853f02f60b4470f82b51fbd) (ReplayFast.packedGroup 6 0x1c13c40118022078a00dc0070345004600883ad000e07e400281d10062009a008c3ad003a0012007c5290125001600381f9000a1d5c00780110036001c0e8809f08ce05747b982f51d8213e492484410071006e00381f9000a1d5c00d4011800e07e400287570022006e0608f728023003c00381f9000a1d5c00d8035000e074404f846b001204ec0ae821300ae3b0427c83c501c2127400c93ad1b99003e00381f9000a1d5c0084005800e074400681f9000a003c0ef8759005e027c10f83171ee63e8c6f58bdd0782017a01fc4670073382c7cc82c51f1900be007802d800e07e43ac806503a100860038326801f001c0e8846b001e008424a91cb0bca079a010c00f000e074423585c726b2008410f88d705d627b2010c00703a211ac006800f1cf20152007c00703a2027c04a8099000a00340549253001e24e404d82f3250e05043158818801f001c0e885c708d64d6400785550bb245d4028400f87ee426c72f810d112610ca002c00703a2003c010802d25d6044400381d10276003423583b102ba41cc435852903f2015473c802f006a177c10981171cfa001402680c70cda1c34179830f04a6089c057402f800e0744235810901aa10ac049402d8042001c0e8813b001a11ac1d8815d20e621ac294802d088e00bc02a811b006a045a017c447000e07440178e71007d00be760834709f2421417d8185156100b62358529277e4a4c07080df010a19640ca8099021a058c2b684bc8043001c0fc8759000e07442338f9900420b0c7c640219f3200b41598045013e491a00dc00703f5003e04380098462001e01081b1001e002400d800708ca00fc07d81ed0d8e37a473881eb22da2e62007c01b000e00240108039005e1d442f2804110a219bca0f800f0c760fdc07180a3013a063c100402f808e00bc00d800703aa036495e81c4808f03ec124814480831d442f2866f0ce218fc31d80ee80731194004402f80120104010401b8036008600380fb037a00bc13a803905120024323802103961a2c15e8221201a01b4443888b0c421f9c3bb91d323023412017c0fb00720674004802f0c8e41ec0e5833f10061e8c0479173044a0a0201cc1e300720c1401082f68073002403a81d5001201d4023811f0072078a023c1e3000e002403a827106ea002401cc0fb030200ba004c039028a041407d824900122ae4174849a807f03d40144009820a03ec004849b09960a8201cc039020a1d1c00d81df03aa44e40e2403983c604141d68759020a09a429681c3075a088401082f7076a200c3d188010fd61d6c0c4871b0a36140415b810f065e4b5c150828d285a091c23c811d038a04b40e681ad01760ea49a5815102d2128412783db060d00ce23e81da803b0024231816f003a4d8c004816f003a1c9484040259c4e0acc711401d801205bc01f80d3003a463c1f986dd27364d7c02981f6803b002401f80d3006605bc00e82b9004a011c57086dd24a204c401c806f030a02dc3868760808f002406981bb02de04e43aa80470716061401c4025803a05bc0128009007e11f400c80d308f613c40198b2b01ee011c0c280f90072402c09884b10401011e15c800901a600cc0b78195016e12c4098806e804b002400e86e1057200fc23e801901a600cc0dd80250a5205bc05081c1030e011c034806300a6097c07984b1026101a60cc9019208e02ac2cc8d8d27ba3c8a023c755023207d200ec009007e034c012816f003a1d143a48139008e0284025c04b056a0acc6ff404b9c020bac7c74047801200fc00e803308fa006402380ab1285011e00480d30e921d14019852902de4d7c22884b123de0c74098815f1c0a159c2cf401d807e13c401984fd0a520404012816f003a039c57086dd030e1d9c38980db00f1007601f847d00320024069847b0066009400e816f008e014c09c94a522d60f6407b939100a9011e01986c1007e13c427e8529020211f400c8009003a05bc4a180c50156503c30584b1008e02e401d40478d820be40c380471f3e3abc1168f6e807f05bc453804b007e063402ec18b0031012e6738008808b3e641208f7e807f002429e8035224500ce989816f001211d44538511271a052401a9125031a0064089803f030d00960dc800982de002401281f3012a027c0198185022a04440ba86831a2242141ac81d8806707cc1af82bf0d06030c8e14025836e006c1cf83ad008a0024040852902de129417c81d1028e061401986ef0b362b8436e925104fa260c34a8a230ee204c41b08363008e009445981df05fa012c38980890f62017421c80ff01660874085833b0f1e1fd43d18827025e4b5c165404b834a1d9c11f803d21423532019c009030a07440a3801b008a012c36082db1d5e04f4019404b828e00240c281e0808b032400e81bd0a361c6c10980c903a2070c004808102de4fa400d83870082040c71f813903be0bf410083f1008a4da4218843901663c6c01e810b154e3a6c3c791250f461f04065812e808b43f411a403384b64af415340098a5205bc02280090b36507c0738ae10dba416c1198983030e0fcc5118131097e1c4406784ff0b0e2e84a3481471032098431540099572011400e816f030e04cc0048237037a051c0208032801303240db804b00120a2415891bb0515012e05a806904a60b3c1988270808b012c022801d0a52))) (q (ReplayFast.packedGroup 6 0x3e0c18f887f03060c0c18e803a809f115403c404d810a27140044041807e011c028800503fa00cc7c782cd1f020c7c0c18f97095a01fa019c051008e0104027804d0065013e25290ef030600fc0ad404d80a211540238001050e16240218ab9207a005c0fe8183009d010600281fc80671154019803d800a43ba01dc9c905fa2fca014c87f010e0a940444023a90a2a2200bc5b30051005602881fc8003010400b8047004600ec0268057012221fc10e805103fa005401693e312fa358c03386010c1a188432f8001006a092c122827b079a1f1406d82c7090602e401e805502ee02746668b4a80ab02e40c180551eb63efc7f781231dd901561598feb1f723ba47ab87c31d71013600a802d12fa022432b8066807b0ae40a582f103061b3a011c03b007a014402f803d0046065201ec051012221fc88d805d1e8201440fe82e915dd008e01190bc80770054004401b80f6336200ac04d00a2005400d809b00d601ba00dc0510122005402a801b005a10bc11d8045009a00f400b900b1cfa411c2ac85550dc6060c0c2805905e602e4047803a80ab013401e801500a20154a52807280ab013400b809100e201540c2806080e30054028842f00e501560268183002a01440488055009e08ea037c20d00ae1e62030c0a315c901360488015032a005c0338053013d005e0268066802b024401680150102005a00ac02d00a2005487b80a100ce081c0364017808a0144048802d0c4203140668057012600d400b818b003201c403b810900a6114200bc06f00ae005c0309092812302440208ab9000a00b4007897d00820124a52804a80c70014031409180820242021c047014e00b40408042814f01c40028cd903361f1418f871300ae00d4151404380a2010c002804503fa02a402b8087012a03445448c8f014e30aa054c04500a20bf402b8087012a03444c98a0713b6029e1cb91f91ffe01d2021c183000a01440fe814d008616dc044404380a207f4021814c814711dc33b83e0808700b4028804300ae021c044809500d608349748035008a140433e86ed0146282c86540a380d600b421b80a1018a22a47c9409f80ae1c8c044409d8f02324204bd4a500920192042c02d007e10c200bc0650026012473e85590aaa005c2404073806a01a4022803d005a021c218806b1f26161410680a280d304dc07440238b5e0222002c02300a2001402e805f80864ba4043405d808639b200dc05d0566006a02ec05d058609047e6405d80d23f42002c005004700fc0484005807e025c04e8183001e017401180050ada0064055808680bb00b402f8031006a025c0cd878500e6007404e8185008a011c55c805d01b6411c25882f30e2602e43aa810306da30bc16a88030f4624da039c01d012e02740c28045008e017c04f808500822ae40078035012239f4823819b20160494179877108fa15b400c80ad018a01cc143916d07550246007806e80bb017c048805d224501a61608fd880370b341858fca801f017c0078011003600bc23a92cd26ae00d4034881f030a0422017c0b50c4618a4007804500a200bc23d80a703a60fc40448307015102d602f802d0062004400787c6812300b40c68500811b0a7c014406980be00a4093808c805f00b4028805f02da00d4106850080371634008800f00be00b403387311572516c82686bd08f63e843b8802902110046022805f012a0044547805f012a00440238c3106e6003c647802f008a521455c880318de1e8c28689d70122006a008c011005e011c3008069199a331c593888b0eee011c55c8ac501234bdc505898307e2060c04485af032901a61cb896c802300bc02f8095001e011402386011512297c287801110aa0e4427d82af02de2b8413e820f141500be02f8095008a011c0288601140e0e04663888d0ef2276ca418992801f017c0348601000200bc007809103064fac00e80910306017c36c85bd0341024602f8091016a065408480b708ea00d440f40b7a3621c9401a82088123018c32f8090816b017c32f8068806700cc16182411ee900ce7c082c11eed00160198004815f219c002405980b20012054c23d0009028e0eb800481430484002409f81ca001204dd0ad0009004e009800481331f84002409583220012049cb950009023e2368004811315e400240878c160012042cbb500090206595800480eb1fcc002406f8f360012036cd8d000901a66c5800480cf339c002406599d6001202fc5250009015e293800480ab1444002405183720012026c74f0009011e0dd8004808b06cc002404188d2001201fc463000900e63a2800480631504002402f8a7a0012016c5130009009e7748eb901d63faa010cc950009006e002801129060e5c4018ff9192a2d32008ca2b22722a3a006c58509b500268408004800f05ec002c005000e0744013802d0036002404f824b049a00840f34009800a00440ef8009000e07e411583171f4500160088005001a16d4014c5ef00ce179a002c005001a16d400381d1036e00b4014801d0686003400381d110fe00fa014c005000e07440db802d001a16d400882030bd603742c38710801b001c0e8800d005100b6008800703f21d62014c02d0052001c04f81d08053009c0168deb000e004401481df001207e4115875911b500b601380110059001601380048023001c13c8010804f) (q (ReplayFast.packedGroup 5 0x5c0c1801b0052019c00b870d030605fc00d83e108f211dc00f9459010d005e01f800c8003000400b403980020232005c2fd001500ce02b8706805f0004635402b820e002a011c001179100860008754803b006400e803f00ae025401580010042200c011402b8002323a00ec001191900660238019000230aa00cc047185e015c00c803f0129006652f8c31001644e400e8005000600fc0338ab9005e01940428049185e2c9c5638abf018a156c00c918f07e602f200ec051001644e40fe8523000601d47ff881123262f646178b27158e2d8c16f83a504ae073c133400d8066012a005c0510016003455c89f305d22812006c00b006a084c0288067007201341d689f3008a01044c98a07001a008444e89cc80170114000805113de00ec02683ad1402010402789ab0056281c00e8a05278e035c401800b02de1e8c00192d700a6266a00ec051009a09fc4e0801d25ae07fc4e6404f809e40b431480850ffa0192027c0510076013450389dd0712000c01f80211336200c0ee800f0c6635244d9403b80ae01444f7804d075a27cc022804113260154001899b007e00b401d8389076e0774795804f0d0a04cc0788a07012a132c502405580a227cc29188af009a26ac1b893c701da4ccc401815502b21e8c4e6800b23060a3c2b1405380b62702026c051008e276a006c051014a281a005c051075a013400e81fd05d2014c02b8033003a00b401c80951afa0034005405380a22812026c01d00660144000802d014200fc810804d0095013e02b83b705d9013601f809e808700fc21b404180a201041cb89da808301444c9403b80a227bc4ee84cb01322812014c089007e015c0168067032a01a42d786590b12014c2f5921b294a025421b82d9208600a4171401f811200fc02b844d005a065403485af0b1200ec00f9161086d00f615a8e22807701243cb40318e4a5292006c71b084202bc7d085930a020a8c48b400981063e5a001c00d043a00240008f170082000c7a0400d8006087402680b1043a021400480670b66197c8504009811200fc016821d001a10dc004825503290026028821d001a017c004400d807e0144043800d02fa01a2006c03f00a2021c024800d25d20652006c001011216242d785ea8007087401d802d0006003478b80812235003610e8003007a00ec41a8c97074a01f401f8057005a02142198585001a022c0098031037e02fc425800f10460254386804307b2047406685c28087241c2238af0807b00f401d4003843a000c01982228083014402e40038076000c026403b810e39140444033808211540198051008e000400281fd009e010c16182e90566) (ReplayFast.packedGroup 3 0x1008e000c1748014800700240008067006a000c01f802d157200cc01c8021000a04240078063000e004c032904707e212cc892847b0ffa012407e814f001a002c1758023004a1a34017400d80023c1c013800d0de200f2006ceb71dce00dc7f340098dde0006022801906e6007400580110032520c4038791005a005c02180b30056034401f8009010e00040064017a906201c3ba803f075a18040078651002a18b499980d100d900465468009807e019c00b870b0e1a0024008801b02fe4d5c04b8084803700448ab929100621efa004c019003a00fc03380170e16002c1d680150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37343 : (runProg 6 (evenMask 217) (s37343,get4 s37343 0) p37343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R (R Z4900 u63 63) u127 127),Z962,Z962⟩,⟨Z1825,(R Z5712 u100 100),Z1825,Z1825⟩,⟨Z2734,(R (R Z6823 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1140,Z5305,Z1140,Z1140⟩,⟨Z2133,Z5864,Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z7103,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z4378,Z360,Z360⟩,⟨Z1369,(R (R Z5430 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6242,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R u44 Z3068 44),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4726 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5577,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R (R Z7652 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5216,Z992,Z992⟩,⟨(R u102 Z1962 102),Z5744,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2776 102),Z6857,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4011 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1190,Z5328,Z1190,Z1190⟩,⟨(R Z2186 u108 108),Z5980,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2976,Z7206,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z420 1),Z4494,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,Z5459,Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R Z6292 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R (R Z7521 u64 64) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4806,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z6546,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,(R (R Z7676 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z5242,Z1031,Z1031⟩,⟨(R u103 Z2012 103),(R Z5777 u100 100),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2829 103),Z6949,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z276,(R (R Z4250 u63 63) u127 127),Z276,Z276⟩,⟨(R u93 Z1293 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2239 u108 108),Z6024,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2995,(R Z7309 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),(R Z4577 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1469 29),Z5501,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2482 u108 108),Z6412,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3209,(R (R Z7572 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4837 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5644,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6598 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R (R Z7722 u64 64) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),(R Z5270 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5843,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2878,(R (R Z7056 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4312 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1333,Z5404,Z1333,Z1333⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6168 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3045,(R Z7361 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z541 76),Z4685,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),Z5540,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R Z7631 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z922,(R Z4865 u100 100),Z922,Z922⟩,⟨(R Z1762 u100 100),(R Z5669 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2667,(R Z6708 u64 64),Z2667,Z2667⟩,⟨Z3559,(R Z7790 u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5195,Z970,Z970⟩,⟨(R u44 Z1829 44),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2759 u38 38),(R (R Z6827 u24 24) u88 88),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R Z162 u12 12),Z3877,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z5309 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z5868 u63 63) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2958,(R (R Z7109 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4422,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6250 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,(R (R Z7506 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4773,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R Z6500 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R (R Z7657 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5220,Z999,Z999⟩,⟨(R u102 Z1966 102),Z5748,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2780 102),(R Z6873 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1196 u88 88),Z5337,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2197 44),(R Z5988 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2983,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4510 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,(R Z5467 u100 100),Z1418,Z1418⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3180 u64 64),Z7533,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4811,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),(R Z5612 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1039 u92 92),(R (R Z5246 u63 63) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2023 103),(R Z5781 u100 100),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R (R Z6959 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u102 Z286 102),Z4262,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1309,(R Z5375 u100 100),Z1309,Z1309⟩,⟨(R u44 Z2244 44),(R (R Z6054 u24 24) u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2999,Z7315,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),Z5506,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),Z6420,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3304,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4846,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6618,Z2647,Z2647⟩,⟨Z3506,(R (R Z7731 u64 64) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z113,Z3829,Z113,Z113⟩,⟨Z1102,(R Z5275 u100 100),Z1102,Z1102⟩,⟨(R u103 Z2064 103),Z5847,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2888 u88 88),Z7085,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u103 Z336 103),Z4326,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1351,Z5410,Z1351,Z1351⟩,⟨(R u45 Z2302 45),Z6184,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3049,Z7375,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z545 76),Z4698,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1498 93),(R Z5547 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z927,Z4885,Z927,Z927⟩,⟨(R Z1787 u39 39),Z5695,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2676,Z6766,Z2676,Z2676⟩,⟨Z3569,(R Z7807 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z5203,Z981,Z981⟩,⟨(R u44 Z1833 44),Z5735,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u102 Z2768 102),(R (R Z6838 u64 64) u92 92),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z166 u12 12),Z3915,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1164,Z5314,Z1164,Z1164⟩,⟨Z2170,(R (R Z5872 u63 63) u127 127),Z2170,Z2170⟩,⟨Z2965,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z384 80),Z4450,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1403,(R (R Z5442 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u109 Z2356 109),Z6258,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7510 u24 24) u88 88),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4782,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1553,Z5592,Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z6516 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,(R (R Z7662 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,Z5228,Z1009,Z1009⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z5752 u63 63) u127 127),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6889 u24 24) u88 88),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R Z244 u101 101),(R (R Z4046 u63 63) u127 127),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1200,(R Z5342 u100 100),Z1200,Z1200⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨Z2987,(R (R Z7236 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨Z1426,Z5488,Z1426,Z1426⟩,⟨(R u44 Z2440 44),Z6396,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3195,Z7555,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4819,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5616 u63 63) u100 100) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2603 113),Z6570,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7694 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R u29 Z1044 29),(R Z5258 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6976 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z300,(R Z4276 u100 100),Z300,Z300⟩,⟨Z1321,(R Z5379 u100 100),Z1321,Z1321⟩,⟨(R u44 Z2250 44),Z6115,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3023,Z7323,Z3023,Z3023⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u93 Z1486 93),Z5519,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2501 49),(R Z6446 u64 64),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3308,(R Z7596 u64 64),Z3308,Z3308⟩⟩,⟨⟨Z883,Z4852,Z883,Z883⟩,⟨(R Z1733 u38 38),Z5658,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2651,(R Z6628 u64 64),Z2651,Z2651⟩,⟨Z3524,Z7742,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z5295,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2083,(R (R Z5856 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2892 u88 88),Z7093,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z343,Z4346,Z343,Z343⟩,⟨(R Z1356 u92 92),(R (R Z5417 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6192 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R (R Z7489 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨Z550,(R (R Z4705 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1502 29),Z5566,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z6480 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3328,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z933,Z4892,Z933,Z933⟩,⟨(R u103 Z1808 103),(R (R Z5701 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2680 u100 100),(R Z6805 u64 64),(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3582,(R Z7847 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z5208,Z986,Z986⟩,⟨Z1837,Z5740,Z1837,Z1837⟩,⟨(R u102 Z2772 102),(R Z6847 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u76 Z178 76),Z3998,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1171 u24 24),Z5324,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2182,Z5964,Z2182,Z2182⟩,⟨Z2970,Z7174,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4467 u63 63) u127 127),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1408 u92 92),Z5452,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2361 109),Z6284,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7516 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z742,Z4794,Z742,Z742⟩,⟨(R u29 Z1564 29),Z5601,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6534,Z2575,Z2575⟩,⟨Z3417,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1015 u24 24),Z5233,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5772 u100 100),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2817,(R (R Z6920 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u14 Z258 14),Z4194,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1281 93),(R (R Z5351 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨Z2991,Z7270,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4551 u63 63) u127 127),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1437 u12 12),(R (R Z5493 u63 63) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u80 Z2471 80),(R (R Z6404 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3205,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4833,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5637 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R Z7710 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5264,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,Z5839,Z2048,Z2048⟩,⟨Z2871,(R (R Z6991 u64 64) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z321,Z4294,Z321,Z321⟩,⟨Z1328,Z5398,Z1328,Z1328⟩,⟨(R u44 Z2259 44),(R (R Z6124 u24 24) u88 88),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3033,(R (R Z7337 u24 24) u88 88),Z3033,Z3033⟩⟩,⟨⟨Z531,(R (R Z4669 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3314 u127 127),(R Z7611 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z907,Z4857,Z907,Z907⟩,⟨(R Z1737 u38 38),(R (R Z5662 u63 63) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2659,(R Z6688 u64 64),Z2659,Z2659⟩,⟨Z3531,Z7770,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z5300,Z1127,Z1127⟩,⟨(R u109 Z2116 109),Z5860,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z7097,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z347,Z4361,Z347,Z347⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z6216,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,Z7495,Z3061,Z3061⟩⟩,⟨⟨Z557,(R (R Z4718 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5571 u63 63) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R (R Z7646 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z955,Z4896,Z955,Z955⟩,⟨(R u44 Z1820 44),(R (R Z5706 u63 63) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2708 113),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,Z4901,Z967,Z967⟩,⟨(R u44 Z1826 44),(R Z5713 u100 100),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2736,(R (R Z6824 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z147,Z3874,Z147,Z147⟩,⟨(R Z1142 u88 88),(R (R Z5306 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2136,(R (R Z5865 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2942,Z7105,Z2942,Z2942⟩⟩,⟨⟨Z366,(R Z4382 u100 100),Z366,Z366⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨Z2329,Z6244,Z2329,Z2329⟩,⟨(R u44 Z3072 44),(R (R Z7502 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4727 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1527 93),Z5578,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z6494 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,(R (R Z7654 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z5217,Z993,Z993⟩,⟨(R u102 Z1963 102),Z5745,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2777 102),Z6860,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R Z5330 u100 100),Z1191,Z1191⟩,⟨(R Z2188 u108 108),(R (R Z5982 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2978,Z7209,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z421 1),Z4498,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,Z5461,Z1414,Z1414⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3175,Z7522,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z755 80),Z4807,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),Z6548,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5243,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2013 103),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2832 103),Z6953,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4251 u63 63) u127 127),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1299 93),Z5368,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2240 u108 108),(R Z6026 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2996,Z7310,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z489 76),(R Z4578 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3301,(R (R Z7573 u24 24) u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4839 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩,⟨Z3498,(R (R Z7726 u64 64) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R Z5271 u100 100),Z1091,Z1091⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5844,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2880,Z7082,Z2880,Z2880⟩⟩,⟨⟨Z332,Z4314,Z332,Z332⟩,⟨Z1341,(R (R Z5407 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6172,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3046 u127 127),Z7362,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4690 u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z923,(R Z4866 u100 100),Z923,Z923⟩,⟨Z1765,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1765,Z1765⟩,⟨Z2669,(R (R Z6719 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3563,Z7794,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5196,Z971,Z971⟩,⟨Z1830,Z5732,Z1830,Z1830⟩,⟨Z2762,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z163 u12 12),Z3878,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1146,Z5310,Z1146,Z1146⟩,⟨(R u44 Z2152 44),Z5869,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2959,(R (R Z7110 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4426,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1383,Z5439,Z1383,Z1383⟩,⟨(R u45 Z2335 45),(R Z6252 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3083,(R (R Z7507 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4774 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5584,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6502 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,(R (R Z7658 u24 24) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z5221 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u102 Z1967 102),(R (R Z5749 u63 63) u127 127),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2782,(R Z6877 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5338,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2198 44),Z5990,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2984,(R (R Z7229 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4512 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,(R Z5468 u100 100),Z1420,Z1420⟩,⟨(R u109 Z2421 109),Z6366,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3181 u64 64),Z7534,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4812 u63 63) u127 127),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1604 u127 127),(R Z5613 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,(R (R Z7685 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5252,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2843,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u102 Z289 102),Z4266,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1311,(R Z5376 u100 100),Z1311,Z1311⟩,⟨(R u44 Z2245 44),(R (R Z6056 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3009,Z7318,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5507 u63 63) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3305,(R Z7580 u92 92),Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4847,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5650,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2648,Z6620,Z2648,Z2648⟩,⟨Z3509,Z7733,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1105,Z1105⟩,⟨(R u103 Z2066 103),(R (R Z5849 u63 63) u127 127),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2889 u88 88),Z7086,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z340,(R Z4330 u100 100),Z340,Z340⟩,⟨Z1353,(R (R Z5411 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u45 Z2304 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3050 u127 127),(R Z7376 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u76 Z546 76),Z4700,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),(R Z5548 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z930,Z4886,Z930,Z930⟩,⟨(R Z1788 u39 39),(R (R Z5697 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2677 u100 100),Z6770,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3572,Z7815,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z5205,Z983,Z983⟩,⟨Z1834,Z5736,Z1834,Z1834⟩,⟨Z2769,Z6839,Z2769,Z2769⟩⟩,⟨⟨(R Z167 u12 12),Z3982,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1167,(R Z5317 u100 100),Z1167,Z1167⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨Z2967,(R (R Z7127 u64 64) u92 92),Z2967,Z2967⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨Z1404,Z5443,Z1404,Z1404⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6260,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4783 u63 63) u127 127),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R Z6524 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R (R Z7663 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1010 u24 24),Z5229,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5768 u100 100),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R Z2809 u63 63),Z6903,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z247,(R (R Z4047 u63 63) u127 127),Z247,Z247⟩,⟨Z1254,Z5346,Z1254,Z1254⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨Z2988,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨Z1428,Z5489,Z1428,Z1428⟩,⟨(R u44 Z2446 44),(R Z6398 u64 64),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3196,(R Z7560 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4825 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5633,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6572,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R (R Z7696 u64 64) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u29 Z1057 29),Z5261,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5786 u100 100),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6979 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z308,Z4286,Z308,Z308⟩,⟨Z1322,(R Z5380 u100 100),Z1322,Z1322⟩,⟨(R u44 Z2253 44),Z6118,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3024 u63 63),(R (R (R Z7332 u24 24) u88 88) u92 92),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z524,Z4662,Z524,Z524⟩,⟨(R u93 Z1487 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z6448 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3311 u127 127),(R Z7604 u64 64),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨Z894,Z4854,Z894,Z894⟩,⟨(R Z1734 u38 38),Z5659,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2652,Z6656,Z2652,Z2652⟩,⟨Z3525,(R Z7747 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z5296,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2096 45),Z5857,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2895 49),(R Z7094 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4350,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1357 u92 92),Z5418,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3055 44),(R Z7490 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z551,(R (R Z4706 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5567,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z934,(R (R Z4893 u63 63) u127 127),Z934,Z934⟩,⟨(R u103 Z1809 103),Z5702,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5211,Z988,Z988⟩,⟨(R u44 Z1838 44),Z5741,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2773,Z6848,Z2773,Z2773⟩⟩,⟨⟨Z179,Z4002,Z179,Z179⟩,⟨(R Z1172 u24 24),Z5325,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2183 u108 108),Z5968,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2972,Z7202,Z2972,Z2972⟩⟩,⟨⟨(R Z402 u88 88),Z4470,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1409 u92 92),(R (R Z5453 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6286,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7517 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4798 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5602,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3422,(R (R Z7673 u24 24) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R (R Z5234 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u103 Z2008 103),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2819 103),Z6946,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u14 Z261 14),Z4202,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1286 93),(R Z5353 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2236 u108 108),Z6012,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2992,(R Z7291 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z477 14),(R Z4561 u100 100),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1438 u12 12),Z5497,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u80 Z2476 80),(R Z6406 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3206,(R (R Z7568 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4834,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1642 80),Z5640,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2614 113),Z6588,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,(R (R Z7711 u64 64) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5265,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2049,Z5840,Z2049,Z2049⟩,⟨Z2872,Z7039,Z2872,Z2872⟩⟩,⟨⟨(R Z323 u39 39),Z4298,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1329,Z5399,Z1329,Z1329⟩,⟨(R u44 Z2263 44),(R Z6126 u92 92),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3034,(R (R Z7341 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4670 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3315 u127 127),Z7621,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z908,(R (R Z4858 u63 63) u127 127),Z908,Z908⟩,⟨(R u102 Z1755 102),(R Z5666 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2661,Z6692,Z2661,Z2661⟩,⟨Z3536,Z7774,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1128,Z5301,Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R (R Z5861 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7099,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4362,Z353,Z353⟩,⟨Z1363,Z5426,Z1363,Z1363⟩,⟨(R u109 Z2321 109),Z6224,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3062 44),Z7498,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z558,(R (R Z4719 u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1507 29),Z5573,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3341,(R (R Z7647 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z957,(R (R Z4897 u63 63) u127 127),Z957,Z957⟩,⟨Z1821,(R (R Z5707 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z968,(R (R Z4902 u63 63) u127 127),Z968,Z968⟩,⟨(R u44 Z1827 44),(R Z5714 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2749,(R (R Z6825 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R Z1143 u88 88),Z5307,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2140 44),Z5866,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2946,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4413,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1374,(R Z5433 u100 100),Z1374,Z1374⟩,⟨(R u45 Z2330 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3074 u64 64),(R (R Z7503 u24 24) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4730 u63 63) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1528 93),Z5579,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6496 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R (R Z7655 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,Z5218,Z997,Z997⟩,⟨(R u102 Z1964 102),(R (R Z5746 u63 63) u127 127),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2778,(R Z6862 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z200 1),Z4026,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1193,Z5333,Z1193,Z1193⟩,⟨Z2189,(R (R Z5984 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2979,(R (R Z7215 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,Z5462,Z1415,Z1415⟩,⟨(R u109 Z2409 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3176,Z7525,Z3176,Z3176⟩⟩,⟨⟨(R u80 Z756 80),Z4808,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),(R Z5610 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),Z6552,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,(R (R Z7678 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5244,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2021 103),(R Z5779 u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2835 u127 127),Z6957,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u102 Z283 102),Z4254,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1304,Z5369,Z1304,Z1304⟩,⟨Z2241,(R Z6028 u64 64),Z2241,Z2241⟩,⟨Z2997,Z7311,Z2997,Z2997⟩⟩,⟨⟨Z495,(R Z4581 u100 100),Z495,Z495⟩,⟨(R u29 Z1473 29),Z5503,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2492 49),Z6416,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3302,(R (R Z7575 u24 24) u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4843,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5646 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,Z6606,Z2645,Z2645⟩,⟨Z3503,(R (R Z7729 u64 64) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z5273 u100 100),Z1095,Z1095⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5845,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2883,(R (R Z7083 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u103 Z333 103),Z4316,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1342,Z5408,Z1342,Z1342⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u127 127),Z7367,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4691 u63 63) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),(R Z5544 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z924,(R (R (R Z4867 u63 63) u100 100) u127 127),Z924,Z924⟩,⟨Z1785,Z5688,Z1785,Z1785⟩,⟨Z2672,(R (R Z6736 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3564,(R Z7795 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R Z5198 u100 100),Z979,Z979⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨(R u102 Z2763 102),(R Z6831 u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z164,Z3879,Z164,Z164⟩,⟨(R Z1147 u88 88),(R (R Z5311 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R Z5870 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2962,(R (R Z7112 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨Z380,(R Z4430 u100 100),Z380,Z380⟩,⟨Z1400,Z5440,Z1400,Z1400⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6254,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3089,(R (R Z7508 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4777,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5585 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),(R Z6510 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z5222,Z1004,Z1004⟩,⟨(R u102 Z1968 102),Z5750,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2787,(R Z6882 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4042,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R Z5339 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2199 44),Z5992,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2985,(R (R Z7230 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z447 65),Z4526,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1422,(R Z5470 u100 100),Z1422,Z1422⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6368,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3182 u64 64),Z7537,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z776,Z4813,Z776,Z776⟩,⟨Z1606,(R Z5614 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R Z6566 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5253,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z5783 u100 100),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2846,(R (R Z6972 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u102 Z292 102),Z4270,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1315,(R Z5377 u100 100),Z1315,Z1315⟩,⟨(R u44 Z2247 44),(R Z6058 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3020 u63 63),(R Z7319 u64 64),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z505,Z4649,Z505,Z505⟩,⟨(R u93 Z1484 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z6442,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3306,(R (R Z7587 u64 64) u92 92),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4848 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5651 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3512,Z7735,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u102 Z2070 102),(R (R Z5851 u63 63) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2890 u88 88),Z7089,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4332 u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1354 u92 92),(R (R Z5414 u63 63) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6188 u24 24) u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3051 u127 127),Z7386,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z547 76),Z4702,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,(R Z5549 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z931,Z4887,Z931,Z931⟩,⟨Z1789,Z5699,Z1789,Z1789⟩,⟨(R Z2678 u100 100),(R Z6778 u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3575,(R Z7816 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z5206,Z984,Z984⟩,⟨(R u44 Z1835 44),(R (R Z5737 u63 63) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u102 Z2770 102),Z6840,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u76 Z172 76),Z3986,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1169 u24 24),Z5320,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2179,Z5956,Z2179,Z2179⟩,⟨Z2968,(R Z7162 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z390 80),Z4462,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1406,Z5449,Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z6262,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7512 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4787,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1555 29),Z5596,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z6526 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,(R (R Z7664 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1011 u24 24),Z5230,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5769 u100 100),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R Z2810 u39 39),(R (R Z6905 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4048 u63 63) u127 127),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1255 29),Z5347,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2232,Z6000,Z2232,Z2232⟩,⟨Z2989,(R (R Z7247 u64 64) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z465 14),Z4546,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1431,Z5490,Z1431,Z1431⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6400 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3197,(R Z7563 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z812 80),(R Z4828 u100 100),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5634,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z6578,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R Z7702 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,Z5262,Z1065,Z1065⟩,⟨Z2030,(R (R (R Z5787 u63 63) u100 100) u127 127),Z2030,Z2030⟩,⟨Z2867,(R (R Z6980 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z314,Z4290,Z314,Z314⟩,⟨Z1323,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1323,Z1323⟩,⟨(R u44 Z2254 44),Z6120,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3028,(R (R Z7334 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z525,Z4665,Z525,Z525⟩,⟨(R u93 Z1488 93),(R Z5522 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3312 u127 127),Z7609,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨Z895,Z4855,Z895,Z895⟩,⟨(R Z1735 u38 38),Z5660,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2653,Z6664,Z2653,Z2653⟩,⟨Z3527,(R Z7762 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),(R (R Z5297 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2110 109),Z5858,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2902 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4357,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1358,(R Z5421 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6200,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,Z7491,Z3056,Z3056⟩⟩,⟨⟨Z554,(R (R Z4707 u63 63) u127 127),Z554,Z554⟩,⟨(R u29 Z1504 29),Z5569,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R (R Z6483 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,(R (R Z7643 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z936,Z4894,Z936,Z936⟩,⟨(R u103 Z1810 103),(R (R Z5704 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2687 49),Z6809,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z5212 u100 100),Z989,Z989⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5742 u63 63) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2774 102),Z6850,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u76 Z181 76),Z4006,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1173 u24 24),(R (R Z5326 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2184 u108 108),Z5976,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2973,(R (R Z7203 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u1 Z408 1),(R Z4474 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),(R Z5454 u100 100),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2382,Z6288,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7519 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4800,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),Z6538,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3424,(R (R Z7674 u24 24) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5236,Z1019,Z1019⟩,⟨(R u103 Z2009 103),(R Z5775 u100 100),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2820,(R (R Z6947 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z264 14),Z4206,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1287 93),Z5358,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2237 u108 108),Z6016,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2993,Z7307,Z2993,Z2993⟩⟩,⟨⟨(R u14 Z478 14),(R Z4562 u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1439 u12 12),(R (R Z5498 u63 63) u127 127),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u80 Z2477 80),(R Z6408 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3207,(R (R Z7569 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4835,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1648 80),Z5641,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z7720 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5266,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2050,Z5841,Z2050,Z2050⟩,⟨Z2874,(R (R Z7041 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R Z326 u39 39),Z4306,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1330,(R (R Z5402 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6136,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3035,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4671 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3316,(R Z7622 u64 64),Z3316,Z3316⟩⟩,⟨⟨Z920,(R Z4861 u100 100),Z920,Z920⟩,⟨(R u102 Z1756 102),(R Z5667 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2663,(R Z6700 u64 64),Z2663,Z2663⟩,⟨Z3553,(R Z7775 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R (R Z5302 u63 63) u127 127),Z1138,Z1138⟩,⟨(R u109 Z2122 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7101,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,(R (R Z4366 u63 63) u127 127),Z354,Z354⟩,⟨Z1366,Z5428,Z1366,Z1366⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3066 44),Z7499,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z564,(R (R Z4720 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5574,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2529 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3347,(R (R Z7649 u24 24) u88 88),Z3347,Z3347⟩⟩,⟨⟨Z959,Z4898,Z959,Z959⟩,⟨Z1822,(R Z5710 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R (R Z4903 u63 63) u127 127),Z969,Z969⟩,⟨Z1828,(R Z5715 u100 100),Z1828,Z1828⟩,⟨(R Z2757 u38 38),(R (R Z6826 u24 24) u88 88),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z160,Z3876,Z160,Z160⟩,⟨(R Z1144 u88 88),Z5308,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2150 44),(R (R Z5867 u63 63) u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2953,(R (R Z7108 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4418 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3079,(R (R Z7504 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4731 u63 63) u127 127),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1530 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),(R Z6498 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,(R (R Z7656 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z998,Z5219,Z998,Z998⟩,⟨(R u102 Z1965 102),Z5747,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2779 102),Z6871,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z201 1),Z4030,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1195 u88 88),Z5335,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2193 44),(R Z5986 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2982,Z7219,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4506,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1417,(R (R Z5463 u63 63) u127 127),Z1417,Z1417⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6356 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3179 u64 64),(R Z7530 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4810,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),(R Z5611 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),Z6556,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R (R Z7680 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),Z5245,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5780 u100 100),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R Z6958 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z285,Z4258,Z285,Z285⟩,⟨Z1307,(R (R Z5372 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u44 Z2243 44),Z6030,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2998,Z7314,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z499 76),(R Z4582 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2494 49),Z6418,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3303,(R (R Z7576 u24 24) u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4845,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5647,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2646,Z6608,Z2646,Z2646⟩,⟨Z3505,(R Z7730 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,(R Z5274 u100 100),Z1101,Z1101⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z5846 u63 63) u127 127),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2887,(R Z7084 u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u103 Z335 103),Z4318,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1343,Z5409,Z1343,Z1343⟩,⟨(R u45 Z2300 45),Z6182,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3048 u127 127),Z7371,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u76 Z544 76),Z4696,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),(R Z5545 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z926,Z4884,Z926,Z926⟩,⟨(R Z1786 u39 39),(R (R Z5692 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2675 u100 100),(R Z6747 u64 64),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3566,Z7805,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5201,Z980,Z980⟩,⟨(R u44 Z1832 44),Z5734,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2764,(R Z6836 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R Z165 u12 12),Z3881,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1148,(R (R Z5312 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2161,(R (R Z5871 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2964,(R (R Z7116 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z381 80),Z4442,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6256,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3100 u92 92),(R (R Z7509 u24 24) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4781,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1552 u78 78),(R (R Z5586 u63 63) u127 127),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2554 113),(R Z6512 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3393,(R (R Z7661 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R Z5225 u100 100),Z1005,Z1005⟩,⟨(R u102 Z1969 102),(R (R Z5751 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,Z6887,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4045 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),Z5340,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨Z2986,(R (R Z7235 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4534,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1424,Z1424⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3183,(R Z7538 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4816 u100 100),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5615 u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2602 113),(R Z6568 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z5257 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5784 u100 100),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2852,(R (R Z6974 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z294 u78 78),(R Z4274 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1317,(R Z5378 u100 100),Z1317,Z1317⟩,⟨(R u44 Z2248 44),Z6070,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3022 u63 63),(R (R Z7320 u24 24) u88 88),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4652,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1485 93),Z5516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),Z6444,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3307,Z7589,Z3307,Z3307⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4849 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R (R Z5652 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2650,(R Z6626 u64 64),Z2650,Z2650⟩,⟨Z3517,(R Z7740 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z5294,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z2072 102),(R (R Z5852 u63 63) u127 127),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2891 u88 88),Z7092,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u103 Z342 103),Z4342,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1355 u92 92),(R (R Z5416 u63 63) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6190 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z7395,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z548 76),Z4704,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z932,(R (R Z4888 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1791 u39 39),Z5700,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2679 u100 100),(R (R Z6794 u24 24) u88 88),(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3581,Z7840,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z5207 u63 63) u127 127),Z985,Z985⟩,⟨(R u44 Z1836 44),Z5739,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2771,Z6842,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z175 76),Z3990,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1170 u24 24),Z5322,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨Z2969,(R Z7171 u64 64),Z2969,Z2969⟩⟩,⟨⟨Z392,(R (R Z4466 u63 63) u127 127),Z392,Z392⟩,⟨(R Z1407 u92 92),Z5451,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6272,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7513 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z741,Z4792,Z741,Z741⟩,⟨(R u29 Z1556 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z6528 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3415,(R (R Z7665 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1014 u24 24),Z5231,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5770 u100 100),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u103 Z2816 103),Z6918,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z255 14),Z4190,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1278,Z5349,Z1278,Z1278⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨Z2990,Z7266,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4550 u63 63) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1435,Z5492,Z1435,Z1435⟩,⟨(R u80 Z2470 80),(R (R Z6402 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3199,(R Z7565 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4831,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5635,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z6580,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R (R Z7704 u64 64) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2047,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2047,Z2047⟩,⟨Z2868,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z317,Z4292,Z317,Z317⟩,⟨Z1327,Z5397,Z1327,Z1327⟩,⟨(R u44 Z2256 44),(R (R Z6122 u24 24) u88 88),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3029,(R (R Z7335 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z530,Z4666,Z530,Z530⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3313 u127 127),Z7610,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨Z906,Z4856,Z906,Z906⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨Z2654,Z6680,Z2654,Z2654⟩,⟨Z3528,(R Z7767 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z5299,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z7096 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4358,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1359 u92 92),Z5424,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3060 44),Z7492,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z555,(R (R Z4708 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1505 29),Z5570,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,(R (R Z7644 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z941,Z4895,Z941,Z941⟩,⟨(R Z1815 u100 100),Z5705,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2688 49),(R Z6817 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z5215,Z991,Z991⟩,⟨(R u102 Z1961 102),Z5743,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2775,(R Z6855 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u76 Z184 76),(R Z4010 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1186,Z5327,Z1186,Z1186⟩,⟨(R Z2185 u108 108),Z5978,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2975,(R Z7204 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z414 1),Z4492,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1411 u92 92),Z5458,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2383 45),(R Z6290 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7520 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4802,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5605,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),Z6540,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3427,(R (R Z7675 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z5240,Z1025,Z1025⟩,⟨(R u103 Z2010 103),(R Z5776 u100 100),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),(R Z6948 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z270 u38 38),Z4236,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1292 93),Z5359,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2238 u108 108),Z6020,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2994,(R (R Z7308 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z483 u12 12),(R Z4565 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),Z5500,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2481 80),Z6410,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3208,(R (R Z7570 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z830,Z4836,Z830,Z830⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5642 u63 63) u127 127),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7721 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5842 u63 63) u127 127),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2877,Z7054,Z2877,Z2877⟩⟩,⟨⟨Z329,(R (R Z4310 u63 63) u127 127),Z329,Z329⟩,⟨Z1332,Z5403,Z1332,Z1332⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6138,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3041,(R (R Z7352 u64 64) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z539 76),Z4676,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1493 93),Z5539,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z7626 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z921,(R Z4862 u100 100),Z921,Z921⟩,⟨(R u102 Z1757 102),(R Z5668 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2665,(R Z6706 u64 64),Z2665,Z2665⟩,⟨Z3555,(R Z7786 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨Z1139,Z5304,Z1139,Z1139⟩,⟨(R u109 Z2128 109),Z5863,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z7102,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,Z4370,Z357,Z357⟩,⟨Z1368,Z5429,Z1368,Z1368⟩,⟨(R u109 Z2324 109),Z6240,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3067,(R Z7500 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4722,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z6491 u24 24) u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z960,Z4899,Z960,Z960⟩,⟨(R u44 Z1823 44),(R Z5711 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2731 u101 101),(R (R Z6821 u24 24) u88 88),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37343 ok37343)
