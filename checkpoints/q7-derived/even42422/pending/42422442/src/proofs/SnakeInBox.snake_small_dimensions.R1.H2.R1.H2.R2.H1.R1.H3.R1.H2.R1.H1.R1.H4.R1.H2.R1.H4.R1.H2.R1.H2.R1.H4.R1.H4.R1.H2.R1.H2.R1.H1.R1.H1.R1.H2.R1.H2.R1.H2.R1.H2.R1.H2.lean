import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s27058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 3825508361) (lf 17046831230) (lf 3825508361) (lf 3825508361)) (node (lf 61028197523471) (lf 109956397858880) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 1153059508886437992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 1080950779504255006) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 9371909845535072895004) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 14227767374) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706483601589) (lf 8707836057283482812428) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509573) (lf 139648916504640) (lf 46731190509573) (lf 46731190509573)) (node (lf 2056381) (lf 900814488306450476) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 698140415144149006) (lf 8389369885) (lf 8389369885)) (node (lf 70927023611969) (lf 7969885242734605287460) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1269899) (lf 918821195066474526) (lf 1269899) (lf 1269899)) (node (lf 47834058006599) (lf 1008901980485697582) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 137999850012710) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 1071965570347958342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 89620667826204) (lf 872488965) (lf 872488965)) (node (lf 3020251149) (lf 94568469331996) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192777) (lf 639040) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 6789140484234552836104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95117487743109) (lf 963864889196724268) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 139652204838996) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 972855590743834638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 117653516173379) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 9298077842039919706156) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1071941932995690510) (lf 6510338079) (lf 6510338079)) (node (lf 3227907) (lf 8707908128071660404772) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552459918) (lf 900815592649981998) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874311) (lf 9371954891426951331886) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1130522266074546232) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 1071975465952673872) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764803079) (lf 131951059927107) (lf 4764803079) (lf 4764803079)) (node (lf 7449468971) (lf 9371756723147742019612) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1135030259721961536) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 9445561702846107680776) (lf 7584211025) (lf 7584211025))) (node (node (lf 43432789794827) (lf 11677491246) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104703966975552176150) (lf 10603724830) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 698134917183275016) (lf 778333) (lf 778333)) (node (lf 114852675792889672658419772) (lf 6125057705276382412822) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 14362001475) (lf 14429642887) (lf 14429642887)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 1130512368188047382) (lf 8657838173) (lf 8657838173)) (node (lf 3244303) (lf 1071947978161913894) (lf 3244303) (lf 3244303))) (node (node (lf 3557138469) (lf 12214992950) (lf 3557138469) (lf 3557138469)) (node (lf 15638012041) (lf 1144013269854847028) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 1071965571220619334) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473751) (lf 8781695132953935151192) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 109961632350236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 123158724870216) (lf 16443416725) (lf 16443416725)) (node (lf 140753663541480) (lf 8707908112678497615880) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 783713206178758790) (lf 963870386754863158) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558581) (lf 138549069316126) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186097745982) (lf 7969741127546529169444) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12416360585) (lf 711654512695427100) (lf 12416360585) (lf 12416360585)) (node (lf 532537) (lf 95662746632238) (lf 532537) (lf 532537)) (node (lf 1892581) (lf 972867689868099620) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 9445624779629170049080) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583015338118) (lf 1144026465202847820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 1080963973643763766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 138005084799056) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195235) (lf 9445831974898843418734) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 860217) (lf 7526983236581629083676) (lf 860217) (lf 860217)) (node (lf 100949364644900102929465358) (lf 1144024264971190336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 1130538762238869612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143932933) (lf 1134993975838007326) (lf 42333143932933) (lf 42333143932933)) (node (lf 29140480991253) (lf 9372026939125384740892) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 1144031961552699470) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 6125057700878335901710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10537312403) (lf 963880282359513160) (lf 10537312403) (lf 10537312403)) (node (lf 2056383) (lf 963864884029161516) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130494775464869902) (lf 15101304989) (lf 15101304989)) (node (lf 70926084087873) (lf 9002902910864219226148) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 121506572181645) (lf 1008893187614048286) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 1144009971320078382) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 1130531060959739942) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 8707836089169320017990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 94567664214060) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 783712101364776988) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716473473078771788) (lf 1008922871206674496) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9372026984762366017710) (lf 8707601867903835865096) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552868493) (lf 11544059948) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 98966650126366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054346977352) (lf 138552827412566) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050111280365750) (lf 6051207677487115059220) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 47832447049751) (lf 131948912164931) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 1008900880974069804) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 1130512368053829652) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 9445777891021384646692) (lf 3482023) (lf 3482023))) (node (node (lf 6510092319) (lf 1080959577745129518) (lf 6510092319) (lf 6510092319)) (node (lf 57729259986953) (lf 9372080992216517935150) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1071957876786708536) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 1071984262045827152) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 139647641436227) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 9297978754052024352796) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 1144046255204073536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194641) (lf 8707754990291166740488) (lf 7584194641) (lf 7584194641))) (node (node (lf 9961593105864873598982) (lf 918833285130903604) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101717107859607) (lf 8265060166213724373022) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 698140414741495816) (lf 778315) (lf 778315)) (node (lf 141304224719085) (lf 7969732112650693017622) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 9372080991117006307372) (lf 4228309023) (lf 4228309023)) (node (lf 106390194929471084095537232) (lf 1130531059885998102) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162391) (lf 8707908129171172032550) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682631049378) (lf 116557896908864) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302231115) (lf 12080234548) (lf 5302231115) (lf 5302231115)) (node (lf 131957033582792) (lf 1130538759688732742) (lf 131957033582792) (lf 131957033582792)) (node (lf 3277145) (lf 9445795934007196483672) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9731907719) (lf 810734798842003486) (lf 9731907719) (lf 9731907719)) (node (lf 532527) (lf 112160655638556) (lf 532527) (lf 532527)) (node (lf 48934106587159) (lf 13690847308) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662547) (lf 8781713103371979554824) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 1135007169977540662) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 8264925065921484406828) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1071941932593037320) (lf 1663131) (lf 1663131)) (node (lf 140204310388959) (lf 9002758795676143108132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101165137297544) (lf 85771571167260) (lf 101165137297544) (lf 101165137297544)) (node (lf 680003) (lf 1080959575597252654) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1062939682415673380) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 1153022668267192376) (lf 3457325) (lf 3457325))) (node (node (lf 3825524773) (lf 131951059927118) (lf 3825524773) (lf 3825524773)) (node (lf 13758980237) (lf 8855337975369133785142) (lf 13758980237) (lf 13758980237)) (node (lf 132507057873101) (lf 1062968269717995608) (lf 132507057873101) (lf 132507057873101)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 9297870667660967264284) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 1008918473160097856) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574767) (lf 1153055653616377972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797121270128132100) (lf 810742495423397932) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 6420241643651337650206) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 16107044942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 7969732108252646506510) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 112155421147203) (lf 117108525670547) (lf 117108525670547)) (node (lf 1400987) (lf 1135001672419377196) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1130512367651176462) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686305) (lf 1044925280483409956) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 990895282651873420) (lf 783720902826508332) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 116559910174766) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876133) (lf 1130534359494672422) (lf 1876133) (lf 1876133)) (node (lf 3227975) (lf 8781695123058330501190) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 9664225344) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 7822203199355556839452) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718215763) (lf 1144030862041055296) (lf 7718215763) (lf 7718215763)) (node (lf 1144045712696983726) (lf 6789149491433807593480) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552966797) (lf 918829986596020270) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 100066161770526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 9372026976508780085344) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 7969732111551181389844) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044238822162438) (lf 963886874261880899) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058205) (lf 8265096202707324796972) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1130531059751780372) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 828753596270444582) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 918833289694380084) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 100067638165556) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 138001997496390) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 1071986461069115472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134560903) (lf 918820090991370268) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 954848888547180572) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564368595) (lf 112163608428616) (lf 14564368595) (lf 14564368595)) (node (lf 132507192107241) (lf 1044909887320621064) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96216999387271) (lf 1008905279020490804) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968320663) (lf 10603839518) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 9076536757075279380502) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145159) (lf 16107462768) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 7379517380278345973806) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 1153059503383511062) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375389) (lf 9076861025044543668262) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 1179712) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 131953475846196) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 138004279394384) (lf 15906726091) (lf 15906726091)) (node (lf 3473755) (lf 9003074085033454960744) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13490004101) (lf 918821190502998046) (lf 13490004101) (lf 13490004101)) (node (lf 925741) (lf 1080949679992717340) (lf 925741) (lf 925741)) (node (lf 47834326425623) (lf 8855446073854818779212) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 7305649320498383061004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 116553870237760) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 98967589650476) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1153059502443986952) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 828752496758816804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118759605059720) (lf 1008892088102420508) (lf 118759605059720) (lf 118759605059720)) (node (lf 15369609349) (lf 900815588220796974) (lf 15369609349) (lf 15369609349)) (node (lf 1925283) (lf 1130538757407031332) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 9445777902016500924472) (lf 3424565) (lf 3424565))) (node (node (lf 319497) (lf 14228258900) (lf 319497) (lf 319497)) (node (lf 15906480269) (lf 12214452278) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 1062977065811017832) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 774704903049543708) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 116553870327872) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 8707502788712033533960) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049483) (lf 918828887084392492) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 8855211861385427648542) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 117661971955796) (lf 1777753) (lf 1777753)) (node (lf 65427854778423) (lf 9076536752677232869390) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14295474325) (lf 13690830915) (lf 14295474325) (lf 14295474325)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130522263255973902) (lf 1826911) (lf 1826911)) (node (lf 141304291786976) (lf 8560262117887677497380) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 86441664369572064459407374) (lf 94567664304172) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575462789254) (lf 9371909855430677545006) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274535) (lf 1153059504457252902) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 9076870049835984470086) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1220741) (lf 116557896908867) (lf 1220741) (lf 1220741)) (node (lf 8707709974640019669132) (lf 9371729701549977747484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1135024762163740736) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 8707610875103090622472) (lf 7584211053) (lf 7584211053))) (node (node (lf 7527046286980976582794) (lf 963865983540813870) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508503) (lf 954849988058808350) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272277) (lf 138554572243056) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 891794095449096212) (lf 2056435) (lf 2056435))) (node (node (lf 10671546503) (lf 14227767363) (lf 10671546503) (lf 10671546503)) (node (lf 16980091037) (lf 117659287601196) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 738675561106538518) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 100065222328374) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 963869282075672628) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 1130531063107223622) (lf 7584161865) (lf 7584161865)) (node (lf 3539285) (lf 1108016358136594512) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208351879) (lf 963856087936163868) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 10469507100) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449557) (lf 13422411848) (lf 16443449557) (lf 16443449557)) (node (lf 1153054011731837160) (lf 1152996279988125704) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 711647915559436422) (lf 1144013269854871604) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076626847213796245654) (lf 123155906297886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1130512367248523272) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 9076861016248450646038) (lf 2089087) (lf 2089087))) (node (node (lf 14563860629) (lf 16912449603) (lf 14563860629) (lf 14563860629)) (node (lf 12819226783) (lf 100067235512366) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652184) (lf 1130504672546062372) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490077) (lf 7969885253729721565240) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 112159850348620) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 100060793143350) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 130850138996816) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 9076870070726705397868) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 963857187447791646) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 116558702215196) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 138552156323916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 891789697402585100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 131952334995520) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 7527091331768779194412) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 828747552983023628) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841377) (lf 8781478931584518651940) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 221195) (lf 783713206245113886) (lf 221195) (lf 221195)) (node (lf 125358017413252) (lf 112161863598126) (lf 125358017413252) (lf 125358017413252)) (node (lf 7852597349) (lf 1130504672680280102) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 9445840952411284226104) (lf 3359031) (lf 3359031))) (node (node (lf 7046750217) (lf 14362476630) (lf 7046750217) (lf 7046750217)) (node (lf 61028331806791) (lf 131953610063926) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091565) (lf 1099005862830047336) (lf 139104396091565) (lf 139104396091565)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 7046897701) (lf 6346391615862070296604) (lf 7046897701) (lf 7046897701)) (node (lf 100949364644900102929465414) (lf 954873077803057216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 1099008061853302892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 10603487262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 123155772080156) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 1008923970718318670) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 9076861010750892507148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 139646432993344) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 918828887084367916) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 1130485979371716622) (lf 15101305045) (lf 15101305045)) (node (lf 70926889525345) (lf 8560181053094384680996) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1286173) (lf 86871082909726) (lf 1286173) (lf 1286173)) (node (lf 56630151028807) (lf 1080959575597367342) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908965) (lf 972868789379727398) (lf 1908965) (lf 1908965)) (node (lf 3391803) (lf 1107994367903793222) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 85771571191836) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 9297933718055750565916) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298487368) (lf 138546787237952) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140203773485231) (lf 7305649318299359805448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112709673787525) (lf 963864884029186092) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 810734798640676894) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438565960) (lf 123159664394326) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 1044913185855504398) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 123156241842254) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 1130534357884059662) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 8781695104366632828964) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 918829991159496750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453641) (lf 131953073193006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1044936279022436408) (lf 16040927463) (lf 16040927463)) (node (lf 3359055) (lf 1098997064119550032) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1543626759) (lf 1335440) (lf 1543626759) (lf 1543626759)) (node (lf 3154436111) (lf 819740898383806492) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610133) (lf 1144037459110920256) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 891787498379329544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43433863667727) (lf 1135002771931029550) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 900806792127774750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 698136016694919176) (lf 761939) (lf 761939)) (node (lf 114852675792889672658288700) (lf 6789140491931134230550) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 1135024762163740739) (lf 14429905047) (lf 14429905047)) (node (lf 4362592287) (lf 131952938975276) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 85222218137622) (lf 6510288977) (lf 6510288977)) (node (lf 3260687) (lf 1098969576328790054) (lf 3260687) (lf 3260687))) (node (node (lf 99517413499013) (lf 109960827043904) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906121) (lf 900818886755680308) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582820) (lf 1130534361642156102) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490135) (lf 9445777919608686968920) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385069) (lf 7822338307344378200092) (lf 385069) (lf 385069)) (node (lf 9003002018649834406036) (lf 131954818023496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663525096) (lf 9003056017858387312648) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 79724190736521) (lf 1008906378532118582) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 139648580960286) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563844233) (lf 783712106733486108) (lf 14563844233) (lf 14563844233)) (node (lf 1056833) (lf 954858784151830574) (lf 1056833) (lf 1056833)) (node (lf 1925349) (lf 1130522264732368932) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 1044936275599687736) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 116557896908878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153036) (lf 12214337590) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722466349) (lf 138005219033168) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309923) (lf 9445840982098098176110) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 860169) (lf 711654508266242076) (lf 860169) (lf 860169)) (node (lf 100949364644900102929432590) (lf 112155421147200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007367613317292) (lf 1108016360619688046) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 138548935098396) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1080987063388209230) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 6789140487533087719438) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12147925139) (lf 13422362691) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 1008900880973955116) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 828747553117241358) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002353) (lf 9076689887159191650340) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 846763051944411276) (lf 1080950781652107294) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98530627489893313900199942) (lf 7896161322331974303790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 1062940781927301158) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8781623065464292442182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 95667175841838) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 7379481341585722294300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078771784) (lf 1080980466318344256) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1080995317913796782) (lf 9002749773083725561864) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293049477) (lf 1144008871808360492) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 9297969747952281223198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054346960968) (lf 139652339056726) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1144050111280234678) (lf 6789140490831622602772) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832446984199) (lf 639043) (lf 47832446984199) (lf 47832446984199)) (node (lf 8389107757) (lf 1080958476085739564) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 81372115501076) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 9076861023945032040484) (lf 3514795) (lf 3514795))) (node (node (lf 6510092317) (lf 11678122030) (lf 6510092317) (lf 6510092317)) (node (lf 57730333810761) (lf 819754092523339828) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1130534360702631992) (lf 16577847527) (lf 16577847527)) (node (lf 3539279) (lf 1099005860212703312) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 734173611149213724) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943849737030778894) (lf 9371765730346996776988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623764) (lf 16912449600) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 70926084153425) (lf 9076689871766028861448) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 87420906365067) (lf 98966985883700) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 738675560167014408) (lf 680011) (lf 680011)) (node (lf 141304224653533) (lf 8560027923010472411158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 8264952088618760306734) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 1062934734277804054) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211543) (lf 9003056034351061729318) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284114751620) (lf 117657408553024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181295691) (lf 116560312827956) (lf 7181295691) (lf 7181295691)) (node (lf 131957033566408) (lf 1153059506604736582) (lf 131957033566408) (lf 131957033566408)) (node (lf 3359067) (lf 9445831962804215513176) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499207) (lf 89620801388574) (lf 110510650499207) (lf 110510650499207)) (node (lf 925743) (lf 9298077833243826683932) (lf 925743) (lf 925743)) (node (lf 65426915254343) (lf 116561923440716) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 9076861008551869251592) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731948684) (lf 109955995164736) (lf 9731948684) (lf 9731948684)) (node (lf 12416630964) (lf 95669054717996) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956932425629850) (lf 1130534357481406472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 9076545771971115532324) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118757323341960) (lf 900805697045331996) (lf 118757323341960) (lf 118757323341960)) (node (lf 14295867593) (lf 11677466670) (lf 14295867593) (lf 14295867593)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 8560262128882793775160) (lf 3457327) (lf 3457327))) (node (node (lf 2617548809) (lf 1179726) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871693) (lf 109963377180726) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1130533263338471512) (lf 132507057873069) (lf 132507057873069)) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 6420241642551826022428) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 1080976068271767616) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 1153059509691744372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86321394720907) (lf 94568939257900) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337380) (lf 774706001621647390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 16912449614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 8560027918612425900046) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283283) (lf 954875276826345539) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 1144008871808335916) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 85221681266702) (lf 14832738461) (lf 14832738461)) (node (lf 141304291885296) (lf 1071946878650286116) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8117414155484147122316) (lf 810742500590780460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200129735) (lf 8265105211006091182126) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 9076843028238220197958) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 109960827043907) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 7895990175650529263644) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5704933395) (lf 1008923970718318656) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 747672310303211528) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 95668451000366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 900806791725056030) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 138553498501216) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 8560027921910960783380) (lf 1040507) (lf 1040507))) (node (node (lf 10671546515) (lf 1008922871206674499) (lf 10671546515) (lf 10671546515)) (node (lf 16980091061) (lf 116559775957036) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 1062934734143586324) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 98965710815284) (lf 352291) (lf 352291)) (node (lf 14564270279) (lf 900818886352961588) (lf 14564270279) (lf 14564270279)) (node (lf 16577781927) (lf 972886381565771846) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 1099008059235991632) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208302727) (lf 89620667285532) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 963856087936139292) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771155) (lf 963880277192065096) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419363565) (lf 1062924286098538504) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938927759) (lf 1080962874132160564) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 1134993975838097438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 828747552714588168) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 9445471638550141501462) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026205551422750854) (lf 16107044931) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 819750794927980590) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 747687708499165220) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 9445795906519405789222) (lf 3391773) (lf 3391773))) (node (node (lf 3691372583) (lf 138548129792064) (lf 3691372583) (lf 3691372583)) (node (lf 15772246155) (lf 138550545711156) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 129752774836304) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 9076861061328427384936) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490069641) (lf 89620801503262) (lf 13490069641) (lf 13490069641)) (node (lf 7583834157) (lf 10469621788) (lf 7583834157) (lf 7583834157)) (node (lf 65426780905495) (lf 123158993305676) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 738667310071709708) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 117653516083264) (lf 10134659219) (lf 10134659219)) (node (lf 516123) (lf 9297969755648862617644) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 738675560435449868) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 7969822192339821985828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118759605043336) (lf 10470162460) (lf 118759605043336) (lf 118759605043336)) (node (lf 15369674885) (lf 7896107279136445759534) (lf 15369674885) (lf 15369674885)) (node (lf 1990819) (lf 1153011674963247140) (lf 1990819) (lf 1990819)) (node (lf 3473717) (lf 9076861034940148318264) (lf 3473717) (lf 3473717))) (node (node (lf 860199) (lf 1144030863249358932) (lf 860199) (lf 860199)) (node (lf 1062970472097464460) (lf 116560447045686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 1130533264412213352) (lf 132507057823949) (lf 132507057823949)) (lf 3309935)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 7822194192156302082076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 117653516173376) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 8707529810309797806088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093899) (lf 94568939372588) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025331) (lf 94568603549726) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348821) (lf 123159530176596) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 891790796914212878) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12147925125) (lf 1135019264605519939) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 7822338316140471222316) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1044920335231418382) (lf 6510338135) (lf 6510338135)) (node (lf 141304157569248) (lf 8707836070477622345764) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 855771350710796430) (lf 1080958478233501740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200121478) (lf 8855446057362144362542) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449927751) (lf 891813891691561016) (lf 7449927751) (lf 7449927751)) (node (lf 3391821) (lf 9445840960107865620550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1351813) (lf 117657408552995) (lf 1351813) (lf 1351813)) (node (lf 1062952877763625100) (lf 810733699129049116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1144031961552699456) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 9002758780282980319240) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980775231620) (lf 1008901984982138926) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 963857187447767070) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 139654083887216) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 1062930883168305172) (lf 2056427) (lf 2056427))) (node (node (lf 12282224791) (lf 1135023662652096579) (lf 12282224791) (lf 12282224791)) (node (lf 1135011022027194524) (lf 8855446056262632734764) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1144037465621446814) (lf 747682760361295894) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244301) (lf 8560181054193896308774) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 100065222443062) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 1008905279020466228) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 1062958374113345606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359063) (lf 1153052355081388112) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 1008895937198424092) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1134992876326354972) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564368533) (lf 116561655005256) (lf 14564368533) (lf 14564368533)) (node (lf 1153054011731837160) (lf 8560262102494514708488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783705509597364358) (lf 918834384642531382) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651826838) (lf 9298167906335885885470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 85221278613512) (lf 1827019) (lf 1827019)) (node (lf 70927023792239) (lf 6789149506826970382372) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 12416376969) (lf 17046986878) (lf 12416376969) (lf 12416376969)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 891802896575283236) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 8560181064089500958776) (lf 3522845) (lf 3522845))) (node (node (lf 127005338427527) (lf 954875280852942924) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124504285802504266) (lf 954863182198341686) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722712141) (lf 138004682096720) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408225) (lf 9445804952201567518828) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476770955) (lf 1008895937332641822) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 9371900838335818137628) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 139651667968076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724904574675183108148) (lf 8707754992490189996044) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7748434236364146507923) (lf 1335360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 819749695416352812) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1044920335097200652) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841345) (lf 9002839860469435924516) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1286299) (lf 810734804009386014) (lf 1286299) (lf 1286299)) (node (lf 125358554284164) (lf 9371864819434403758126) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 972886377069412422) (lf 3424567) (lf 3424567))) (node (node (lf 466981) (lf 15033565280) (lf 466981) (lf 466981)) (node (lf 44535523106831) (lf 138550679928886) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057627309) (lf 1130537662458789992) (lf 132507057627309) (lf 132507057627309)) (lf 3309943))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 7046733833) (lf 6641539521041959993372) (lf 7046733833) (lf 7046733833)) (node (lf 100948774286038799349235726) (lf 1008916274136809536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 1130537662727225452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 9298167905236374257692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 1080981565829988430) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 6051198666989325418510) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981046450943836164) (lf 109956397858883) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564843) (lf 94563235004460) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 70926889525313) (lf 8707755005684329529380) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1946329101) (lf 954849992085504030) (lf 1946329101) (lf 1946329101)) (node (lf 43435608825863) (lf 11677581358) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241445) (lf 1130522264866586662) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 1153030364848586822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 86871082557470) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 9371720694350722990108) (lf 7315234853) (lf 7315234853)) (node (lf 12396644407632502292552) (lf 139646433083456) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203773452463) (lf 738665111048454152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293082253) (lf 1008900880973979692) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025301) (lf 7379508364282998194206) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210438565960) (lf 131955757547606) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805189939383) (lf 8560262105793049591822) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7822230220957683957892) (lf 123151745400899) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 954857684640317484) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1107970730014720014) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 9003056033251550101540) (lf 3293443) (lf 3293443))) (node (node (lf 4362330141) (lf 95667175931950) (lf 4362330141) (lf 4362330141)) (node (lf 57730333745223) (lf 138550143057966) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1130531062167699512) (lf 16577798375) (lf 16577798375)) (node (lf 3408207) (lf 1108004263508508752) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 1179715) (lf 2617368583) (lf 2617368583)) (node (lf 7449468967) (lf 7822239228152575868956) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262711230546) (lf 16107044928) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584194665) (lf 7969885227341442498568) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961448981879698046982) (lf 1144009971319988270) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957927) (lf 7896107270340352737310) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 114852675792889672121417788) (lf 7305649325995941199894) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100615985488019) (lf 1144031961552699459) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 138550008840236) (lf 8523358271) (lf 8523358271)) (node (lf 8657838169) (lf 972862741730230294) (lf 8657838169) (lf 8657838169)) (node (lf 3195157) (lf 1107976775717748774) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 112159850332224) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874296258696) (lf 109963242962996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461640) (lf 1130537660177088582) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178841) (lf 9003074076237361938520) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 1144000075715338268) (lf 1122313) (lf 1122313)) (node (lf 4362461229) (lf 7896125283639350624284) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 138551887888456) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 9076842994153359736840) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 12215148598) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 783720897457799212) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 1062934733338279944) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 8707610890496253411364) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14564139157) (lf 810733704497758236) (lf 14564139157) (lf 14564139157)) (node (lf 581699) (lf 963865983540789294) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885)) (node (lf 3277089) (lf 1071957873766563896) (lf 3277089) (lf 3277089))) (node (node (lf 8486322024707295297670) (lf 117657408553038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285802504204) (lf 1144014369366474806) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68726792233005) (lf 1044953871208480856) (lf 68726792233005) (lf 68726792233005)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 8855148809891132719132) (lf 7046897673) (lf 7046897673)) (node (lf 100949364644899552838074382) (lf 954875276826345536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 783720897659125804) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864357) (lf 139648446742556) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 15033172046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 7305649321597894688782) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14295408787) (lf 1135017065582231619) (lf 14295408787) (lf 14295408787)) (node (lf 1466523) (lf 1080958476085624876) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1130504671069667342) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002337) (lf 9445624768634053771300) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 990878240020267148) (lf 10604380190) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 8265096203806836424750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 1130533259983028262) (lf 2007269) (lf 2007269)) (node (lf 3162439) (lf 9002983994349209714758) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 98965710725172) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 7527055294175667142684) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 14227767360) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 9076536749378697986056) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112710479093893) (lf 95668450885678) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 7896026205547059920926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 131956428636256) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 7305649324896429572116) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256632915856606773254) (lf 138546787237955) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107741) (lf 11543363628) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 137998642053140) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 9445831934216913190948) (lf 3547567) (lf 3547567))) (node (node (lf 158336117096476) (lf 1135002773273673774) (lf 158336117096476) (lf 158336117096476)) (node (lf 48933703852041) (lf 819754093462863924) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1098979471933243419) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 1108013059601662032) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 918820090991345692) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 17046683712) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8657969257) (lf 9445624753240890982408) (lf 8657969257) (lf 8657969257))) (node (node (lf 96216999387275) (lf 954862087988478004) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669463) (lf 963857187447881758) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1130493675550572552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664395965) (lf 8781388851895389683734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118208171532423) (lf 1135030259721961539) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 1071941933532561430) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 9076843010646034153510) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682161262724) (lf 123154966773824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214667) (lf 117659824472116) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 138003205521488) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 9445840970003470270552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490004103) (lf 86865915412510) (lf 13490004103) (lf 13490004103)) (node (lf 7583834159) (lf 954848888547295260) (lf 7583834159) (lf 7583834159)) (node (lf 48934106488855) (lf 9298113888429124780108) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 9445795890026731372552) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948680) (lf 112155286855744) (lf 9731948680) (lf 9731948680)) (node (lf 499739) (lf 810742495222071340) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1107970729612066824) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 9445480653445977653284) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118759605059732) (lf 918820095554846748) (lf 118759605059732) (lf 118759605059732)) (node (lf 14295834757) (lf 1135002771931004974) (lf 14295834757) (lf 14295834757)) (node (lf 1892515) (lf 1130534359360454692) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 8707908139066776682552) (lf 3375413) (lf 3375413))) (node (node (lf 7046750245) (lf 138548129792078) (lf 7046750245) (lf 7046750245)) (node (lf 15906611405) (lf 112162400469046) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639757) (lf 1130534362850115672) (lf 139104127639757) (lf 139104127639757)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 774704902110019612) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 13690830912) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 1153059509825962102) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95117487743115) (lf 94562496806956) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 774706002561171486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 17046683726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 963882476215304259) (lf 10537312389) (lf 10537312389)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 137998239399950) (lf 16980353181) (lf 16980353181)) (node (lf 141304291885280) (lf 1098968476817162276) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1302559) (lf 94567664189484) (lf 1302559) (lf 1302559)) (node (lf 117661167575174) (lf 117659421818926) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449944167) (lf 1107976778201088038) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 9445777909713082318918) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155205) (lf 112159850332227) (lf 1155205) (lf 1155205)) (node (lf 1062944631225090188) (lf 8855220867485170778140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1080981565829988416) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 7969741112153366380552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7526974222789667537028) (lf 95662746656814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772698647) (lf 918821190502973470) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 139653010145376) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 7305739396888977145876) (lf 2072827) (lf 2072827))) (node (node (lf 12282159251) (lf 1080980466318344259) (lf 12282159251) (lf 12282159251)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1130533258775068692) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 8781478932684030279718) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 12080775220) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 98961281515572) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 1130522267014070342) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 1108015258624950352) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355786375) (lf 85767142006812) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 1008892084880932892) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 1008916274136858696) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363561) (lf 1098953083654373384) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96217938911371) (lf 12080930868) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130504670667014152) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 8560036930209727168534) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659209) (lf 1135039055815114819) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 1130494776941264932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 9076870032243798425638) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952352403462) (lf 139647641436224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128656552321162) (lf 139650057355316) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040943787) (lf 130849266335771) (lf 16040943787) (lf 16040943787)) (node (lf 3539291) (lf 9445795942803289505896) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900799099506311300) (lf 86866653634590) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 925761) (lf 7896161312436369653788) (lf 925761) (lf 925761)) (node (lf 103367511432038939215151174) (lf 9298167931624653324364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415253) (lf 7969732107153134878732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 123156241842240) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 9371756731943835041836) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 8560118002699601379364) (lf 2105473) (lf 2105473))) (node (node (lf 237595) (lf 1144000076923781148) (lf 237595) (lf 237595)) (node (lf 125358554317000) (lf 109962840309806) (lf 125358554317000) (lf 125358554317000)) (node (lf 1089999768121016482) (lf 1153059504323035172) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3506485) (lf 9076870042139403075640) (lf 3506485) (lf 3506485))) (node (node (lf 3825524745) (lf 1008923973939626070) (lf 3825524745) (lf 3825524745)) (node (lf 44535523139655) (lf 9371909859828724056118) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823917) (lf 1071984265065775208) (lf 132507057823917) (lf 132507057823917)) (lf 3482023)))) (node (node (node (node (lf 729663413244969092) (lf 3506559) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 123151745400896) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 8707538817509052563464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835723) (lf 94563235029036) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447573) (lf 783713200876404766) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 131955623329876) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 7969885230639977381902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295408773) (lf 1144026463994478659) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1130531059349127182) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 8781623046772594769956) (lf 3195139) (lf 3195139))) (node (node (lf 999886538786652302) (lf 11543904300) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130512370469748792) (lf 7449927719) (lf 7449927719)) (node (lf 3440973) (lf 1044953867785797712) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 117657408553027) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 1080987063388209216) (lf 16309182611) (lf 16309182611)) (node (lf 7584211049) (lf 828737103596027912) (lf 7584211049) (lf 7584211049))) (node (node (lf 7527046286980976582788) (lf 1008901980485607470) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104730989123407855654) (lf 1008893184392560670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 9372081028500401651824) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 1098959680724140052) (lf 2072701) (lf 2072701))) (node (node (lf 14429708439) (lf 1144030862041055299) (lf 14429708439) (lf 14429708439)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 828747553654112278) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 972868784883367974) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 954863186225037366) (lf 1466531) (lf 1466531)) (node (lf 15638143177) (lf 12080119860) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 1130533262130511942) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408215) (lf 1153056753127964752) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 1080953531236483100) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1144000075715313692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 8265105225299742343240) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990184) (lf 8707836055084459556872) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 783713206245908618) (lf 100060793167926) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653868811560468630) (lf 9371954882630858309662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 137997836746760) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186634747998) (lf 7305658340891777351716) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14563860617) (lf 17046683715) (lf 14563860617) (lf 14563860617)) (node (lf 17114325151) (lf 900815587818078254) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 1130512369127571492) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 8707755016679445807160) (lf 3359007) (lf 3359007))) (node (node (lf 819750800901554310) (lf 13691387980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249052440094493458444) (lf 963870381587300406) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722662989) (lf 134148203872283) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490145) (lf 9076897092324469669996) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624254603) (lf 1008893184392585246) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 117658213859356) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 963886874261880910) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 1062926485121794060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 548928) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 70927023743073) (lf 9076626836764408348708) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1302683) (lf 819742003264143390) (lf 1302683) (lf 1302683)) (node (lf 125358554316932) (lf 954858784151945262) (lf 125358554316932) (lf 125358554316932)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117)) (node (lf 3473719) (lf 1044943972181082182) (lf 3473719) (lf 3473719))) (node (node (lf 303113) (lf 16107307120) (lf 303113) (lf 303113)) (node (lf 61028331806735) (lf 139650191573046) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 1108013062084804712) (lf 139104127590573) (lf 139104127590573)) (lf 3342711))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 466953) (lf 711654507326717980) (lf 466953) (lf 466953)) (node (lf 100949364581849158054887438) (lf 13422362688) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9298240007368015970476) (lf 1108015261108060268) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42333143932939) (lf 10603749406) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 14362001486) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664330421) (lf 6051207674188580175886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645083369476) (lf 954873077803057219) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 954857684640202796) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 747682759824424974) (lf 16980386013) (lf 16980386013)) (node (lf 70926889394241) (lf 8781541981979301953572) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 85837127663780156267462668) (lf 963857191340261406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687948871) (lf 1135002771931119662) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 8560262136579375169606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 86871082819614) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 6715398554930970476572) (lf 7315234829) (lf 7315234829)) (node (lf 12396716465226540220488) (lf 963886874261880896) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1144046262788374758) (lf 8560027915313891016712) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112710479126669) (lf 1080958479508570156) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936804533563976614036) (lf 810734799580200990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549287205854937160) (lf 9372026971011221946454) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280365782) (lf 9076861011850404134926) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1237015) (lf 131948912164899) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 963864884029276204) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 1130494775867523092) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 9076843009546522525732) (lf 3449251) (lf 3449251))) (node (node (lf 6509813789) (lf 954858788178526254) (lf 6509813789) (lf 6509813789)) (node (lf 48933166964745) (lf 139649654702126) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1062950677531951160) (lf 15638257863) (lf 15638257863)) (node (lf 3440975) (lf 1062977062656868432) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764852231) (lf 138548129792067) (lf 4764852231) (lf 4764852231)) (node (lf 7449468943) (lf 100066027552796) (lf 7449468943) (lf 7449468943)) (node (lf 12544200349672429731860) (lf 1135039055815114816) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8657969261) (lf 8560181037701221892104) (lf 8657969261) (lf 8657969261))) (node (node (lf 9961593105863866925062) (lf 98960543318068) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091751) (lf 109961766567966) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 698139315229851656) (lf 761883) (lf 761883)) (node (lf 114852565098911132447113276) (lf 738672807629848598) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118208171532435) (lf 1080987066810892384) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 139649520484396) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 1044920335768289302) (lf 8657838161) (lf 8657838161)) (node (lf 3277077) (lf 8560262118987189125158) (lf 3277077) (lf 3277077))) (node (node (lf 810742502000967812) (lf 9664315456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1107994370387132486) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211609) (lf 9076861052532334362712) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1188989884648439812) (lf 774706001822973982) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7583686701) (lf 8265060165114212745244) (lf 7583686701) (lf 7583686701)) (node (lf 65426915254355) (lf 139651399532616) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896691) (lf 9445777875628221857800) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 12214362166) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 7895990184446622285868) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 8781397866791225835556) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14564139145) (lf 819740903752515612) (lf 14564139145) (lf 14564139145)) (node (lf 614467) (lf 1008901980485582894) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1130531060825522212) (lf 1876131) (lf 1876131)) (node (lf 3260711) (lf 1098979471933440056) (lf 3260711) (lf 3260711))) (node (node (lf 319525) (lf 123154966773838) (lf 319525) (lf 319525)) (node (lf 15906480331) (lf 900819986267308086) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 1130531064315183192) (lf 139104396091627) (lf 139104396091627)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 44535523156041) (lf 963882476215304256) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 1153055653616320539) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797112474035109892) (lf 810742501865848876) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 9372080982320913285148) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 1144037459110920270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 738668409583337486) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516339626131) (lf 112161125417036) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 11543248940) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 891797947900542990) (lf 14832803997) (lf 14832803997)) (node (lf 141304358904033) (lf 972867685371740196) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 990895282651873428) (lf 1144001176435408926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821732469624815622) (lf 8855392014166615818286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1071947981182058534) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 8707908146763358076998) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122437) (lf 10939924544) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 783712102304301084) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1135023662652096576) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 9445471630853560107016) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112711552835717) (lf 900815593925050414) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 8264961087021922041886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 9298240000213807661152) (lf 14564384981) (lf 14564384981)) (node (lf 1144050110474928310) (lf 738671708118220820) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10256777031044682629126) (lf 139646433083459) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058221) (lf 1144008871808450604) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1044920335634071572) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 7305739406784581795878) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 98965710700596) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1153059505665212472) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 1153049056546455632) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 89620667170844) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 85767141982236) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262711230484) (lf 1144052852273938496) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584161873) (lf 972852292208951304) (lf 7584161873) (lf 7584161873))) (node (node (lf 87420906365063) (lf 963869282075697204) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418967) (lf 1008893184392675358) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 747682759421771784) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 9002749780780306956310) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782210711) (lf 1144037459110920259) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 819750793988456494) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1107970730551590934) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326231) (lf 9445777892120896274470) (lf 3326231) (lf 3326231))) (node (node (lf 8412526040113556504708) (lf 131951059927104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 123157382692916) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 127553751547984) (lf 16040960235) (lf 16040960235)) (node (lf 3440987) (lf 8781713156148537688168) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9731907717) (lf 900806791725080606) (lf 9731907717) (lf 9731907717)) (node (lf 532525) (lf 963856087936253980) (lf 532525) (lf 532525)) (node (lf 65426915254295) (lf 117661435084876) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 6051171644292049518604) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731932296) (lf 10939383872) (lf 9731932296) (lf 9731932296)) (node (lf 1007677) (lf 8264952087519248678956) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 1153006725885853704) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 7305739405685070168100) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684649324680) (lf 85771571281948) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14295867525) (lf 1144009971319963694) (lf 14295867525) (lf 14295867525)) (node (lf 1990891) (lf 1107975678689460260) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 8781695115361749106744) (lf 3391797) (lf 3391797))) (node (node (lf 466983) (lf 139647641436238) (lf 466983) (lf 466983)) (node (lf 14832738445) (lf 963870381587415094) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 1153059507812696152) (lf 139104127639725) (lf 139104127639725)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434569) (lf 1135019264605519936) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 8707493781512778776584) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112709673787531) (lf 900814488306475052) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 8264916051025648255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 8855401042256591503444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 9002749776382260445198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147990677) (lf 1008918473160097859) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150015983770) (lf 8855337969871575646252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9298167940976408625308) (lf 972862741193359374) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1157564759124345056) (lf 1107975676206120996) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 2080563215) (lf 918828891647868972) (lf 2080563215) (lf 2080563215)) (node (lf 126457260597382) (lf 9298122879135705120814) (lf 126457260597382) (lf 126457260597382)) (node (lf 7047274567) (lf 1130538757541249062) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 9076861042636729712710) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 9664315459) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 95667980976156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 14362001472) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 8560036922513145774088) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 954858784151855150) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 86866653610014) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622493385) (lf 9372081019704308629600) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 828743700665794580) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 14228414548) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1153059503249293332) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 9076626837863919976486) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 1135006071808557108) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 954862082686713908) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 1044943975603830854) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 1153051255569743952) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10134610055) (lf 954848888547205148) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 1080949679992602652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832836821) (lf 1080973869248528456) (lf 14832836821) (lf 14832836821)) (node (lf 141303419347177) (lf 1107960283043332104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 117658348077086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 1044917583902015510) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416376981) (lf 16912769148) (lf 12416376981) (lf 12416376981)) (node (lf 17114325175) (lf 8264961095818015064110) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668568) (lf 828752501791981604) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473693) (lf 891813886658396216) (lf 3473693) (lf 3473693))) (node (node (lf 100617059360903) (lf 13422952520) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 918834384642506806) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 130852286480464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 9445804950002544263272) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 954849988058832926) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 131955086458956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300565) (lf 8560027917512914272268) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013723795) (lf 123151745310784) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 819749694476828716) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 1130494775330652172) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841393) (lf 8707691955289546227748) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 253979) (lf 774706006990356510) (lf 253979) (lf 253979)) (node (lf 116561924391044) (lf 8265060175009817395246) (lf 116561924391044) (lf 116561924391044)) (node (lf 1876069) (lf 828753601303609382) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 9445831945212029468728) (lf 3522869) (lf 3522869))) (node (node (lf 7046897703) (lf 1080981567977685078) (lf 7046897703) (lf 7046897703)) (node (lf 61028331806795) (lf 123157516910646) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091597) (lf 1130534363923857512) (lf 139104396091597) (lf 139104396091597)) (lf 3195253)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 8264916049926136627228) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 131948912164928) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 6125057697579801018376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321394720901) (lf 954857684640227372) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859493557) (lf 783713201815928862) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 138552693194836) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 8560181040999756775438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295670933) (lf 116553870327875) (lf 14295670933) (lf 14295670933)) (node (lf 4362575901) (lf 112161729380396) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 9076770951952484466724) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459926) (lf 95667175817262) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852103) (lf 9298167915131978907694) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 138001057972280) (lf 7986798663) (lf 7986798663)) (node (lf 3457357) (lf 1062968266563715152) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006706695) (lf 123156242235488) (lf 1006706695) (lf 1006706695)) (node (lf 3154468903) (lf 98966515908636) (lf 3154468903) (lf 3154468903)) (node (lf 1089988771796639890) (lf 15033172032) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8657969263) (lf 8560117987306438590472) (lf 8657969263) (lf 8657969263))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1080950779504230430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638600) (lf 139654889193596) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 70926889558125) (lf 9076861015148939018260) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 14362632278) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 9298167914032467279916) (lf 4362592311) (lf 4362592311)) (node (lf 6510338137) (lf 891797948437413910) (lf 6510338137) (lf 6510338137)) (node (lf 3211535) (lf 1044926379995037734) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 1008906381753581622) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 1135006070465888308) (lf 14564270217) (lf 14564270217)) (node (lf 132506789388489) (lf 1071965573368102982) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424599) (lf 8707908156658962727000) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 1080949679992627228) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 7896107269240841109532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832803989) (lf 117661166649416) (lf 14832803989) (lf 14832803989)) (node (lf 140753663541484) (lf 8781623031379431981064) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 783713206245908614) (lf 954863182198366262) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 972862740790706184) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634616894) (lf 747687703466000420) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14564139159) (lf 1144052852273938499) (lf 14564139159) (lf 14564139159)) (node (lf 1144019320927797406) (lf 918829986595995694) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 106994141370981130044981282) (lf 90170356006948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 9002902921859335503928) (lf 3408159) (lf 3408159))) (node (node (lf 1035927981531652258) (lf 1135019265948090444) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124497688531386380) (lf 1008906378532094006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68727060930637) (lf 134148673929296) (lf 68727060930637) (lf 68727060930637)) (node (lf 3514795) (lf 9445831973799331790956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476787339) (lf 1080953531370700830) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 9298122869240100470812) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 1080980466318344270) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1098955282677628940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509587) (lf 138546787147840) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548443) (lf 9371765739143089799212) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 1062934733606715404) (lf 6241755165) (lf 6241755165)) (node (lf 70927023743041) (lf 891802891542118436) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1269907) (lf 86871082795038) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 963865983540903982) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 91269867634726) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 1062958370958999622) (lf 3506487) (lf 3506487))) (node (node (lf 860197) (lf 16912613500) (lf 860197) (lf 860197)) (node (lf 61028197556295) (lf 918844280247222336) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42d43c880070ff21d0406241e383c61d16017807483c7078c0ad8ec683c7078c76f85a1009a1fec739836502ce05840378f0f1d5e11b40788027030a0e3c3c788030e8a041422084431e2a16041bd47fb81c63a3c164c1972189078e1b281b90b520b240f190b11d8e0acc1658f1500963c5c332859f08e61fec16d510980e62742883c50f031944162e185630c55440e2c091018b4a170a87fcedf03de3bc210cc5c30aea086430d825ca1fb3bc487c81ef1dbd43ee0938d5f1d1e066c0cb898ca1f316a487bc3c121c543d6400874887df00d41f747fb8f2a1fec34d4299853a0a6418b50f381e204c2878c56d00390fbe1f8837887d30fbc1f484eaa1df121427550ed828605c2335c66b062d437e86f8f108007167c00147fd8f121ff2875c5a921c11f8640187e10abd43a63098cba8ff71f5c3fd50e78372078a86fd0df21cb169c1da90e38b06171a3f9c7950c2e1f5c3f950df9dfe081c77890df21c307c476f400380820d942368003071d437e0208365037216a416481e31d8e0acc1658f1705b611cc001c78d0f2620043f8872f0e9a019c0018130a1bb0b2c0f150db8b9e18aa86cc6510b4618aa86bc6510c55434601c90d0a1ab16a416450d3803e008c757845b0b0643461de837aa19f0d942cf846b071d433635590cb86ba432629c819ea18f002c2c6845906f543160b381611e1e3abc23680f12169430e2b78630a183417c3f250bf93d627f43078a00892b0edc83344938926136424a50bd80c240d285dc4af086a124285cc6670b1a15d285bc58d08b241a285ac365071e04bc856879285b7167c239838e85b30b6418182daa167010c0cb812ea16316042e350af8ff21d02856c7f10e990ac602d8396855b0ac417d82aca157140c854c52f0aa1409e0309026a14f04f429b8490a14b04642878462977f11fc1c94aeda14a2efc1958aeca14b0c8418d831d15e51a4e0db8033038d1a3e33c8a78896f140c25b85508c171a4c2b2868e8c0f182c2b18606a147141c38885548ed320343fa8768a143154429887130aad115622a84eaa13f199c346509d8cce163434641e586aa0d640f2509b86a60b4a84cc07901b5425e03c80b68d5f1adc35a87148d571aac2b586aea0c30bdc8308804a00b05f480284ea8ab3140c282837c8aaf15642678556903f207c3c3c2f70f161e1a84ac2bf10321dee3ff877aa1270b34247419182f60642848c5330aa1423e03c80b4a11b06040bd80b4a11710dc33850898f1e1fde40187f6a10f01e406c50858376084c00e50838486267a840c0170ae941fe2d0838d86ca0e3283ec365009a0e3a83dc27b062d41e60dc85af0ae911f607c847d087d17061e085c0a0ef090c4d2507588a241a2839d05f0f5941c63c688010e5d41be1d783a119b141b6222906b90161ed63ff87b4a0d30efc833c02f06f541962ba86b90cda13aa831c5a30b85418640a8780a0bf20043c646c18d621b02334c6b90cd213aa82ec6870da5416e1e484f107b902f629c835d0de102e605c800d017918be1aa862ea0b31adc29a86a30ddd415e341867d0ae90f9619585e50d89067e0be819e87bf0f7c26283e4a0ab13bc2508548996f32dc6218c3d0dee310265bccb719621bec6574cb78dfe1c1465b46d58a221b52829c4190dfa183c7dd50518d6a1b4c36a86670b0e15d2827c1b7005a163c15181cca09b00e41bb471f80121c7c38e448b80be122a825c8130fb1122e245902ea093160c1ba42c983720b240f150478b02170a22bc45108ae13aa822c283062d410e28583f28de71adc3795041836e00ec00e4777886a13aa1f6c3b5207100162c483ed06f9000600280010eed40fe40187448fdf20043f74d219a463484275503d8b2200ec1bc4777820e1ddc253503b8cce1ab281cc5a7072d020e0c08082a06f1fac3e4c7f10f913fd600c81528f533fd43d450358b6a0e5a819c5b303c53fb62848fec82470cd40c741118246044400e411d821a047400e5031842209720c7c50f031d40be2d8839aa05b16d41cd502b8bf208da39dc7f90e751e8e40a87a28e8f1fc43a347c78cce1a2a3bbc7c70e891cb63968776a0531ad436a50278b6a078a3ddc8150f75406e80d87ba8e531ca43d447c38f76205440247bf8fbe1f0a393c7270f7d40963e187df0efd407e0bd901e8f8f200c3e340b18a2602c2811c13d02e1407e28a901e8ddb1adc376502182fa060406c501f8672064280ec7710ffe202a80dc8150ed940661088258a02f16942e045cb8ac21aa22e4c5c90ac2172a313c56b0ade189a80ac5610ac6189a809c72b101d40464098804a01f0b741858260a01b06ec0de8316a017084411b5009828605aa803c6b5066e17fc36b4ff98d623fe27fdc33f1ff51d4e4048752a00b03e40cf476f90121dba801c42f08f1400613d8fff84220cbc18b4ffd8662045c7f34ffb84f20afa7fcc5010d853fde08f81728c5f05f409d819e8c5b16341bd40df8c5a15a431740dd81ba004c06f4ff58fea206a3b5c7f50ed503ce079801c834305f40d04ff3886a118a403c809100d1d7640a875c9fe320743b0c7df0ec1204e40a88129fdf0cbc11940b182f602c47f6c33503211cae39587589fd715bc2b183390a2a3f9c0c786d7022e1a420c7c17b0232063a7f4c56f0ad205f40cf813d02761ab27f3c17b031d3f962eb831109d5) (q (ReplayFast.packedGroup 6 0x2a9a862c3d1010542d66ad8d5d09d539de76583a11d8906c63fa816720b2058c83f83650742011c7658e771dc63acc15a80f1032e01dc01381b1025a42b4004500f86a6403a855c1971d95422e792828f136541fe781905920e707dc76e505d832e3b0a7fccedd03de3bba77ccff91ddd301678181f31db910960178051000630141ca842502ba056c7798e8b1dde150c1cf83fb18aa155c8038ef9025e416e2e487910c66416a212c051072a3014001815d02b61fd47798e8b1dea3bbc2a180470b2e0fec1c687910f5e10ac212864307ae3c7477b502da05a3b7a82dc7af0855416677a83a11ddd40d674983a11d1940ce2cb864f071a40b6839842a9ff73a441d58e929fd7193c3208f229e3b16241bc4c0580a2000c1ca815d1e3a3fec602855718b2401c7f54c05872a400460283fb1d22150c62e81ef08d63a241688e98980b3c041b085431809401e32a85c8a0030d846004ffb80063fec7fc83fb04123a4a7fdcc530ffe0b447fc82091e3211ac7934ff984123c0a7f6c2091e313fae4048e8d07fa3c1a78ec0030fea43e439bc7371d630e7c0f78ee08e6f07bc76e408f8e6e3b747468ead1ce23c1c0228077030a009c12483fd011d1cde253839f10123a447708eb11cea3c7403b8185004e1cda047c0c7011e1ce439f4fe581260072313c6270d4d3c5e29981a0902b14240c6480987f60fe474a47f58fea3c041d08f189007136423147ff841207bc77147f98b5e07823a3c74700111fd61d5839f1e051fc62da83988fc7169c1cc47df809642d20f2c17d03c91f7635d8fe48faf1aec7f542db86ca0b6a1f2c6b107c91f5635a905c8fa7104482d46c78d621b1a0c3c175030d1e2e1708ffa833305dc0cc438f86ca0e3a371c6b30dc51b7e35986de8dbb1acc36e46c38d621b0a362c6b10d891b8635986e08ec71e2c3b1475b8f161d6a3c1c7df0f051f463ef87dc8f431f7c3d047258fae1c923cac7d70f291e7e3fa879e8ee31ffc3b8472390121c8a17bc80905ed1e6e404879a8f9720543e54779902a1de23b2c7f10ec91ebe3fc87ae8e73200c39c455f8fc6157a266c7d509991f3e3e784cc8f9b1f4426647cb8f9613323c1c7d309991c8e3e684cc85ef1e0c17b40098e460022390c72100111c9639280089e2b168402683fb07193c4e0bd91069e2316b41c9412f808e04ba787c50921213bfe25690aa9de31ae48454edf809a41fa36ac6b50da93b1e0bd8fec81f705fc07d46718d7219c210dc1bb04351bae35b86ea8ddf1adc37746f18d6e1bc20f0c1b903c1077e0dc81de831705ec0c5418d82f606320c9c17b0325073e0db81ce839b06dc0e641c9836e07220e5c1b7039507760dc81dc8baf1aec2eb46d38d6a1b4a368c6b50da11b3e35a86ce850b06f414241c7836e071a0cec17d0339068e0be81a2833705f40cd46d78d6a1b5a757c32d1ff10b4602e82d09d1f017486a4e2586ae416205ec6b701791a6e2889006894f011c0268e88818306144b940038182129c001815b0d3508ee099801c846b08d417e823a900303f40b644a79002030476384a700963bfc02985b5072e0edc06044a79002030425380530b6a357e1db83969003200476f4bbf8b620e5a400c1f300051ff62d683968f67015481a43ef8b120fba3c2c35320011d663ac82f70fbe1e123c6c05303a91b9637286aa894f0304253800302c21a6a3a7c3d107e50b161628316894f000c77f874f074a1ecc757859706ca03040ad8ec708da43141c7802f0f1a20043e284a70952110422181a91e2a1634884837a8e9f03043a78f0e8263199423982bb02611d9e2d587668e9f059c3d940c98f2242bc064469b84123bc2098c1310d361ff43a742d183720b4481947b39de2082400141e5837207940cd42cb83720b2c2d981de83ab06e40ea47978b622efa3c4c8090f65117e030902c88ab117c22a47678dca1a9a3a6c05b073507562d990dc8183389410580039e2203042d38003073a075438e8e248913122487747498a16118a39ec5a70e3b01541cb41d58e923c42060ceff00063c4406087891e1e0e9c38e8e251dbe43dc0d8804d0b42168c2d2815b02c23c4c78b8ec71d5e11ac07882bb02621d343f88767048a075239bc08f04921cdc06388010e791e260b38f111c4a1d2687587488f030064070474980063c441ce90e28593160c16447358e1e1cbe29885548183030487f471d80063c441d390f91c4915761b0828f15450b2622d90d084a716a42e341e3902a1e0417b40c19e2243e486f400383c6000c02a8e2500c24382001c1e31dfe157400180531dbe013c028803d1d1e3b1c2d082c880073c4400181e2800f199c353400380063b7c0f88e248007157401e801700ba016477f8ec71c4a3a3c0608f0f0b5203b400182b303be08f4003859b1e26094c87d40039d8e3a3c0cb8d5f00063c5c16581df12fa0d640cd40c18b52434c0b28eaf01e2019c39a80c10f12119423987971e2e04bc1658f130d5a1aac0ef85650c42170a2aed0df00a643fa1c5c2b3025904be2cd84010719030639788010e921cd43c487970e62200c38e8365071e04bc1c5855d0182002286fcef1040e3892813c78d10021f1425341e3a1be389478881e31ce7169c1dd83968ff706e481341e39e22437c71290fd1dfe0f040f147418b0219548314007808e0d942368197071e) (ReplayFast.packedGroup 6 0x19544fb827513951e36236804b0b2e08241c78e8b0f26058485690f31d091d96211808f00e62ecc746804502ba0b447488e9908d627e23a1c27b054d16562d981e0894b1294213455d832e11cc566455b8eca1d0a230c46106f9108e047842300060fec03989ea894f15a430044a58b2a1eb43d787ef0fd2185c2ad85ba8847023c3ef8423011e2ecc1e08f028847023c02285b7176601cc77c878d02b63c2c5628ec4808b0114744808f08463a441e1855d1d25108e00180450a86023c74484a51d1a129c21181ef1d15189e2d58626894b0eec0f98e92856b168c2bf86510b850116001808f00e61e441fd80450782443c0ad8161056a3b02022c791011e1f241e0816102b6059c2d0837f011e0e7425280450f891f2604783c1221d1e4604783c117663012252c1f31e31108e2d0839d00e2056c0b08e871d0a11b41c787910f261ebc85687c921e6129415982bb0882110c74c8e970782163481d8e9306fa16ac1eb8e95101218ec21147df877e0edc78047c59d9642ac759846d01e21f7a372c57f0b85192e23689e48957107c4fe44a986ae0c5a215c5070d9d04b617e8190808b011424c808f073a000c039815b02c210ac1fd8f0721d63b147568197025a43fc4fc412d81e216ac25484ab0f8a1f2487a87eb025a0acc372903b1e1a3c2432589e78af216ea254c44108863c242c6903b0cce0ba4348442b873a000c15a84991d8a3aa478a85430f221e4c3d787c9085612a4255863b0c962d4c2218ecd1da6279c7674bc38b120df215ac19705692ece1db808e975b16b41cd4ac588de27e2561c35d154b14e40d04113822603ea4f3c6670ecd26fe17c82dc931700bc3fac58306f107962cc85a11e0503262d285c6811f023c3fa816302ce03247428e8b06c207942128e930b5242c41568e97051e2eca212c2091d15079674581ef1d1103263fa816702c606c404784250006262c4f383fb019216a40f290b122160ab47f68bc28193011c00183fb137e2a9476d905d01912a960cb8ac303360d545f382e51801279e7628ead1dde065c7fc85a903ca42c41568f09051e2a924c5c16700063be41fd89e700a6262c8858ab383360d541ac81dc93cf059c88747f58362279c74684251d0e3a4423687f5011e000c2a18c5d0aae314c803880893cf1fd40d8808f084a000c5d681e515661e344f383fb1d5639dc78f819708e62b12755cb5318a52ace0018ab307f6442c8008ec295673b14777819706c22aca5d6c425011e06c43fa800313ce0fec0238bad1cee3b840cb80c99e2a090c0644e77a20e000a5d6c3fb1d923b042a1905b1e29279e3ff89e6937f3b0c0f78ec08feb06c4047842500061fd47438e9321fa3a423fac7f50362023c2128003137e1e344f383fb18a62d4c88384731e3d2d4e764846b1da1279e7628f0121d643fc0cb8c5d21de2b124dfc00313163be48838ef293173b0c1048eca8feb06c4047842500061fd47438e931d123a447468599009a11b487d47f58362023c2128003180a1fd488387368feb3b040f98eca8fc709f407d47379e3207cc77042b59306066c0ce90ef05f2133c4f38fe72229023e2128003011e3a1c39b90351d1a0e7c748816302ce42dc87c8e851d163a5c1568e89051e0ad4758880917591cde02a87e30fe23fec7498e890abb059c0fb8e8a82632dfc0948b52800f1694003408f811e00a400181b10262058c0b087f521ba160c1bd8379021a157403480970e6e200e0dc801c8abb000c21290d5032e1fd44c5819b033a43bc29c83550d5626fa0f2c0530b520792098c1b1011e00a421280031006059c85b855d0b060dec83a84b902612eb65d682d90fff169487b41318b061ffc87c802906f2065c0988069012e029c2e3856d0b46007478380fb0606066c55b8a0b03562b3a098c197008643840cd819d0a720d5435589bf1dde3aac77e8edb1df603c42cf81308fff0ab47628fed07f62f222aec80302ce42dc15681b1000641642ae806900a641fc1d083fb21163aca2aec803216e109400181b102ce0ab482c8e77032e15740cd835906aa07743ff49bf93d610541fd89bf05723c2a2aed0d107423ab42ae8f08a2270a0407d48038362023c014842500061fd486a81970b060dec1bc88031d623c1a401c50b0fea05b4401911300d2260c0cd90ef05f2279c0c79115938e06ac4b75113805201d404b91130039200e2b688732162200c0ce51138872444607d828104fa0baa887c7ff1dea07cc76d510d8a260632885c1971585315662a90ef1585442626d8550a20f0fec2368c52a1ff11b42378f0aa1fb3a34025846d0b2e43ee1c787930f92150c2544fed9d523b0c1478ece9de73fb477950ef8a660672047c08f01d6275a875c5431e013c1e1fe83fb1e0d39be230862c836301541ca408f805e000c0d8858306f6023c73790d31d1a0e7c748816302ce42dc7428f13055a3a2c74b8185051e28fa869c0550fc5023e00190d300d20154029808f02ce43ac7fc408fa1a6014c02a802f0362160c1bc83d7011e3ac62d190f6811f000c04781611d6143ae1fd89eaa1c3260c20a89889d6343747588ff8a1bf14e40d1498b8006260c20b841507fa0fec4c589891e0e19542ab50dd9dde0e7c77950d59d920e7c76241b1884a000c869805500a606c481a50d3805e03ac03a50d19e063c9475983fb051e))) (q (q (ReplayFast.packedGroup 6 0x1a5c13c881e96a70d645a94e958b620e4a749c7a908053a4629483c91ced3a3633486909d1709e4744c3270cf2040c14a87750ee21cac40581870d8e02142ec82369d0f18543704e858d2e3292741d01d052939de37087a9081139ce157830b046539be3dd87989cd71e8440e4e098f062072703c7b50889207e40f86e298bb18541c08f9898ab14a41c08697093a10bc23a4c058d2e1b7a58ac52f16292f9e19184f701162ece081818696a7034c78b4b178972140c2a94b15895a154a566c7bf10392b162d8871c95671e844074a5f87aa13aa4fbc80d0f3e0f824fac0a50321279e23180391e39209628481908f67017c1ca47af8b0a1e0601681ca8e7b0eec8694189806204940bd818909d503ce02b80f28e6301e4077403d81ea0a1200fc0570f02054a004c01f007a0024047c059011d1c7e2b78690884f1644412401f803e00267a8800903e239aa097c0370ff1007e3d98fd3003e0024735803d0e7a161483141078f7a11d2078c03506ed00fe2c8803b06f9007e31980091cd63a9c3d98fd31f6a007c39e8e091c0e1c7a00fc12f1ee63a3c76c801f001239ac01f800b00c23e5c1d183fb03fa3cac2c287f9039a019c75f82870e621ccc078903f0f5e041c213844107ae0df24e5c21b062d17562ea821a907715bc2b18690904b00ec1bd471f80761c7a400c0391cdd00961f0879f0f99008e084801c803f0024735801f004a008c7958ebf0ff316143f6c2a103990f3e1e785d68fd7160c3f4c3bd0b8d1f7e2d383b5216100f601e80091cd607f401d8f2a8773169c1dc85c68f6700241058e6a8f2b16d40f047918b36010401083f900920e3201ec0091cd600f439ec1fd1e5500f60048e6b025e3dcc01e81f11ea104be00482071cd500f67ec8fb5001239ac7048e0704163f4c2c2871f039a00f4030805905423e5c7538ebf0746008c0978049a0e2019a004c0090092059c7b94049809207bc7a840498e7a01223a5c7b50f9d1d1e2c781cc8e7b3824703874b03f63caa390c27b06a60b5a004c7210011010e26784908013002402a80431e5600b439e81cd0ac20e5a39ec0090e7a1d1c7e9478d8b5a19723b2c32f20151d1e10481f31ee63d4417487fa8e7b1e34004408d826e03ea004c08d1f8e3e5c3a38fd3074a00240718ea71f6a011c2a18764811b1cf40218f2b005a1e440e6832f01191e4602185911e55023639e900b046e1d1c7e980431e5600b404683050616014c0ee82e905ae04d484247479f2e3f1c3a38e071c12010c795874b1ea200b42c281cd00121e4475380e30f2a07bc7b947959d061cf419787211f2e010c7958fc70542056c75f818b1db2124c0c2846d14bd1e467da8e071c12010c795874b1ea216143908f971f8e0fec2a1902d0c6619042e285a31fb11d2e01680530e3d1d162c281ca8e7b010c795802d0f911c8603980088087010c1e0872080873f1c00480431f6a038c0df82351d06088c3a2874b0e791d1602783b70ffa40e47da8fd90c823f4c32e83ab162d010e021873d8e8a3b62021cea71f8e010c7da85430f2a1e447e987b30fbe0e7c39e47df8a86065c0938c548f670fec39e47919d4e010c7da8fc70a861e540cb812707561d947cb805518aa0ff43c84795873a0edc1e08f971fa61d961fd90328e97049c7e38f97092611b41cf8b14871713642a84009871600223a3c39f1f690e2e0288e091c0e1d14795802d02b63dcc10481ef07151d160ff81e703f63f4c7a88e8f1ee51c860ff8fd2809308247e9402780a201d2004c0091d0600a40138f9700aa01247e983bb00e90126024808d83e63d42024c0271f2e0edc01387b31f2d009e0138fc71db23a9c3b28fb4804f002474180291db23f1c0278075073a02347a880490e423e5c23685a1004d1c861dd81f31fa5023602780091d0600a403a8721009e023c7ec80091d0600a403a839d1db23f1c025846d0b36009e1c787950fda009c1e08fd280130024753808d0e77013c3a2408d811a1c861db8f96811b3f1c76c80091d4e0e74025846d07823f4c2cb802721820e3a013c04f041207cc0ff8f731ea23cac047904f1fb23f7431e89e6801302340048027017e01b40b08ab303363dcc1b08f5106b2420a013cebf017e02140368ab3033606147a882f906b2090c0c589628013023476c8fc700e201b43908ebf01e2009c00447219c12381c0b08f7303f608240f78f2b07173f4c38f8f50801301b403b8043010a0e2c75f8197030a209441389610012205478990ad1312261424d90b28e3f16a42c290e703c207343c281ca8717010c0b08f73032e2094413820903de1c7c7e98f510e9616a41c590e6820b16440e6408d817e3b647e3808d1d7e05847b98361032e04144bf41af860a08da082c19d21de14dc4e189cd093e272a046c0771db2010c04280f1004e20040c281051e5608d40d782231052023439d8720820b3b640788fc7005a413c03a8fdd00aa110c7cb8493020a0d94236883b0e8d1f262c881ca8f8b00b40e347918ffa3f6239ec73d1f2d1e3602a8e728ecb049c24c837f07f611b424989e4884b045c19885131fcd108e4fc89fb093627c2159c5fb0cb9023e12a87f8808b023c21180451d220f0c0b384251d25011621187651d0e023c0398bb31d1a0114029839d000612642a1846d13ca27d440485570b5e439c159878d1d26) (ReplayFast.packedGroup 6 0x60402481bf2082332a0dfc04919820fb466b916322de036418882ff09be13940df8223046207ec6a98cd31d1e0754664849719da11cc15a8b2707f233a2024c3ed09d205fc26f84d709ca060402483a3208207f485a404982fe060402481fd208233ca024c1fd0042458c1f6916f09d2137c26b84e522be42d40208207009213a426f84d709ca42d46ab80411aa63a3c0ea8d3905b635ba8b8c2071b3545be670817f030245ba1f6d16302fe06041f68ce122df41048b6c1fd1ac936a61038da8a2d70324248416f828605ba8b4c2071b45456612c9158939f16a42e149a9961628540d38a92933726a44cd899504ce273a4cdc26504da266a4d4c991135209cc4cf516783fa081c6ab51638416458a8b2c56f0c11458e0bf8181208245860ff8cca91eb173c83c487b838608c242dc85b10f6069447a50f7a1ee43c60bf818121e1200e1888307030205f42d185a904b203823efcbd30df62f5206cc80301b21f7a8a7c17d1da533e61058df08fbf00ec0178d69043307f4672409180ee024206cc2ff062208dc40180d90432089c27484d7005e1f761f98cdb07b21f7a10cc02f198103663ee80d9229e082c67d85a319f6200c00882ff062208dc18381f103fa081c67a8cf319f207842c28218a29f06040be80e104aa07c467a47df81de265a3eec1fd0fba01948af8d528fbb0364113915f0fb908662b782188fbb023c03282ff062208dc27484d707e603a400183d9132d0366401801105fe0c4411b84e909be0c1c26b830d09ca1f748b0825901b207f410582070fbe35ac6fa914f1b5133e618684e519e633ec67c914f8b0a16a40ea914e8fbf135c274880309be13943ee8311060e458412c80d903fa082c10387dea29f15d48a786708fbf004418684e5007633cc6b28d570b52160c0ea85750ce242c43ef839d1ab61e4400140d986220c1c8b0825909ae137c27484e50fba200c00882ff046e0c348b280d91982089c8b181ff03f6338466985a90b063a3c0ea8575199233b433890b10fbe0ef466b848f19b611cc1fc8b2681b3200c037818102fa0c44183916101b209728b2c02f19d1458e01d802f199545868af916122c6332c6a9820b03c216a46b25163a2c2457c6a981fd03fe07842d48ce0a2c300bc401515f82fe0604820515d8b5207828add15b048e090c6c7515b89d2137c26b84e51a0e09146905159830205f4070515782fe06048a8c1b70039200e401817f030241048a89155a2a60f046a9cd5303ce07f46674d539aa607c46655153a2a607fc0f98d52a2a735940f38d86a2a306040bf801d0ace13a426b83f306f1200e0bf818110051f5628683330fa9409e2359027219d453e15181c88be717a42f98574a29b1aec8a5c5d309d5452680f80312215451e0a3814d003941c627890708d0b17c42f385748cff19fc3428574a28b0d5429b814f033d450e2b585610d2145061aa813b033544fe29b813d033944f620287290f8144ee29b813d033d44e61aa814b033544de2c6880106f602b40c944e189c2136c248496992d2069c4bf51258d621c14892513586721b4a83fc51520fd442e28a910aa26738a479081f91dc9446e28a911aa263132c223512f8ce6112212fc4111801096e12f830504b544b608c8f12a1bb0cc486e43e589e23a9c1f2512b87923f1a894c42f0f95449e38791218c424482892cfc70d89438635190e0a24716140e7512186b61bc288fc5091ff9447640c86dea237045c8855119814e407a88bc5070a621c342aa510b86723f9a769cc071da609bc58c5107814e063287fc52f0966154287ec679052943ee21d80faa1eb14bc259849109a215427f8c52d06a21a5c7f850eb80b2077282dd05b101543860a182d6a1bb045c0c5481186522f9c33c875b10221b1a38fc5870e3e181286ac4fd0d89434e336843e9fe304a43718ff10331434602e81dca183162c0e442898512061a859c5050e692c562818b14a1570f842648548a11703f40c5508381be3f5a363c5e509fa1b1a83fc33920510bd627e83e485270ce40c7421f85ea087c1494e838cf23a0a83ac0fd088d41c61e483e0a0bb14c4379505b8f6a112282cc1d7213517d62fa85eb0ae940fe03780eea0770d1436f4ef38a523bca81ac3270cf21b0a769ced3158d40ce19a80a50316042408a8069210a3b3a77dc3371df5407628285509ff302847fc50018a560d447794ffb8c221b827fcc09500393fb613d82aa9fbb02a42ff8eb29fb3136c1f94fd38b120dea7e3c783101d3ed655983da9f2f02a40774f7387920f6a011c50900453d4638785569e5714c4386855280473b1c7f380310132008a78fc2791d070c9c74186c29e2b12cc2ab4efb8a0e3bea783c58d06f1077e2d781de9dfb18841ad82590fc3016412e478f8fc21e3a769ced313ad3b6619a8ed89da73b4c60383351df93b4e7698f07180d3c3621c80fa9e17075c06882569e0f3b6477ec1a514c13bee3888ea89df31c442ab4ef38c1e1b8276cc50913e93b4e63081a9180d3b3e052818b046e08c408a8ece9da314ac06181989d9f162c0e64ecd886a123a764c0a5203d3b16052818a9d1714047454ec38a5e12cc2a94ec180d2038275fc3c908113ace88483f29d63016400e423f847e0af2755c04f01c13aa62fc90289d4f203c3e885489d3317ec05482369d2f14cc317481f8d66)) (q (ReplayFast.packedGroup 6 0x34ec0f68d4681b3056c26f84e502ce123c2ae817f030205f44578ed32082011406c8803073e1fa22aec15b02ce05f403680551da615746a18d45073e34fa2aec16702b601b4027805300aa1574034800b02c2135c27288cb1fa6413c23148af82fa361c6bd8d83074a3b4a2aec4df09ca123c1888307061a05f42bf82b50192098416e88af153e36546838d7b1b1e10042ae4a9f953e343c6e38dbf1b66092415d846f16a92a7e18384df0de613a426b84e502fa2a7c7058d21057611cc0cb8aac953f05f40988d171a4a11b415d8b5517de18545fa4131849210040988a9e915f137c188830704c213942478d451a0234ec69f8d4d1a9e11ac12488ae930f00a402441bf82fe06040df48cb919605f43f48aa7130e03646bd4aa79a3607b468348cb89be13a426b84e502fa000c85a89871a09200e6f281ed1b051fa66bf81ed1b9d02ce2e1908d0bf602ca10cc47316fd04be2d5862a81b336dc0f68d5a80d7374c097806b1ad205f406c8ed3078207fc6f840d98432347c06c8dbb07f604bc0358d6905fe0c340be83a1073e37c46f490b70592380c1578d3305222a9c4658197100601446a540d981b233fc01a812f076e0154816412f843201ac06c8cff06220bfc11980ed025d08660358d6901b233fc18882ff046604bc0718218825f05ec0c08035016501ae0bf8181208201ac6678d4a80d733e46dd87e9025e362c1888307024e339468f83fb04ae01ac83b4ce5809e3392667c12f1b160144667406b86220c1c05f83fb0486018c12b806b16e133e602a8ce599ca04bc8a747e98fd233941d183af075a36ec6f88de90b0a0ee23f4d15f073a036467f803305fe0c3402a8dbb07420e7c6f88de90b0a0b2486381cd0c97059c155412f81b233fc019864b00b2014c030805d1a3e33946dd83fb19f216140e685a9025e081c6d3412f8b0a352c6dd84df09ae139409782a30fd234cc70184631bd2123c236844318f933e667c8ce490a700cc00e464b81b233fc0c0803302fe454206cc0850c96347c42980d9199f07c4672490f8b4e170a44dc4bb0789214e6c58059009103663258d1f010a0362325c4e909ae02141f98df919ca192c1fd8dbb00aa00bc40183b70ace0de2325cdf919ca13a426b808507e60c4417f817b09be1394429805500a236ec6a5889b199e08e481e83bf091e192c6f4489b80aa36ec0be806b1da6262c1d08df090a737e467284e909ae02141f98085062205fc17f817b0302200c8208853121e08e4045889a9bf302fc27484d7010a0fcc18882ff02f601948a78049046e03a40308df91b75453e0f88d8aa1b30a8423150d7897a12cc1c9502da1e20e5a6fcc3fb199d036602780d89abf002c0704ab5834e2ad2697c05901c133ce4fd8cc394021c044e848b39166330c6794d138a020cb43624cf583e2363a679c311060e012402c8259009e05f4491c0ef01b923be1fe83fb1b7d21ce43988ef0352248a3cac0610f29333e4b7899901162762663c4e909be135c2728d131a420fe468748b39986137c188817b060e05f4024825d1166014c16580e90de6331c667899f12c606944bc4ccf89d2137c26b84e502fa09a44bf89d5018618546904cc7934a09a44e348b38622330c183825d198e1f7407481f122b6341c6c788b31afd331e02484df09ae01a40b3888f8aa2223a661ccc301d6194c26f84d70aaa223e0be817b111e331c4b081a912e1331e0d581a51311223e0be817b111d330e328804900b2013c3ee8cc183e2082c6c347f9840e35da3eec2ff06221fe411b8cc119ca089c27484d70fb91fe63fc8cc319d2190466d4cc3856a33ca3fcccf300921fe4661805b00b2015c2bf8ccf19ae002c18884df060e354c0e582b519d209641228cc70b4a03242e1839d0cae17e466d8cef0de20fe45c4902d0df22e1a679c0490ff2330c02c8ccf03e63382663ccc9199e335c26f8307061a139467682dd092e11cc15d8b54964f06944b948b387fa26923fcc0490ff2335c02f8cc900c2333c1218307017e0c4412b88b28ff301243fc805d199202fc0be8cdb01d2261e1fd8197130522ce05f817d01ca065c4bc47f98ff2337c1bf80bf00920c441838ccf04ae018c1218cc102f603944b1818502b2331a3fcc0bf19820124005831102f60c1c07288b300ba333c12b824312c6354c0f981ef030a338466987f9198d22ce24c837f09be13940be8cc9091e065c2368986915f10045bf488f92d227320dfc5670039012602481bf101306e440145c1805a455a1f6c0730b8d0b6e32b85c2837f06fc1f6915f22a617040dfc31122be03641838257037e456c8a985cf21b106fe16d83070622095c0df82ff22be08c402488090ada222c1118d5f1ab52026024880382fe0604017801c85b7457c16d41bfa2be0b6c188888f05fe457c11881bf00920364183831104ae200c0bf8181005e43c400e85711012456c86b915290134554457480382fe060401790f1003a15c440190d722b6222c45982231011223e17f831122be08c40df804901b20b6c1f685c102fe0604017801d1006453c039902090070bfc186839d07420e7c7e98d651bca116422d82231bf234bc1578291111d170606c80490afe200c32885c087db0c44183915885b733d40f38cf2837f35fc0bf818103ce06fa024c04919b605fc0c081fd037f4104001404982fe) (ReplayFast.packedGroup 6 0x360e6c18c3e829f14dc0a781a283c3078416b4d879c62387c1018e36879f18641e74d839a4232d26a3c5a31a8d35fe28a910b054a1b5a6bdc5bd0cb935de2948e769ae7013c02982569adf04fc82c4d6b861a02f42d59050852f08bc0c9422d865e0a5c1164d6989b602640414d65840e082c0f88f329ac3399c0ff8e2e9ab709ec1694d578c2a3f8a116c22d062d354e0cf80570341048619781210156062a6a7c805102613a26a6d0990335352e66a820919c5351e2d286f29a8b0c2c11841e18b6601640f04d438b4a1aa269fc5a50d5a15942e14c8b8c2a322a647c613191d332e29c8cca9a7b097412b85af1a77014c8734aaf86b62aba1ecc4fd07b21b12459c8b3196534e619086c29a671a8c3794d25873a16ea690c6ff195917a609e816c879f17a41e74d1f823e0ab2557c6250c462aba68dc5fb0469345e2fb86d49a1f183434a88ae9a1714a47434d07809e015c0b54d0582be067a680c3c9070202ca67fc11f04fa33b267dc1bd16fd33e631080bc99eb133c7ec423b827208ea677c04f00e92a961ae80bf154933b60998f0c804f05cc013816c99d312bc21a90a499cb05fc13e8ffe99c312d40b84c0581ae301266fd0131d5d336e1728bf699af070c8474cd3834201e44be4ccf8a7218ba665c317034201fc4be4cc98d160aaa663c10f02420072660c3d112f9301606a801c97eb042c00e467184fe19c25f7c5e116392dfe13e801c955f0cbc7ff900d04fe15d254fcfe7153e0642556c343067e2aba3a2c0330e892a9e02c90e6953f00c405b49f583223f9c0189096931709fc18b49878aca1584356480990120aba4bec19f0342015c06d4923806a0df2477c66d0ae9086e03f821a9197070c11a48b38e0a32b2457c53906ba1bca447c6250ae921ce30680bc842b08542eb48538bbe4352404c30b0471200e1988fe68c37186c30f85748ff3133481944c5898a44c210fc323043d1fc62838fdc89cb163427247e9869e3fea1e1c51b07851f861ab90e08fbb1044838479187461e422e0c52d0b8113a61a584e88f9313e481a46c786561b1a39fc33513e91cf62838f2a839f162c0e740918b1a024239cc03b0f911cce28a91348db70f044c5406180c21fc20e3c03b038d194629984b90aa517ae0c89149016d17061a886de89d3149460244e586ea144c89b4023866a008a266c0a521b91186053912c88ab0cc40c743c38936400a186c53906ba1bba183c3c909ee1332178c13b06aa0b4a177c1a11da50b6e12c825d00f23ac2165c5fb046d0b0e01c84551fa50b062898190856b17fc36a421986b6188437641d586ba437a0e7c033045e073a072c2c305e20b02063c2ef05da1f32059c523085e44f423b40918072118203bc05701c1019e0d28c1080c706dc429404980d600860318067198201dc1dc804900c2018c0338077077201240728cc100b2017418884df060e13941058db71a8e346c048802103aa09746fa84971bfa091c10c40919b6e0fec6e74077841645b2033c06301661f7467083b922c100862e78063061a139466080e5041607f46db8d1b1aca01042c583b9009233ec005802100ee41e40e681cb0546087433882cb047a031c39f90af0e721ccc048806707ae0e7481e40e5841645a2031c2b505b60ee405987dd00c636a405982db07721f74031804909d201848b880590786100407243c3840e342a072c2db0772012405987dd00c613a402c80e913d5018e031857f05b60ee4459910080c7018c05982db07721f74024805d00be015c15a8cf5078603940f88d7a878707c468340e58092015c183805d0622095c200915b01ca2692031c2db077201240598311060e05f41e185a70b52168c0318259124513a60f887f887870c3427282db0772012400587450afe07340db85c30bd617ec2ba86710d0200fa1dcc03307850b6e2bf80b309be0c1c2728d530b5213a466581fb19a63a3c16d8cc919de0ad467481d50de2336c67686db0b820ee466b84970ca117066768cc909be139424885c119bd13a60598d5303fa459c2d482db1ae63a3c69c857f09be0c1c27282b503aa35ac3788d6f0db613a41dc84910b823582274cd6f000635ac69c84e909be135c2728497216a194623983f919110b6e2bf82da83ab0c4418382cb0fc207522e0c46f0db632aa2aec46b07f2321a1ddc55d077617022aeccd30aba33822e2cca11902183c64e45c19b4608146ab43bb841a0eea2aec203041a332a1ddcce10402359206cc14302d902ce0598311060e05f43f480d9009e014c12b8069077634f46858d77032e090c4bc43bb81b201a4059830d060e1fa402982d3009e0eec2ae817d032e25fc172897c8abb07bc68343c38b1608bc0e540d9809200a40df90f10b8205fc26f84d7030205f400e81b922a60f0c03a85c501b2195c3288555207221cc2ae8cc711de10046eb43c387861cf22aec0b30aba366a3f4c0510b821fa440491528fd301440248029037e43c40ae85c70e7b137c26b8073111d157627484df09ae13940fd85c121690eee0f78d3a81671574404815b02ce137c27280b30fd215fc1dd916b0e791fa62ae85c122a502ce2ae80b32042036607180488167157406c87e900e601c4878857f02f6060405980488fd31fa403790f68fd3261c03a40d98aba056c0b380d900e6137c272848f02fe060482080451196)))) (q (q (ReplayFast.packedGroup 6 0x1614795517d8d761ae48be51a98792148c3a551a78c9e33728d2cdb907463742795c6bb0d723caa8d1c5910d721ad48d15183a306109a8d1c4590d15350e35c86b71a8527366d083a51b39262659389d092e325844c489cd034a25c28d0c4810f65467e189830904b20c3c16a8de31b02367c6ed82b7048a2d628cec3a11b99466e6c0804d1b611abe2a886aea333158435351978d761ae40db85910ae939d61128e748953014c254507d8e0240ea557c6b7155d1d1e15187468b43168483e519580063d9c75bc2911d6d18ae5a9862aa32702a411a4ff38a0612b47f9519186b214e4561819f026630128aec5f70e161b3a82dc1c100053a263e4867920b5016602c915c852f0d440cc422d82f608b426a82969a431c046904129869204a2676c10d19d9342e1a78d0a8ca3140c3284311862201242ec82ff046d1b8e27c8e8885b71b8c16d51258642449240fc34b103d3b3e19a8ecea31f0d2c5a7518d85522004153432b86561b0a8c5c2ab109f0be416b484b9096213a8c4c013001602ea046c10b0119461e0d58ac0a2e3160c8b851858b1a0df28c1c4590555460617a8994a2ff0d7c18b439980be0e628bec5b50ae9248e1f8892290130b4424642a190120dda14bc32f05420a5a8bdc3330dad45e618182f9055145de0f381fd1c6545be0db916e99af0cbc1198cd7046d45d628a86d6822710e408951738872054a6e7c5f91b9d352e6a5820704163692663ccc71fcd45c601a837aa2df06ec119516d89e213bc606408d887602328b5c4f109de276a8b4c225044639f2664c43d1991459e81e8375209a163415645eb8a2a407c03c85eaa2cb16042c282a8a2a345444eb51638b060dea8b0c4f309de30ba8adc697186d45662748bdaa2af13d427884ef14c5202601d8808a2ab2b5424d8ad69c7f32ac24d8ca09c630ccc33f86d69acb359471f81f3041238c271fcd651c6e07bc71f51538aca45928a8c41b13b918262b489870c11453e051801c822709f4089513d8b161e02046c27d01193e760d38ef183522962535cac10356283a4e1c4f309ea13c4535496b86063bc2435c9c3035625aa340c68108c5213e43581a7109d212e0d481ab10952fd60188bf49deb02ec0774ab59ef63e741d48e4e9413282455a8a4c941306a40d58a089ce70cbc7394edb8b120dd2491c5891245388618182f9055d361e13e82ae85cb0b945604a9d95222a7218ec31f063a0c84511497f80aa12a60168074841b00b467742018d6e09ec25441f583ea083410081ed040a361a106c1f5041a07dc6c342019c4207e476d41f583ea25fc0f482011b0d25fe79981eb1c7d07d677a8ee303ea389a404c32f006a00e4404497792ee25fa86ad0d5186d44de13e810b01f544d609e84b5091d356e2c280c892d3015c02c8d5a92c325a40d581a912c1265e4d18265132d44c620d83e496ff40345bf8316a1fb015407644238a7a108a87bc56b0ac21a2a878c5bf06f943864bc826912fd0b0605382c0953b2a741318a9292ef25dc1328978a1bf30b42508c0685cb0b945584c6d89e613c42778c6ca1ab126c61650c789a203ea548c26904de2a426cac2ab0cce33266ca8cc8a18709a41378990a16b146c23a50af8a1e1cfa84cc01500160492094c527025206622f6c35d0bd940463f4901110a5425613c8c70a11f063c348508d850a0c5a36ac35d02f61adc19c900d0da941de05582cf822a062a142c2cf0509369e0068da691df14d4378466f91de13aa2f6c17d0d6e40342f6428581ee19bc1424bb3864a13ec5d950358a26045481a507182520bc2832c2e7187d180e1a58602a0b3021480f429586360a5281cc037046140d6056818c99830c843624cb18b624192657c4db198131d62b08cb098e3083c19182f697df15ac8614b3b967631d459f85e3195d2cee59d85df17dd2cee6388b3a856b0cdc15a5033866e0c5a6b5c35d0d6e05f480690290bde35aa816d09d08c5408635190baa0070d4c80c4ffb8032003c05a46038a4a180a658c5630c61322e6458cb11741322e6458b9b1fbb183c5c04c8b8c22322a7ecc02901693de614082d69a670d5c6994f2b8b4e15d2658cc8f196117562178446829f0d540a7424f849e1752758c0bd061a3fa409742f186961a5c84a84e883c3450409d81e105e13a1e0eb82569d0708448058233006616140e64e778b02170c2b5868c9c5f161411a4e0b820643f2701c50102063a0a6fec5610d1937e61a58ef2820b00ec0824baf8b021a32171c2e3175e0b9c5ef42e385c60b945dd4df5846e08cc3a3c0330e8d37c60198031054d37a63858cf8996b2fdc65a8697194537961a28ef2911f188c4474dd7902640ea05bc013001602da6e9c6ab1ef1373e19986870a1a1b5a6e3c1cb005a0a9a559c3df15660bd26dfc56b0b8531c62f28c709b77085c04d90c48ed316142c082ac8ad315bc2b486ac8dc706ec0dc825883970a9c6ca81ca84571da411546038d2e1b8a0a5c57f0b8615a430141458296051400e4db79b66017412b498b8d72262a6d9c25d04ae22ce2d790e68eef22cc61f450b8a161dda6d4c35d19a5369e00580da8bab01fc2ea4da39b4632ca36ac51520fe35ac2e780bc8bdb144436a85ed1ad5368e65a86fb187d366e33385cb0d153656153858f0555363e28885f70dad362e29187a30f76132e20484cb08f1) (q (ReplayFast.packedGroup 6 0x2482f804d219d04c633290cf211219ea020c64f192e07cc0988d7c800300ec0169197020a164439c84dd06121354271804100020f041df8df31b72379c1dc8cfd048e413c01b822d1bf6118c698803f088617ec15b82b90b5637fc246846b030a29d215ccd8906260c2412c8df70c8209145c742b79bce36e435d86b909ba138c83c85b31bee37fc24683f908d631f2123c03b00020f041df8de7008236e48cb85910d761ae426e84e31b4a07bc6c490790b6637dc6ff848d0ab9000601d8041005a465c082873900a20c24187903d084e0ae40008dbd1b7236742fd85a30b4a16a46e18dc905aa35f432082b717d1000608f8441050e0c0426e830f09c60aac85b82ef0b4a172424685fb048e34d40008dea85df36946988de703de36242d980011bfd0ae6213903d00761644271904f006e059c3a44041876e28d201dc03b00820ae48db91971b7216a43c742b98416010601d8591036e46c466c403b8b22010435d86b9007641e48cb85a9057200b46f98df707721e4467e42b98416010635d86b90b2200ec83c802d19ce33ac1dc83f901de27aa01dd197007601048d3864119c6168c67540418076193c320847305de465a01dc051232e00ec02082b905df168c8da42b9805a07c46c68d9107721e4467b404186260c246688ce30b46096467583f9048a2dc42de8b828077082c8d7402d8b2206dc0208401005a0ae401d8cd885730c54671403b808210040168ce3235e1004020802d19c6190c2ec85910d761ae483c865d19d60fe4648402d88021ce42ec8313060208dc8cb87ed005a16bc01d83ff1b7100ee01687390bb20c4c18082370076465c2d7840105de0fec15c42efa32e00b42d585af0e7217641898301046e1fb4028803b05de02a4039903c85df0c2418982570602137426a86b7061e138c1778cd3077e12342a8838d05ba26ec4d289ef13ca074c34b8d96871b05547f38970805b1ce42ec8313060208dc200838d0cba00b401d878d13d201440398c568077041401d830f09c606dc3a3402d8e7217641898301046e1fb40168dc28fdb1ce41db897f015240f2016c4010bb219741c6873906260c0411b859109aa138c01683b7077e36e46da87ed0412367482780371b8a34a423187f3888631fa3f6c02d076e041401d830f09c606dc1fe8d110e8f013c0718079210e410411d8bf501f500b639c903d015225fc01644018e7217641898301046e01048cb859300a213741848f2b0b4616a4324825908020f043a386da8f1b0fec1fc8d22880333646758cd10b9a0fe412287f31dbd019626e84d50d5d01062ec80410802465c0328f2b0f1901968cb805100ca168c2d485bd18b211cc1fc878f83e235f2032c73906260c0411b8065232e014426e8309078a197481e861f0e8f02a42bec09d0fd9100602080650bb2465c10591b70c9215f41e284008afb168c2d285a908e607c426e84e3091a35f46c283f902623212239c1f11b2110062c884e709aa138c81e842707e6352c3a380370e910ece01b84628083465c02085af08e60ef4200438d8c8618dc6fb404188e60ecc1de80650bb2465c2c9873900a20c4c18082370cba192410581f11b1216cc6a587471b7237ec6fb8dff06ca01042be83f90b9a19941c689270f1d1fb64be8ed288e7139c2ec903d0e7213541f980a900a2275a200c20b23690ffe0f98d7c862b45f48d7426184123682016c02d0c1a01441898309095233bc6be8d1104c209244d042cb8416337215ccd1d03e63422123c6b71be6001c004400188d6000481341f783e608246bc413188d6365a06ec3ff0f9500de01b87ec80a30e7481e813100a20c541ce8313060213741848739232e16a42d185c903463a6412c8cd301ba091c0fb8d7c848f0c4c1848259048e33746758cd1198a09144e64247874607c46c041f783e233620d1c73906260c0416541318262014418a91a519c504c6028831520de33741d48db080a304146588053073a16448cb8069048e068c213804f00a207dc09841a39b020e7c6c28167057104c61ce83090626095c26e81a3061e340c68a839f074234646a48167019212bc2d182d3026107de1238cb1232e01a41848313009e014c12b8051048627344d284011bb6168c6a481f708e527361fd89a4848f0c54658919700d20c24189804f00a6095c6d88d111afa091c1218db9134a168c1fe8dc2848f32c418a80531afa07dc6ce8167048d0ae6180830f05723612239c301061e46ac12342b982c642dc1554247862a0e7426a84e3139a109c82790d8826304c468481ef1a1904c60988d791b2e364423982b9048e2d52098c13103de36aa6a4c3090626095c26e81a31a3a35240cb90e099630c041878cb1235604128cec1ef1b0132c61ce802d00ea0c5418983010e7240f474c85c9196246746d883a51ba146761d5839f1b7132c66da919d1bcd0c561ce91b9236628d435d84e7062a0c0426e84d5061e138c0db8591020a465c24a917d196216b408f91ab08c6413c8cf83ab237707cc6c251aba16e46aa51ac97f1e560c4c1808309036e1ce42c88105232e125481e84cd22fa16b408f80a91d3236246fb8d3119fa09641228dd10c82061451a51b9841646de79581b70b2245f48dac1f11b1146ce0db8591236345f46688f2b03e6338a8d7c1f319a146b60f98d80a357058c3254f2b836e) (ReplayFast.packedGroup 6 0x1a9e283853306723f9c41291491e2e067c03c80f28ba316ac81485cf20a1168602d83948b3f071c001435186a21bdc7794595885e146c23b44e38a0a15521c7c135027e25f2100c6ad04021a9a189c03512460df42c686d680fb174403e83d4861f10bc16bc4f91d110b36017837683bb165416b81dc809b20144098d0a8097012c02681ff000208246ac4065958a123a025c04d009600040328cd503f63332032c00103fa081c6ac404b859a012c03286b500961adc38a8583005e12e41bd43098b5234ea166c04d0002359c0fd8da48523061451b404d8096013426e84d502ce1aba026c04d059a0a440ff82cd8002359c1058ccc852307f4671404d8d761ae402681b913510136872804d02ce00041488d5503e23332148c1e703fa3342026c04b009a0a4427184dd091a000418983010612172432a865704b208cc1668d811b0a365c6c8839f07f211ac62942cd859a00040f382631ac6000c6b8846b073e2dca166c00103ce358c6b68d7108d6091457342919afa00040f38d5c809b13742718d43071e0b3424785a50fd5012e1878e01000235d402587eb0b521682025c2911b960c3c70089e50b06032470a859f134234dc0008d750d761ae426e84e31bde123423588cd009624243c98575215a16a46cc81eb009a33c40ad8d51057643ca466cdef0522372c0008d75139a16860f38d98871f1ae435b85a50d4d012e2d0838f1b32012c7478d50861f00040ff8d74852300046ba82911c0207b44f442919342169c8588d37000235d47098291061e0c0415786bb0d72135427185830fd615d46f78463088623324f4d0bd1b3127966d7800103f635d24e6c1b90d761ae41d28e01135316a42c18574934300046ba89a103f636ba4d0c0011aea07f40b08cf08f0b0d4c108827b0f0a33940c083111be200744b48e868dd31ba4353497f86160bf415347f38fe626a450f81a5152d25f604b914e924f027c7f247f798f61c0460a406794122b240338a668fe71fcc0d381a914291fce50181ab15251c8617487208fdb41d488547e781a645023f2c7b50f39037629286b3085e13bc2a487d910261eec36f86dd08ea0bcc06e442188420b1c3f447918a6e06d23c7c5310dd51e3626a84dd0aa91d1e19681868cf7147c3f44665814a08c2325c6f905e9171688781fb03fe079c79945bb89360b1a01bc037000504c612681308b5f45dc00145a383fa079c0ff8e368b273ca40f98eec836b034c0da457d81a62b0a2bcc3810805116e1ad845a8abb01cc076403783fe00da2a7c5f720fd129620983c913ed125619b85f90da111ce19b8ea888b7188412e41938672064a200c1d31e890ffe1ae913a87f7144c88343bd9dd207c471543b38a6e44d21c6c07302e50c5620883e485df0abc0b282a885ab201c3e442cb8a3e41f2163d04b0a910b163ad8306857307fc0f38f46856f14bc24742b3860a08c2151c5070a5e153a130c3592275091e2678fe6845b088c74041b586b206820d9c1b3036a0bda0fbc5011f6a344a0d1c359033d04c616382c480a33c1c2314041a07a02a439c403b8a06154201bc1fb1ec500b665685b918c10006000802d1b3e00dc1048dd0806f00040168d9f232e16a48ce402d805a00046e68105050e465c2c8873900a2135427182a3006e37842318d2d007e110c01d8dd10af204c41598040826316b42d785ab1b62466c0988de28083327431e81f31bb616bc6c0403b805a00046e68105054637842c880371a5a110c26a84e308c6109c8cb86b70b4616f42e28dda805b00b4000803b1ba100b6016810506020c3c1de82c9230500ee00091a31bc216dc01681050b220c0418786730556116c8348d4a805b00048cb8593020a164402886bb0d720a8c0169079007637846ed8579008218f42dd4041800204141518de10076465c01685b31bc615e43328591050e1f9c3fb867b088241a4165403ba32e00b42d480011ba100b600091970e720144189830109ba0c240168dd10b460ef412c903d0b92068c74c857c805b46b4000c10506020c3c01d802d000242dc22d864a800300048cb82b7008216cc0fb4041808200b400082b7232e014426e84d509c607dc2da848d18be321c1b58c6f082215446514041856e00048cb82b900820adc0008591036e08b2020c26108ca091c020422d845a45f40fb42b98b5e07da130c00104c20ade016803b0b221354271904f0765091e01d83b70361010602084dd09aa15442a18c8c808318340008247007500b626e85910076125483484e3232e00b42d9848d000200fc35d86b920f2193c39c85b7056601046528247841208b41fc8d9d1b6a3724237815b1a81010626e85910076125483484e3232e00b42d9848d0e7200042db803f0d761ae483c82b30c9e3214020822d9b8638342358dec808300042c8803f005a1aec35c90790c9e1ce42db82b307ae0144020823d094901065c18269183d00b639c80010b6e00fc01682b30c9e164401d849520d207cc0fb8d7d1b0a3644827803707f2364c3f98d26805b164401d9069000246ec2c88001005a08b4123803703ed00b626e85910076125483484e3232e16ac246803f000200b42c9873900a21ae435a868b008108b62c880010d721ad4221868b0459091e0f98d26845b07cc6c94041845a38142fd8040845b15e432780410b7617ec3f28dbd1b1a))) (q (q (ReplayFast.packedGroup 6 0x1cda602c6f91899018e10882fb050208cc031900a97eb0d9c1b48722956718546bb4a67866a02948054a038a0e1b5a096c927025a020a4e6c109124d25f65e78c9b0cf232ca2f5c3390bd505fe0f881fd1dd50046008817e81e700440794021802200823c9c0110f252096008882480db0044036438f80220e3a36ec0110db9005e00880168f0b00443c249278022249a4adc01112f9255e0089190837b00440de4951802238c2337c0110cdd25260088bf4828b00440a2423b802208ea447c011111d251e0088c048beb00442fa461b8022186a49fc011228d0476008811c8d0b004434245f3802217ca33fc0110cfd04460088110926f00447fc40238022008a480c011217123ee008905691f300448284575802215d200ec011003919ae33586d291c3118405388d59fa6287a45fc18b031a0be4267819e9177142439a4011802209bc47d48ad814e03ba454c50921fd228625c803a911714cc851487fa26621fc7a481eb1cc121fe10281ed1c71218619882c090bb13cc75387c890131fec404484d8a221b5a2e7c6610b9e198a425c4b12151210e0e18cfa848f091c0cf483f850243ea417c4fb02061122410c5e515651176885889308ba1cf240fc17b0a6a10d41f446f3867245d2357c5810afe1b3a353c19d0336133c357417f82fe3fe4188467b820a08d2314c5350c5119962668ece8b2b126c2ca4629828640822ebc6fd0cf5174638585d68ae72734353457186b61bca2b3c6ff1bc90fae2c0909e852f14b414b407d87d601f2177c525103d0a8676d82a0837b0cc466341bb865a382a0dbc3371ad503ce29a86dd0ddd02d63858d16804343240798ac28037334c89640178e1a1742008c8a9002218a400b4011804222a42b88011066a06f42b3882f10420bbc0d5883e802300440dd81b7046202944214011a2de17ec0dd81b70462004400d80b50ace06f22b8c0211152280c0de8573140615c441f882f035620822b8ca030ae115ce501856794ce15c442541bd909a22b40d582ef1175008645481bb036e210c2b981bd0ace09ac47c4017866e008400b456784da159c42e82ef034a005c0be887e837b06dc0dd88a9108615cc0de886111f518a619b893e8c0b02a468d41bd9152210c0db81bb0ae63bec2b84017837606f400b86b52065164e1ad83168ae70cd4332457185de23ea2b6c4bd2121159e4a381ab10b911be13c9070837312f42ab4017929215b42b380170b8606e42c981e703fe3d3a00bc2f9108615c42b3857311aa005c28a8ec90582181436b8d7f211d07ce2839090802f222c45f88d505f2210c2b685670ae6170c00b8a6706aa18a435488a112a1005e44588bf11aa0be4174856d0ace170c42180170ae606dc354890103e2079c0f98f271c4e01cc0ad81671d963c6415d839708de124c4704901836e06e42b6801711423b8c1058e1f00e6059c7698ee1074a0e5c76e48a18ada06e400b81bd036e07fc2d18f4d00e605840ad8167055e3b5415c86c9072e11bc8b789370926089445048bf86ba1c34425488b91aa222c1ab82ea9117235417c88430ada159c0dc81bb036e170c1758353111608c48b7862912a2168c03983ee8c5315c42b68629036e079c0f98f231202091413a88be92a315c42b68629037206dc7738ee3120218f413488be929323ec4a8870912921bfc88b895a852b0b8413c8294927f17e48b7490191f222b430889008bd312cc2f448858df213a2430c8610356252242dc70f06190bbe44282ef096614bc2b6857310b63a5c09e86a909221344848485b90b62182442c86105de0ffc42d42ef90c2069444282ef0ada15cc74b86ad108615c42b6830d115e1c3c3154021804245ba472c533033d0bbe43082ef1d2e216e0d2888485df256c42d82ef127e13a447242ef90b621840d282ef1109216e37d895685df205c403895705de0fb628184b921210bbe43085670ae61a2c4218b531d5e216c0db81bb1a2617647f7888b0a6615c42b685670022006c318865d05de0be40cf8c532122141405d83ed01dd314e0ac8d0505590bbe757885b036e06f462982ef17d1314e00881bd036e006c6898eaf10b6176415782a922de058477a4be98a0a42425c7c531224d2e0e288915c94cf06e40dd835914cd229e28f86e091271c3439941938a2a064a445c893111622b413988be91272e0c449826d114d2e0e132826711f10906402881303c609043704b718c2a030c7f84b55841e41823acc75917cd2a4e22883e8946b14cc2aa48d5836e06e42e2856d0ace170a42dc85b11a90ef651a83bc94cf034c12b4593837206dc2c94937837206dc79081e71e91216e33c89369097212c42d4a3583fa079c71d4a1f8a0a3aca504c12705e1280e2b8856701620cd4300916e93ef0e044f4c49d0165279613c82e11c0500960bb852b079200924e6c17b0d6a0ce480649a985f20b4a2ebc5e713521bc426784db20520bf42eb49a985f20c1481484d30bad1a8635086ea8de7188437948f584ba23d412b48258026002c41242ab84f60ba415549a18d6213e439149098a66138a466c35901a6066a412c5330476033c0ce47eb8b021f1a079c0cb01e51b76350869d0ae90fd635983f507f21c8c40b86dc8dd714d437545d18a62141c37785d10de101c629880de80db01c4036801c8f2701e401880f28d770684357c2f90321) (ReplayFast.packedGroup 6 0x1f94223452d86ce13f47da82f4890714bc80e403b807623f2203c36f003900ee01d89190a0a101c4ae85310aa2101c4ae803b1232208c48590b312a614b443184b9096624e44a0848309320d941b38ac3219602fc4958127082e02ca296c40712ba14c4422803b123214142aa86f5222e256424c836907f60b0407e833111ae0b5c2308938880f211401d891906d214b424c862b07f6446416080fd12b20cc437d88d705ae101a315c52d09321acc1b4836506ce218c0ba84b3080e250427d85250f9e1ed43938447088a11dc23a80fd020619cc09386950d2e235c473827b05d2462a296c845007624642829091110e208c6628341a06a23820f9c0350c5906de1c983950ac2002c1bc403b836e254c01d83411ea100ee0db895300760d0477c403b807607cc4ae862b225a048c042895910461bec296886f10ce208420788748a5b13f4359882306d20d9c0bb852d0f061f34407879f05ea0f7444b840f113900ee29981f3068200ea272d13f027a42ec21a845d891e16c415841f388ba14cc1a081b703e624d449e84e512761bec27e88030a12215c0ba883916a622dc48f86b306d20d9c66e480386824242272c50709c907ce22e8341212213dc268845d100614cc317834107ae208c4ae8845106207ca420c3690f9219e4836480388ba24e4422882312ba242c1a28b53036e0d9c4a988031182222c89f8959017e24ac37d840f156520c641290a7027a2efc247445d88ba24e4411862b0a1243fc7698803893a2502315ccc5110d11764ae86b3036e117449a88810a5a18ac0d2885e8c5713dc1b4836702ee1f2c3d8844701fa111428488032216234c33c895488bb24e427b895d0d660da41b3888702ee14b43e587b1100a111c07e8cc50a1211744ac86fb0f92200c46b44e58e22154a22ec8230e220ce4272873288a71afc22243418682257422e88630972114c29884b307ae208c241862f10b6261c1ba4483834a221a083cbf5020d11760db88bb12a5114e0db8952868312cc359849907ae0da41b389410a4a12e449c84f703e63a5c4438177034a1f2c43187b1223e111422388d701fa19e4885895883e724e44a085250d66208c1b4836506ce239c34b84750f7a1e24391844702ea03f443180f1102906de0db81f30dfe0d0c1a0892a880f12e449c41f39172101c4ac81f308a611744ae445392ba0ce441184e51125101e1b3840683e733140dbc1f3036e114c88b8865068a1bfc1a0885488a707cc443857306b20d7419e863307ae114c76c883112b9114e22988c504ce22aa229c6ff068209b445a434186ca0d9c2098529199a3bca0f9c95910460d9c2ef870509fa0c84429880d0f3e21041ed41b7910e18cc1eb848303e631f4418883710a221240db884683e7120c27f81750c662d4c31581f3025f1c3405e830d0b5604bc86d845283e72d4c319882306d20d941b380df18fe0d0448289110c2620940f98945072a148c6e087230f4a104c20149058a6624bc31788dd120a24840f9c4b303e52416359836906ce3342315c4831172214413688c2890718cc411836506ce1bd43828905017a0c3445c8ac3219616ac05f812719e22d4c31590db08a6243449683ff0ca2250c4f4893a88a702f42e9856f06ba432c35b830d0a6605f4283873d229a1b3c802848308a610fa678d117108d33462928e0909d12446359836906ce244263fc36906ce231445a86b3068a24462948c7e920b1bfc4ae48b99046210620e884090a30d9c0fb48418826241200bc35b002d208e4208887104614142b648238ada211429981b519a2208c31980df117223f41b4836709da14242838cf10a4a21444888855125a177c0ba912499e309b446248b9908a14cc0da8cd1104618cc47e8cf111712146359836906ce14a43078567102e1c8c0ba8dd50826214245cc26d117133c6258884b0aae33ae283871299a321044438531108a06d441188fd04da2302411c95310462a9625e8f50904724ac422882319a214cc0da84b711fa21041b4836712b2257446089390df614a468584f9102e1e2440389a10f9205d446b8ceb10c60cc424c850920ea3f9a411ccd11116254a203c32109fa177c3828cf0836f0d741b283670a0e1c340db80bd0ae620a430688230116178c1ef87990f462a942034831906e14a44184cf78ce61112678cfb510a51f8613d82e90fc133ae4438f0f10c5338e2098d7699bb342c2948e0899b30bd42f28cd5901a1e7c1f14cd38f12111a668c841110d24a62ec86f2908324a425e873d12ba23f44948841034a211448c911910c5216648a911910b1210625e855712521c4437a892b12a614b41b2836719a120c61b28367106e20c44208c7d199a159a668c413200233363078e92925324a447e4c7d906e20d4209884098a71bd42ab4929897a155c4ac8321097a0d9c37a8c530a3213042958c7d203a2444387892910a6177c406879f07c6021441b8cc780e603ba629c6f512b21ac425e817706d20d9c62987cb100a34e43398cc712721f2446b911f1989331e01d84d9214a33160d28862996301cc0b54c9781fa05ca646c6a3092531fe7048ef298fb14ac296892e98af177c68941f78bbe07da629c95909fa13e448c836b12713016432891d08c22122261ce070f9d112e22584c3089d1cde6d187370e0e1c0465f47379b46301462542b98572)) (q (ReplayFast.packedGroup 6 0x200a063c36906ce0f6c3cf880d018e1b12260c83d093620e20c8c879093621da036c6f90a3e13cc358836906ce01b40c78123225a33a417c8319010a19cc89d86c3100a1f2c0bb886f014e209a036c6f90a3e041c24c89390942130409e913b227e053417c833d06b201b43a5805b01b601e40c884d10e5a429a3a5c6f90a3e124c396c6950dbe205c40387c9105900a603c816b1a0e00a400e406da27e04f408b90dd011a05ac03c806d1215130628f84f30d620da41b3872d0982109486e8085104e05dc3e585430f320f7441a472d89321a84260c52d0df2147c27986b106d20d9c3e584c08d43045c04690dd124e0504034816a8a5b05dc44344c1900a111e3e488d687c706a441c8877029b111c89f81150212224a0a3c5e50a59041e0838863028e1f341f18941108a0534260464b866a3b12260c3fb09e61be428f86b306d20d9c22384c102ee06a43e588050c960c6419a86c5112a1794476464b8df2111c26084f306ce0da428f86b302ee1f2c3ec8549100a0fec0c580a51232192c208889c89830fec27986f90982062c04280a510dd13061fd8331098221a442d8876888f04f489d913f117e0c0c17c80cf1fce431c493414d8df2147c35980fd00720464350885b029a05dc08b8109088e21a2350c8f1035204540848877088f224c89f43e391fa051c3e6870110c6041c0d48447128620f4149885912620f8c2088920888f111c4448827052644640c94447827a44ec89f830305f20d640c786a1022a0424223889310551a8688588bf1fce211c04f84d101f6224a223c36901fa04540848893107220dc27787cf1a1505361b4836709f21d2c1b484f9088d051e3e6810710c6051c4ac814d12b918ae0d48886829b05343c188868b2b1c2c83f87330bce23ec263c61d0d41051e0a38940862b147418a414792ba1f340a3814d835223f20a3c7cd110e2114865814d028e2b0c49380cb1126208449c803909e6062c47e83310e0e210446b44c18a1e13cc857818d010a21ba21dc5710e35043e21d8147021e1f8a1f1c4f106ce0f8c82c83dc87c70da43ce87b50fd90b5e20c8548820f218c42282d70076041c1498123031e44b417d82f9013e024c1b283e30982246c278894c898300ec27984fd122d0f8e042803b06d20d9c260894d122e21f445286b102ee149c2f287cb0f320f8a260c08506d20d9c28d84c102ee256435881a90f961e6443244c3826a04fc49344c1910222221b2cced112608ec0cd410785ae18ac260910b2292042426184c706ca21dc3c18897127a237c35988f10d2e1c040834365a216407c07e808506d20d9422387b10f6e1eec3cf90b50b2a21c43e988748b2b442c084901f010a45243c188970b2a1a5c46d87d311b9165649787d31239131e885810901fa452401d836906ca24cc43e84470f06225c3d8894f11c61eec292869708e9130e01d8857126613dc48b44c18076165427684c1098e31b47fe84c31299165601d836906ca1ef407e811502121654444894d1276224c44b8447158623a43d8895f0f761a5c85a45958f7a042408a80fd06d20d9c35887c3088e1ec43db87b90f761e7c3968595010a029441888711046219a418c0a5010a220442888648b2b045c084811501fa00ec2ca887d11a2225c33c88e3052a23da2cac109022a0d942ca8127110e1a9e44986a68f8700ec49988771126225c56188df106224f434b81068f7b00ec1b483650f7a24cc49d88771226146c440818b117e23c419a81270e0e227c23b87c305e91ef601d87bd129a245c43e886d10a223da436c03b06d243740c588d1066a19e4452844520d61b1a428c03b013e024c052823b114a233413288bc8f7b1ef4444891b11fe21b4042809f012608ec46690cb118624b44af8851116921b61b28367031a062c45f84cf05f2049c0d080bf125a104405947bd8a360da41b2888121ba062c19a888d0f7a11dc09388bf10da21a4383885a911b0da43c48807088a19e446488c711221c1c17a4881810a027c04980a510de08ec46690cb110223b444c8265116122064408895111a22744558707116b1f4c7358d0a91030d9c2f283e30f3e203417a864b0e0e240a437c36710da219c438870719b1215e27784f1122518ae16b888110ae21bc31581a911d921be80f886e8c5718ac885886e8c57021407e8193116a18ac49d48b5882224b2440c8570076064c4a648578a4e05dc01d836906ce1ac442b8ffd21ba133427680850f961e6443281a9114a208c48b486586ce225441188ec90af149c0bb8865098700ec49984c311a10b5e01d8513108a11840538ffd203e0fec81a810910060b5c43e894d10ae24cc468817709850b5e07e888112b221b438382d69007064417c889303361aec09c88030475224e0678892912f450417988938196007216bc36910ee0b5c43448818a362194437c1a911fd21960bb81a911e2130c463485f86b2251c0cd485b89f2210242bc03b0a462492261c6b106d20d9c27c86790985215611d90ca85e7033c89c41078a360da41b290b5020e1c9c179911c90a31c1c380895e906324ec37c893c904717941f1482182223c4a401c4db0259064e19c85150626064c01c809106fa162437947cf99a6205a3e6c03b1295074e0e980e48f07432c80f910b0f262b0a315c36906ce18aa083c36906ca041a315c4f707ba) (ReplayFast.packedGroup 6 0x324a12fc25f181610545ff425f8836097a452c3330cfe1b4a451c4111829227e44f8c130822307a44fc419083e302a44ec53d0e6d22662ef8cc08eb3028481e82348653083c194817504f21d62163c2c71a1522563088c1e912327642f28998821f043c4e2431d863a1c0c57640638422018a446c20b03fa3ca2444cc911746185465d48878a3a3afa118d08504610a361468eb680c7075c031915f062d1b2e36585ef14bd018e14181d900c522060a18c8c8aff15fc717487d861603ec84248798a6a34ca2e5c5650b9521b678e88010dad211611b858b0c0120fe85e8ac505b105260a4883e840f2114103886c90ef00bc8c244a78ac2129a43ac8711f4e18f47d848718c7219147d4486f8cc2173c318486d83de38ca2c5c2370b1608c221fc01d087e020a434c9d10e0e27fa375c1070dba15d430e86ea8e070c9c1928a5a8dfb1bf4384870719711be637c87090e021c1c65e46fd988a1c0c62546f990d21be437e8c4690d331243818c4e90cf313437e8c4490cb14d489042a186ea163415044058a3a0f24208840480db14d4036486389de29e23f6c7ed15c1216e27a84ef14a12166213823488bb04f429b845d214d19ee27a84f114d102be057867a90af00bc78e48519f5e18d47db4849805e00e40b54847878a160c1be45938d6e08442c948459c7a07c47984841a07a160c0fa483d8ac20df241cc9ed0822277a379c83b0de5174e2e9808107a905460a88149003920de5de8c4b0cf230b241acd0b13d520ce4ed841113c5010e2688042906326d43e489f0905b27c44ff8679136920ae7838ce8905309ec16e48278d4a1a7c84042c385860fca411c61516d5207e1a2834f231d1f5e0a087d6887f026421f48038e661bcc2fc87188fdb2b5433c8aa88fc7106c82a47d7826e0072255c4ab13b9163e4f0841113dd013602687c8855f04dc084816c80fb01f4153c9d1048306a44c6420d8a3a104442e410f8822271a055cd0b138d01f629b87cd066a01f41ac82110342067c06a893f015640e40c5407da2760c0c3e6862b227e04f406383ff066a451429b853d0f9e01f4175810f22363ff408b90dd00521c542688099096a007402d84971b360abc1dc8d5b0cc501f689d8303227e04f43e68335041a1f3c8a287cd07fe14f489d833d060a031c29b807d0b1e1c5203ec53d19e601f44e0824114010836087811721ba00a40b482a7096a08323e7c9d104ea27f2120c60b0a3e1acc4e889ab13e226d44ff831b04f219e43e48e0f0481163e058833502fa17e428a901f0de61f5c11980990b1e0f54746407d82fa145480f907f0e6601f42fe8e8c8f9b27443dec1ab12e519b600c80f5139515ce1ac8572887f02ac00e40f98cda03e421f479d86b2084419a862b048e217c4a3823b1ad20682123c1330212091a3a5c4bd20391c96824865a8d07342c643452d8a5a2f32315c33520ed14b633c8c98807714b401d46198d7241122e8c0fb0039157e37d8caa8a7f329c6858c84807700ec2af452d80761c92260c0f1209a2052223c9471b75110628e8a6e8403262c10043e38a3a32220f0c27b03c1018e2fa806286d318542088e9086cf1c2c23942cf924e0b3a0eac5b103a90d9605f913e85ff14d421a850d0d6a1b3c814868305f20bfc079914b0de10bb62c68374807700ec3e681ab11f908e628688fb0d9d07561cd848b00b607520c8c7290819041e30c85d080db1a8c2b8403b8076252c431806d020e23f43de8845029a18aa056c09b015a00720a3c927203d031e0c782f9227501b6036829312b101b603684f30d62041c1b483670a7e031c0c888050f9605dc11c814705da126c3a5852d0e5a0ffc424423989e60d9c1b486b1020e14fc0368191100a1f2c0bb80c70882063c8968c050f9e0c0440f84610e96127c3ce4191818e15142798239031e0c64361867319d2064447688f306d6127c4754191847213cc2a2818f06321b0c3398ce90882031c0d487cf08c20dac0c84239818e151447e81a9028e109417687c904722362176c8770e5a20e211cc49b0f92233c1ff8868828f2474438891307fe126c48a40c78a86151429f84f30d620da41b381470fda031c3e5879907ba02141f140c78a7e15142a187ed09e6031c2ec814707ae05dc1b2844712ba05dc1b2803f0a8a08e401a809905da215443b42ed89e6151417686c30ce61f2446b81171ce5111e44f88ab10ce126c1ff88a287c744b486e87e3088e44b444f8335031623c408a81a907c621dc260802186ba00823f6c4f3018e17640a383d70d620da41b38805101a1f2c3cf83dd010a44b486e87e3047344b401f82388fc724f446c87e3115508e686e912d02ee13cc11c87ed10ce21a43f1c33521161f8a3f6c35d22761ef211cd12d113e21dc19a82392196062c109811504751f8e1b486790f9241ac2264191907a127c419406d820e01b40c847bd9282126c49c41919282064424f849b0df2150c3de81a90f9e051c1b289070982227c0528cc686cb048c0c7912d10520d9443347cf922621c441a87c3831e44b41b2c2fb05f2027c04983648f7b23c44768123028e22520c8c941093e126c0c8879d89820dac4194191814e1cb40c881a9225a23c2396c3fb014e144c3964191a25a06423a5c4f30d620da41b388050f9605dc43c874b014e20f23a5c513221a20f4396d0350212))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac7648aed10fa11ac764853d0a3e06ac38c8a87056a1f542eb867b14d229e440e841f0fa2152424c849b153e29f243ec46b066617e446588ed0dea11cc43e8095124923b62358ec915da373c76481e1177e070c0d58a69148e29e453e88ed14e530163808aed83562a32235d11b15650ace29e873715da06740d58aaf151a2abc159826d150d0ace28f8aaf0a7a2efc0e189c30e2a29cc5348a7d1a16185420883c906d2206c40e80bf0e521f448a084030a921aac2358fbc83870cbc4a4913b0142070c1594bf5a1d232525dfc0a9065e17ec43e4aed833a2b365578ab3835609945104aaf9ffa437404f809312492a7e4a4811b129204f4037816a833b06744d54a998d0e1f546c7871894bf1c1c5e9419d833a26d23dec6d50f7906760ce911b0f7917b637a85ed1a2e231a431c4f510c5067643487bd13de109486e8ffd0c560264267823b1b52067405f89eb13ba0da45004a279b4e425a4f7c265133927a638a8dd293c31c1c54549d98d2e13a456683c293970c544d24289820a18120f6c17d0d6e0d7405e830d158607b4865422b8a021ac4191808b04560bd4402880f03c61cac14449bf814e03aa32dc34d1da117461c7895112b508ae2f2808b04560bd216dd12d031e027c26182fd12a20b6a1f5c06f02c217421b8c3eb213e161c32d424f826a3de20fcc371003907ae0f58e2b1e4a07e4774420585f626fa0a9c2fb01f5003e007800b02a507b6127908c83d707ac0f682051c7507ae7a581eb1cc526a67288ab5074a390a4aec00d1abd232e05088ca85a70774169493592ba2d9c1358c3c924330fc49a89a90d4e24824d4cc3f131709a45ce42a582e20a940b5487d846a08dc0e18305042608ec0cf819b09b2033c48f887c92d704fc09a893692bf01740b8495d973a09b46564949a27e0234449492584761344267819f033a0c0c0678893129203ea270c7d709c1248649289211269256605180ee8c07185430142018e160ccc0838cf907fe0802376cdc702d10bbe191820f05dd0bfe257843506d624ea10dc17d0e160bfc29c830d017a2b0c30e85d3043519662fb870b020e02d411c82f90c3a1bb42d2865892ab00d405d495385f626a24a8c281021a3c3249ac935187d240667a89010ddd253e3858107061a02f42d58238929b01cc25d81729297325c0c349459172205a4a1c943191e2e824a1c6111fb9250603980e6927f149c2958c82927b41945e741e185d207823d4c07319c1180e30187a90af124ee22e913e91eb0c0c13fc30b04fe23d249cc0d301d924d61378b3c8dd7041c10c9121099e23e236ec36d003919f61e486150e3d19c61e4891485df185417742ff820e1c2c17f86eb01e61b7433e896a8437041c35a850d130e19ba100c17d15860d7418680bd04360802263c70b098e19c2474c5f10d21199610886648d4f0844474443f814a224c3538139087d063608a818c926702943fc80ee8e3f1acc2178e090c0507861aa81e08c4b09e417090708c471c6438f41c5866e0844119900b06b61adc67281c505b618943118aaf09ae2542498d143208d23a63f3835911d124be38d8928925b062c07e8f1e925701a400e49298a720d747584925834a2b62490cec91505247e085811b0039247628a8ffd05261c7e83f871f0e65246e24e8d0088e3246c077440d88e2103248dd18900f203823f2c72708f5112e3f2844a804b103c01249199a9e0bd2452c32d0a4a229248bc3c90c1e338a48ac52322510f7627b83c9081e0f722bcc5230792103c2bc42c582ea2f9c21782c49227140c23149119bae1d42486c2fd042e2a7a458c8b10725242e76d90490cc506461bf8190920f0e5c15890fc916316842d6c5ad217a096a443c4fd110d0e264588c14870f0e1c1c4803a920b085c00e49038ea21eec1e148ff8b02198a262c7510eaa13143e548fd84de2a62015c67312521f72010c02b004123ee3858495020e0c3405e85ab0cfd20d635b835b19ca0844197845b1dfa0334008893710f62dfa100c5ab04011e8610b87a0898b1ed4262466d906a26aa0a2c5490fb2204c3368a3682231ad480f91490222024c0a288cc91ef456c5f148f389e223c620882c691db104434b80dc91d7104406e48e981a636dc46648e789d219b451346f3882228ba336cd0b14e506f661182f51609044680f809322160ce428a817b06aa0bcc4938111037a19b42f386f2805700ac07748e38fb223864098b6b189a237e6858c2091bb13a455843e38a360f8a46dcaa10c2a2b42036ce2500da1c6a17fc58905fd178e2f18c4691b31f7461048d78a3a147c6124775852a1dd43ee48d3968e1c0458748d1a302274a3d0c35320f51dd63d08774916b187c45a41db83b6096a467c0cd01a20072031c00100c523265e982f515e1231e29e88671a421c2465d48c5862a2b42461c4f10fa21e8485548c18942217245fd1311da522f63cf87dc91730d3c3599094864f0cb419348b79e7e07bc7b14327864e281245ac5bd0cc1229637b901090db00e4436443fa10a10fa44cc8ab18410da61a78368859f003c16748878e0a2262438c411110d1e1632488708dd71c2c37546e98b561ba23bbc6fd0eed1be637c8cb68e070c6c38143f58a520fd206ec49b01b91a1619787848ce31c2c0838333114a19fc26886d10be21a1436e867091631c1c63c48ab8e0e) (q (ReplayFast.packedGroup 6 0xb72154c2a9161a0b5c582422191ae06740ba82210a7e44ec19e861303be1b8440b881d0ea6175c3e88bb3010a1fa45868b05198e106482a8b008c2731241338b128a7f088406f86130442235c0ba853f102e1fa45868b0508320aa416347e99172099c5f045d7960e22e45ed453f91ae175c3f4853e8c27235c1928175184a30c45f28c49162630ec1a382790832184c107849b0a921f646ec81e284430c940ba8b6f169e2b945b18b6116d21acc40f82791bf2205c3a982f704422eca220c51b088131fe1348a3696231a845888a1504c628a2588c6a1147309a41378a12944b28e41328a24951f28941318a3894ff06a453546a18c3e233406981390266256c073427f850e1a840ce827f1447034c30f80ec918b29fc2748a8e90c3288c0d58b108d432184642845504fe231424c86a122a9231663f8c85084a446c4308ae1159621844624c8590c229aa506ca0d03562afa3bcc00f23123fd405d40e58a921f643bc80e503e2393a4b3c9b90356259a13fc27f13a127564ba81ab13a929162748a4498ff2a6c430c1a91f3a11540ca8c8513a231fc4308c89182a0c5461046098c12197a63fc49918fd32260d48b0e990b32140d48c4a990f304c46480d112b640fc00e4c85a2363e72641c34b122d31fe35090d48ddb0ba437642a9960e126c58441819672126c5994001855200040c04c7d806a3c1a3fdc7fb21ce16a41e2418184f635bc0c0891e8f4345942e3418183021e8230fc8cd027204cc3f380d306b201bc30f458b893e162a623c15d219530f624f89d68b27127c55a458b8936316a21dc53908760c32188c217123d09fe137899c846f1adc1ad8ce5065e02a411b83110b2508de19782110152304c43d82370b1609fc00e482983b220a2609c217019a0f4404b808284ff034413f43e38a3e0f8a57ac3a31f0d274e1ac8db7033522364468d60920b017487340dd8d2a037230fc9051b65076e30f81da90f70844197887a92c3017c0ea48ed95be1c2456048c981da03ac034895a917f023408b90dd0126027c49387d700d205a2200c06f125506f63c981708317062c0ce81bd03522b5a0decc3703172bd40d48af51192227c0c581a714b206f42668400837b330c263886883172bd40c5845511d9062e57a852112c206740d38a590662045c0c581bd182a304c4e88b0f0d42126425a88be837b0cc408b818b010a446c4e98c17185e1a8426684b51da6106c82a87db0f36201c1ee81bc95eb2bcc44f819d0356283c198811703162bd4609c0a500f92bd61328a9a95e70674560496192c206744308f9c95db2b043838ae092c306744b04acd8152331c54c4a41866602d24b0c961158128f60758eab01dd25860d58861141d256640b8d0a90c321842128960919306744648a3d03522b5c51e81ab035225645074a3d986e2b040d38a5912b30cc422a82c121ba1a8404f84b506ed23ee56088ed834e2962464c9f900fa266a376c27b0662045c86e84c30dd9227e0ce8aa103522daa1c6c38d11d916d617481430d4a0b642da8492912b2dac3838ba490fb0ccc68b41c390321a5c39380dc833b06740e18b6a8fcb0e043f248678ad637f22f6c8c9178d070e0e1819d1779070e0ce81c30bda29020eac1d5175a22ba2f6d0cb1586032c11d806f026621f42004541961e099c622440184c62c3a1c6c70b0fa90ad629c835d1a7e22bc6a391048387067452081c31899074e61b849f180d070e29e81c30e32219c0f080df03a61aac47b8fe303bf185444a41d38386219c5578a9f129223ec24c806f10b62b344ac889e8387147c0f08aaf0a7a070c0e985410dea1cdc61b8c21066617b43ea8a59185a2f8c30a8c1502ea28f20e9c1e1038623dc3558c211a1620643bd82b5023e077c20884150802097c5eb807309760e340b582df024e074a200c5430a7a23b45df87151f9a12ec1318b0083bf07840e186ab184223dc0f0861517c63ee40ef8400856b342c40c87270a3e2abc86a885b159a104415a8c0f181a293447b80dc856b147c5578d0b10321c9c5df82b5186e23dc06e8263160d0ad61318a1483872abc0468a9f129223ec0e18499096a002c037885b056a097c566826311a52b3628f82c71841175e2eb84e917c128f61e4871e81bb13d40ba842f093628f406e4a41833a274251ec3f508e91abe24d8a788cb3126c24f8c028c971a5c52342b38d2e27020cec19d05662d32010c0a700420fea28ec70b0cb106760ce82b30a3a06ac3258707147e1e0c21f826515e5192e0d590cb02660d7429c8d5307fe192c5e48a3f179a1e0c21f892717a62bc4896831509362f2a325cbc70e5a28fa2ddc33b03d914761598acd0d5e0acc0ce81ab179214743258a3d147e2f545e38bcd0526342c27884110b762f2a51ecbc9147a342c40b8a3f178e201c21f88c8947b290421f826515e9192e0a6913f148228f405f8368887f192c39f862b0212134c21f46af833a1cb41598aec8cb30c342888b830cb217dc33386910d5e198a576c1ab147d2b363808bd49533109c30248fb895e2a7a476c33315310ace159819d155e232e0d58a3690fb14e41ae8d530cf724dc07742b3833a19ec159420191f6080233dc53906ba2b3456190cb1aa611ae0658133126e40fc11d441fa1962b0c065823b00de04cc1ae85391aa60ad64ad80ee85670674159887d118e) (ReplayFast.packedGroup 6 0x354c1ff87830d6e05f4396851302a632bc056896109d64434869815902aa0c34457871b0caa0f14161402b822200ac4f841118056044416a819d031a01320dac9ed135a0da44ef418d815600ac0c685eb227e06d216ac18d005609840dac9f9036a08ae24d822b048f27fc4ee820d13d508ae13f8993136626c418a89b6836b02ac0c68192809b27ac4d5804d13fd0636055802b030327448618153a06a054c09984470475054e1ac885f033e042412384d902a50446500802b8156053439683e3025a00ac088818121aa45b45b18c0d11e230620c0cca1022302ac096819d029a04440c0818d03a20634055802b02220604277812d033a05341f1872d093606d44788c20836b31a46858817100e1f2463c418d822202ac0a68e3f0e5a31ec64a812d061e06720c0c12d029a2e54096819d03022e1424d82d4830304b43968b78822302ac3968192805702ac0a6872d025a00ac5c883e3022209940c08b2511e62c6a088c265166900ae055812d033a05341f1872d04560c940c0802b036a2cb2015c0ab029a0c940c0822b09de04b40ce83e30e5a09fc29e910b203e188c07e8085022206340158b390d2e2cb44758b1e80572cbc0158b22864b0994115430f841a32fa115c0ab025a06740a6872d04562e5424d8b79170a0b561068ba4845702ac096819d029a0f8c396827f0a7a442c80f862301fa02140888b9509de126c5bc8b8500562d620dac4ef036a342c16388170822201c3e48b20836b2d241068b22831b2bfc57d88f115f100ae20885490fb61dbc3cd802b052904b60da88cd01a6133c26d81390266249c096818d0039051613f89b481bb0b8452340ab828a02ac11581ab139102ae05590cb024e2b0c05f83ff028a03748ab822b035627e415fc51b138a070c4e3428f86d2278a055c14513e2051411580dd22ae02ac0d5827f13aa26544d789c50a3e2f9c3a987db021e1522115c973028b03748ab81450afa2b0c1ff80cb05aa0c3c0d58c6b219604cc667819d064a05d48658127158602fc29c86b702fa09fc5838b6317b63064045820f04ce09e41a3822b185630bc385810703da02f418683d50c1a1a54869887109d61e943d386cd0ea631c43bd81871c220a3c15f430f85aa05142be8a1b1462099452842d5828a2b0c05f857d07fe03748ab82d503560c3c637819d16122d9460d8be710221d4461c82670f4630d4438870b10e50c3e8658ac3024e02fc28d8c150386308216ac1450afa0ffc06e915705aa28cc50e826514a50b5622090cb024e2b0c05f8a6914e6070e24d8411079215243ec87a30f76102468783c2828b03740a281c303560b546188c0d184e44fc13080bf16c60da460c42d5838606ac0a280dd22ae3284635817504fe2edc583808b18320b5424c849f180601cc1878b6306d20bbc05f914117b50c3e19288cd0fce049c5ed827909d20bc440b82df0ea6252a16ac51b08220b1c2a48b630fb21f9c40991588387051406e915714c629ec16a81c314e90b5689f8261017e28c41b48a6c838729b420886af0a3e0b1c2a48a310fb21f9c4098a44828b03748ab81450356070c626830f05aa0b5e8a09145017e303c5b2836918350b5613f82d502ea0cac1948b0516120b5c5724329903e1acc5f387511026229c4118bd906522d82195cc0b17ae2c0c5af89451a150c3e13f82d504c2303c5848c1b01162f9c3ab879f0fa50b560ce82611771070e62682d504fe070c08186b3085e126c28d8175061e0cac4518c0b160a13145f3432b8a920b1c3ed8c0b160a1d4c5f3430f96be2b941628b6085ab09fc0e186b30a3623343f3812713b22f5c5ec82c515ed070e28d819d0fce2ed40e18baa8553192c546414581ba455c51182a92282451405f814515022994519836914dd05168a080bf0c5e146424d8a8d05aa05141878a7304430da4110430f8de628b20a2c49b02890aa606e915714460aa45468a3704c6286450b8a1d05af0d941b442d59432285c4788a128553126c28d8a8f11ce20743e88549055228642088a1685530aa42088a4f04ca28ba154ca2d0443099452640dd90c60372055c1ab02ea09fc24d89f9228a09844dc89d5132a26bc4cf88b9102e02aa06ec22101ba0a060d589d084ef2314524422181ba25ca0e8cca90f922014409868281bb107c35080dd033a08840d58b6b04fe074413b8b07183230c46178d0b102e201c41b832a84ef45140d5810304ee0a046858263102e0b5443042819846092c60d4277989e30ec125c49b061d07460d58175033a074460c8c310bae25620e8c19d0e0606ac0ba824b03a221840268b0483a307440ce424b989e2f9458986b10f920d1c13c8b5484430374350819d0442294452d8a4f14521f24402841f1026342c52e422181ba1a840ce841f144a28dc1108d0b04ca2862110c22104ca286a110c817100e1f24132886083bf126c42e40dd8d4209fc58881ab01ba14742a08b6a81bb067419280dd0bee077c317914505e604ec26c8cf5010a256c14080fb01fa43540c387510eaa204c3da822111be30c42ea8c3a84432d8c2ea8b6483bf06745b58c4d161e074661081751a16205c45c8be28387070c27440dd91ae05d40ce82212282451409d8355017e2dac30986b3069e077c37088171032206c40e87270ed61f44154820f18e2099c1258277186a307c61581d101ba))) (q (q (ReplayFast.packedGroup 6 0x4242ae80ef078a016c49340e59da603940c990de81cb0bd4406879f101e1f442f280e508360f944618521010a44b455c4181836a035c019802b003609fc0c0822b21aa0752115c0730455075613f801b005600cc06b86bd09e606d417a880b0f6a06040398c3703aa08ae08c8f13097625340b584c305d5075641b8c2d085e11120c0c1811da6074c89841c3896a01cc0b9816b02860baa0c9c1191e26027c41541458c0e1c6c0a28fc9095e064a0dac033016e305206bc033189602dc06b802a833713c421784490f6e1e7c46c41938c1620dc7ef41818a36148455d41458bca178a019c1a904de00ca073c11901ce3c4c1b680930fad04ee0ff81fd1ca1039e08c84af086a063c789816d02d60bec049806907d5039620d84f10fc613241ed40d78526064a06ac53501aa1adc0bd84af19d2142c1b7909d07a2138206ac3390169031e88082dc816f02dc4e880b70036090205bc0b7161e00ac88c8461016e45841fd80fd04fe031c5de80d50a8630b433c87c920d6113a06ac27f0382167a063c02b016e446462540b780560b0417e83fb021240d405380b7119e006c0d48a90816f431449580e6815712bc8044081826a2542019c01b153500ae015801b11f500ae00d8a7e805300a455181a7147500a60d481ab1409006e014835d0a7202ac01580330036070a019c029005600cc4ab8035225900ce0c080ab010200a405b802b006609fc0639150810300a41ff8029016e00ac13f80330102031e06380d701aa04740b9836d047600744a882ea810300a404080c7805e255a040c0ab030227e404080b701ae00ac06a811d018e270c019817305be146c01485390ae21a5405590cb199e049c61e80e512cd020604080c7805200ac063836d12ad031e0158033016e031c21a845c818f00a401581810a1a37a405580b7018e035c0ea873b015600a40c084ab006627e44578ccf130e405c2c9886a818f14e435b817d0ba613ac21c8437128e0dcc44740b7958600a2019c181005202ac0158ac30066289c89680ab030200ac01480c700662b0c09d827f067602da09dc5390d6e05f445785d308ad00ce0638029005612bc29c835d1a0a2b0c62381810d6e05f429e843b01aa04ec896850f0c5e255c7f48033130e0f543378d470b6607d209dc02b0976060405591510302031c4e1802b015612bc4fc851b093215243ec87bb018e02ac29e8029005610ec34a84af13f2146c25d84992196049c23d9115070221aa063c0291586060429c86b7005605f428680c7020e1c2c4a780bd061a17c42d5810f8ba619ba063c0c70156266a063c02b015600a40c08c47158612ec29c835d1a0a031c6f484ab01aa143435b817d04fe071c22884eb07aa158c80b8036818f37a425588af04aa081a05bd0cb06ba1adc0be82851995020613f833b005214f438d81ec805306040158029015627e40638081138609fc18e8537027a42ec34a822b016e20e408782cb102e201c3628891082206ac4b640b7830200ac01480ab13f2031c04089c304fe0c7429b813d21761a542578435091e0dfc115851f227e02fc89d8261067a06d436f88171036201c39486c51122102c30a8405134502060158029015627e40c08537027a42ec2578435091e05f435a850d091202dc0a7895108ba016c04086dc816f14dc09e90bb02fa12bc21a848f0a1a1ad424485b10d5215bc1ea8081227d00a611581810056070c0c782fb19da0be408c912d052602ac0a280b70052049c09d8243138209e417082f0805300a40cd40b78156070c0158293030208ac89680b7031e0bec67682f909760afc09d8d4d006a217a15fc53d0e2a119435589c10d2e45447de42bd833e0a0613c82e11411090e4e288d11a9e26e20c0c1c301560602115c0ab140108862d8874c8387070c0558280838725cc055c0ab031b2b0c06590cb0476054e0378111806a03ba055c0ab0056033c0888153031a288c5ee82d71875054e08880ab0056146c0a9818d038613d45118be322820bcc09d80cb12a2047400e806f02d6126425d825f0a921f644098c211a162daa0e1c18d02a60444055802b0f86288c5219141149e02fc50a82211451063608881ab00561f0c51c87e7148d054e0a98c4c822300ac06787c303860632067d13f019e032c08e813d095e32c408841c3838608ac1218175144606746108b6b05de2c3a121c02b0f86070c52c422b989a070e055802b0f8609fc19f81530d2e13a440c881b03561dec39481c3033a09e417082bd0456284c1228243143221c450b422b84ca28da0e1c1ab0d2e2334093878b147d054e0d5802b0f862a32055c02b01564504179813b0196254420340ab8156054a0c6c18d186d02ae01582ff07c602ac0ce872d038631341a788f70dbe205c5f18a5902ea22e458741c38e5a2aca0c6c1ab14f9054e01580ab16d600ac055872d1195044621a893a8157233460981390266101a015c0ab00560ffc0e189f90a361e0c29e811118da054c1158c6b031a203c3e8842310661522115c783193d063617a8b3282a714f4055802b02220ffc0a981c313f2432c0938ac3017e1e0c0c641c3815600ac1ae85391aa6432c0998927158640fc449418d8936146c27782bf031a265c0e18265133106364d689911396268a0a9c53d015600ac08883ff0f0615f411589f88223432c099835d0a72) (ReplayFast.packedGroup 6 0x42d20e9c5470a8a1bd45878c2d182a29ac5f3830d017a2b0c86587510d2a183405f81271b1506863be877f0e521efc265412d98162adc5828c19176a0c348658be70d2a049c48140b380420c54059841f021d02ce01083150356008418a86f5016633e408740b380420c5408780b30712146c23286f5033a14e41ae830d017a333c1438d53033e068434a860d1132049c05f80cb10e2047419f87a704ae074c3f240b380420c5423286f50a7a145c059810f834e2bb2059c6b702fa14e41ae830d017a333c0d08569130e187408740218166008476491190dea2472059c12d032a02cc01086f520fe179c2a782070e6504b60598021025a083c3808ae30e02442c08480fd203e02148a486f50a9e41fc2ec87330ce6067444b825f16b62dec3ba8b8884bf1c0437a87330a9e1454239907f0bb219cc3fb8bfd221603f480f8085052a09943b988bd165d083e5608021221604248a48893203e273403480ec8337112c1ef40b380420a4c01086f50a9e41fc2ec87330ce6407c885808501fa02cc0d48c1508ca43540cd8c2c8167008488580fd025a1bd483f901f010a1b5428a84730a9e1764399867315962a44232915503362ae2010c53d0e6e008405980a7198d00860598021041e2bb212bcc070e0e3192107c4650a7a118421284bf0b16182c10781a9106d083e2a38fa281670e2409686f5041e1c1c0598c650456327c16d819d21960c3466781270d2a2fec1e190250f1502ce455841b093e1c1c1e4838105b6432c3e18ac3024e327c05f80b2841f095c1158389025a22641078aed189604b444a80c302ee0f24278851b0dea1ac4616842f122a0c1c39188050ec61e94094887117c6183416b83570de220dc26786c70e7e2c3a115c4550455083e1c48411112a1bd40ce80bd0f8610fc5578ccf1586183458788370c162f8c05f8871041e0c8c6ef8ddd068e09e43c387aa84af0b1c5768389025a225412f88990186312c23281d309e2301c1c084050f4a1e6c3c48257185a048c8968b0f010a17943ee42c78dea432c18680bd0f862b0c09386950c1a226405f825f058d0bce00f855c858f146c16387c10e5221c4205838117fd0b1e32c851b08f60f0c1c08c0284af10bc2298f72825b095c09686f5058e199488c891c858f0ce410c862105e61694330412d858e04b416dc1a915d90b1e16386fc85a30f2448a87991ee50b1e12b86f50c420b44163889885a3029c2309035198e3f4c32f42c784ae1bd489084cf1ffa086431084d906b604b4232838908220b1c896822b05b6027c4c38378858f0dc433284650a7a435441b82c700e622d42ae80ef1caa197c06881f122a6249c4e68f4305a2444c35642c788ca22c425f8f8d07023b4a12bc89d118e1bd483f85e70672345c399812d040f119429e853b028f0a4c88d80138b0e14540bd86910cd20f540098019028d075e0b6817100d20472074c353042201cc040820701d1075600d834f03a903a6074825703ae24da103c08106da233a0eac207034e0752103c1d500360b1c1b2801b040e01cc1b78ac11586432c07780cb014208ea1b2c53d06ca0dbc6268c2106d21c6406f905318890da6103801b0aba0a2405f836918290d960ea81ab16d50cfe175894c80ef08ec03b4207840e0cfa1a4c34906862f8a103c01b069e081a163c287045a0d9a103c2c7003607540d58367045a2b0c8658ccf050e032c875823b18420bac0378415040d0b1e163833f83aa06ac60342c780360d3c0ea82c703563132163c1d506ce0b1c0ea81ab0a3e075427a8b6b188a0d9421042c780360cfc16386a71da50b1e163833f1da50b1e19f801b045a0a1c14482c706df06ac0ea42c783aa13d446b825f16ba302460082c706cb074c06790de867f006c19f834f8d4e0d3a19fc33f069f0d9c0ea433f869e07540d584f5003608b4143828906ca033c89f88d704be02fc19f4365803608b4143828903aa06ac1f184f504be0d921a7c53d00360dbc0ea81a703560d3c3538ac086df2b341c68288869f07541a78367834e461a1a7c1d5035613d446b825f06ce437c1a7436783aa06ac12f88d709ea09541b2c1d3069f238c2a441d5803624cc0ea433f867e0d3c25088c1113e2ed41638bc0869f30c45b18c1906d2303219fcc4f18462db41b48c1686570cdc2fc81070e160d9c368865f0cc6133c2c0861d0cfe15d46fa8667060a1bba0eac32b03a90cf617486848657296400d86a718fd0ca62fd860505de2b34054832520862efc07580ef07a23b02192c5fb0c0a0bbc0548764838b1adc1ad82d519ca071446785d90bfa23d40248ffe862b278452c430f88ca23da12ac53704a90bfe520851c85e71c2c37542ef85121ce216fc8c71b050b5e26686ec85ab028443d41e18fce0782165c521127d0afe44f8b4a83170a1c0c542858d6a1b2a12ac4af09c9090e35c866a845b1a9c0ce41d59de2283a0e1d169000506f634987c501dd06d60da82271ce906d61168f1a830306f40b9414580e611c42ae40e5919e03b206bc073096a15740778079013e1f5c0b589cd07220df42df83c4816f2b8c46e8ad68067069c543401b8066006c587402b8b0e1a3200dc03313a200cc05b802b003609fc29e80d70d7a06d42f2818101ca01cc073860b106e05142a18fb3124603ba0a2c0e7106e182c25a8073028a3f147e581c30cae)) (q (ReplayFast.packedGroup 6 0x18c4ce81c713d60fdc82d413f971e280204cc4b90232142409f406382f60cd4763809900c504fe80e813f09b240b2045c50902f60ce41498efb01161c4448682430e6623a483f41d59382189450041d38cf213e40d341ab80262cf20d4c01315b10136079911f009a26d20d3cd4f0d8506760098bce83370be44fa414791c22012026c9d11356013409189ee809b051c4e8819b14021bec35e804d13e1066e07985090e6a043a09fd12d031e046404080ad027e05ac02982048327004c5ce4151802632d20a6c4f90cf21e242264147935627fc079810f13a23bec4f7410f9356274413689fc820f004c64d40f3802627ea045c7110a9d01f60098c3e807b00f48bf40338026307200dccb30027051c0d5808b0026006c019879d021d00ce0a3801303aa06ac4b981070066067400981d5003601f44fc8123016203cc4d289a71346126c10640f38066004c00d80b1024603cc08384f3033a051c0ea807d13f2146c0a689e313b620cc0c986151a160f2447880bf1036450439489bd080609e4170846d05e10536019801300360cd40798107033a075403e89f90f92092c40280fd10263f9c4428d0b099e18bc4dd40f3820e00cc0ce81470026075400d807d13f206ac0798975024602c44f9858f0299041e0a3801303aa06ac4b9815100260754336801303aa006c03e8123084602c48b589f90a3603cc29e8817103a1e243e88549107220cc8858803085e041a019c1470026075400d807d13f2146c0d480f30a7a25c4019898f024602c48b589851302126c4788982832703cc00989f3134e0a3c4ed418b85f2067a045c08b12e5018e10883530c3240640ec80630bea08ca0a8c01303aa03cc500412182a21242079c18b002609fc35b810f06ba03cc0ce8ce50afa2b0c4a381210f99062e00981d501e6004c0c9818b003603cc3ce819c831703cc0c5419392ca06ac4d7418b935e06a44bd414d8a36004c0ef412b8d3204ac01d410781fa44ba079c0f3020d051e00981d513a103ce0798783021f022c15340f381e6004c0ea807d020e0cd40c780b10846091c4f84107802607543e640f38026006a045c1d50027022c00940d5a0363152009c013198502d61548a7c81670acc500408b8116004c4e8408b8116004c37a87bd00260902045c01310d100ce4bc81a9133d00a635986b1197d00862e984ea802700a43808013004232ac0d581a9151a053457140298a7a004c39b86f505be00a468b82f90a9e29640108c3722760d9a014c013004214f439b8029177a446c52c818b186e09841b340298042004c3fb8c370a7a1cdc16f8c4d0052296447d8175227644fc0678261228a308417c8305017e30b45b58be30c2a21c43d2875311722ecc4698085205500a62a3854500261fdc29e87370dea1ccc83f8293203e442c33985d9185a021407e819a802700a404587090a7a004c3bb81ab22322a1a014c01301161c240108ca50a7a1ddc37a83ff005200ca045c08b002614f43bb9119004230dc1ff88fa8117004c0108c3707fe14f43bb86f511f600a6764891c8027004c01086f50052022c17f854f14fd022e08381ab0352022c29a814707fe29aa045cad70daa29f2014c0130e0e008465483ff05b5004e01086f5016602d4083808b10ca131c29a80290e6641fc2a78595002502d637a81d3186e21940c540b38dea02cc04580d5020e02d45c185f705f223fc07940d5850e1bd4059828901aa0cec18a81ed021d035614386f501660a24587808b0a6a151c05382c105f20bf447786ef079e187434e80d50be6240441b859f1f6608a473f40b38dea022c1ff85350166041c47d81478e66051c83f40b381160ffc5768899034e0c54059822b032502ce1ff8aed034e0c5437a8e2517c609e4432889501860d340bb82870a8e151441b860b040e02cc587862b06ed02ce143860b07121bd4432889501661e94438860d0401081e25a8fa284031bd476d87248167151c6ef8c708117008461b403383522832010c53d01160b7c05980210afa00cc38488fa8067022c059857d11da008401941a185f6213a059c08b0042146c37a85450a8e02cc3848701035606a45068a89033a0c3405e8ac32196333c34a860d017e049c5388bf903421e2a059c021016623ea0e4c42f0af2334c3d240b3811614f437a892905bd007e00f8168811702cc0108c050a8a02cc37a8201039221f43fb87d5050e00846168a5906ce07840ce822d041e034c61088d30aba022c1038c06839302cc0108c050391083e1878c4c839302cc37a8201041e14342398547177a234c37a81c10006072486085610ac608e2107c2010042119437a885b041e14442fb86cf0ce643546168a59085e2ef4417821b0f721d6c5d98085198d086e21786f5040214442fb86cf0042146c1b38a2302ea19cc2a38029020620bc3d887b90eb62ecc04283f310020f1c69587ca841f080405986f5041e234c19b84950bf220ec8a1865f0cc63a0c318420f804202cc52c8c2d0fee146c62686b3177a0b146104029833a00a2100c53d01661cda0e9ca5f177904b62f9865e816702cc0d480b3034e008452c40b386c602cc09682ff158104b637a81d3025a33e456041d3865602ca096c12d199e2b02096c0b3025a086c560412d8166008437a8a5903a62adc100812c83a700840e98af2840f10bc1c083dd1cde) (ReplayFast.packedGroup 6 0x4c65141ad802606b2162c01315910af60098abc8567004c62042af80263042154c01317750a9e0098a96852b004c594428f80262c72143c013161509fe0098a5484c3004c53b425f802610a212bc01316ed092e0098b92848f004c5cd424380262e02120c01316cd08fe0098cac8473004c567423380262b6a116c013188508ae0098adc8453004c5d0421b80262d0210bd12d0232020425c8093098610040b540298a0612e408e8028840f047c343846283cb07942cb8edc840301e40718fd882431a8c09041ed8962120a0e9c5850b8506be17c81ae83a3148c217849d070211da0ddc0131505053600b807c820705d427f82d081d30d4c1278c8681cb13f4358852702ee0f24061cd0b102e206c40e87230e521d8406140dd84ca2d3200bc26f002d02be02d8bac802f004c057801719562ce453e8ca3034a03a456b40178026037413a8103015e005c0e8814d16a603941348ba481cb06ec86581331586224c0378b530a663a5c41288a101ca24a45fc8c9d0dea27920ddc5010d6214cc74b8175168e32ec5fe828905c209e464a88a118f632841e489150eda06ea0a6c14d045214c428086b102ea22840d28adf15aa1fb47a890b3085e12645658ad1235220ba0e8ca8714422a3414485310e1e22840dc890a839301cc2e441a78afa24ba081c013015e28fc5788bd5179e069455480e9904a432c2358ac281cb1c3c33d85ba815f09d400980af01bb2a0c59e81a515b21a9c4c540af802e02bc51f8bcd15e22f4c5e881750a4a0a242808bc7034a2aa474b853316a62ec44508b4d179219f45e540c38a4a196c30a80c3081902be00b80af167228845a282070df63a5c2998b5315fa228410d40af815e0a2408182170512040c18d86b30a4a072425c85031142155c26c86f5034e283c5348a8b14e605dc27e83c904d228dc06e808101d2298445882e70702103c7bd8f5701ca201440987cb08ce1702072c0e50d85069e0d28289029a074428081750a4a0d143598ad115960f240d3808101d22b1c45882e70702103c7bd8f5703a6201440987cb08ce1b7a0e9c5011d5e039666086730bb2118c3ac816101c9069e28081750a4a0c6c36c86b30d5602dc558881705c209e434b81a70ea6201c39182f10ce611a42318fa501fa0f640c341d1834a09a455041c98512040c0e486fb15c2069454541c98a4a1acc0e48a79141e29a45458a7309f210bc3e48177225507260a6850102ea149435981a515aa2b44565842f22561f220a6c1a515c1040e36c86a70a6622840818c9919522e542af81d0820714cc4508e97029a3a5c18d810314f2291c0e98a8a829b1bd437d81b903d9040e0ba8e9703924244276820104362d645f98bf11a16040c217814d102d086e0ba831b068a1acc17082790d2e13a4701881710322e4417b877b047d08062928c7917f62e94649867d193d072624c84bd03da14041008b5917da2fac5f98bf10c2a040c0e4420185c209e47018b9118b632043018c6a83db31e45fd8ba51926180c63240af8db21c4c04c8a87015e069456f40af8db23a5c35386ab17f22e8c06f8c911d0a355a00bc20103da004c49080af002e12e439e8cbb151a08a4353826d174d005e00989210a0e005c546821b04530694571421b997632ac41286a70ada0e5406f8ba718ce32545fa82158702105c7c0401780260cdc4908017066e141c38690290da617bc8a188f921b61e3a057c0af0429037652380dd08dd085e56b81a514f9085613a820d95be069454340af8026248428388251d2e1a9c2b68217042a0e5436c86ab04361bfc106869b0bfe02bc316421b8db2037c3558c6317f22e8c6488e8518b9085e00986d912423a5c35585330a0e15b4353882509722c5c3f886f5072a083410acca504da2e52106c6d901be0d141068215042e09b45c242178c1e3bcc1c0881b1f321ca434b857917d908561368b74841b31dc6318bf91746180c6484207834a2a6a0f6c0130402248410381ec825f004c4908b53025d081e5a98b4304da2baa100c01312423bec44581ed95360694510419b804a27e489f819b2275077e0098aef167e1f2459841d58e2a1c6c43c86a30c3a075204dc11919d244b42578c7d206a05ac886809b0fad02b608c912d095e00bc41582af02da050405640c98192124a0ecc0130c1625f47bb41d58e3a124a0e3c0131279048e0098c6081ab08542ba408b804a27e445480f280c7004c5fb404d8df613a2012c025223e03ca012c025136900a61c58748804b00a4045812301e600a437a808b00c604fc0dc804d0ae60a4c885901f0e6641fc2a780fd010a19cc2ec89d1140200945588ad515a22b1c06a8294804b1acc4f889dd13ae27ac21784f7004904fe4e88a010dfe27f2031c04d01e600a404586f500c6048e4ff89d10df6280204cc09902461c1437d8cba8247311437b8c4c813332e465f86ff1895022e01486f501e61424397406386a605ec19c829322164524399907f0212161c34882830c32085c00e855702ca35ba014c0f3009a1f3c5c7802913a2018c4e08a01131a14cc1ac82bc80c701345c781d4805303cc3e78e9713a22634079804d06a6022c4ff8029024644b404c899d010a27744f582f509fa17941e48cd4805301340798353011627fc09f83430a4e05dc5c7802913e220c421784f9100a204c3e586e10c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b6406e8af083070ce476c85ed100a2f1c284817717a62f2c27c86b121fe14b43388bc882f70ce441b81030fda05ec1a38509214212f4260417b867220dc08187ed105a05dc5e88bd3179613e428290ff002e029c16083fb0e7e4284296817b206a0c0457884bd085e149c10a85e1224a152c1e382c282070ce40818b531369040e5a68339020628fc284808b0e5a15b4260410382062f441368836820720dc19c8bd30d622f2c0c186f50fbe1afc0dc90b307fe2f145e48bc70a5a103c0814183830620dc19c853307c62f1c416801707fe12cc89f813d17922f541c580bf0c2a342c29483c9091e064440d43e3867220dc1ef87ed0306141441690910966005a1efc1a5106d0d1e0d28a3e85ab2f4465c8679193908de02d891f1ce5071657181a51519020e259816a80230b5435b835b19ca233c10881c5046e0cbc41a8083068e0042159c033034a08e2008c01105650f7686580571585082e1088cd713a502b6793820b1c59026e056809a87b70be412e401b81be006a06cc2e901b10f662d6871c86cb01a41b242dd87b20f6c16e83dd1c890d1e6b980ec810f002431c8086856b1a3c545427f8aca4662116c4bd198e01cc1e080ec8413141c19f41ff90ce42c20ecc1d903f6082479041d99eda07fc77b41d186a63c2a0d9cc650df6319a0d3c34710a218dc31d8fd482731cdc02540df867e03ca069c7370e2a0762009c01301a606ca009c0d303a204e40d3843f04fe004c00b822c802709fc31981a701a60cfc37c8717019e004c06f83390c163f8213fc2b5004612d454f422d84820abc11682d1114a09fa15ac63301a60ad20d3c33f0c66069a09cc0a9198e008a069c0d30d4e06aa069c33f0c6615f437c80d303a21e44466802304e608b41689141027204cc1738919055e256c4a043dd87b60e8472d43db87b20b741d5839f1c8d0b761d783ad15e9017e02f82dd104e3a521ecc9a9156a0ec41d38f7c87ab118c5e18a02871713441c543d39dfe212c1bd43d1a16e1a6a1e7c5df094a315a02cc79500b20f121e1c58d14050e165c2860f174d0e0e53e8c37034a2b5a1a5c01321050d1e7ed8fd7063f190c7dd42b5867e1ddc38d81e1034e1aac00980df02a23f8a148cb69183e2afc61a8c4916e22f82061cabf183e14ac6298c7714ae2da460f8abf189230d40ba84ff07921acc061416f85d205ba138cfd306ee18b44264267802e20da10ac4e31fa633d2109c4d32211020e109809501060f4c422420f84ea07de138828683a30cfc00d41b383660c5413682868367099c1398240804718cc01181b30c3e0d0a0d9c1b30c66074449c80de83a306cc01181d112720d1a0e8c1b3004618cc19f87170df203bc1f78fdb0c923eea0d9c57d0c66008c19f892e835b18445fa402384d6008a0bcc8f7041e30ea0acc8131a163162044c089024504be2ab8ceb0aa1031641285330a12273408a88930d750226603826d0045021e3248fb8808f3b6c42c403b8a6612da011c089010e02245a9863301be04bc4128e970a66008c282872d12121d2c87f86f5072a2e14355860f172a10bc10a8b5114561a5c0ba84fb1f720fd47cc402387862d4c0118e9716b1008e0448b530c66037c5c28159079214a43078413069604bc27b81950dfe159c1398917102e206c05f88070e5244fc4438403008e008c38f817502f206b42ad80c4804704bc4128b5315ce2e5c0118507146615b401d8b7282b3183c209834b025e2d4c299815916ca12cc89f80bf122e1bd437b85530a0e312a0acc3c90a5213dc6ea871e825f2d4c1f68b9081133a5c5a9863307fe2b0c8658961019604cc2008089097a0ad41e2408996a62dd41ff8b5301122e541c08b84811302245618b530196432c03b83ff12c204bc20b8b84825f04cc4128b5316f240d45f4895b02b239e41488eb8811318cc0978b53174a022420e83d721962d4c319812f07fe258474b85330bbe06cc7bf88a117160e045be41b386ba129c86d88af1fd2261c300408996a60ffc56180bf2196049c20e8633025e02245b585df09ee221c406879f1ee62e12044cb9712362e1a043cb53174d00ee18f8b53083a0f240fb84ff030605d41e780bf158643bc093913f002e07443cc87b107ba3dcc04480870bb2176c2ee83d10d663bcc3078529102e206c39181b30e5210c4219840307060e1401d43d197522e64283917b085e127467b41d190261eec2b381d117310f3e48b8b53083a0f240fb83cf17520ffc8658b97024e27da1e7c91716a618cc0978ba687872d4c5bc400184f600047f643c181c606021c6cd3b12be439a0e0c1ab038206721c4c02513f1036613d8025022e0cc422a911b13f21d0c6ca814301b20b640b484b509510dce19f871a86cf160c2c48662860f01f4134819285670cbc18b8b7f108602841b3423384660acc0d2830686e301f41b7c1bb06db06940d443698f0a21d4320864f1f9d091e12385df04ad0d9e17d8d4486cb056c1f54357999244da1a7c3c120cd0d361a986a51051004e0098c8a868f004c4a14343802624d219fc01312410ce6009897c805b004c016432b80262cea171c01305c50c8e0098aac8637004c66d431580262ba2187c013173d0c1e0098a8485ff004c63942f78026128a178c01316ad0b9e0098bde85c3004c61442df80262e3216dc013166d0b460098c32858f) (ReplayFast.packedGroup 6 0x341c11380e087ef04640778cc702c60d040fc43f58a121cfc1398b3887a3029c1e8421788aa12e410b912d05d60f021f6ce411ed20e7c19b8f6121ca3dc21f5ce5d073e3e221f2c1a51a26312a1f1c8370c1607aa1efce951e221ecc8074187830e069427d8ad4867b0cf462543118722122c0b5831105310d361a68a2087bb1b244f343cf8ed20ab487b85c687570b3408e8148869b2a6c0d28b0e867b30542f28b0e853f0eac1e78c0a829f11740a741f981e20b34077412d825a12cc0a182e9053e05c2096c0f302860ba409690bd107e0b6423f8170825b0e043f0871503f2050c19e80d9099e134424b848f0d4a1a7c25785170be604b433187e10c62158c2e341f98fc2050c04682e9067a03641c0827b099e13443908d6f069a1c5434f8397091e12bc28b812d182607e430d436f899e13441ee433d81b208fc00984d503ef08fc1a1833d06de07da1eed09309190f561208263050d0f4e66783708583192416043d18e9e28f206ac5f501a90a2e1458ebc86cb0c3c7ab435f9526458a1abc35706be3a8c1c28e9e86bf0c541d08e9a86af3a8474e839b1d490cd67f9917312250c7625990228637037c3e3430d80160dea104c22d04110b160b3815d06ad06c60d885a101d9029619a808b0e7e0294276892c84af0b1451182568043194401042fb86ce4052012c509004a3b0c4fc40f993ba26742f289fe817b0c6c03e4021a19602f41868ac301f2008215bcec3053f13440218ac5056d070e29783b70716123a089c11305f50526017805106ed044e0a4811302ce0584039806f07160b34028c50300a106d60e181b5070a056214dc1a504de2882032c52f0716019487a414981f60bec08981670aae1bd480e852f0a62137c26e84d900d201bc03985050292056c0b0836506260ca4888840112b6304c3a788d50bb2118c075867300fe0a6c1748017063a312c0a386c085370bac1af829b053e0c5a1b2c11302ce01a4037807302b6058480e84d90a0a4284181911112b50c0e2ab901d09b2141450f86c908c63f4a17dc0fb05460526089808b02c214247f382fb102a059c049838b06c903ee0b0816702b6044c07d8533033e0d640a48269135507561c08550829305840b3815b0226274407dc533033e0c0c877806f11260e2c07d4113822601cc079411381e6024619f809102b6059c08981d501220cfc7128737228a05840a4806905d201f40d481a503761fe41e287c50382182c19c8f2c878b249c789411381220ba403e80170ff20eba048c2eb01e60ec4034806f00e6056c0b0832f078a0244089862d1b0d0f160ad80f300e60f140898426878b03cc03483b1080224dc03e87f901d6032c1b743b180fa0ebe13781aa875b08bc03e439d861e3e6a17bc39d05ed02262dc80888757105c04443a9881e02221d3c3ad01110e961d4808887470e9c04443a1874a02221cfc3a301110e6e1d08088870b0e7c044434f8762022219bc3af01110c561d5808881870f1406141218a6a048206cc2d701b1011e078804680030ba400040c5821203120f2c5b703c9081e286820682731ad409c41d38b52074a167c00b059d0c4e77c833e81f3121c07c42858b060d3a073c38122f5035e07380d684c3149438f423189f21404130422f84de09a418a421581be1c52104d03d22ce347c3448379005e3fda0d6c65d06d227f20c0c55907a5043600b8c4481873dbc3208f62812324dc11840498122012419f833700e601bc1cd409180920cfc1e887f0803322240d68384802b006400a80e08093024402484590185024604880ec818703bc104833701520c4a048c091030203ba048c0ef0412024434d833706260284024833f01da0e2c1ea80c3021a233a061c091066e012434d80a104120cfc1c583d50dae17f41e9822f06264244369870d1db23bec10a811f002e030c2d78c1508263082024c209066e1b5c2ec80490da61a6c19f854b01de02541898451050902461048337012211647cb831301dd0246104833701de02a418980910d0e05ac4b582ea879f107404443c58c9e18f47b243c383ce3cda1cdcf1d07860de21c0c2090a0e03ca1aec1a5148d0d1e079833f0eed0c3e1c0808885bb0d3c456837c836706cc1ca422780e6157425e8cc701a2089c491803521e21972113c655175a04ca111c0b313f106ce5d68d7b073505660ac8e71044a39ea0acc223044e3c120a8c15113d104ce1e282dd0111048e1b3837a811302246338159180d02264eb8ed306ba048c0448b5311ca0f746318b751ea2311c099867b04c62c620acc1231da614cc4eb808916a6318c5ba815918a2228454c82651631056609189d71da614cc0d9815914c205d44508c5b18b2048c74b8beb0112318c4458c6509fa2d4c5ba86b31a1614a430a83c9102e1c8c38f842d18be12cc49d41598246275c769808918c6222c6328b5316ea06cc76c8b1905ea056440241b382461b6437a81b30a0e28d47694301884e4632161ced901150b063278fd4854726244c6428181da25c2136c35b20b9091e35883c91f8e1b1a09cc6b70271085607780ed012a34ba0c8c247061d060e28083ce82f70a044fc41038e220a8a06ec9b502f6037437a8339020620da0bdc0dd02f60ce445d87df106d040e78a801681bb040c41b83390fda0f7c51f89b50306029c1fd80dd182603bc084840081bb)) (q (ReplayFast.packedGroup 6 0x18e0dd801306d900ce06f86d90e2a03cc01986630e6e018c03280ef012600040a187a905d2073c4464065802601941b840938cc6198407680ef015e04cc49184bb07dd00ce36c8033034a06ec06f80f300c60b5c38a873700ca024c19c893301de027c891860b03823cb2032c0f300c60b5c06f806900ca0204493912c812703cc077809f01da24cc04088cf075902460528eae80c701f41b08033060e006c03e809300c603cc0d281bb0cca024405f82c702521d8440e804d013709bc10d409181e606940dd866501da157407583d9012209bc14a80bd05b60ea41b24093813603cc0488033012601f40d280ef0376027c05380d7105607e204dc033060e03cc03e81a50376026c0a08137124e03ac077806f119d026e07988bf01be1ea404d80d281270d0c11f807d002603cc1398093015608aa049c013035201f411f8273068e006c07980c501260a52062c32101be03cc1a88817100e214c0d281bb0cca02f486e912d03bd02f60798665014e0a3a055c21b0127069433281ba811301cc3eb806d8e621572019c1a9002703cc51180131586432c065815300ed004e0798a23075a004c134807c8027024c0798013047e054c4a483290066065400d80c5037614040ba86b114460904178822900da095c37d85290792092c02688170e4610bc16f8cff1126022407d80ec812703cc5118033003603140dd82e3029a033c89d82f9060a02ac1348093057e1b8c16f40ab8066006c1738c2d1d160aa2044c033042a02f407980df01122a7c25a894900de0fb2046c15322c5022639b8150805b148c1c38477025611d2015c08905a9004630a8a8c8003004478a80111c4a000406f873701e603bc0768079005608fc01680ab023a03441a1402d81de38941f7803522c60dec17d81a68057000400880f301de00ac01a8122805703bc0768079028612bc055811d00b60d9c06481328003037c019802b000233a41b8400181e60044712806501b206ec046827b0e6e050c0898139006600ac034806f005a07dc07e81630b6a000417c832f05a6233c64380eb010a08cc3f9806704620bd4052d0130e8d000613d80010315019608981c701a500b6089803305560ab40fb832f0f5e44f43314011802212cc25780f3067e0dcc00f87148023050c008802d02e222041b790ff0429017e7b5839b1eb1010e1428f5a805b00b40088881042900b60a180648023050c0088113107d00460a190bd005a081402190f502d600ac01c805f0c520044138871a80bf1c5438c8d8f10d900b6242814f0d4a0e5c01682b1120e022c140402d828622a487f8eff02d604b484c402b805614bc450802b096614bc01681d50c1500b60ad802b805603cc19f802d0c161f8438a402d867e18a438a402b814a03cc015811305d20294712833f0c1607fc43384af005a19840be886f0b9e04cc3fe856505060d4c85e805e805b0cfc39b802d1f86399c1a5820f074608447ca81d1072d00ae0528033005603cc19f860b027203640fb802b014a03cc19f860b04f6050c0b781a1060105be18d87eb0b0e198a015c0a5005642f40798143095e3b3426e84930d4a1a7c0bb811f0d12064c0b785750ffe173a0bbc33f213900ae25780a51c4a050c16c869f02ee3b3426e80df031a0d1c11f8193175e1a340159015034d064e019845503ed0636052814312a60b6434f86a501be38940be827b2136062e3d0886e82fb2ebc015866282ef050c257883f02e1029658a817705d20294305417782ee12cc87641778966050c15b415b825a43fa08bc9dd13d60cb437b8853101a1e7c2ef84ff08263dca010c70d0a0e1adc299817d004104467268f85066e3e540889162821308d44ce40a58a0e3b0a049c2f104f20afa036c243144608e2019c355227601b4062803280db07840794033829a03ca00fc033003e0cc40c6401f80660294084806d0022062c0c690dd022e0b3c04981cb061609f467d84011dfa007c07640a5831a0424019833102b6024408b8ffd059e029407684d12222233a0adc06d0759042601982d707a500ce03681ab04de006c35e833902b601b4008818b057a0b841688287006605dc16584f9085e091c157903507f604244df418d83160dc20adc0110299041e077809f01da05ac4e6805b05b902460398090814b3ff426790dd02ae0fec0ad80110316003c0768057124e0df44c38571002901b60c5893306e1004600d80f300fa0294036819300220eba052c06d014a06ec26682650355029603e818b06d901b635e818b014a0f4c0368e2510f2194c08380f30a260f42083c10701150296175818b06e20b8c045818d064202940ce418d820e40d41fd89bf0162042608488cf07a9041e06b81f8814b0c8c031810704f21af4305833906c602946d686b10f92201440581e30ee2087c0d5418b831a03ca062c0c50e5a022a062c22f058614cc284819b018a20547f3809f012608ec0c54403a06e3492117c07d080603cc511822e88070b0c21f80f287ef19741b4823e841f083c11f42458c721734122859d0c2d0fd61128b2a822b30dc1fa8ca50806042408a811907ee029c04989cd080203b40fc805b097a0b76099858305b9100e1fd8815013e100c25c838b042e1574028440387f6100c03981f8880b0bf417c8d3d04ba1d9c1274403902a024c1fd850901da07e42b684bd0372) (ReplayFast.packedGroup 6 0x84306803d00e202561f7865c80e31834061803707fa307a01ec0210c1a044c00883c104b600f403781cd0f8a15848188353071900f60148011014a04b400380210c1a034406984d902260f04039806f00d20fbc0f180410cba0da4054809712b633ec48f91371b8e25fc1c782f904ba0a42014c0210c1a044c00883c100d201cc052812d09b201bc00b80410052078c054809712b633ec48f91371b8e25fc1c783db21a100a6010860d022600441e0825b014a01a403980d109b200a4102809500bd00a60898011000e02a439c85c4800f0084306811300220f04052812d01a601cc03780690db6458c02080a9012e174401480450612001c12d81fb025a0344069803d00bf0a6c54e403d82f20f0a010c03d014a04b40678011004201cc0899007078243e4020804506c2079c79a403d8042033c05280d3025a00440398113200e01a403787f522c643e43ff85d102f23dd40f78f54804301a403980a5025a0e54055811300220f04067806900e6029409680d300de008406c804900e240543138781007a0d4c12788c906f10146112834c807b22cc2e24021819e0294069871300e60294069806f00420dec63a80a5025a01cc01080d1019e044c00883c1008201141668653064a0d3411281d88043033c32981130022029409684d900e601bc0108097012a014439c811f002e0cf40ec402180e601a408980110802020445980410b890046067806900e60294096839500de03ac010807f019a017c07b8313007a041400880aa820b033c32b8cf50fe900f609680d101a6137c26e84d902262fbc04786530dd233d40288155023e0b64082803d046a0cea008c0a501ee0c4c06780eb0042033437a860d0cba176406880d30022047446d8ae2823b0f940d281468023034c5398011146d03de0758021019a01a403980a5025a0e54069807103920064055c0ab01ee3e841d08f8081ef0c541cd8f8a81573f047c883851f51017e039806f03a607e2010c0cf00d201cc05284d90042017c32b80aa80bf008418980cf014a01a406880eb01c2100405f86f500e604b41ca80d30a32137c26e84d9022601bc0e5865d0bb208140e983250102075c08e8739024e03dc0fb867303aa0ae401b8251049a017c18b82e506320d240cc875f0ec2201c40e83e50d8209da0eac6ab069a00dc18a83851f2609bc0bc41cb8042033c052806900e6136432980ab99ea0812010c0a500d201cc267806f004202aa061c0c3006e07ec7f540ab80d20294267811300de02ac67d891f02da012419981ca81570294096811300e6005c05581d500921f142e4803683ab0294267816c8043074c08e81d502d9004e0108012841b085c00942098856004a102c3ab0025045608a80128107020c00941c38386004a012c025002507fe552801280a3014400941498292004a0fbc335002507b618e801283c7082400941e1844e004a0efc1ed00250756181801283a7235400941d19152004a081c1030025073e1168012838f43d400941818302004a0e0c38b002506ee1098012807700ec009412f825e004a0dcc8e5002506ae0dc8012805300a400941a98982004a0d3d01d002506864258012833b0d04009419b943e004a0cac56d0025064e2f4801280e301c400941918ca2004a0c7d0d70025063688f8012831743fc00941838e6a004a0bed0b3002505de7a8801282df1cf4009416da142004a0adce97002505468778012829f2054009414d9dfe004a0a5d091002504e625b8012825b14bc009412b8a96004a08bc4ad002503ee25c801281e712cc00940df8a06004a06ec4bd00250366388801281af1c3c00940d38a62004a068c5330025033e2ab80128197155400940c98aa2004a062c54d002502f628480128163141400940ab853e31dc1d48c1e814b004c80e801300e622840fc409f82da044c0b5409b84da004a03ec01301de03b4099901d00b614bc1f88bad06d101961cd83a51cad018e88b801280970834622403393fa25cc4ff81171401007e15a80dc8037004c02586f50f19004e00d801301620ec2009c01b01e624cc06f801f0c0e0cac0098347047e03cc1b982c11f6d006e031807c802700cc2d4801f068e08fc00980f303a60c1c2e186e5076219942bf91930376021417f82b30306006a019c033003e07240794033803e08fc07980a50136019407785af0152192404f8e3903ce00ca04dc01f047e09ac04d80ab1c72079c714858520c639a43208e528157026c00f823f0026037c079832b0156299c17f85df046502ae00f80df0321029600f823f03fa07c405280ab0c721924001801f0b0a418c7a040ab8136007c1a380f306e63d4a052c1f103fa007c11f80f300ca03bc2d780a90c923b9404fc01f01be052a04dc01f01be019e25386e480cb03bc0548744806738a40f88ee4803f01f4079801f1266018a00fc01b01e6037c18380650066007c310809f00ce02ac37a80a480cf019400d8013013606ac2f2806681370c1c019809f013502ae190801301e609bc14782a7052a13f41e486c5101a1e7c0d281bb08aa44b408c82eb010a25341d483e0814b21943048218813f03cc00f83d30102063c08c83c505fa3bf204dc3070c420d6c079801f00ca44b40c7809f05fa3bf422d825901c6026c25d87fa81373c743fa83f680cb00cc079801f08c2018a019c0330135))) (q (q (ReplayFast.packedGroup 6 0x3cc0ae80fb084e057c00d837b0ac2014200dc0fb084e057c02e801b00960574005808d07ce07d445981ac811b109c1ba856121ce07d202ec15d01f602c41bb8375001615840af90e71081006e00d815f02ba03ec21383bb03ea0174873856b0ac211f41bd84eb01a2003a028c90503e9012e0ae80fb01de00d41bd856508fa03c402580ed0036015c0df83e901a604ac1f7803502460142025c481073215840254071950e09cc510402b81ba03ec046802a806f026c0bc402b806e00ac07d80dd00e201a421390690ac2439c2e2407181ba03ec015803701da012c2b08aa71ac900de07d80dd006e012a022c1fb0089012e0a9837a806f158c2b0804b006e00ac06e80fb01e607e42c4817d0cba18c413f80e8809703ec06e808c806f00ac07d80dd084e07e40a9862d1fa6008c07780ed006e029c04b838f009605a48bc8969123d008e07d80dd02a63f4c31681f9084e03cc0b183fb055a005c0118c448057037407d802b03f101ae5ac8a23156100ae07d80dd084e059c07780dd07de059c07780a302ca0fec07680fb01e603748b180370056005c02580930cba036404783e2809703cc086402b81ba059c07780a301f60dec0f99163015205941fd815f01e60ba4710898703720264015806102fa012a030c17904de0d32015c0651cca07f4793402381ba008c01580378c920022015c0dd084e00ac1b4802301da023c2d7402b81ba01aa011c28506d20374017837b216e008c319901500c600dc327802b1f6500de14290b71fa220dc1b081671ed9008e32480dd006e182c03583690c8a01840b3815d00463b5c3f68197116e023c751406b8c66172201bc0490c6603740b385c90f8a192401b40618c923eaa006c0dd02d5002603880cd209202c48b1803519ea002403080ca80130034004806b1efe0e8c7cf406b801a00241d383ea80c301c400480cd209202c48b1803507e6139c01c8427001a01ac03080ab073e0302055c14f1efe39f475d81850155033600680cd073e0e8c07d8f9e819b00340048f7f074e03ec1f540c1846a05644ce400d80e200240358e4919ce394c1c283eb001a0184066808c80c304ac04680ef02a611441f487f4801b00240388e491ca60e141f582c919ce01ac00681051cda04ac8038e6907f2030470d8e17029e0182082c0091c92394c1c283eb00e2041401a9163022e27e418789ea820b1bd400680b119ea032a060c03506bd003600480711c92394c1c283eb05921fd482480351c2e002c0068e1b10420302038c00900e23924729839b1cc101c60388337073e3e3a038cfa7074a3dfa030c18512dd0026004806100e203dc7df83a71f4d018600490e51cc1002608280091cba0c5472940098012045c21385b7217a21fa004c0611c72394c2d08e1923421e5c7888e1d001239a415d824907fa2fc41ef8b84820b0cdc1a780f71f3d02661ca8099072503de07980fb031e0e5404cc561061901e61df82cc80cb019472583371f0501462e480cd084e40542c68209019a07e405480990222014472c83a51f5d014607b839b00a23f541fa8f2880a30e6c1fc8fd68083001c07680cf02a603bc03c83ef0216052c08281330b061fd41eb81190c6619540208051023607c41298f388237160c1cf825303e23cf2028ce4f1cba397c72285cd0b360fe412f87ad0fde091430b8e35047a34ba020c0ef02a6042c08281330fea02a4053814b07de046c0208003023a0e8c0288e52823b01447bf4041808203ba08dc0ef021604140a981330fea02a4053814b07de0e9c1c28e49069a08940208e22823303bc08581050b9204ca085c0df016203c200fc7ed034a007a082c0c9025a06c207bc10b01ee0412085c0f71faa18fc7e741058c9a18f47ed40f78c8e03dc31a831e81ef191c31c8fd681d7282c4998a94819b03ec06740c387120154111407f80fe03ec76d40ab92de03cc18789f880ff215c03f8edb01be05b40e083dc80ff195c099807f1db502960bf85a31c5902560a582a280ff05340db4075a2c60a1401c817280e7022c151405582b60a8a029c28d0515010e0a6802f008616440c04043850a04b407980a500aa00bc08980431e063bbc039807500a641ca039c12d01e6029402a828500863c0c780802f08ca069c0e1800503820604001887702aa050c78288090aee190c7848ead03ca01ca021c12d01e6029402a811308ca01fc7ac80430af602540d381c3000a07047ab887702aa050c7ae88090c863d7c75a8f2f0b3201ca04ac12d01e6029402a811300863d6418a8f5680ff0a1409680f3014a01540178203012a01d4029807e812b080c142812d01e6029402a81c30382050c404807f83d23cea039c44308060bda02ac02f00aa0edc03a402180e60ed4010407b81de0a8a039c02100e3169c871402183a203cc09681c1091e04f40108153054500862c18180800b062c0a68021000a044c0c980f3007b04b40528028800b03cc0b5813d029a062c002815300530744151402180720012008c01105d2055c08d81c70b96060200cc0b900f63fba008c157025a05940e0848f0722247c085811b0316135c26a81c702c207fc37382990622421403f80ed1335001e03980a509b2001c0ce81a902320522003c073014a034c00880210c1a001c0148095003100a60148073022600441e08069014a04b41ca800706ae) (ReplayFast.packedGroup 6 0x1c0768793019e0024000800f00221b24881874112620e040b7910b00920ba40ca801500e2069413a88fc802b00046228179010d003e0018041198e005c007892301cd003e0018009002e0ba40c68041198e001c0768793000205b4058801500ce003c3bc8e73108e161448740178006001c07680570012010403682eb026a054c00e400d81a201ca001c00301ba00042e4801a80070034001802b01e6005c039815b2199005e07980030056037400c801f0186005a00fc0030056432c039400381ba03ec00c84270276000a00cc15d0046022c1518001003e03440d180011336000401280d102a2013c0cf90cb0346006406d809d035e17fc3894025811603440d18151033e0064012800100fe08040d7899a804b0344865800101ba04ba011c001003d00660008019003f001c0b380228033006406880cb032202c403c80ce80330094151401780ca0142006c0dd0019004600080111cee1604005868a802315946df400d80021722005c00b01f60704103400b81f6037c000816c8013073c0204005817a029c0d0806880030024002800113f2073c005815b032a0054175400b800201741c14009800a03740008009019e15741898177039e331c37a80bf010a002c008818d05d2005c0ca80c90a32009c3a888050032205c40c8727001a2b542178ad1141e220c5588ae102ea14047578747134219dc33a8443020203fc1e583cd00590036000800501ba0c4c0bb80cf0dea073c0058011031a0ba42ae80bf003220743b081c1198e001c0368129003e0a5c093800d226e00c448f88cf00b6211c566805f161e098c5a74019816e00640bc85c11899006600c81a5151a013452340278eba204c05b812906ba2f8a00fcbe5034a292a00bc00501ba0024003855d039e002c008818d019e0704663806d000202c40f08015028a0284423805b003a247c00b911080332b840d28276802f00240058011000a037405881cf05d2033c00081e105e6005666380dd000e01b40a989248023001406e83130aba033c00380010c16004405e80b104ce078402c803f0779004600281cf05d6056c06e83130c16331c2ae80cf000e000406484dd09be00440f080a705120bbc133833b02620ef2008c0dd000e01b44ae80e100ee005468381070249002e00280dd019e1bd40dd81c1198e001c03681cf02ee0c4c2ae800100760dac10689550142002c2df85bd0caa035400882eb002e020462588cf189a30546108ac101ca2daa008c0df023e1a02005c00501ba001c036855d06d6331c000803b041a25540bb889b08be016c057822101c206cc801823d0772002c2d180ad016a1a5c01b81a500d5002e0e28c4c801300244ff800107122744593801113a2002c0048005000200640ad898c80331bec29286d90642277427e8389044640ec40b88070d861b1417a85d9133a09a44c680d1027220b410589aa802300140ff8a0080170014058819500020e241514009800a03640d540058022002c00480cf000a044c0998657033640f400c40058002002c0208389001206dc058819b029616841ca83930bf6076c4ce800513a1006602081b502110046000800b00820e2400c8039004e004400f8170804f002c0dd80cf001201d43fa86572085007e3d98132802300e40208155002100660208173005e009a005c009000203ec005802b01de044c0b1814f084e42dc00182ad00a6005c5de400b80160d8c4e8400b800200241c480fb13e2002c00c89f901ee007c0c189eb0d5602cc1ce401f800200241c480fb13e2002c00c80b1121500664e0897302ea13ec4fc842f09321bd406c80d7018a04ac4ff89d1140202cc02685250546205c40c880713421c9c66083c708f217641f9812701f206bc0cf400b80020152004c00901f645c400480f7001203ec000800b021600d41bd818304fe012c01a800107120574008c2a319de0542005c009005603ec0a980f1084e048c54c800301b2011409d4009800201041c4810b012900161328977034a258a000c12d01e6069c07980050082022c002800101e6010400482550545002681e82cd20920bb41bb83751db6002400585610022082407c82a1105a439c0f540119db60b3400480d9008e03e2002c0dd025a05340e081df000a00440b88143004200fc40481f4802303740e08005007a07b41d9837f008500160ef81ff029a037400281c70022056c2e5884906f9004601481d101ba040c0a680cf000a044c0418011003e0064077401f803e20da00cc0dd019e044c0028083002203f40e0812d038e1a540c584ed09aa1bd40ef81bb03fe053408181d1010a062400c8ffb043a01bc56a808900f62b8a044cc4b140e2a8c66f8bb280f72b541a2807b064e34e4402880f10261cac36f81870a5203aa03dca1115a62aac5d98529122101be34a84ed00de2a342e08817100e296469c8a8a80df06940488c4a803302e4018806d017500160ef814d028600fc0a08137000a0744175806f006a0074044801880df044c09e81d100f501a641e874c808b058c1fd80dd01e601bc034815d02ce03ec071809712b6011467d9137058a10f417c8739080a07741e785c4808b038c0b3802b01f603cc3058267037a01147b3406581ba03da02ec11513f1014e02991948097030c028401b81e6006c025805587120152028c0651f5a39941cf8f928037)) (q (ReplayFast.packedGroup 4 0xf2405f8261227e27e2001c00513fe0014007800301be005400889f0802b0004002800d00120ffc0194011800a27e4000800513fa00344ee8887100a13f4358800913d6001400689dd0ce205d44b94003800e000c064400f800a022c0028973000a06944c6400d800e000c0d34009800a022a003c00d000b000c00380ed0082331c0078133006a0044002806d0382033c000801502da1c4c058803f230a005c004812108be099c0f540098006000400a816d0162005c1758008802f000c0208cc7000e03b40078133006a0044002806d0176461401f8923046d00560018041198e003c01a8015000e03b40998011000a016c004838102de01240c5873908be40bc00b82e900c2029200bc003000e03b40208cc7001e04cc01a8011000a0e040c5800100da012405d807d021900460018041198e003c01a800700da03b4099805b003a0024005808105d5003e0018007008201b46638001001e037c1b5816d052601244aa400f8006001c020806d01da00246638001001e027c0188011054a247c14e805b108e248c058884d02d900460018041198e003c04f8031002200560018007008201b400080d110aa04ba008c003001e027c0038041020e331c018812501ea426400480ed00da03842c182eb00020d4c4e780c6801f00840018041198e) (ReplayFast.packedGroup 2 0x513a2001400489f10002002c4da400180020014007800306b2043a001c001000e0014007800d1382000c09f8a01227605ec0cf400d82b6003a004c009000a0034151400380c6000a006c001000a00344ee84f7000627f4004801302b625cc4e08a01217e27ac09f81751906))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27058 : (runProg 6 (evenMask 217) (s27058,get4 s27058 0) p27058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h60 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1003 20),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1996,(R (R Z5709 u96 96) u103 103),Z1996,Z1996⟩,⟨Z2781,Z6672,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z4239,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z5182,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2224,Z2224⟩,⟨Z2982,Z7017,Z2982,Z2982⟩⟩,⟨⟨Z477,(R Z4550 u96 96),Z477,Z477⟩,⟨(R u93 Z1488 93),(R Z5454 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6106,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3274,Z7532,Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4775 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R Z5561 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6420 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,(R Z7772 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3978 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1098 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2047,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z2047,Z2047⟩,⟨Z2822,Z6795,Z2822,Z2822⟩⟩,⟨⟨Z285,Z4346,Z285,Z285⟩,⟨Z1347,(R (R Z5232 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2253,(R (R Z5851 u60 60) u124 124),Z2253,Z2253⟩,⟨Z3042,(R Z7145 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z502,(R Z4627 u103 103),Z502,Z502⟩,⟨(R u29 Z1504 29),Z5479,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3321,Z7552,Z3321,Z3321⟩⟩,⟨⟨(R Z774 u80 80),(R Z4816 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1824,Z5580,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6508,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3677,(R Z7799 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4035 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1152 24),Z5126,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2136,(R Z5745 u96 96),Z2136,Z2136⟩,⟨(R u24 Z2850 24),Z6838,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z315,(R (R Z4411 u60 60) u124 124),Z315,Z315⟩,⟨Z1384,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1384,Z1384⟩,⟨(R u45 Z2297 45),Z5954,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3180,Z7307,Z3180,Z3180⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4683 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1555 29),Z5502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2451 16),Z6260,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3385,(R Z7608 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u98 Z1860 98),(R Z5607 u96 96),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2675 u124 124),Z6587,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3721,Z7819,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4178 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z5154 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u98 Z2182 98),(R (R Z5780 u60 60) u124 124),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6869,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z352 u103 103),Z4490,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1414,(R (R Z5310 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3235,Z7494,Z3235,Z3235⟩⟩,⟨⟨(R u76 Z605 76),(R Z4751 u8 8),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5534 u96 96) u103 103),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7704,Z3465,Z3465⟩⟩,⟨⟨(R Z985 u84 84),(R Z4875 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1948,(R Z5659 u96 96),Z1948,Z1948⟩,⟨Z2749,(R Z6620 u104 104),Z2749,Z2749⟩,⟨Z3767,Z7850,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5064,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2001,(R Z5716 u96 96),Z2001,Z2001⟩,⟨Z2785,Z6684,Z2785,Z2785⟩⟩,⟨⟨Z265,Z4247,Z265,Z265⟩,⟨Z1315,Z5189,Z1315,Z1315⟩,⟨Z2232,(R Z5827 u103 103),Z2232,Z2232⟩,⟨Z2992,Z7082,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z486 76),Z4566,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1492 93),(R Z5458 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6120,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3284,Z7536,Z3284,Z3284⟩⟩,⟨⟨Z715,(R Z4779 u8 8),Z715,Z715⟩,⟨Z1783,(R Z5565 u103 103),Z1783,Z1783⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6428,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3991 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5104 u96 96),Z1114,Z1114⟩,⟨(R Z2054 u8 8),(R Z5733 u96 96),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2835,Z6801,Z2835,Z2835⟩⟩,⟨⟨Z289,(R (R Z4358 u60 60) u124 124),Z289,Z289⟩,⟨Z1355,(R (R Z5244 u60 60) u124 124),Z1355,Z1355⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5860 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3047 u124 124),Z7174,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z531,(R Z4635 u103 103),Z531,Z531⟩,⟨(R u29 Z1508 29),(R Z5483 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2396 45),Z6200,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3335,Z7556,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z787 16),(R Z4822 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6518,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,(R Z7804 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4047 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨Z2159,(R Z5749 u96 96),Z2159,Z2159⟩,⟨(R u24 Z2856 24),Z6851,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z325 u8 8),Z4435,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1394,Z5280,Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z5966,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3195,Z7313,Z3195,Z3195⟩⟩,⟨⟨Z554,(R (R Z4698 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1565 29),Z5508,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2456,Z6272,Z2456,Z2456⟩,⟨Z3422,Z7618,Z3422,Z3422⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4852 u8 8) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u45 Z1873 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6596,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3729,Z7826,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4203,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5162 u60 60) u124 124),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2193,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2193,Z2193⟩,⟨(R u113 Z2927 113),Z6874,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4507,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u76 Z1442 76),Z5426,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3254,Z7498,Z3254,Z3254⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4757 u8 8) u96 96),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,(R Z7711 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4879 u8 8) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u98 Z1957 98),Z5668,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2763,Z6634,Z2763,Z2763⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5071,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2032,(R Z5720 u96 96),Z2032,Z2032⟩,⟨Z2796,Z6707,Z2796,Z2796⟩⟩,⟨⟨(R Z270 u8 8),Z4319,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1327,Z5208,Z1327,Z1327⟩,⟨Z2238,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z7088,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z492,(R Z4591 u103 103),Z492,Z492⟩,⟨(R u93 Z1496 93),(R Z5462 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6136,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3304,(R Z7540 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z721 u80 80),(R Z4799 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1800,(R (R Z5569 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6436,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3645,Z7783,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4007 u8 8) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5108,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5737 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2839 u103 103),Z6807,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z293,Z4387,Z293,Z293⟩,⟨Z1359,(R (R Z5255 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2273,Z5865,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7208,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4651,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1532 93),Z5489,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6212,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,(R Z7580 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4829 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1838,(R (R Z5595 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R Z6572 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3707,(R Z7808 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z5141 u96 96),Z1191,Z1191⟩,⟨(R u98 Z2164 98),(R (R Z5758 u60 60) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2867,(R Z6857 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z332,Z4451,Z332,Z332⟩,⟨Z1406,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,Z7318,Z3206,Z3206⟩⟩,⟨⟨Z558,(R (R Z4710 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1569 29),Z5522,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6292,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3451,Z7625,Z3451,Z3451⟩⟩,⟨⟨Z936,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z936,Z936⟩,⟨(R u109 Z1906 109),(R (R Z5647 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6608 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3738,Z7834,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4219,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5168 u103 103),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2204,Z5807,Z2204,Z2204⟩,⟨Z2942,Z6950,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),(R Z4527 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6028,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,(R Z7514 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4763 u8 8),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u98 Z1757 98),(R Z5543 u103 103),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2517 113),Z6396,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z7722,Z3566,Z3566⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u98 Z1969 98),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2771,Z6654,Z2771,Z2771⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R Z5094 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2038,(R (R Z5725 u96 96) u103 103),Z2038,Z2038⟩,⟨Z2815,Z6743,Z2815,Z2815⟩⟩,⟨⟨Z281,Z4335,Z281,Z281⟩,⟨Z1336,Z5218,Z1336,Z1336⟩,⟨Z2242,(R (R Z5840 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3019,Z7093,Z3019,Z3019⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4611 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1500,(R (R Z5470 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2382,Z6144,Z2382,Z2382⟩,⟨(R (R Z3315 u96 96) u124 124),Z7546,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z750,(R (R Z4805 u8 8) u103 103),Z750,Z750⟩,⟨(R Z1815 u97 97),Z5576,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2579 49),Z6448,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,Z7792,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4023 u8 8),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1146,Z5114,Z1146,Z1146⟩,⟨(R u109 Z2116 109),(R Z5741 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2844 24),Z6813,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z297,Z4399,Z297,Z297⟩,⟨Z1370,(R Z5261 u96 96),Z1370,Z1370⟩,⟨(R u76 Z2281 76),(R (R Z5869 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7257 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4663 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1536 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),Z6238,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,Z7598,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4838 u8 8) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1852,(R Z5602 u96 96),Z1852,Z1852⟩,⟨(R u20 Z2647 20),Z6580,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3715,(R Z7813 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5145 u60 60) u96 96) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z2176 98),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2887 u104 104),(R Z6862 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z348 u103 103),Z4467,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1410,(R (R Z5304 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z5996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7390,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4723 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1593 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6360,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3456,Z7698,Z3456,Z3456⟩⟩,⟨⟨Z980,(R (R Z4868 u8 8) u103 103),Z980,Z980⟩,⟨Z1940,(R (R Z5655 u96 96) u103 103),Z1940,Z1940⟩,⟨Z2734,(R Z6615 u104 104),Z2734,Z2734⟩,⟨Z3758,Z7844,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4231,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,(R (R Z5814 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2965,(R Z7001 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5445,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6058,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3267,Z7518,Z3267,Z3267⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4770 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5556 u60 60) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2524 49),Z6408,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,Z7732,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1983,(R (R Z5702 u60 60) u124 124),Z1983,Z1983⟩,⟨Z2775,Z6662,Z2775,Z2775⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1004 20),Z5058,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1998,(R Z5710 u96 96),Z1998,Z1998⟩,⟨Z2782,Z6678,Z2782,Z2782⟩⟩,⟨⟨Z244,(R (R Z4241 u60 60) u124 124),Z244,Z244⟩,⟨(R u93 Z1293 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,(R Z5823 u103 103),Z2225,Z2225⟩,⟨Z2989,Z7029,Z2989,Z2989⟩⟩,⟨⟨Z478,(R Z4551 u96 96),Z478,Z478⟩,⟨(R u93 Z1489 93),(R Z5455 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6108,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3278,Z7533,Z3278,Z3278⟩⟩,⟨⟨Z671,(R (R Z4776 u8 8) u103 103),Z671,Z671⟩,⟨Z1771,(R Z5562 u103 103),Z1771,Z1771⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6422,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3591,(R Z7774 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3979 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),Z5100,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2051,(R (R Z5730 u96 96) u103 103),Z2051,Z2051⟩,⟨Z2828,Z6797,Z2828,Z2828⟩⟩,⟨⟨Z286,Z4347,Z286,Z286⟩,⟨Z1348,(R Z5236 u96 96),Z1348,Z1348⟩,⟨(R Z2263 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3044,(R Z7146 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z503,(R Z4630 u103 103),Z503,Z503⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z6156,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3323,Z7553,Z3323,Z3323⟩⟩,⟨⟨Z776,(R Z4817 u8 8),Z776,Z776⟩,⟨Z1825,(R (R Z5581 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6510,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3680,(R Z7800 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1154 24),(R Z5127 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2152,(R Z5746 u96 96),Z2152,Z2152⟩,⟨Z2852,(R Z6848 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z320,Z4415,Z320,Z320⟩,⟨Z1385,(R Z5269 u103 103),Z1385,Z1385⟩,⟨(R u45 Z2298 45),Z5958,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3181,Z7309,Z3181,Z3181⟩⟩,⟨⟨(R u76 Z548 76),Z4687,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1556 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2453 16),(R Z6262 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3386,(R Z7609 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z926,(R (R Z4849 u8 8) u96 96),Z926,Z926⟩,⟨Z1864,(R Z5609 u103 103),Z1864,Z1864⟩,⟨(R (R Z2676 u84 84) u124 124),Z6588,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3722,Z7822,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4179 u60 60) u124 124),Z139,Z139⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5158,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2185,(R (R Z5783 u60 60) u124 124),Z2185,Z2185⟩,⟨(R (R Z2892 u88 88) u104 104),Z6871,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z380,Z4495,Z380,Z380⟩,⟨(R u20 Z1415 20),(R (R Z5311 u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z7495,Z3237,Z3237⟩⟩,⟨⟨(R u76 Z606 76),(R Z4754 u8 8),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5535 u96 96),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7706 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4876 u8 8) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1949 u34 34),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2750,(R Z6624 u104 104),Z2750,Z2750⟩,⟨Z3773,Z7851,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z5065 u103 103),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2002,(R (R Z5717 u96 96) u103 103),Z2002,Z2002⟩,⟨Z2786,Z6694,Z2786,Z2786⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨Z1321,(R (R Z5190 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2235,(R Z5828 u103 103),Z2235,Z2235⟩,⟨(R Z2993 u124 124),Z7084,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4579 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),(R Z5459 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6126,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3292,Z7537,Z3292,Z3292⟩⟩,⟨⟨(R Z718 u80 80),(R Z4780 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1787,Z5566,Z1787,Z1787⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3995 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,Z5105,Z1120,Z1120⟩,⟨(R Z2055 u8 8),(R Z5734 u96 96),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2836 u103 103),Z6803,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z290,Z4367,Z290,Z290⟩,⟨Z1356,Z5245,Z1356,Z1356⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5861 u60 60) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),Z7204,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z532,(R (R (R Z4639 u60 60) u103 103) u124 124),Z532,Z532⟩,⟨(R u29 Z1509 29),(R Z5484 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),(R Z6203 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3337,Z7559,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1835,(R Z5587 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z6520,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3688,(R Z7805 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1174,Z5137,Z1174,Z1174⟩,⟨(R Z2160 u34 34),(R (R (R Z5750 u60 60) u96 96) u124 124),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2857,Z6854,Z2857,Z2857⟩⟩,⟨⟨Z328,(R Z4438 u103 103),Z328,Z328⟩,⟨Z1395,(R (R Z5282 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z5974,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3198,Z7314,Z3198,Z3198⟩⟩,⟨⟨Z555,(R (R Z4699 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1566 29),Z5516,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2467,Z6274,Z2467,Z2467⟩,⟨Z3424,Z7620,Z3424,Z3424⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4853 u8 8) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 Z1885 45),(R (R Z5635 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6600,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3733,Z7831,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z174,(R Z4210 u96 96),Z174,Z174⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5163,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2197,(R (R Z5799 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z6876,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4515 u96 96),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5428 u60 60) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z6016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,Z7499,Z3258,Z3258⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4758 u8 8),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u98 Z1749 98),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z7712,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z992 20),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1960,(R (R Z5669 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2764,Z6636,Z2764,Z2764⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z5088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2033,(R Z5721 u96 96),Z2033,Z2033⟩,⟨Z2797,Z6708,Z2797,Z2797⟩⟩,⟨⟨Z275,(R Z4326 u96 96),Z275,Z275⟩,⟨Z1329,(R Z5211 u96 96),Z1329,Z1329⟩,⟨Z2239,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2239,Z2239⟩,⟨(R Z2998 u124 124),Z7089,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z495,Z4595,Z495,Z495⟩,⟨(R u93 Z1497 93),(R Z5463 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R Z6138 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7542 u104 104),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z722,(R Z4800 u8 8),Z722,Z722⟩,⟨(R (R Z1812 u97 97) u103 103),Z5572,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2575,Z6440,Z2575,Z2575⟩,⟨Z3647,Z7785,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),Z5109,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2090 45),(R Z5738 u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,(R Z6810 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z294,(R Z4390 u103 103),Z294,Z294⟩,⟨Z1360,(R Z5258 u96 96),Z1360,Z1360⟩,⟨(R u76 Z2275 76),(R (R Z5866 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7209,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z539 76),Z4655,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1533 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z6214,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,Z7582,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4830 u8 8) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u98 Z1846 98),(R Z5598 u96 96),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2616 113),Z6574,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3708,(R Z7809 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4158 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R Z5142 u96 96),Z1192,Z1192⟩,⟨Z2165,(R Z5762 u103 103),Z2165,Z2165⟩,⟨Z2868,(R Z6858 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z334,Z4455,Z334,Z334⟩,⟨Z1407,(R Z5290 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z5986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,Z7319,Z3207,Z3207⟩⟩,⟨⟨Z564,(R (R Z4711 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1590 93),(R Z5524 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z6350,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3452,Z7626,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4857 u8 8) u96 96),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 Z1917 109),(R (R Z5650 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R Z6610 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3739,Z7835,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4222 u103 103),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1216 24),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2209,(R (R Z5808 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2946,(R Z6951 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4531 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1475 29),Z5441,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6046,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,Z7515,Z3263,Z3263⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R (R Z4765 u8 8) u60 60) u124 124),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u98 Z1758 98),Z5545,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2519 113),Z6398,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3568,Z7725,Z3568,Z3568⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z4888 u8 8),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1974 u104 104),(R (R Z5690 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2772,Z6656,Z2772,Z2772⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,Z5095,Z1091,Z1091⟩,⟨Z2041,(R (R Z5726 u96 96) u103 103),Z2041,Z2041⟩,⟨Z2817,Z6759,Z2817,Z2817⟩⟩,⟨⟨Z282,(R Z4338 u103 103),Z282,Z282⟩,⟨Z1337,(R (R Z5219 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2243,(R (R Z5844 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z3023 u60 60),(R Z7137 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4615,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),Z5474,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6146,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7547,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4809 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5577,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z6498,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3672,Z7796,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4025 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1147 u88 88),(R Z5116 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5742 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6815,Z2846,Z2846⟩⟩,⟨⟨Z298,Z4402,Z298,Z298⟩,⟨Z1380,(R Z5262 u96 96),Z1380,Z1380⟩,⟨(R u76 Z2283 76),(R (R Z5870 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7267 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),Z4667,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1552 u96 96),Z5499,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R Z2433 u103 103),Z6242,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4841 u8 8) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1854,(R Z5603 u96 96),Z1854,Z1854⟩,⟨(R Z2649 u60 60),Z6582,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3716,(R Z7814 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z5146 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z2177 98),(R (R Z5771 u60 60) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2888 u88 88),Z6863,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z349 u103 103),Z4479,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1411,Z5305,Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z5998 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3216,Z7490,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4726 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1594 93),Z5531,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z6366,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,Z7699,Z3458,Z3458⟩⟩,⟨⟨Z981,(R Z4869 u8 8),Z981,Z981⟩,⟨(R Z1945 u34 34),(R Z5656 u96 96),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2737,(R Z6616 u104 104),Z2737,Z2737⟩,⟨Z3759,Z7845,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4234,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5177,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2214,(R (R Z5815 u60 60) u124 124),Z2214,Z2214⟩,⟨(R Z2970 u60 60),Z7004,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z455,(R (R (R Z4542 u60 60) u96 96) u124 124),Z455,Z455⟩,⟨(R u93 Z1485 93),(R Z5446 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6078,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3268,Z7519,Z3268,Z3268⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4771 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5558,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R Z7769 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1984,(R (R Z5705 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2776,Z6664,Z2776,Z2776⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1005 20),Z5060,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1999,(R Z5712 u96 96),Z1999,Z1999⟩,⟨Z2783,Z6680,Z2783,Z2783⟩⟩,⟨⟨Z247,(R (R Z4242 u60 60) u124 124),Z247,Z247⟩,⟨Z1304,Z5185,Z1304,Z1304⟩,⟨Z2229,(R Z5824 u103 103),Z2229,Z2229⟩,⟨Z2990,Z7039,Z2990,Z2990⟩⟩,⟨⟨(R Z481 u12 12),(R Z4559 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3279,Z7534,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z682 16),(R Z4777 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1772,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6424,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,(R Z7775 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3981 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),Z5101,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2052 u8 8),(R (R Z5731 u96 96) u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2831,(R Z6798 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z287,Z4351,Z287,Z287⟩,⟨Z1349,Z5237,Z1349,Z1349⟩,⟨(R Z2264 u12 12),(R (R Z5857 u60 60) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3045,Z7152,Z3045,Z3045⟩⟩,⟨⟨Z510,(R Z4631 u103 103),Z510,Z510⟩,⟨(R u29 Z1506 29),(R Z5481 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6162,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z7554,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4818 u8 8) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1826,(R (R Z5584 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6512,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3682,(R Z7801 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1155 24),Z5131,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2157 u34 34),(R (R (R Z5747 u60 60) u96 96) u124 124),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u24 Z2853 24),Z6849,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z321 u8 8),Z4419,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3182,Z7311,Z3182,Z3182⟩⟩,⟨⟨Z550,Z4691,Z550,Z550⟩,⟨(R u29 Z1557 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2454 16),Z6266,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3413,(R Z7610 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z927,(R (R Z4850 u8 8) u96 96),Z927,Z927⟩,⟨(R Z1869 u104 104),(R (R Z5614 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2677 u84 84),Z6592,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3725,Z7824,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,Z4187,Z141,Z141⟩,⟨(R u24 Z1203 24),Z5159,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R (R Z5786 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6872,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4502 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1418 20),(R Z5420 u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7496,Z3242,Z3242⟩⟩,⟨⟨(R u76 Z607 76),(R Z4755 u8 8),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5536 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3472,(R Z7708 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z988,(R (R Z4877 u8 8) u103 103),Z988,Z988⟩,⟨(R Z1950 u34 34),(R Z5662 u96 96),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2754,Z6630,Z2754,Z2754⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1009 20),Z5069,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2003,(R Z5718 u96 96),Z2003,Z2003⟩,⟨Z2787,Z6696,Z2787,Z2787⟩⟩,⟨⟨(R Z268 u8 8),Z4315,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1322,(R (R Z5191 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2236,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z7086,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4583,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1494 93),(R Z5460 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6128,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3293,Z7538,Z3293,Z3293⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1788,Z5567,Z1788,Z1788⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6432,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3642,Z7779,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3999 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z5106,Z1128,Z1128⟩,⟨Z2083,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2083,Z2083⟩,⟨(R Z2837 u103 103),Z6804,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z291,(R Z4378 u96 96),Z291,Z291⟩,⟨Z1357,Z5252,Z1357,Z1357⟩,⟨Z2269,(R (R Z5863 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z3049 u124 124),Z7206,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4643 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1510 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),(R Z6204 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,Z7565,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4824 u8 8),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1836,(R Z5590 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6521,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3689,(R Z7806 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z5139 u96 96),Z1186,Z1186⟩,⟨(R Z2161 u34 34),(R (R (R Z5751 u60 60) u96 96) u124 124),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u24 Z2858 24),Z6855,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z329,Z4442,Z329,Z329⟩,⟨Z1396,(R Z5286 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z5976,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3203,Z7316,Z3203,Z3203⟩⟩,⟨⟨Z556,Z4703,Z556,Z556⟩,⟨(R u29 Z1567 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,Z6278,Z2473,Z2473⟩,⟨Z3427,Z7621,Z3427,Z3427⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4854 u8 8) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 Z1886 45),(R (R Z5640 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2682 49),(R Z6604 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,Z7832,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4211 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1210 24),(R Z5165 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6877,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4519 u96 96),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),(R Z5432 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6022,Z2329,Z2329⟩,⟨Z3259,Z7500,Z3259,Z3259⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4759 u8 8),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u98 Z1753 98),(R Z5540 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z7718,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4881 u8 8) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u98 Z1967 98),(R (R Z5677 u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2768,Z6640,Z2768,Z2768⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R Z5091 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2035,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2035,Z2035⟩,⟨Z2807,Z6712,Z2807,Z2807⟩⟩,⟨⟨Z276,(R Z4327 u96 96),Z276,Z276⟩,⟨Z1330,(R Z5214 u103 103),Z1330,Z1330⟩,⟨Z2240,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2240,Z2240⟩,⟨Z2999,Z7091,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z496 76),Z4599,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),(R Z6140 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7543 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z724,(R (R Z4802 u8 8) u96 96),Z724,Z724⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5574 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z6442,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,Z7786,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4015 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1144 u88 88),Z5111,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5739 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z6811,Z2841,Z2841⟩⟩,⟨⟨Z295,(R Z4391 u103 103),Z295,Z295⟩,⟨Z1368,(R Z5259 u96 96),Z1368,Z1368⟩,⟨(R u76 Z2277 76),(R (R Z5867 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7239,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),Z4659,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1534 93),Z5493,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6216,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,Z7584,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 Z1847 98),(R (R Z5600 u96 96) u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2617 113),Z6576,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3710,(R Z7810 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4159 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R Z5143 u96 96),Z1193,Z1193⟩,⟨(R u98 Z2171 98),(R Z5763 u103 103),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2871,(R Z6860 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z340,(R (R Z4458 u60 60) u124 124),Z340,Z340⟩,⟨Z1408,(R (R Z5295 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z5988,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,Z7326,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z593 76),Z4715,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),Z5526,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6352,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3454,Z7628,Z3454,Z3454⟩⟩,⟨⟨Z962,(R (R Z4858 u8 8) u96 96),Z962,Z962⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5651 u60 60) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),(R Z6613 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3741,Z7836,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4223 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5172,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2210,Z5809,Z2210,Z2210⟩,⟨Z2952,Z6952,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),(R Z4534 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5442,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3264,Z7516,Z3264,Z3264⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4767 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5548 u60 60) u124 124),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6400,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3569,Z7728,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z997 20),(R Z4889 u8 8),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1978,Z5697,Z1978,Z1978⟩,⟨Z2773,Z6658,Z2773,Z2773⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3885,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1095,Z5096,Z1095,Z1095⟩,⟨Z2042,(R (R Z5727 u96 96) u103 103),Z2042,Z2042⟩,⟨Z2818,Z6774,Z2818,Z2818⟩⟩,⟨⟨Z283,(R Z4339 u103 103),Z283,Z283⟩,⟨Z1345,(R Z5224 u96 96),Z1345,Z1345⟩,⟨Z2244,(R (R Z5847 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3037,Z7138,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z500 76),Z4619,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6148,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,Z7548,Z3319,Z3319⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,(R (R Z5578 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6500,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3674,(R Z7797 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,(R Z4027 u8 8),Z88,Z88⟩,⟨Z1148,Z5118,Z1148,Z1148⟩,⟨(R u109 Z2128 109),(R Z5743 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2847 24),(R Z6831 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z299,Z4403,Z299,Z299⟩,⟨Z1382,(R Z5263 u96 96),Z1382,Z1382⟩,⟨(R u76 Z2286 76),Z5871,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3158,(R Z7269 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z545 76),Z4671,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1553,(R (R Z5500 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2435,Z6250,Z2435,Z2435⟩,⟨Z3382,(R Z7605 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4842 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1858 98),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2660,Z6584,Z2660,Z2660⟩,⟨Z3718,(R Z7817 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4174,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z5147 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,Z5774,Z2178,Z2178⟩,⟨(R (R Z2889 u88 88) u104 104),Z6864,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4483 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z6000 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3232,Z7492,Z3232,Z3232⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4727 u60 60) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1595 93),(R Z5532 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),Z6368,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3460,Z7700,Z3460,Z3460⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4873 u8 8) u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1946 u34 34),(R Z5657 u96 96),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2746,(R Z6617 u104 104),Z2746,Z2746⟩,⟨Z3762,Z7846,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4235,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,(R Z5817 u103 103),Z2219,Z2219⟩,⟨Z2978,(R Z7011 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z459,(R (R (R Z4543 u60 60) u96 96) u124 124),Z459,Z459⟩,⟨(R u93 Z1486 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3272,Z7520,Z3272,Z3272⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4772 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5559 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3577,(R Z7770 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1987,(R (R Z5706 u60 60) u124 124),Z1987,Z1987⟩,⟨Z2778,Z6666,Z2778,Z2778⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z5062 u96 96),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z2000,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2000,Z2000⟩,⟨Z2784,Z6682,Z2784,Z2784⟩⟩,⟨⟨Z256,(R (R Z4243 u60 60) u124 124),Z256,Z256⟩,⟨Z1307,(R (R Z5187 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2231,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2231,Z2231⟩,⟨Z2991,Z7054,Z2991,Z2991⟩⟩,⟨⟨(R Z483 u12 12),Z4563,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5457 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z6118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3280,Z7535,Z3280,Z3280⟩⟩,⟨⟨Z696,(R Z4778 u8 8),Z696,Z696⟩,⟨Z1782,(R Z5564 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z7776,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),Z5103,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2053 u8 8),(R Z5732 u96 96),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2834 u103 103),Z6800,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z288,Z4354,Z288,Z288⟩,⟨Z1354,(R Z5239 u103 103),Z1354,Z1354⟩,⟨(R (R Z2266 u12 12) u60 60),Z5859,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3046 u124 124),Z7165,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z512,(R Z4633 u103 103),Z512,Z512⟩,⟨(R u29 Z1507 29),(R Z5482 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z6184,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,Z7555,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z781 16),(R Z4819 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1827,(R (R Z5585 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6514,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3683,(R Z7803 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2158 u34 34),(R Z5748 u96 96),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u24 Z2855 24),Z6850,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4427 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1391,(R (R Z5274 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z5962,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3183,(R Z7312 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z551,Z4694,Z551,Z551⟩,⟨(R u29 Z1564 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2455 16),Z6270,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3417,Z7612,Z3417,Z3417⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4851 u8 8) u96 96) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1871,(R (R Z5622 u60 60) u124 124),Z1871,Z1871⟩,⟨(R (R Z2678 u84 84) u124 124),Z6594,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3726,Z7825,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4195,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1205 24),Z5160,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2192,(R (R Z5787 u60 60) u124 124),Z2192,Z2192⟩,⟨(R u113 Z2921 113),Z6873,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4503 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1424 20),Z5425,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,Z7497,Z3244,Z3244⟩⟩,⟨⟨(R u76 Z611 76),(R Z4756 u8 8),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6380,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3503,(R Z7709 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z4878 u8 8) u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u98 Z1956 98),(R Z5664 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2762,Z6632,Z2762,Z2762⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2031,(R Z5719 u96 96),Z2031,Z2031⟩,⟨Z2795,Z6705,Z2795,Z2795⟩⟩,⟨⟨(R Z269 u8 8),Z4318,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1323,Z5192,Z1323,Z1323⟩,⟨Z2237,(R Z5831 u103 103),Z2237,Z2237⟩,⟨(R Z2995 u124 124),(R Z7087 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z491,(R Z4590 u103 103),Z491,Z491⟩,⟨(R u93 Z1495 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z6134,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3298,(R Z7539 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R Z720 u80 80),(R Z4783 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1789,Z5568,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,Z7782,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4006 u8 8) u96 96),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1140,(R Z5107 u103 103),Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R Z5736 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2838 u103 103),Z6805,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z292,Z4382,Z292,Z292⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨(R u76 Z2272 76),Z5864,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3050 u124 124),(R Z7207 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4647 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5487 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6210,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,Z7579,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4827 u8 8) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6532,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,(R Z7807 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4146 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R (R Z5140 u96 96) u103 103),Z1190,Z1190⟩,⟨(R Z2162 u34 34),(R Z5752 u96 96),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u24 Z2859 24),(R Z6856 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z331,Z4447,Z331,Z331⟩,⟨Z1402,(R Z5287 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,Z7317,Z3205,Z3205⟩⟩,⟨⟨Z557,Z4707,Z557,Z557⟩,⟨(R u29 Z1568 29),(R Z5521 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u104 104),Z6286,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3430,Z7622,Z3430,Z3430⟩⟩,⟨⟨Z934,(R (R Z4855 u8 8) u96 96),Z934,Z934⟩,⟨(R u109 Z1905 109),(R (R Z5644 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R Z6606 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3737,Z7833,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4215,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5166 u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2199,(R (R Z5804 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z6887,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4522 u96 96) u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1472 29),Z5438,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z6026,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,Z7513,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4760 u8 8) u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u98 Z1756 98),(R Z5541 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2515 113),Z6394,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z7719,Z3564,Z3564⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4882 u8 8) u103 103),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u98 Z1968 98),(R Z5681 u103 103),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2769,Z6652,Z2769,Z2769⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2036,(R Z5723 u96 96),Z2036,Z2036⟩,⟨Z2810,Z6726,Z2810,Z2810⟩⟩,⟨⟨Z277,Z4331,Z277,Z277⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨Z2241,Z5839,Z2241,Z2241⟩,⟨Z3018,Z7092,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z497 76),Z4603,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1499 93),Z5469,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2381,Z6142,Z2381,Z2381⟩,⟨(R Z3314 u96 96),(R Z7544 u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4804 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5575,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z6444,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,Z7789,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4019 u8 8) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R (R Z5112 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z6812,Z2843,Z2843⟩⟩,⟨⟨Z296,Z4395,Z296,Z296⟩,⟨Z1369,(R (R Z5260 u96 96) u103 103),Z1369,Z1369⟩,⟨Z2279,Z5868,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7240 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4662 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6232,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4836 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1848 98),(R Z5601 u96 96),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2628,Z6578,Z2628,Z2628⟩,⟨Z3712,(R Z7811 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z5144 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z2173 98),(R Z5764 u103 103),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2877,(R Z6861 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z343,(R (R Z4459 u60 60) u124 124),Z343,Z343⟩,⟨Z1409,(R (R Z5300 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,(R Z7371 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4722 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1592 93),Z5527,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6358,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3455,(R Z7697 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z979,(R (R (R Z4865 u8 8) u60 60) u124 124),Z979,Z979⟩,⟨Z1924,(R Z5654 u96 96),Z1924,Z1924⟩,⟨Z2731,(R Z6614 u104 104),Z2731,Z2731⟩,⟨Z3756,Z7839,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4227,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5173,Z1254,Z1254⟩,⟨Z2211,(R (R Z5811 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2963,Z6953,Z2963,Z2963⟩⟩,⟨⟨(R u65 Z446 65),(R Z4535 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z5443 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z6052,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3266,Z7517,Z3266,Z3266⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4769 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5554,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2522,Z6406,Z2522,Z2522⟩,⟨Z3570,Z7731,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z998 20),(R Z4890 u8 8),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1980,(R (R Z5699 u60 60) u124 124),Z1980,Z1980⟩,⟨Z2774,Z6660,Z2774,Z2774⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u24 Z1096 24),Z5097,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2044,(R (R Z5728 u96 96) u103 103),Z2044,Z2044⟩,⟨Z2820,Z6793,Z2820,Z2820⟩⟩,⟨⟨Z284,Z4343,Z284,Z284⟩,⟨Z1346,(R Z5227 u103 103),Z1346,Z1346⟩,⟨Z2247,(R (R Z5850 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3041,Z7139,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z501 76),(R Z4623 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1503 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7550,Z3320,Z3320⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4815 u8 8) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1823,Z5579,Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6504 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3675,(R Z7798 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4030 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1149 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2133 u97 97),(R (R (R Z5744 u60 60) u96 96) u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2849 24),Z6833,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z300,Z4406,Z300,Z300⟩,⟨Z1383,(R Z5264 u96 96),Z1383,Z1383⟩,⟨(R Z2289 u124 124),(R (R Z5872 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3169,Z7285,Z3169,Z3169⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4682 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1554 29),Z5501,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2442 16),Z6258,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3384,(R Z7606 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z883,(R Z4844 u8 8),Z883,Z883⟩,⟨(R u98 Z1859 98),(R Z5606 u96 96),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2666,Z6586,Z2666,Z2666⟩,⟨Z3719,Z7818,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4175,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z5151,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u98 Z2180 98),(R (R Z5776 u60 60) u124 124),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6865,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z351 u103 103),Z4487,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1413,(R (R Z5307 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6002,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3234,(R Z7493 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u76 Z601 76),Z4731,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1604 u96 96),(R Z5533 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2505 49),(R Z6370 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7702,Z3462,Z3462⟩⟩,⟨⟨(R Z984 u84 84),(R Z4874 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1947 u34 34),(R Z5658 u96 96),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2748,(R Z6619 u104 104),Z2748,Z2748⟩,⟨Z3763,Z7847,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5181,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R Z5819 u103 103),Z2223,Z2223⟩,⟨Z2979,(R Z7013 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z466,(R Z4547 u96 96),Z466,Z466⟩,⟨(R u93 Z1487 93),Z5453,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3273,(R Z7531 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4773 u8 8) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,(R Z5560 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6418 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,(R Z7771 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1989,(R Z5708 u96 96),Z1989,Z1989⟩,⟨Z2780,Z6668,Z2780,Z2780⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27058 ok27058)
