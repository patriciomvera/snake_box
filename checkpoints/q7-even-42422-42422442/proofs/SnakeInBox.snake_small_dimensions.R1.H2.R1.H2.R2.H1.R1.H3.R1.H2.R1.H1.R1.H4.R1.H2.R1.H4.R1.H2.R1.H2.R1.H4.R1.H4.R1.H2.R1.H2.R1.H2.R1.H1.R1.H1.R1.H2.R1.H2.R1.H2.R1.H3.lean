import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904033) (lf 6789149491433807593480) (lf 57349)) (node (lf 1302559) (lf 10603487262) (lf 1302559) (lf 1302559)) (node (lf 35737953558581) (lf 117658213859356) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 14362001492) (lf 6241820701) (lf 6241820701))) (node (node (lf 11208302727) (lf 3522847) (lf 1153022669206519822) (lf 11208302727)) (node (lf 57727112241189) (lf 12080144436) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341871) (lf 9371954882630858309662) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1107970729880502284) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3424597) (lf 17181376568) (lf 95118293049477)) (node (lf 103915460010125) (lf 17046986878) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 8265006130714777223212) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 16846094424) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147990677) (lf 3473789) (lf 8560262117887677497380) (lf 12147990677)) (node (lf 29140480991253) (lf 6346391615862070296604) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 8265042163909842763828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952553) (lf 1130534361507938372) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1597573) (lf 3293443) (lf 7969885227341442498568) (lf 1597573)) (node (lf 417827) (lf 1008898681950724136) (lf 417827) (lf 417827)) (node (lf 864792845495992488) (lf 9371702681051725103134) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827031) (lf 139654083887216) (lf 1827031) (lf 1827031))) (node (node (lf 9740205152083120300038) (lf 3326251) (lf 9076536755975767752724) (lf 9740205152083120300038)) (node (lf 11342766217) (lf 1144014371850010678) (lf 11342766217) (lf 11342766217)) (node (lf 1441187619047702584) (lf 7896017203845363302440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3490145) (lf 15972810832) (lf 87420906365063)) (node (lf 16040452263) (lf 7379409277394614468624) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906183) (lf 131952938975276) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 1130494776941264932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546503) (lf 79170474893328) (lf 8560262118987189125158) (lf 10671546503)) (node (lf 134702322573461) (lf 92369446043676) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 139650057355316) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 138004682096720) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 91268860657676) (lf 1409392645)) (node (lf 99517145063557) (lf 1008913530458210348) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466539) (lf 7896017198347805163550) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 1130504670667014152) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1138699) (lf 3359035) (lf 9076536757075279380502) (lf 1138699)) (node (lf 3154485291) (lf 13422362691) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 963862685006069800) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 10403102742) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 3178861) (lf 135255768875116) (lf 44531361898505)) (node (lf 16174669969) (lf 9371720687753653223440) (lf 16174669969) (lf 16174669969)) (node (lf 15839494340) (lf 9371810776238875213870) (lf 15839494340) (lf 15839494340)) (node (lf 13503584177088541540398) (lf 1130511269750145062) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14563860617) (lf 900827138327379996) (lf 891820483728162884) (lf 14563860617)) (node (lf 31339772796967) (lf 6715425576528734748700) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 9372026953419035902006) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 1130537662861443182) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 91268994875406) (lf 13221798021)) (node (lf 56628540203047) (lf 1080959579020197934) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 900806792530427934) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 140754333794312) (lf 1990885) (lf 1990885))) (node (node (lf 9887580933094851559428) (lf 3260741) (lf 101166210285606) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 14362001443) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 8264925065921484406828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 11007123492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161207443) (lf 3195253) (lf 7969822192339821985828) (lf 14161207443)) (node (lf 1080969475229286544) (lf 8265006115321614434320) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 62128917192721) (lf 123156980039726) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 1044936279022436408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286299) (lf 878296495940796446) (lf 1099005860212703312) (lf 1286299)) (node (lf 101717107859607) (lf 864776895999770652) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 9372026958916594040896) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2089087) (lf 107761266884616) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 90119) (lf 141304291786976) (lf 8707610875103090622472) (lf 90119)) (node (lf 10551960982613777399830) (lf 1144003926154002462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511056563710617616424) (lf 9371954881531346681884) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810589) (lf 1144037459110920276) (lf 1810589) (lf 1810589))) (node (node (lf 13355835527) (lf 3260709) (lf 1153051256509267982) (lf 13355835527)) (node (lf 31338833158153) (lf 864791188510081078) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575583) (lf 8264916056523206393896) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 16845488142) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 127556503011396) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 6198808649475800924176) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 16846258284) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3383707) (lf 9003056033251550101540) (lf 1237015)) (node (lf 64325255864357) (lf 7379409283991684235292) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 963869282075836468) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 138001997496390) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597575) (lf 3375365) (lf 1062924286098538504) (lf 1597575)) (node (lf 1466531) (lf 11275624488) (lf 1466531) (lf 1466531)) (node (lf 516139) (lf 7895981169550786134046) (lf 516139) (lf 516139)) (node (lf 1826975) (lf 698136016694919176) (lf 1826975) (lf 1826975))) (node (node (lf 11342520455) (lf 3457325) (lf 90170020102166) (lf 11342520455)) (node (lf 128104447402121) (lf 105558753960000) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575609) (lf 7896026211044618059816) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 1130512368053829652) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3195235) (lf 127557845188696) (lf 11745239183)) (node (lf 131403384938639) (lf 9371657637358869921808) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 98967723868206) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 1130512369127571492) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429642887) (lf 10939924496) (lf 882806687403638840) (lf 14429642887)) (node (lf 134702591025317) (lf 774704903452196892) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 7896107283534492270646) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443539636) (lf 1130533263338471512) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 9395896332) (lf 4630683653)) (node (lf 125905692565637) (lf 11543273516) (lf 125905692565637) (lf 125905692565637)) (node (lf 9224227824150015983770) (lf 9371756724247253647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1130512367248523272) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3506491) (lf 91270471270436) (lf 9597722763)) (node (lf 7181033515) (lf 123156241842260) (lf 7181033515) (lf 7181033515)) (node (lf 11953868501719538221060) (lf 8265105207707556298792) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577847527) (lf 1130504671606538262) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851336) (lf 3342701) (lf 17181818990) (lf 1225023080250851336)) (node (lf 12953428113) (lf 6715425569931664982032) (lf 12953428113) (lf 12953428113)) (node (lf 129757137633420) (lf 109962840309806) (lf 129757137633420) (lf 129757137633420)) (node (lf 17114734831) (lf 1044926383417786406) (lf 17114734831) (lf 17114734831))) (node (node (lf 14564139157) (lf 963859940924637212) (lf 1062957271447371844) (lf 14564139157)) (node (lf 65424767508503) (lf 7896017197248293535772) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 8855337980866691924032) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 140754334695542) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 130851414065166) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 13087653934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058205) (lf 9371846796239801221150) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 16845471756) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3211591) (lf 130853024677926) (lf 86321394720907)) (node (lf 11068532857727317475340) (lf 1144031961552699427) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118210990497927) (lf 810742496564248620) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 16845684774) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004465171) (lf 3162487) (lf 9076626836764408348708) (lf 29139004465171)) (node (lf 7717953587) (lf 7896107262643771342864) (lf 7717953587) (lf 7717953587)) (node (lf 1728595) (lf 7084369478396991160372) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 1130534360702631992) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1286173) (lf 819744752982736926) (lf 1108019656671526992) (lf 1286173)) (node (lf 135801968418983) (lf 105563585773596) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 1080973869248577608) (lf 1810587) (lf 1810587)) (node (lf 1720444884563509310) (lf 127552476479496) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 155659) (lf 1157564758318907584) (lf 8560117987306438590472) (lf 155659)) (node (lf 999886538786652302) (lf 810740302842593320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107974313) (lf 6346436652957855711262) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 123159664394326) (lf 6510338079) (lf 6510338079))) (node (node (lf 1122313) (lf 3211559) (lf 108861583835156) (lf 1122313)) (node (lf 10920724715757726105608) (lf 1008906383028650038) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17114325175) (lf 7379481348182792060968) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 137998239399950) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3391835) (lf 13288210502) (lf 25840603766799)) (node (lf 11142328850567594852390) (lf 702640712344371216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259970569) (lf 1080958476085788716) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 16846323828) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3506559) (lf 828753596270444582) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 8855148809891132719132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1144013269855010868) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1130531063107223622) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8560262102494514708488) (lf 1335443)) (node (lf 29140078338053) (lf 819749701120606252) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548467) (lf 783713202218582046) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1130485978969063432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11342520453) (lf 3277107) (lf 127553416003606) (lf 11342520453)) (node (lf 101716168319113) (lf 1080969474624847936) (lf 101716168319113) (lf 101716168319113)) (node (lf 17248559289) (lf 864783493069537320) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 1044920335634071572) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3342691) (lf 135254426697816) (lf 96217938911367)) (node (lf 12953444525) (lf 8855193839290336739344) (lf 12953444525) (lf 12953444525)) (node (lf 972888033719779464) (lf 8855256906177794457646) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574827) (lf 1071946881670430756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 100615985488007) (lf 1144021517400522768) (lf 972878680488017976) (lf 100615985488007)) (node (lf 134702322458773) (lf 94568469331996) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 12214501430) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975162455) (lf 1130537662458789992) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 130851279847436) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 819750800632234030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575901) (lf 9371765731446508404766) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 1044920334828765192) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3408193) (lf 11006509092) (lf 1155085)) (node (lf 15772000427) (lf 1335380) (lf 15772000427) (lf 15772000427)) (node (lf 13490495621) (lf 8855446054063609479208) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 1130522263792844822) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 3260783) (lf 6789149506826970382372) (lf 9731940489)) (node (lf 16174817449) (lf 98965710602256) (lf 16174817449) (lf 16174817449)) (node (lf 15973728454) (lf 1080959575597416494) (lf 15973728454) (lf 15973728454)) (node (lf 140203773485231) (lf 1130534359494672422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118759605059732) (lf 1008913529384468508) (lf 972886377069412422) (lf 118759605059732)) (node (lf 65425170161703) (lf 9371756723147742019612) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272279) (lf 1080969471202066496) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 1152999579059339272) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 6125057700878335901710) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 864790095440904244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592311) (lf 10603888670) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1130512367516958732) (lf 1925315) (lf 1925315))) (node (node (lf 10537246859) (lf 3342663) (lf 108863999754296) (lf 10537246859)) (node (lf 11611234445) (lf 15033720928) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 98967589650476) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 13154607172) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3342711) (lf 8560172045895129923620) (lf 46732801187861)) (node (lf 16308936883) (lf 9664364560) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 7379562419573154644020) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1130512371275055172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 89620801552414) (lf 1153055660595642472) (lf 85837127663780156267462668)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 8855401035659521736776) (lf 2056403) (lf 2056403)) (node (lf 141304358953183) (lf 17180983304) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 882780299124572168) (lf 1106053)) (node (lf 1335331) (lf 900812289283219496) (lf 1335331) (lf 1335331)) (node (lf 12416639145) (lf 7895963155152276619294) (lf 12416639145) (lf 12416639145)) (node (lf 15101321431) (lf 139652339056726) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740061023700435124228) (lf 3326247) (lf 135249863294996) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 1080963973643788342) (lf 101716168335525) (lf 101716168335525)) (node (lf 9371810785588483047582) (lf 95668786282536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 1130538755930636302) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 135253218738246) (lf 9961448974183116652550)) (node (lf 11745452175) (lf 6346391609265000529936) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745161) (lf 117659287601196) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194605) (lf 2097179) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256777044239291965446) (lf 878296495001272336) (lf 1044926379995037734) (lf 10256777044239291965446)) (node (lf 101716973740197) (lf 6715371533333206204444) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 8855446060660679245876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 138003205521488) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 872488965) (lf 3211529) (lf 78074720927756) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 94563637682220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 9371729702649489375262) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 1130493675550572552) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490069641) (lf 3424567) (lf 6789140491931134230550) (lf 13490069641)) (node (lf 15637881001) (lf 13087801408) (lf 15637881001) (lf 15637881001)) (node (lf 614467) (lf 900812290088566824) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1098963531162615828) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 3228009) (lf 134155988795496) (lf 6420178585566483398790)) (node (lf 11745435793) (lf 6715389541134645952528) (lf 11745435793) (lf 11745435793)) (node (lf 1486246156182241290) (lf 864786791604420654) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 69826438324271) (lf 1130538757407031332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659209) (lf 783715955829489692) (lf 140749837041720) (lf 10134659209)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 8855446061760190873654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 1130534364192292972) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3490067) (lf 1044912086343876620) (lf 11074117765)) (node (lf 30239724216359) (lf 95668451049518) (lf 30239724216359) (lf 30239724216359)) (node (lf 499765) (lf 8265006123018195828766) (lf 499765) (lf 499765)) (node (lf 942147) (lf 1098963530357309448) (lf 942147) (lf 942147))) (node (node (lf 15944059559941) (lf 3547567) (lf 130852890460196) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 139646433132611) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 9372026945722454507560) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 1130537656955863062) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 8707610890496253411364) (lf 82814444134824463330082835)) (node (lf 1080969475363537064) (lf 819734302656217104) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130856783495310) (lf 8855401021365870575662) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040911023) (lf 1130511270958104632) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 13087506460) (lf 9076897071433748742214) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 117660629778496) (lf 778333) (lf 778333)) (node (lf 208914994790460) (lf 7305586267904576503816) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 9002749776382260445198) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 963869287243235380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 1130531059214909452) (lf 1597603) (lf 1597603))) (node (node (lf 9731940485) (lf 3342667) (lf 129754720993336) (lf 9731940485)) (node (lf 15906218149) (lf 16107462768) (lf 15906218149) (lf 15906218149)) (node (lf 40136939708425) (lf 8264961094718503436332) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 16845946950) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537312403) (lf 3375485) (lf 1153029267752779812) (lf 10537312403)) (node (lf 1482805) (lf 9371954874934276915216) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8855301945472603127860) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194345) (lf 1044942876092203076) (lf 16175194345) (lf 16175194345))) (node (node (lf 990878240020267148) (lf 963857187447791646) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9076626847213796245654) (lf 10469670940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 131954818023496) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 8560027915313891016712) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 90117) (lf 141304358904001) (lf 7305658325498614562824) (lf 90117)) (node (lf 34636696838159) (lf 10940039198) (lf 34636696838159) (lf 34636696838159)) (node (lf 31339772813353) (lf 9371909845535072895004) (lf 31339772813353) (lf 31339772813353)) (node (lf 761885) (lf 1144031961552699476) (lf 761885) (lf 761885))) (node (node (lf 13355786375) (lf 3178789) (lf 1098956382189256718) (lf 13355786375)) (node (lf 31338833174537) (lf 13087703092) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341855) (lf 131951999451166) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1130538755796418572) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246853) (lf 3359063) (lf 108864805060676) (lf 10537246853)) (node (lf 130303739076749) (lf 17046683715) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 105564659515436) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 15570526312) (lf 7315742795) (lf 7315742795))) (node (node (lf 12147925125) (lf 3506557) (lf 8781623046772594769956) (lf 12147925125)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8855337974269622157364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 1098986071620747332) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1138823) (lf 3318163) (lf 9002902895471056437256) (lf 1138823)) (node (lf 1351843) (lf 1008913530189774888) (lf 1351843) (lf 1351843)) (node (lf 516157) (lf 6641602572536254922782) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 137997836312584) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152083120300036) (lf 3375405) (lf 1098959680724140052) (lf 9740205152083120300036)) (node (lf 15637749927) (lf 900825483422728227) (lf 15637749927) (lf 15637749927)) (node (lf 175926223028284) (lf 8264952085320225423400) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 1130494775867523092) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3514795) (lf 16375513168) (lf 9731956871)) (node (lf 16040583343) (lf 711647911599128592) (lf 16040583343) (lf 16040583343)) (node (lf 119310502125705) (lf 9372026947921477763116) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 828752501791981604) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224791) (lf 963877532305375248) (lf 8707908129171172032550) (lf 12282224791)) (node (lf 103916265447589) (lf 9371702679952213475356) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 8265006136212335362102) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443654324) (lf 17181925456) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 101164465455116) (lf 2483134469)) (node (lf 125906229469349) (lf 1080958476085461027) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 882790748243132424) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1006739467) (lf 3391803) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 3020251147) (lf 13423370312) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 1008898681950863400) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 16845553686) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3195245) (lf 17181802604) (lf 44531361882121)) (node (lf 12953428137) (lf 6715398548333900709904) (lf 12953428137) (lf 12953428137)) (node (lf 14765555852) (lf 7896107279136445759534) (lf 14765555852) (lf 14765555852)) (node (lf 140203907735787) (lf 1130512369261789222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14564139159) (lf 85767544397852) (lf 7969885260326791331908) (lf 14564139159)) (node (lf 34638441930791) (lf 7084360458003596869660) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 139650191573046) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 1108016360619688046) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 101164599672846) (lf 7231862348606289805445)) (node (lf 56628003266567) (lf 11677319203) (lf 56628003266567) (lf 56628003266567)) (node (lf 12953559213) (lf 7896107270340352737310) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 698139315498287116) (lf 1876163) (lf 1876163))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 11140726822) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 14362632278) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 95669054717996) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960348811304) (lf 16845668388) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161436819) (lf 3228021) (lf 8560118002699601379364) (lf 14161436819)) (node (lf 1466419) (lf 105562780467216) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 9371954891426951331886) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946257) (lf 1130531062167699512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302683) (lf 783715955963707422) (lf 140753058463824) (lf 1302683)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 139650862661696) (lf 1827037) (lf 1827037)) (node (lf 69826975227999) (lf 108860778528776) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 155655) (lf 141304291786944) (lf 1153012773199069192) (lf 155655)) (node (lf 10551960982613777399822) (lf 1144021518340046878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1405154423445291048) (lf 131951865233436) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826911) (lf 16107044948) (lf 1826911) (lf 1826911))) (node (node (lf 11208417415) (lf 3309861) (lf 1153052356020912142) (lf 11208417415)) (node (lf 57728185999397) (lf 900819985864613942) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114341567) (lf 94569274638376) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 738675560569667598) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3277145) (lf 134153572876356) (lf 1171471)) (node (lf 61026049810471) (lf 6420169578360718196752) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120437257) (lf 9371846803936382615596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 15973179502) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 3408255) (lf 9076843009546522525732) (lf 30238650327059)) (node (lf 64325255864341) (lf 711654508668895260) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254355) (lf 1008905279020630068) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662547) (lf 972886381565771846) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1098953083654373384) (lf 1204363)) (node (lf 1351717) (lf 1144006675268616232) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 1130481580922486792) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490004103) (lf 3359023) (lf 108861718052886) (lf 13490004103)) (node (lf 12416524453) (lf 963875879145463872) (lf 12416524453) (lf 12416524453)) (node (lf 17248559295) (lf 8264961092519480180776) (lf 17248559295) (lf 17248559295)) (node (lf 7449944167) (lf 137998642053140) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3228003) (lf 129756868477016) (lf 96217938911371)) (node (lf 131404458745999) (lf 6420223621556246741008) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 1130522264732368932) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429905047) (lf 9664225296) (lf 9002893914660080746552) (lf 14429905047)) (node (lf 134702591025301) (lf 7895981168451274506268) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 8265042165009354391606) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1071975468972752984) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 118756651761676) (lf 4630814725)) (node (lf 125906229436549) (lf 13087637548) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548349) (lf 819741999237611550) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 137997836746760) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3522875) (lf 101166076067876) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 131948912214051) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940559313576148996) (lf 8855401018067335692328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 882790749182656534) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250834952) (lf 3162479) (lf 135256305746036) (lf 1225023080250834952)) (node (lf 16174817453) (lf 7379508356586416799760) (lf 16174817453) (lf 16174817453)) (node (lf 16040845511) (lf 9371846805035894243374) (lf 16040845511) (lf 16040845511)) (node (lf 140203907735727) (lf 1130531060959739942) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14564139145) (lf 963856087936163868) (lf 1098986069003206724) (lf 14564139145)) (node (lf 30239992635415) (lf 8264952078723155656732) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854937160) (lf 109964048269376) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280234678) (lf 5460866824533992112136) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 134149948997646) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 1144009973803499566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 963857187447930910) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1130494775330652172) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3227975) (lf 134151559610406) (lf 95117487743115)) (node (lf 11068532865973856059404) (lf 1144031966183538774) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 7896017206044386557996) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 12348489755) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190509587) (lf 3211639) (lf 1153022670682914852) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 8265042144118633463824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 1130537659237564472) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10478020865789331144716) (lf 864780749256523806) (lf 140753863868496) (lf 10478020865789331144716)) (node (lf 105015642742935) (lf 9371810766343270563868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 13422461000) (lf 1827027) (lf 1827027)) (node (lf 1720444884026638398) (lf 129751499767816) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 286739) (lf 141303352131776) (lf 8707691939896383438856) (lf 286739)) (node (lf 999903581552459926) (lf 819747502097350696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639157) (lf 6641584558137745408030) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 9371954913417183887446) (lf 8523604055) (lf 8523604055))) (node (node (lf 22541129293831) (lf 3227943) (lf 9932767252) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 1008906378532118582) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12819226783) (lf 783718699776720936) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 972862741193359374) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3440987) (lf 118760544075846) (lf 25840603750411)) (node (lf 11142328850567594852366) (lf 8855139796094808195088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333810761) (lf 11543412780) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584194667) (lf 16509747227) (lf 7584194667) (lf 7584194667))) (node (node (lf 10256632915856606773254) (lf 3539327) (lf 8560118003799113007142) (lf 10256632915856606773254)) (node (lf 93091568025198314593337364) (lf 86871887822876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 8855401024664405458996) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1130533262130511942) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8707908112678497615880) (lf 1597587)) (node (lf 55528894341157) (lf 864785697394393132) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 7895990176750040891422) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 10402988040) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490004101) (lf 3391797) (lf 135249997512726) (lf 13490004101)) (node (lf 128105521160357) (lf 12885426211) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151800) (lf 7896071247040891846696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1130533258775068692) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480967) (lf 3424615) (lf 17181638744) (lf 10671480967)) (node (lf 11745468561) (lf 92368640737296) (lf 11745468561) (lf 11745468561)) (node (lf 1044945627757707400) (lf 100067235512366) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856929839) (lf 1130534359360454692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171532423) (lf 734173611149213724) (lf 1044936275599687736) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 9371720694350722990108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 8855401025763917086774) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162423) (lf 1108013062084804712) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 134149814779916) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 864786796906020910) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532541) (lf 7379562407478526738462) (lf 532541) (lf 532541)) (node (lf 843811) (lf 1130531058946473992) (lf 843811) (lf 843811))) (node (node (lf 15944059559947) (lf 3473729) (lf 118758262374436) (lf 15944059559947)) (node (lf 11745452171) (lf 688195) (lf 11745452171) (lf 11745452171)) (node (lf 125907571875973) (lf 123156577386536) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 1044920335768289302) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724123619464) (lf 3285391) (lf 7305658340891777351716) (lf 79724123619464)) (node (lf 16174620817) (lf 9371756716550672252944) (lf 16174620817) (lf 16174620817)) (node (lf 14899789966) (lf 11677630510) (lf 14899789966) (lf 14899789966)) (node (lf 16040943791) (lf 1130537658029604902) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684649324680) (lf 1080949679992365084) (lf 1062958370958999622) (lf 972878684649324680)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 12885590080) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 81372987424776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 6789140487533087719438) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 900818886352863267) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592303) (lf 1144001175227105310) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 137998105182220) (lf 1925283) (lf 1925283))) (node (node (lf 11610988683) (lf 3162443) (lf 12348686392) (lf 11610988683)) (node (lf 15906218155) (lf 15033172035) (lf 15906218155) (lf 15906218155)) (node (lf 44535120453701) (lf 9371756731943835041836) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 16845930564) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 8781532974780047196196) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 1143993478645710864) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771729391762) (lf 864790090139303988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363565) (lf 138001863278660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914386137229) (lf 107212987596830) (lf 1153052362329145452) (lf 103914386137229)) (node (lf 7010591510958326464662) (lf 9371846795140289593372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 117661166649416) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 6125057697579801018376) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7969876220142187741192) (lf 1138821)) (node (lf 303139) (lf 92369916166184) (lf 303139) (lf 303139)) (node (lf 12953526453) (lf 8264898036627138740254) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 131956428636256) (lf 1843423) (lf 1843423))) (node (node (lf 9740205138888510980100) (lf 3375401) (lf 17181081620) (lf 9740205138888510980100)) (node (lf 92919941079177) (lf 12215148598) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 9371729708147047514152) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 698140415546802196) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 17181491270) (lf 9961448981879698046982)) (node (lf 16040452267) (lf 6420178585559972954128) (lf 16040452267) (lf 16040452267)) (node (lf 119310502125765) (lf 8855446056262632734764) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693613) (lf 2097307) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671546515) (lf 819744752043212816) (lf 1062940778772955174) (lf 10671546515)) (node (lf 101716973740181) (lf 7084306414808068325404) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 123157382692916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852433461) (lf 127553751547984) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 6789068428839538032652) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 963864884028997667) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 7084360459103108497438) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 747682759421771784) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110512261177481) (lf 3178809) (lf 7231862349700968775702) (lf 110512261177481)) (node (lf 15637749897) (lf 109956800512035) (lf 15637749897) (lf 15637749897)) (node (lf 680003) (lf 8855337967672552390696) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1130537656821645332) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 3260777) (lf 135255500439656) (lf 1187857)) (node (lf 16174669993) (lf 774698306382430224) (lf 16174669993) (lf 16174669993)) (node (lf 15906611397) (lf 8265006131814288850990) (lf 15906611397) (lf 15906611397)) (node (lf 13503584177088541573222) (lf 140754334023716) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12416376981) (lf 810737553593761820) (lf 8707908139066776682552) (lf 12416376981)) (node (lf 9002857884217955877012) (lf 8855220867485170778140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 123157516910646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 1130537662727225452) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 82472901722126) (lf 13221601413)) (node (lf 25841275035655) (lf 963865988708352046) (lf 25841275035655) (lf 25841275035655)) (node (lf 4094009373) (lf 8855301933377975222302) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740152582149) (lf 3178821) (lf 134151425392676) (lf 24740152582149)) (node (lf 1417261) (lf 1008923975214694486) (lf 1417261) (lf 1417261)) (node (lf 56630687883271) (lf 139649252048936) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960349040712) (lf 1107970730551590934) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 3408241) (lf 1153012775078117412) (lf 10134659219)) (node (lf 1080959579624636560) (lf 100065222246416) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 62128917192777) (lf 117659421818926) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 1130512370469748792) (lf 17114718383) (lf 17114718383))) (node (node (lf 237595) (lf 1144003926019784732) (lf 1044953867785797712) (lf 237595)) (node (lf 93696104730988573316399126) (lf 100066027552796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761883) (lf 123158187999296) (lf 761883) (lf 761883)) (node (lf 208914994659388) (lf 90169080578056) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 79187223900077411688054791) (lf 3440927) (lf 747675608838094862) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 1080962877555081268) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 9371909846634584522782) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1130533258238197772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293082253) (lf 3178833) (lf 130854232637496) (lf 95118293082253)) (node (lf 12684992653) (lf 16107044931) (lf 12684992653) (lf 12684992653)) (node (lf 48933703852103) (lf 100067101294636) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110232232) (lf 1269840) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12147925139) (lf 3391869) (lf 7969885242734605287460) (lf 12147925139)) (node (lf 31339638579237) (lf 131951059927056) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 105565196386356) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952559) (lf 1130531062973005892) (lf 17248952559) (lf 17248952559))) (node (node (lf 990895282651873428) (lf 963877533244899358) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9076653869361651826838) (lf 1144000075715477532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 9372026963314640552008) (lf 794717) (lf 794717)) (node (lf 9445881521099733975230) (lf 8707601867903835865096) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 155653) (lf 141304358772929) (lf 7969741112153366380552) (lf 155653)) (node (lf 10551816850382935736334) (lf 10603749406) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35737953558569) (lf 8855446047466539712540) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843421) (lf 1080987063388209236) (lf 1843421) (lf 1843421))) (node (node (lf 10134610055) (lf 3195173) (lf 1107963581578215438) (lf 10134610055)) (node (lf 57728185999399) (lf 1144013272338382900) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 9372026940224896368670) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 698139315632504846) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3424599) (lf 13153992772) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 17047249022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 900814489111822380) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 16846225512) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516339626117) (lf 3539325) (lf 9076770951952484466724) (lf 99516339626117)) (node (lf 64324987412501) (lf 6641539521041959993372) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 109963242962996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 1107993270875504708) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204359) (lf 3326211) (lf 972852292208951304) (lf 1204359)) (node (lf 1368227) (lf 1080956280485314600) (lf 1368227) (lf 1368227)) (node (lf 499755) (lf 7084324430306089467934) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 138004682096667) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731907719) (lf 3391789) (lf 140747421122580) (lf 9731907719)) (node (lf 101716168335497) (lf 900825483422752832) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028280) (lf 98967321215016) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 1130504671472320532) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3539297) (lf 16509747280) (lf 96217938927759)) (node (lf 16040452239) (lf 8855148803294062952464) (lf 16040452239) (lf 16040452239)) (node (lf 128106595147913) (lf 139649520484396) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177957) (lf 1130504672546062372) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429708439) (lf 1008895936393117712) (lf 1153049059096592422) (lf 14429708439)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 105565330604086) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615604) (lf 1044953871208480856) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 107761535320076) (lf 4630618117)) (node (lf 99517413499013) (lf 11543085091) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056371) (lf 8855247890182446678046) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 1130511267736879112) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 2885787659) (lf 3440955) (lf 1062931982679932950) (lf 2885787659)) (node (lf 7181017131) (lf 117653516222499) (lf 7181017131) (lf 7181017131)) (node (lf 55531042054213) (lf 1080956277062533160) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257863) (lf 738675561106538518) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 134156391448686) (lf 1224988445433233416)) (node (lf 11611218065) (lf 783705505637187600) (lf 11611218065) (lf 11611218065)) (node (lf 15839297676) (lf 8265042160611307880494) (lf 15839297676) (lf 15839297676)) (node (lf 16175194347) (lf 137999850012710) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416360585) (lf 107212853379100) (lf 9002902928456405270596) (lf 12416360585)) (node (lf 31339772698647) (lf 7379508363183486566428) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 900825484228100160) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 1130538762373087342) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1105927) (lf 3211543) (lf 9530114062) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 11678277678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559197) (lf 8855337962174994251806) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 1130484879725854732) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997286160605194) (lf 3342661) (lf 118758396592166) (lf 9887652997286160605194)) (node (lf 11068316684945203691532) (lf 14362001475) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503794375) (lf 7084360466799689891884) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 11140382747) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 8707691955289546227748) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9371810759746200797200) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791027728) (lf 131953073193006) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 62129856913489) (lf 1130533261190987832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269907) (lf 810737553727979550) (lf 1099008059235991632) (lf 1269907)) (node (lf 135802102669463) (lf 8265006121918684200988) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 963880277192114248) (lf 1810643) (lf 1810643)) (node (lf 69826975227967) (lf 9127460872) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 286727) (lf 141304291655872) (lf 7305739390291907379208) (lf 286727)) (node (lf 86441664369572064459407374) (lf 774711505823563816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1405158271937314856) (lf 9372026939125384740892) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510338135) (lf 1144046255204073556) (lf 6510338135) (lf 6510338135))) (node (node (lf 13355901063) (lf 3326245) (lf 90169885884436) (lf 13355901063)) (node (lf 57727112224777) (lf 100066497560630) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 9371720700947792756776) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204107) (lf 3342681) (lf 135253084520516) (lf 17043571204107)) (node (lf 61026049777679) (lf 6641530507245635469328) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745221) (lf 963864884029325356) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 16846274670) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 3441023) (lf 1153049058962374692) (lf 47830836371475)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1080962874132299828) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880275) (lf 1130522267014070342) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1107960283043332104) (lf 1335435)) (node (lf 29140078370853) (lf 783720904101576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455200006170) (lf 94568603549726) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3408175) (lf 10066984982) (lf 9731907717)) (node (lf 11342749833) (lf 1008911880586788928) (lf 11342749833) (lf 11342749833)) (node (lf 12953559225) (lf 100066832859176) (lf 12953559225) (lf 12953559225)) (node (lf 7986815079) (lf 972862741596012564) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3260771) (lf 130856380121176) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 7379454313390888255504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080994218402152620) (lf 1044925283906158628) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615985488019) (lf 13087408144) (lf 891813886658396216) (lf 100615985488019)) (node (lf 103915996881045) (lf 8264916049926136627228) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 109963377180726) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 1098997066737025112) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 78582687194285503361908741) (lf 3211535) (lf 127552744914956) (lf 78582687194285503361908741)) (node (lf 6641602578041397330052) (lf 1144008874291871788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 972862740790706184) (lf 827427) (lf 827427))) (node (node (lf 11476787339) (lf 3350935) (lf 107763145932836) (lf 11476787339)) (node (lf 11745468587) (lf 131948912214083) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 117659019165736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956877) (lf 3211631) (lf 17181868148) (lf 9731956877)) (node (lf 16174653585) (lf 810727103401459728) (lf 16174653585) (lf 16174653585)) (node (lf 14966907023) (lf 963865983540953134) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 1130533259983028262) (lf 16175194287) (lf 16175194287))) (node (node (lf 101165137297544) (lf 1008892084880695324) (lf 140750642348100) (lf 101165137297544)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054346960968) (lf 9371846814931498893376) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1112522164304265398) (lf 76974940848136) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 135249460641806) (lf 4764803079)) (node (lf 100617059377319) (lf 819754099167117364) (lf 100617059377319) (lf 100617059377319)) (node (lf 864795044384964764) (lf 1008893184392724510) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892515) (lf 1130504670935449612) (lf 1892515) (lf 1892515))) (node (node (lf 9731940491) (lf 3260743) (lf 135251071254566) (lf 9731940491)) (node (lf 11068532865973856010252) (lf 1080987066810892384) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036103) (lf 8264952087519248678956) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 12349300792) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004465157) (lf 3252619) (lf 7305793448880598712356) (lf 29139004465157)) (node (lf 12282405043) (lf 109960827043856) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 8855256909476329340980) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138960) (lf 1130538758749208632) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10478164998020038606868) (lf 864777994370547742) (lf 1153055659521900632) (lf 10478164998020038606868)) (node (lf 135802505322663) (lf 900805693018800156) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 1144024264971288648) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 134149546344456) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 1153022668803866632) (lf 548883)) (node (lf 999903581552459918) (lf 864783498371137576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719529) (lf 7379454321087469649950) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 131955757547606) (lf 6376054815) (lf 6376054815))) (node (node (lf 40133315338247) (lf 3260711) (lf 127553281785876) (lf 40133315338247)) (node (lf 10920940896786378424328) (lf 1008913531129298998) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 17114325167) (lf 8264925063722461151272) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 1044920335231418382) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750407) (lf 3490139) (lf 127556637229126) (lf 25840603750407)) (node (lf 11142328850567594819598) (lf 85771570872336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933703852041) (lf 1144008871808499756) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 16510050422) (lf 7315742765) (lf 7315742765))) (node (node (lf 10256777044239291965458) (lf 1335363) (lf 8707691956389057855526) (lf 10256777044239291965458)) (node (lf 93091568025196665124454420) (lf 9371657643955939688476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003799) (lf 117659824472116) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679253) (lf 1130534361642156102) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 3490055) (lf 9003056017858387312648) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 94563637493795) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 16845438984) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111941) (lf 3424565) (lf 17181098006) (lf 110512261111941)) (node (lf 128104447385737) (lf 12886237248) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1071941933398343700) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3178857) (lf 129757942218856) (lf 11745222791)) (node (lf 16174669997) (lf 9371702673355143708688) (lf 16174669997) (lf 16174669997)) (node (lf 1044953874296258696) (lf 9371765740242601426990) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856897071) (lf 1098968476816801819) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782210711) (lf 878288799225069596) (lf 1062950674377605176) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 783712102706954268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 117659958689846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1130538761970434152) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 135249326424076) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 864786790463569966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074925) (lf 864777995511398430) (lf 4094074925) (lf 4094074925)) (node (lf 942187) (lf 1130533257969762312) (lf 942187) (lf 942187))) (node (node (lf 24740152582155) (lf 3506497) (lf 127554355527716) (lf 24740152582155)) (node (lf 15772016811) (lf 1597524) (lf 15772016811) (lf 15772016811)) (node (lf 15369543813) (lf 9371954888128416448552) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 1130531059885998102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3309935) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 16174817425) (lf 7084369458605781860368) (lf 16174817425) (lf 16174817425)) (node (lf 15973531790) (lf 1144009971320127534) (lf 15973531790) (lf 15973531790)) (node (lf 17114718439) (lf 1130538757541249062) (lf 17114718439) (lf 17114718439))) (node (node (lf 118759605059720) (lf 10940022812) (lf 1098987168514834502) (lf 118759605059720)) (node (lf 93694038668630720082395158) (lf 819740899725983772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 1144019866924777536) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 9002677715489687502856) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 7969732108252646506510) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 900818886352986164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592287) (lf 8265105202209998159902) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 972862741059141644) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3244363) (lf 118759604551736) (lf 86321394720901)) (node (lf 12684992677) (lf 15033983072) (lf 12684992677) (lf 12684992677)) (node (lf 48933166964805) (lf 7084369473998944649260) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461608) (lf 13288128539) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182981046450943836164) (lf 3187075) (lf 9002893903664964468772) (lf 10182981046450943836164)) (node (lf 16308953267) (lf 117657408552976) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 7896071253637961613364) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194349) (lf 972885282054144068) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506572181645) (lf 963857187447529502) (lf 1153056760509939822) (lf 121506572181645)) (node (lf 9076653869361651925158) (lf 1008892084881096732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967398977690) (lf 123158724870216) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 140204310388927) (lf 6789140484234552836104) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 9002893888271801679880) (lf 1204357)) (node (lf 319523) (lf 963862690173468712) (lf 319523) (lf 319523)) (node (lf 12416622761) (lf 8855193846986918133790) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 9372026976508780085344) (lf 17114603743) (lf 17114603743))) (node (node (lf 79791760605864921497911300) (lf 3457321) (lf 6789140490831622602772) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 12214362166) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 7084360464600666636328) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 10403086356) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3408225) (lf 14496235600) (lf 87420906365067)) (node (lf 12819226791) (lf 6641539514444890226704) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147973) (lf 123156845821996) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 2097403) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12282159251) (lf 864770297789153296) (lf 1098969576328790054) (lf 12282159251)) (node (lf 134702591025331) (lf 8264898035527627112476) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 9371954894725486215220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 138004279394384) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 8559955859918876213260) (lf 2483101701)) (node (lf 99517413531813) (lf 963864889196724268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564827) (lf 7379508364282998194206) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 1130494775062216712) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490266249) (lf 3211577) (lf 7305649325995941199894) (lf 13490266249)) (node (lf 8560118005452542083208) (lf 13422362659) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1614019) (lf 109962437656616) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1107970730417373204) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 3309929) (lf 17181769832) (lf 9346855575561)) (node (lf 12953444497) (lf 8855211853688846254096) (lf 12953444497) (lf 12953444497)) (node (lf 14832672909) (lf 8855301942174068244526) (lf 14832672909) (lf 14832672909)) (node (lf 13503521126143666995246) (lf 828753601303609382) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14563860629) (lf 819744752848519196) (lf 9003056044246666379320) (lf 14563860629)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 9371954895824997842998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 140754334613612) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 6051207674188580175886) (lf 11074183301)) (node (lf 56628003282983) (lf 1008901984982138926) (lf 56628003282983) (lf 56628003282983)) (node (lf 499757) (lf 105563719991326) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 1107970729612066824) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3195205) (lf 135250937036836) (lf 24740957921293)) (node (lf 24741897609229) (lf 1080981565829988387) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 783720898799976492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960349040680) (lf 1130538756467507222) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 3457393) (lf 7231952429390097743908) (lf 12013707411)) (node (lf 1080969475363537040) (lf 9371765723749927010320) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 53331750363153) (lf 9371909855430677545006) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017710) (lf 138001057972280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 756694358199435294) (lf 1062968266563715152) (lf 253979)) (node (lf 101717107957927) (lf 9371765730346996776988) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 9371954901322555981888) (lf 778323) (lf 778323)) (node (lf 208914457788476) (lf 91268592222216) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 1153012773601722382) (lf 9597689991)) (node (lf 31338833174565) (lf 12080021539) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341879) (lf 8855446048566051340318) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1098963530625744908) (lf 1876069) (lf 1876069))) (node (node (lf 10537279629) (lf 3211601) (lf 134152767569976) (lf 10537279629)) (node (lf 15906349229) (lf 16107724912) (lf 15906349229) (lf 15906349229)) (node (lf 57729796874311) (lf 7379562415175108132908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992018976014504) (lf 2056272) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 99516339626131) (lf 3416479) (lf 8560181053094384680996) (lf 99516339626131)) (node (lf 31339638579221) (lf 139647641436176) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 9371810779537410097204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 1130533261996294212) (lf 16175177961) (lf 16175177961))) (node (node (lf 990895282651873420) (lf 1008895937332641822) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 139651399532616) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 9002749773083725561864) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 548869) (lf 141303419248833) (lf 8560036922513145774088) (lf 548869)) (node (lf 10551960965571011592206) (lf 13087522846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542185) (lf 123155772080156) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 15033172052) (lf 15101304989) (lf 15101304989))) (node (node (lf 11208351879) (lf 3227941) (lf 1153049057485979662) (lf 11208351879)) (node (lf 57727112241161) (lf 864791194952532022) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575599) (lf 139648580960286) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 10403037198) (lf 7852630117) (lf 7852630117))) (node (node (lf 11611119757) (lf 3490135) (lf 118760409858116) (lf 11611119757)) (node (lf 1433647) (lf 5829873768000938803216) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 8265042159511796252716) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960523) (lf 15838961772) (lf 7449960523) (lf 7449960523))) (node (node (lf 810733704834072708) (lf 3359103) (lf 1153040262869221412) (lf 810733704834072708)) (node (lf 31339638464533) (lf 7084261378811794538524) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9371846808334429126708) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1130538759554515012) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1044909887320621064) (lf 1335431)) (node (lf 1400995) (lf 11274616867) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 774706002963824670) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 698134917183275016) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499207) (lf 3440941) (lf 9003056024455457079316) (lf 110510650499207)) (node (lf 128105521160359) (lf 105564055699520) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223011896) (lf 7379517376979811090472) (lf 175926223011896) (lf 175926223011896)) (node (lf 9003074085041038983332) (lf 882790749048438804) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671497359) (lf 3162467) (lf 2097232) (lf 10671497359)) (node (lf 131403384971407) (lf 86871082516496) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906181) (lf 8264952088618760306734) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 882795697320525860) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 9663963152) (lf 1153052357631524902) (lf 12282159239)) (node (lf 101716973625493) (lf 7379472334386467536924) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 9371810780636921724982) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 1130531064315183192) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 108861046964236) (lf 2483200005)) (node (lf 125906229502117) (lf 11544059948) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 140752589652184) (lf 891797947497889800) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 5033287691) (lf 3473723) (lf 1098960780235767830) (lf 5033287691)) (node (lf 3154468875) (lf 117658683621460) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565910847266882) (lf 11274977320) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080250851340) (lf 3309933) (lf 135255903092846) (lf 1225023080250851340)) (node (lf 16174653609) (lf 95667175669776) (lf 16174653609) (lf 16174653609)) (node (lf 15839494284) (lf 8855337970971087274030) (lf 15839494284) (lf 15839494284)) (node (lf 16175194343) (lf 1130522264866586662) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563844233) (lf 963856087935901724) (lf 972885277557784644) (lf 14563844233)) (node (lf 65424767508519) (lf 810733700471226396) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 8265042170506912530496) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 1130538762775740532) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 127552879132686) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 11677491246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 109961766567966) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 10403020812) (lf 1925351) (lf 1925351))) (node (node (lf 9887652997286160605188) (lf 3162439) (lf 127554489745446) (lf 9887652997286160605188)) (node (lf 11068532865973856059428) (lf 14362894422) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512007) (lf 7379508371979579588652) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 11141341222) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3309941) (lf 9002839860469435924516) (lf 1220629)) (node (lf 3557187603) (lf 900799095949033488) (lf 3557187603) (lf 3557187603)) (node (lf 1513271052884049936) (lf 139649654702126) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129722695761) (lf 1071957876786708536) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269899) (lf 878300893987373086) (lf 140753326932048) (lf 1269899)) (node (lf 100617327796375) (lf 8855301932278463594524) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1008916274136907848) (lf 2056413) (lf 2056413)) (node (lf 1720444884563640382) (lf 118756383326216) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 548871) (lf 1157564758318907584) (lf 828737103596027912) (lf 548871)) (node (lf 855771350710796430) (lf 783718705078321192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719541) (lf 139648446742556) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 17046683732) (lf 8523620447) (lf 8523620447))) (node (node (lf 13356032135) (lf 3162407) (lf 107762072190996) (lf 13356032135)) (node (lf 57728185999369) (lf 1008906378532012067) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292319) (lf 6641611585233067819048) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204103) (lf 3359067) (lf 17181474884) (lf 17043571204103)) (node (lf 11142112669538808283150) (lf 7379400270195359711248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166948361) (lf 1008900880974118956) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764565946538) (lf 16375832692) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 47830836371463) (lf 3473791) (lf 9076897052742051069988) (lf 47830836371463)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 12080283700) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1044943975603830854) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 3482023) (lf 140746615816200) (lf 1597579)) (node (lf 55528357437477) (lf 810742501865848876) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564861) (lf 9371720695450234617886) (lf 1564861) (lf 1564861)) (node (lf 53332690018385) (lf 698140414741495816) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 110510650499205) (lf 3457327) (lf 118757322850326) (lf 110510650499205)) (node (lf 15637749925) (lf 1008913531800387648) (lf 15637749925) (lf 15637749925)) (node (lf 17248559293) (lf 9371765736944066543656) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 1130522263658627092) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3309923) (lf 134154915053656) (lf 11745222795)) (node (lf 11745468585) (lf 756683907872915472) (lf 11745468585) (lf 11745468585)) (node (lf 1044953874296258756) (lf 8264961095818015064110) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 1130533259848810532) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 1143993478645309456) (lf 8560181064089500958776) (lf 118208171532435)) (node (lf 134702859460757) (lf 8855211860285916020764) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1008906378532257846) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 1130538760896692312) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 129751768203276) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 810743601377476654) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575917) (lf 100066161770526) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 1130522262853320712) (lf 876647) (lf 876647))) (node (node (lf 765696608578928779) (lf 3375425) (lf 108862657576996) (lf 765696608578928779)) (node (lf 11611234443) (lf 688163) (lf 11611234443) (lf 11611234443)) (node (lf 15369576645) (lf 9371909852132142661672) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 972862741730230294) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956873) (lf 3244399) (lf 17181884534) (lf 9731956873)) (node (lf 12953395345) (lf 8855247882485865283600) (lf 12953395345) (lf 12953395345)) (node (lf 16040648847) (lf 1008901980485746734) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 1071947981182058534) (lf 17114718443) (lf 17114718443))) (node (node (lf 118757323341960) (lf 1008895937198424092) (lf 8560262135479863541828) (lf 118757323341960)) (node (lf 65424633258007) (lf 98966515908636) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509769) (lf 963875879145603136) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 78074452492296) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1543626759) (lf 3440925) (lf 17181032462) (lf 1543626759)) (node (lf 100617059360903) (lf 864790088797028387) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 1080950779504394270) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 882790748511567884) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3293511) (lf 17181229094) (lf 95118293049483)) (node (lf 11611234469) (lf 15033172003) (lf 11611234469) (lf 11611234469)) (node (lf 8486466154191170060422) (lf 8855247897879028072492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 16845832248) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509573) (lf 3277175) (lf 7969876235535350530084) (lf 46731190509573)) (node (lf 12148170899) (lf 1080943082922999824) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 100067638165556) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 891820488761327684) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10478164998020038606860) (lf 900809546275553310) (lf 9076897090125446414440) (lf 10478164998020038606860)) (node (lf 135802505322647) (lf 8855337961075482624028) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826971) (lf 8265105225299742343240) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 135249057988616) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 900812295390167080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526455) (lf 756691604454309918) (lf 12953526455) (lf 12953526455)) (node (lf 8523603999) (lf 9372026971011221946454) (lf 8523603999) (lf 8523603999))) (node (node (lf 40134926016521) (lf 3309863) (lf 134150351650836) (lf 40134926016521)) (node (lf 11342766245) (lf 1080963977066709046) (lf 11342766245) (lf 11342766245)) (node (lf 17114325151) (lf 8855220874082240544808) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 1098963530759962638) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961376916589078724614) (lf 3539291) (lf 134153707094086) (lf 9961376916589078724614)) (node (lf 11745452199) (lf 9371648630159615164432) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874249) (lf 8265105209906579554348) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194661) (lf 16846340214) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777044238822162438) (lf 756694357259911184) (lf 1153022670817132582) (lf 10256777044238822162438)) (node (lf 93091568025198314593222676) (lf 6641584557038233780252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 9371909858729212428340) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679221) (lf 1130538759688732742) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1153049057083326472) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 94568939421740) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056381) (lf 95668115193886) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 738675560167014408) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11342585993) (lf 3359031) (lf 6125057705276382412822) (lf 11342585993)) (node (lf 12416524425) (lf 12885450816) (lf 12416524425) (lf 12416524425)) (node (lf 581699) (lf 105564391079976) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1130534358286712852) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 3211625) (lf 130857453863016) (lf 11745353871)) (node (lf 12953444521) (lf 6641602564839673528336) (lf 12953444521) (lf 12953444521)) (node (lf 1044953874296242312) (lf 7379562416274619760686) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574767) (lf 1130537657895387172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551422750854) (lf 756694358065217564) (lf 1098979471933440056) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 9371909859828724056118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 140754334580840) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 17181016076) (lf 10000375941)) (node (lf 1368103) (lf 900815593925050414) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 876579) (lf 1130534357481406472) (lf 876579) (lf 876579))) (node (node (lf 24740957888523) (lf 3522881) (lf 129753378816036) (lf 24740957888523)) (node (lf 15771984011) (lf 139648916504660) (lf 15771984011) (lf 15771984011)) (node (lf 1026930679425286276) (lf 131952670539816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1098963531296833558) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3342703) (lf 8560036937906308562980) (lf 3422724115)) (node (lf 864786797510852752) (lf 7379517363785671557136) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 15973728398) (lf 8265105211006091182126) (lf 15973728398) (lf 15973728398)) (node (lf 140203773452463) (lf 140754334040102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118759605043336) (lf 10469531676) (lf 9003056051943247773766) (lf 118759605043336)) (node (lf 93696104730989123407855654) (lf 7896026204447548293148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 8855401031261475225664) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056427) (lf 6124994647185017716744) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3359007) (lf 8560027918612425900046) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 963869282075574307) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523358271) (lf 8855401012569777553438) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 1044920335097200652) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3293515) (lf 127555697705016) (lf 95117487743109)) (node (lf 11611185293) (lf 1144037463741677664) (lf 11611185293) (lf 11611185293)) (node (lf 57729259987013) (lf 819749695819005996) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855486620552901755048) (lf 13288824902) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 9076680879959936892964) (lf 10182981059645083369476)) (node (lf 8929043885775664726162) (lf 123154966773776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 8265006135112823734324) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 1130522266879852612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 846763051944411276) (lf 963859941058854942) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651925142) (lf 1080949679992766492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9371954905720602493000) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 7969732104954111623176) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 891787498379329544) (lf 1335429)) (node (lf 352291) (lf 1008898681950502947) (lf 352291) (lf 352291)) (node (lf 12953526441) (lf 92369580261406) (lf 12953526441) (lf 12953526441)) (node (lf 15101321375) (lf 139653010145376) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205152082650513412) (lf 3309867) (lf 7305649324896429572116) (lf 9740205152082650513412)) (node (lf 12416524455) (lf 13087719478) (lf 12416524455) (lf 12416524455)) (node (lf 1441187619047702584) (lf 7379508369780556333096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 16845537300) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 3473761) (lf 15570108496) (lf 9731956875)) (node (lf 11745419407) (lf 7084261372214724771856) (lf 11745419407) (lf 11745419407)) (node (lf 110514274869385) (lf 9371954890327439704108) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 747687708499165220) (lf 16175177963) (lf 16175177963))) (node (node (lf 14429642899) (lf 79170474631184) (lf 140748629082150) (lf 14429642899)) (node (lf 99517816152213) (lf 8855193845887406506012) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 131953475846196) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654372) (lf 138004547862608) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 90169349013516) (lf 4630585349)) (node (lf 95119098552453) (lf 1008900885470511148) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056383) (lf 810734799982854174) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 828747552714588168) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7379454313395251101828) (lf 3277113) (lf 8560027923010472411158) (lf 7379454313395251101828)) (node (lf 1400875) (lf 13423108168) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 9371846801737359360040) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 1130538756333289492) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 44531361898509) (lf 3342697) (lf 134156257230956) (lf 44531361898509)) (node (lf 16174817455) (lf 94567664025616) (lf 16174817455) (lf 16174817455)) (node (lf 15906414733) (lf 105564793733166) (lf 15906414733) (lf 15906414733)) (node (lf 13503584177088541573166) (lf 1130504672680280102) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12416376969) (lf 864780749122306076) (lf 1153049060304551992) (lf 12416376969)) (node (lf 1499191) (lf 9371729701549977747484) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 131953610063926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1099009161364930670) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221666949) (lf 3227925) (lf 90169483231246) (lf 13221666949)) (node (lf 30239724199943) (lf 1008913530592428078) (lf 30239724199943) (lf 30239724199943)) (node (lf 499741) (lf 9371810767442782191646) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 1130538755527983112) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888517) (lf 3227973) (lf 17181212708) (lf 24740957888517)) (node (lf 59926403964965) (lf 1080981571400237142) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 7895990184446622285868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807456308923179341512744) (lf 11006148635) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 3482023) (lf 7305739405685070168100) (lf 14161191059)) (node (lf 1080969475363504272) (lf 864770298930003984) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 62127843385361) (lf 8855446057362144362542) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 1130522266074546232) (lf 1974385) (lf 1974385))) (node (node (lf 221203) (lf 774708756708950046) (lf 140751984590928) (lf 221203)) (node (lf 105015777091751) (lf 7379562406379015110684) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 131954281152576) (lf 778267) (lf 778267)) (node (lf 1711431637323710524) (lf 101164197019656) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 828740402130911246) (lf 10134560903)) (node (lf 22542605918217) (lf 12080930868) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228243487) (lf 123155906297886) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1130537656284774412) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611021453) (lf 3244369) (lf 135252279214136) (lf 11611021453)) (node (lf 15906218125) (lf 1144046257687216240) (lf 15906218125) (lf 15906218125)) (node (lf 44535120453641) (lf 864785692092792876) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 14496784472) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 3441021) (lf 9002902910864219226148) (lf 10537312389)) (node (lf 64325255864371) (lf 6198817663272125448220) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 900818887158333492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952557) (lf 1071964473856475204) (lf 17248952557) (lf 17248952557))) (node (node (lf 8117414155484147122316) (lf 1080953531370700830) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515577) (lf 8855401011470265925660) (lf 1515577) (lf 1515577)) (node (lf 761941) (lf 1080981565829988436) (lf 761941) (lf 761941)) (node (lf 9408965512754617893054) (lf 1153011673687425032) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p39439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d029a6c21d078e0a1413492df0dc5213e4b6884ea69719d433493498b5213ba9a3c21d0506099c9a2d2eb013d4d0e33b8669063e021c13a53418d6201d41344867843a05541e28269032e22541dec95310cd0ee61de843107714cfe31084e30b69499e0479266a67b186c32147b78cb61edc494897712d54cee31387490ff149ce24a9272a673114c22e8ce4a66f4cdc99c90d5051243da99cc28d051e432a99bcfe91fbe0a2c7ed5335a29a437c1c6909aa6673f4c7f6838d1fb54cc6111805904994cbe23a861125591ea63cd8bf88f471ea433087a2a65b0bac995c9811153257c45453298d5e1b82993c2c106254c963528254a64703240844215886a10bc30f8214a64304b401a531f8e5e154213cc48f092609e298ec4bd0d4a09540be80f100694c6e24683f2a633197498bc65f0eb9486690c8312a62b233449f53138d3a495a988c6b100f21b8440bc817126908e610d804305c608e2987c0c902711f3e3e9880c8f971f2c33487cea48b078c92285f4a61b1b4413c530b8c0a4ada323c5e30aa1084e31482128c8b191c2f18644919710b446c88ca917325cc45c53098d921fbc3e45275892649d2983c7c90f8e0fc42db41fd83c207f2982c4870eb94c0e30f864092c325dc4b05301844e0b3c01a52dd80da4b7297fc3c704d14bf641b8817902e239c26f52fb804e19ea97cc14322454bde35e84df896e137a97ac3230fe61d72979c4b700f21382978c88912cb254c4b252ef86da1122976c2250d9a19ea975d221106d4ba60b085a10ae54b9e30d8552a5cb0a94366808104e94b8e03e92b2910b2214970c97710714b7e9108934a5bb12dc26f809d25b7239c4ba8836a5b3145c27e8e489d773dac1c38ebaa5af15fc4bf890192e6240296ac75b0272154a969c4bd0a524b4602a84d6a59f1e4422452cd8cf61f54965c78d0be94b263168812a58f1b0437a52c5885a233c4c488c092f711cc24f482b92f620ac48e8634a587114c3ec44cb896a132a960c97511cd4afe2f485428013002407152bd843608e295dc4590fb11e2e3ea878aa57312d4341850909954ade30d86408f171e2c2fa52b5870e1a14023823a91771a0c28686e0911f102c447897511754ace16680cd02714ac60d28625042d4abe31584970ff9489e2479226a55b4a8c31a52ab8fa6188c3e287faa55311cc94552a788a617ec30692a58c6e4a8e25192a19242248c46a529f83c6084a94ec48b0ff94a6e0ed86350af607b294cc7d70c4e1d3c3fe843b0e1d0ac611180530d460ea41588252903720e440cc0171036206294bc63724b71fac890d205123541a624a87fe854f08941f082a704ed20ee483883a801b01b40a1800d222102563428238801b050c03490ad028601b4033800d20ca49e489040938126418419290e881270c8418f9068801b050c049809500d6019c032800d00024194871831f044a1b4c949927104ea447c1f082970d5643cc868868524b61b8488289371036221411d83790712448c35087a8a52b1b1c13b5293844a1b1c1518274911b0fc444652918d9e1e241f287cca51f0dd4224528d86da0fd2945c453094522f694488bc8fff1f4c3ff48bf92a622fa4b3d28b0dc121764bb885c929725d44a548239046259a945c937251325dc44252878b0e172a446c7890f99209e413888ca50b00d4067c1e7019d242e18e83170891241e4a9890a90ef241c43b4833910218dc4198924a50700ac0db527ba4f621da940c7d304f21b3436887fea4ff1b4413b527d844a09e293dc989123549e62a79110a4ef498c31b52758c52078c09b8214a4c3078493052738fa6189c3ad87fca4e308943698278908b25b4422525b8d56496a92fc1e124bd49be470886192a621824a2c96d128949b63c4879ea4d718142a1526992ee2372933c6d304ed240e4c48902a4cb21b448e48a592fa2292931d20f1239241e4c48978920b248c483482d905a2412930c60924bf11940fe525d91c6246444551ff8c1247fa437c8b512e621ba92dc00f00021a0c26586e124b323744bb89369a6f11dc2408d36a4af1c24396495992b21daa92ac8b512e625fa37ec65d0f911bee37d865d0df9261e418898292bb1b243e44959930e26244ac482f905e257291ec45b2479494e9028978a4a30ff4927c4410659493608181fca497089c11484488737073c1cd81d4a45711c4915524991a221b64be886ca48f48cc24f524582c2084a459c97d1165490e26085f48b3b15ac2ce5241820a0914182523f8e320baa91ec60324771c643ee523986da48de1668467089148d60ed860303d948ce90788d0a46311a4917c18103f548b611e835ea4570d941ec52298c061f6a913c1e30346084a912c6a109ad488e441922192ea223a90fd201094948764c9921b893e235e41988d6924f205c493865aa4331fac4c7c98f115f257c4575217892a121c40548ab931222aa90ac15b0069484e0f18214a4231dac3ee895b241f25f44bd520d83ba11d4251820b2417233c904c98910ed481e4c8887f924621fa902c989130d480e2519201930e262446751ff83c2041c23581fca3fb11cc439c45103b6128c06e88d503de20c64188872a3f7076c06e81ef028e129e436897d10a507ee0f081fa894b129c21184a4a3f3076c2fe845103d947de0ee861108ea082231dc0bd03ad18e631d85d90c71) (ReplayFast.packedGroup 6 0x246441048ef923223ba428c91910a1211e48c8846913b257c44e485592be215235fc9730d7d22d64b988b4918725f4461482992fa20a2463c989118d22de4c488b686d7254c1b548ff92a625ba458c96d116123e64b688fe908725dc42148a192ea228240ac97510291afe49986be8cb724c432d48f7925e196a47ac92d0cb523ce495865a8bc3245c2f048c992261782463c90f0bc1231648a85e0918724442f0453991f214e2458c8f50a7122864798538913f23dc29c442d919210b242cc8c5085920d6463842c9053230c216436b91620daa165c89f0595207e45082ca82b321640ac407b906a01ea026c8290099005e40f8016903b207400b4815902a005a410c821002d20964128016a6c71a6c9b1542b8cde1cb29d5c07327554d2e046934aa70301e49c043fb897e0fea9d3c503274d09e61128278a64b088c99252e5844a4b9211cc68b04714ba626092e8a6771f4c99d52f780f24bda958c1e325614ad614592b4a53b1f4c94e416583ca059216cc22705b11fe63e987f88ff71f4c3fd47fd8fa61ff213ac22504e909ce112827283ef07840fb41f983c207e20ffc1e103fd0956111825484a7088c129424f8446093a128c22304a109c611282708e1f1f5c38744ef897e13ba1bbc22906ed15ce2608572849b088c126421183c6084210bc1e3042d083e0f1820ea453117c914527f811649fa9f6c62727d94f9e36793e6854f022c153470b844e1c2a949c08725254aae24892aaa55f1f4c9575271811e49c2a14c44108760fd2a13c19b00695096150814f017d4e7e286939ea8170a9493352918b664a42134c6b1043a502c134542381020894150831f04e950862e0941f82ce0742a0ec7610db5192e39e864b0db94d7e024935ea8371ab4a059358a833148c25f85a707f5505e2f18552a473123491c4899919a2262a0ac7ef0f954ea614293a8a8270f74224541182720d5c987835f019a1dfc18253fd8d924ff296fd2df0dbd503e3578816a73f012445d925926bd4d06142934090d34e7c434540d850a028ca05d2df0dc149fe11283f124fd4d969b286de87c708941f186d104e55026314855084ef089413b827507ba242a9c8c22527214d7e25a868326bd501e14f9266a7df01ac37093ef27ed5016924849ca7e712dc9f954038f1617d40b08572a8030bfc1b044cd896a13329ffc6810dc14efe10e8268a753087435893be8e171c2c9d4537d843a4eac186937ca5fb1abc97e53fd8fde1f1a9fdc13d01394c36045822507e24c329fcc6af09bd499e1129266a7ef00ec04f53f5825e00d29f9c59109c1499e1f09266a7e31a0499453918da24e4298ac83f262a1b7a9f7d315107d4fb63ad9068a7d74b8404f5349811a4d229f4c54d0be94f9e25f808d0b6613ba9f2c70112531cf432d894d12ee24a2433c07510cd4e3e15d93e4a52f0aec9c74011802204624b5c60f252d004e35987010f7225ac4b88977119a24a4434865b0026065a9f2c7790ded250e4bb8942a7c71a342be879c911f0a0c1e3888f0145212e4ba884a929f25b44a7537f8d2e4dfa9f0c0c102314f7e40093dd8c3a190a460c989118210b29c9c6c527254f6e0aa8579009205da9ecc57b0b954f5e1788152a7ab119c1dd53c7a78e4eaa9e9d3cf01354f4632484dea79f20fc46688f109bb12dc26e53cd82220662484c3c52701239e47389751212172a9bcc07926f24e029e5c22524cd4a561129294a77b01e49de5379a6f222629e4c8230f3924360aa8579032e172c43488cd1219135e25e84d6a78f046442788eaa72f1b0c37a48dd91ba25dc03c9396a78b01242bc8155099a065c46d886392ea218a941d28302714f0e1e487b8a783193432493bf878a09a29dec6b926d6028a9ddc06d26f74dec04f40a3843a028a9dcc7010e394ede34b86f4a76b161c3e5421384264c3a9d9c155032d4d2636284bf0a424d22949c31f25254ec6335866d00694ebe25b83d326ae4e049b5d36b11dd4eb629e85f4a7271a5c9c953ab8d6a137a9d4c31905e6033416c53a780da1ae29d2c6270ffd4e8e151877d0de90fb61f483ed08914e8628e86f6a73f23344b8539d92ee24a432d48e3844a09da411c82311c525a64ba8968a7371b1428e86970df14e66970809aa72f23a497b5395a6f6026a97fc21d00d6028e35d92fe8143028400080a2a7271474379539187c609da9bfc4bd26fd4e3e3bc86faa71b21b443c538b85aa1122970d2e111b94e260f98186a70f00fc968537f80be4dfa9c2c6c705464e0e3c086f4a703087435e8268854f1b1c153537f8a4e135a9bec8ef26d6099a9bdc83f26f3233447892f68d7312dc35c858f09c14dde1909292a6eb125c9b9c62b253d4dc649e86e0927f24fc44c5341878a0e2c4479340a6df1ac41e2934125be1692178c2fb05e211229b6d26911d14dae48c8896a6d319bc3ae45a58cfe1b822d0c5a50b4217d24abc8990e021d8446689570e794d9e3709365a58224d29b1c72d0cde1e7a968c4b50d1a15dc26645bd897e147c96845bb8b7617ac2de53618f121a8433d535f8af213329aec6a125a5489625e9224a6b701a40cb8005013d4d661e99340927f233449f86dca6af1ae42cb84e0a6ab4ca40369353927a027c41ec91910790fee367808309dd0fe61fc843907f54d4634a86f8a56b086c95a534f8f3e0dc43d15341843a)) (q (ReplayFast.packedGroup 6 0x13c44499169231645dc3589073273e4f440dc90a09127147c2788893216e0fe41e985931951224e35d80710a3e148c27881b911260f1c866907321a945d626f876526c9457637086e30d021a0c3b2915d22e945ce49a9171a5824bda8b7c78d0f9945b605e83faa2c31abc26f868326cd457e3159212a2bb45cc5b49178a1731a0c370509f8cfe1d9c36f509d8c0a150283bc8d90af223849348907126e17342b086e2a0e71a0c1344def808a4ae25b4c78927f9213e34684cc903b207408c46e58d621af48be464b8d861be21fdcb6907f6213c372864b1bde4a5c2aa4def809e37bc0a8907181020a8405f4def83964de26a1c46503f5318e244820e96d3417c1fd884f0dca192c0a890d10aaa4b9c8a98b6918c60444a218d431bde1d342b08df0a0bb123c1074c63a886318a449d15d213a458c9cf916087f7192c427808328064bd494d83fb0dca4344449815101064bd41fd804f2871213e868909f109d37963bb86f285530aa404080be96af18240fc46e5a1a21b946f294310c96072c4278b57282e150a5abc08307f64a6c97a83f921724174839907716ae41c285cc3f9216e432c86a8b572191213e42790cf09e64332427c08325364fc240ec84f1039379682f90d1217250d4372916d0c964d1c34a90d3219e433486d94410aee3792860c2a101024c7285cd0c1038a4344a1890b90dca45b4325855516d2432c05b80a5263a457c86450c18c961b9485c81d10c9615548b7832125c942fe47c88dea1734344372916d0c96020c1fd92f5280645c25abc3c5050a329c05b8b56a16f42fc85c90bb218242dc341807112d945c6868916f038a224e44990caa2df42a4869806f21aa4234866903f219223640aa8041096a030c10e9432a2db45b4041929b22e245bc28491808dcb417c3728697268f50d449546e5a13e192ca179347038e072c9ae855521524344a1886e5016e029498e90d5211a432c86d934121911b961dc8b4b219642341c590da8dc71b9432486e2a68f50bc9a381c521a250c484f864b16d202dc0528555287a4c74864543da19e12dc97b88e900e20874846903f2152055402080c310314d1e8689431285e427ca1e8081288a02dc9a354458c962da65b49443a19e51068698591215150f6a17909f0c964de686490cb22bf50f48af9379219d50fe34e8546a87b0f14854543b9be606446d6542f810650baa1cc0bf2192106485490dd07a636b2a1bc7810df550d6041929aa7831b042aa509fa13e01549bec69709ad45ee3158216925724ac2aa509fa1a2427c041937ca13f43449be909f0c9643441fd92f522f6072c9e05251891a49428bfcc4f0806311a8bdc3f9219643249e88cad22bf0a1486a509fa1a2427c26c937ca2a718a4108509f8c96434415b82a1285e42f48bd917d22be454c0e3935d213e4d048bf542f80aa13bc32e84d6a7a30f141e390c0a7474f44265464ba86a01fc9d1929b0c96013ca1790d0a86b01fc9d1929b0c96015486881c122d950ce40a88daa85f0704056942f2863417c09f903ea85f2da49738b6b16ce170c86953a380fe50bc0df81c12746432aa17c0b10c9550b692c940ca2e3144c2839170a84b4824104540d8d061b7aa01c6cb09dd457e8b184fd22bd4fc686a85092199192e32581bf21954f0686a851321a54ebe9b59380a6df49fc864464b80fe434432581c103724e8c94d855526de24ac84690d307fe1a5c34a90cd0772436c2bc838b1afd4e8e86990d121aa4e8c2aa931d0a2643241428cbca747435428993a28c970aec325524d8af21322325c1c10c9643449d7827b0372434c82f90d5219e423403986af273e493486653af80fe4e8e27793e725ea1b2c449d05f21aa432486e889321b14e3e2f585528c970704325537da1aa13f4867464b8c9643429b7d0d309f6433a325c27b00fe0aec150917b27ce192c28990d4a6c31dec1ac535f81d200d29abc61f24254c1e30381f8a2f74c1c8bd84fd23014d563bb86faa69b186c2ab53478aaa4c7619091858d9a09d28b6d16d22f613cc8b7516d8a0e13ec8b651838c52125c909507590c2005a449c0710eca25f2325d075230245548c2807101461ac4038889711de192c8bd84fd09bd192e91089351126253c35884ef0d96192c8c153078a2613ec8be52f58da613ba94dc6c509dd4a060898818a49b1abc26f92c1126a4ca433e84d68c971d94186864aa47f17f494d522ba486500a8fdc69b0f3d2626368930684ef0a7c13b497d8d624d324bbc06b268d25d6282935492e7088c98e496f88b647ea4b6c6b12819257e35a937c911f01ac4474953850a4dba499c225250124c622e923e925f021ca12492d8a024fc2495c6c1271d248e03a93c092431a4c9d14919897a4d8248bc079275d245625b9356921301e448449138ef64bd204ac21b012907b60ed81ec840b0774102420b83ba082a488c609249908de10d8236846b086c11a423b843608ea0f7c1db03dd07c60ed81f083d7076c0f544c7896a131a264c4b50991243e200922a841b0774106420983ba0822103c1dd040d09ae10e826a84cb087413244e1896e1382133c21d04cd2366286935e91032364440487591b221d242bc8d910ad231649188c482b3248c0ac407b924601ea466c9231241207e466881e904b23344124849919a212241fc8cd107d227e48c889e9043) (q (ReplayFast.packedGroup 6 0x400e242841709653f6642a887c9faf430c7ec807900ee3f5a7ecd0c3200601d47ec50c380d201ac03690c2a9c701ac28186bd013e4b6c27054e180a60942a6fc1ab286b1494a1a53a18d2e4e82a6ec741071222f2a6dd471110a0282a6cc04b0e82497496854d780ae061c0f081f50be9533e1e194cea42b021490a54d58d7a099a194c0870651534e342803d107220dc9449221012a08ec9c2845505825342006c09f001a0282a68c6b100d64e149df836508f2533e18988af106953369f592d0909f15f442754cb82764b728c2c0872309532641e893d298f1ac437054c58d6222ea9c4c0572712061c925935ea9870f1420454c19182228c17554bf8076143ca29528180b20942132c8cf0945064e41b8863244220e410e946f078a055432882652502064aa5ec4ab089152ee46e84caa9431a94a5054b98a421beaa5bc099110a08eaa4ac05d292952d602b84bd006a03c40c354b3917e102a9c4c0572711513e3528061289d52c602e86a30762094aa57c03b12e9515e04e883d28ad52b616c84488e1b1c3416c54ab807e027aa54c75f0dc5529e2568448a7f700e403393faa94b16a428d92f4a9470aac1d48252a943018426b549f80721aac0a1949d8eca4c5698a809c8b474964265459f8b46167c2fa53f3a7e608ea9b8c83d26e1526e186938492e725cc08451758d5645d2a4cc06128a1525e02f9224a8a30a74a28549585661a64a49c3a704a51d061c494928e7f1a54379464f8e7e193c3a054938d1e08eaa48c69109951ad635a803902864b72a47c6c50ded52361b683f6917b22f420553f3a7e605daa45d171106d522634b85270df1329e1fc83c5194d521e362851d26a152160478276a5d71adc0358141061a02749758266a9071b1429086f8a903022ca28547fa8fa09dc32e825304a20e64177890b08920f7c138547d85ea0e8c126547b8da609d2a3cc2ef089151de03393ab25b6026a180c3a3060151d640a884101c551ce26592590dbd51c60248387047551be03a83c5277d51b648088c8a8d71a8c1295459809613dca2c823aa8d30db424683f6a8cf178c2dc54658cba0942a31c6990a4a518636286f8a8bf03fc2a2545d833e059215ac2b500a60204a28545b8d320942a2cd289126e4ca2a2bc93d0dc55156025869128a60e1c47288270475514e2bc84cca2e745cc36f4301860209326f2c6c11bc951463638699289f238c13a825324720942a26c6a504a5512e3528250a89343042aa544785ee0942a22d24d0b22239aa21c6b112cd5106029824ca87b1ac4a1cd2b50d0a259aa19c049096a055483a93daa85b18842ab541b8106149405f54158c524a7a9f9c86111114fc602a852b017d4f460c08469279b18240fd53a98d0a1b829d1c8ef127a4e7e35890b8a70b1ac41438266a6f301ac14393f6a6db1b4c0948274a6cf2dd45bb93658b862dc293ec6470a850ca619486cd24f946161949184a68f00d40d68138a5cb50b46f752978ae21e3c0b2419382aa064a926c07727e52236368888ca3171e1c96887b911fe2382002c00520bd45de0229176a2fb22a441a51798c6a230c48e51778ace23f447d926925824e8a8b6c36d076545a63688274a2bb0b5433d50cd8bd6155a85fc695270942a62f785528b974db49d54005800a45b42e58081263a13642aa40cb8e1a032c16c43fb833a00d2002c3fb000a433c29190d2800b172c04083fb09e2434415090cf263a149428f93cb21b2435486683bf0d561d9434186db126e24e493488f911b242340dc90a900de158c3418937126a49a443192b9098e00142e18196a177496436d47718d821a4c3b886f491d718246a14893a17e159a2e5d05f2192172c475889291db1de496348eb87f623ac27885250a5a02e447690d29dbf0c1c1ad48eda5ee23c444c88ed077a23a493486bd00e242ec85e908d038a06e486590a928860f1476f50bd91d249a45b450bba17606e4854859116e942ee8468b6980924932475c52b2199224e1fd85cb0a4a433a2e5c5cb20bd1b9624884488b97224c2e583fb11d614bc86484f1219e072c0e090d525ee23c444c86e5219601c45b493a9217542de258877b06bd41de258836096d31a0c14286e1126a07045b448eb8a52434a449d05f2192172c83b88928acb4bdc47588f90ac941de1fd81bf038a41da850c6810db541de03885c109e2433c846944321524bdc47683bd27660efc1e990dd21be50542aa48939126435276fd3cd04d532a633f87670db5224e2e5889296d301c491092c127524bdc85e495fa4021faa449c3fb09e201c486790cb25ee0a14960895f277a24d486c90dd125a436c5b490de8b9743242e5905e8b9b01d49d445cb87f6148c2e690d319520fec0df81c521aa01c410e84b509e2434444980d121523b7c846804911b215e40aa88db11c220544308907018e172a449c4f1215240fc449908c99530fec28f90cc8b9b173486a48938092030c83b45cd9952224a2e5d3db02ea17342e584570bfa07bc317858d118e21aa654c2852195224e8b68ca9112541de25a81550af2205446d84c899530fec28f85230172071486984f119524342449c3fb0a46224c86950738d06506a449c3fb00e2147c8b684f121a2224c83990d50d62457449a922121964ea48545073817213c486881b919532ccc86690d520ee4232449c0710a3e) (ReplayFast.packedGroup 6 0xa347454ec59da60a3476256098c9638cab01c2f90e593cf6776828f1e053c8eb0196089e3f3c8c14482831e3d3c8e79e827f1e4558fe770828d1e053d867b0828d1e453dbe1478f6e9e9358fc7a4827f1e5958fe143828d1e3d58267b082871e79581671d82811c6d580e14782831e9157ee145828f1c6d3dbe72882891e593b063be86c72c113a760f381e3063e04e2486c2ff02110c0e34f830304a1192e486864b1dce248636389208c97192c776827b04fa5902486c64b04f63bb4781828b2c81192e13d85ef0be607140e581bf2c86192c11293912c0a16e4b01890d25ea3dbc7608ef71dfe3a747788f1500ee57ea486c2252c0a06fc0e581c503ca079c27880b3276200d447184bf077e3b0477b8e9d00ee3bc477f85911219580e0e585ef037e17cc9c885b9286a5802325c1bf039609ec2f785f32c0658fc34985250c9650d2b01d6032c7d590e13d807d0102020cb21963f84f658fcb20d6411dc1590e2f787710ab15906029956ea91f1df4349948eac1707940f3960aac7f3b9c1408f02aadf0be4ab7563da5c24fdaa51c6a3294558ee46d83072c754fce347838d27e558ee9108266ac730f14a6e5637937203745165635910a4ad2b19d223257958c602780beac5f14746f2562d8bde079c0f18139064a1542b15c1e10bd2079c084805b0a8158a614780a0ac370c7c043931d2c35589e13f809cac4b0f8413856238c2e082aaf5c4ff2bd5588677382871e05587eb0c85e90a8d587633f82870dbd586e2f7947b0aa158663bf8f1aac2f11442fe932eac2b180c22f87dcac27482c25056118a2214647ba547b811e51eab07c8d10939583628b8685051a527a35ac4ff0d6941d683a8176ac131a4c37b4f8b8b22538a7b7cf6f2c1213dc2868f8a9edf3dbc7bc85011ee95826b048f8eac17198c3328034ac1313d47d25607897e1542b02c1e503ce12f402a8034ac0709ec2f796018ee21542affc6c70de957f67bf8eb51ece213caec8fbe9d6b3cc47b394951d691326934881902d61322325c64b0b7157ee2bc86b89d5b213c9c38eacab470174ad155f984f61bd21d8c3b1030d4bb638492ecabef20f449e95f58d5a1b82af9c283013d4ec60f281e7276157c60f2843d0886078c0db81c307e957be3b086dcabd357a411c55ed8a22132aaf5c5170a9e3e3aaf4c88b107a0032793cf2700c2015471b4f279c86014c79355e78c2256eaaf2c587077e01a49d955e38d8e09d2af0c5a707ed577e23a84a0abbb1abc96e55db812a239e94489370db91ae62c788e70d71513e369808f289d57661d4824eabaf17245b647258e3e1c9433d55d5898212fc2db55d38bf654baae8c4d10a6d06ce0d781b30069573e30781db0bfa230aad1c3b12b45573625e8540ab97123c31281b5253d57262fe95b4ab8f123c0d1820e842318940d28210ab8b18940d2929eab87123c0d8820eab8317f4ada92650c6956fe2fe95b524ca18da42bc857124956f608181feab77082c176d27b0c690ba6176842505d156e69029209090655dc105872f02161562adbc6210ab156d622d80dd03dd56ce307861118bd56c62cf8552ab5f4d3c1d955ad8922189c3fd55ab83020ee2ad4c5e32aa5569e2279556ab4b49541cb55a38d4609521cac42b0729568631084ed0ab155c62349570ab3f2004acbc74b2b2d55e63e29578ab3b36142008dacaa6b54d4aa3559b83520752accc4910f99565e24a87fcab2b181c9185593a4021fa2ac8c79b1bd5563e2ff8deaab1b059c983558b81fa07e2ac4c8ab061d229e45382e4ab0f1b4413943938f360e4aac2c56f02c9560e2768552aad3185c24187b52ad15606230841b096555fe0438270aafb4f9c97a83f4aa9f553c4bf557b8e6e55daabcc1ab07ed55de24186170fd555d60bd8183006955ce06882e4aae306040fb556f8d3e0942a8cc1672a314da63349368a9830b04a60556d8f1a15caab5c60727b955a60c887ed240e08329eec80527b9559e46088a305cd559634f824eaac722e442c556184b20c3aaafc6072679557630293deaab70b044bc8981115622a4417831105ce0a043b4555981fa4982aabc2c105d5229e45a88a6a9fb1e6ca7e5555893e109c1c955538e9a04a42ab5551816e10740eb554f9202160aaa6c26f2635552e41088f68e431c9c390867aaa9311dc3f4554788b21e6c3ed554588d603ec0fb817902fe029401a9301029e033aaa1c6050c8154fe07b953eaa831cdc3f5553f81d600d2a9ec11f019d54ee32286410c3a202aa9cc5432a6f1a7426b5535918a260aa99d2470fb554c63d5818907f154be24f952da4661f72a95c8010c8953f622c94fd0fb554a645c887aaa4f09cc93887550aa954963668272aa4711ac30394ecaa43107c05481d4aa3f1c443ee551d83020edaa8dc23d076954663c983b6aa2f09641eb55158ba24adaa89c73712b1544627681a90b75543e2b994d6aa1b181ca84550b93062334318495992b21faaa84c8072679541e30f9226aa0b1c6491e932b05cd20d61b28259106a22bc18854f1892653c2a81c4830fd25406903820aa9ff1ed470a54fda4aa0e4aa7dc8c5132153e63038d42a9ef0b7c41454f58f6a1fa2a79c365118153c60929356920b24144c854ef8d46093aa76c0fb03f953ae02e824ca9d306243d583f6a9cf1a6412754e58c0e497a861c60703f9)))) (q (q (ReplayFast.packedGroup 6 0x1a9aa40d23d0c06261cada547f8e32450aa3ec441060951c611582e8a8b322ac46754538e8a1d1c33d544b88d207ea0c9c075032550ce2409512a83b157ca5d53e388be54129edc517293d45de2799176a7b30a64a3f497380c225ca7c7cf851f1d390e35e8e429c5b13f471653c98efe0f829e3c6b12c394e8622995d2a73301acaf95397808657a29c3c28329854e163699484a6f301cc9e3517589fa45d29b6c69128b10a7614e9480a5cb1424972516189ee45829b5c4812a811676306859c9cb31aac72c53578d0257d2717c68f1c5d4c9634b962ea63f1244abc52fb8c2e540a97ac4692a39003601c800ca5bf0a14a6252bd88ce546a95dc51926f14a1e047936ca4ef01aca4d526f808652420efc04928a505660ef815886d708841b542cb843e0b2a40fc21f103d22c625c88b08a7312e429c489f8972227a450c4b911413e0e30b8f829eeb11f47ba4e9588be3a52933c6050a8d497602594909d830a8c760518b80f253528bdc5ff2a8d41d636293a0a0bb143c9c3484f8092213a7e1c46b29d922362d5888c860301641804fbf855651f27d9c08d2949245603b89149f5b12249ab4faba48e4aea488c1e112213c9e3148f269f4b0184a254fa3811e4bd27cdc06126493e3e31592af1d3a489c36487cc9f0b1224ae24f8389061fa27bfc45f0c0621b490781ed2a3248a27bcc26d26353dd630994f49edf113c24e4f618c0256d2796c6172412481410483c90fd13c9e2498137042d3c8e2a885f51e3f1b3c2d684ee9dff183c31a4ee1a87e150a07dc0fb2ae13b6e40992729daf204c9574ed38c1a17f431a4ecf836a4172765d2050fd61f9c2ef83cd11813b1620284a49d7b030c02090749d73049c0a94eb58c3e201c3214eb18c523ab609392129d4f18d489087e88b3b170c2ce4e9d8c56125c3fd4e9b8346123c1f94e978e924aba74ac60303dd3a2e74585569d27017ca9b4e8d8c1207f2745d30f01121542742c7cf1f453a0624b917a9cfb0f041874e7780a60ab4ab74e758a7617d2737c03f0d0625d2731c03d0d0a25d272ec06b2709396633f941c9c9b1a5c2de4e478a3a135a721d24d26d651ba71dd289047138de733813d1d0d2b1604693e7158938be1c6823a9c5b01e48ba48e791ce08ea714c2ab076d389e0468ac58b5257c251dd2df04cd271e1e2826892cb02140db49079de23bfc27a8ef690c31a44025886091c300a497d48618996497495e483b8d22536a411c69128e11bfe4418863032d192e34184ca860749dc3ee41d980b20c0a008cf0703b200421f0c4b1101507661f085ef0c961b1498f81d88c971df434995f887c31df4349827b272d076613d877107c20764349963f04f63d3cb218fab1f8609fc141956f05f2080c7b38eb5006e093c7bf95d906f2143c7df88232bf90f8613d86930efa57fa0ecc77d0d2609ecaff864b03b238bc71d963f1c9a1df4349827b0bde10f422185f3272e16e41fe8e5d07a6164c6da41d98c9609ec0ec81bb1e3e0174ab741d98c9658fc726827b086a110c71681d9040638dc1f083bb1cb215ec1c68d8e87c309ec2f794872c01080e030956e83b3192c3be8e4303b21a4c13d86f50cd21e7a0ecc1d90c9658fc7268e2d009212d471d821d0efa1a4c13d8e590d1a4b4446d88e112ca4e5c72e86bb0f0e4f8c493838d0dfe580c71b41d98c9658fc726827b09e213d4a478e4680233c1cb1f864b04f607940f18f23002208ac34f956f05f20174aec8019006e093c1bc81d92c423c9c7288e4d1c5a3964341850d28a615e44708861120e25949ed93e31c5e1e1c72e83e5250e06da0eccf0700221a7c13d82f9049e0de479195d92c7e55bc030805d006e006402c822b0c9617bc2f983e12c364e442dc8ac51076076474a8e931d0a3a5c746961104064e1a41dced31d963a6c7678edb1dae1a0ca5f85790f0e4f220ecc06703b23e947ba8e751f5a584409e93991d5907660ec85931f663e1475e8683297e080e93793da83b307640f081e31076087c1108a3b138e27d422d82032acd20ee7138ebd10763a02713c06703c6389c7588eb91d4e398cb0886ad270e15dc8c584b501862394635818b1049389e41d8e771cfa39bcb08938710471e1c411483b80ce04f406194331ef23e0cb0893d91076026a562c5ef0be616e401b8f271c9a38b47138e2f1c52397425a93db0af20554061806f0b26216c562881480230044b04490d810e3a72008c64b1e923b840088019010e3a2c762813b027a243473b4ec584f658fc791864b1e920f847628ee11f4a00440478f8f0b22140c796803d00d24f4a008c27b2c7e3c8c3258f4907c23b147708f2d007a3e9403485ef0be64e447d985b91ec2004441b809b09e2140c97a8f8e8023164c034827b2582212c43193a71f1e51ec9e58307063e0efc7458011032d3d863258f491dc204ec74e8e8b02823e6a1f0c1e50bde17cc0f1808b24fe0f8493385b5036d3b861468ee09e47192c7918e3f9c7e3dbc7b04e3f9c7e57ec7284f238c9609ecab78f2304f60064b024f239e46394471d82851c7d3c7e78f8e371c7609f471f563f8c9609ec2f796452c7e1a4cb20564584f617a4ab7805900c2150a83bc77f20ed24360f081e71219590e7a7827f1e615906a419600ac0b4c742f7961b0aad3d267a496051ca158feb1f8e329047208c9f14e8b9d2a) (q (ReplayFast.packedGroup 6 0x5a0612281830771598611e82bcab7b0614ade560186da0784234818125ea0ecc351960104a241a402c9660ace3044423f94d4ac8b3a6c0d1964504e9592e0498ddaaa4f55fca934eeba0c655fc870493384b243821d0c9872451024e0498d9b1c3e0e84b2596711266189c3a48eeaacfb22a44384eebabb24a0c22984a3119e48249418eeaace71824b394eeb8aa2138caf94933ad02125c31587492a2624cc3d581e32506114c3e983472cfe128c467967d2ae23bac1b182f0acfb0d1c23387492a2618ac94184530946234446788b7115659fc3d585571ac2154408586cf09c659f43e683711efd5a0694184530946234443693d12c1159fe66984051b7559f65ec8b9d04b259eea8b842b061d593e22983710f1211241db82bf02ce0c4c456886d2c9d59e62718550acef1e4c3ed4a41948219ec1608a5e9dd722dc94f90fb1dd643840c488c107b20c2c697472788ce1c9c1238304ace3114cb3595ad0e9259c425188d1241e599cb3ac62706da11a40c092f50f261f6c2fb96739d1607fab38c36d08a6119cb3784a311a23dfc603566f88ce12441b6818125ea0ecc11e82470f3e19a43de83f507ee59b60458274acd718ac913558988e64aa41609589119d59a60f385510aae139c09c56679ac23474603860323f9597e3cf83b682fb05f40c28034ac970e846cd964b2cbd59963a5966383c2189c30496050aa159862f181feacbf4f44b2ec3352cb334742298dbb180e11c4b2c564b8742387c0498d9b066a4fb4b2a8d1d2c96596e2298c7f180e11d4b2cd4852caf4924251565583463c9ab26d20b0945592e3de836d08d24bd40c083b30d461e7ab23d229180d58ae905820a8743114c0498d9b1c3e58ac40983a1255e56b431384a30ffa234421c842f1efe591c1ae55ad88e611d461a43a1902656b4b26835d0fa61fd42299283094623449078f1b08ce0d7c1d082f108924af4179964a87430d7c11e86c908a64a0c25188d110da0dc43e680bd0ba60e84ad59653877259460b3964fa46a301a1d0c3a103ad5936ad687f510261f4c1ae836d1e36114c233844906be0bc417992bd2c96261446b92a91ac1592e3c987db0bee151ab24c11118f956b640995ad0c4e1fec21c835d08a64a0c25188d108ce3dfcb23c35f047a0ecc986c181180d24ce98689332c8b021c740515f9266021c8af4329865224cc0458216ac8715cc2fa56418c12151ab1fc0d11d2958be91683b8ac573b6c70f56219c363474a408c06ac3f089433d561d888210cc1da561b825600d2ad3c17b0069540e1da83b7272301741284a41947e290433d52cb892a544c16681371e4e0cbc93f832c952b0dbc01a4a23952a1014511516f88ce48dc92583710cf5024e0498dda8dcf0c3c1e58204873b11743019485130e1f7211bc9792412082a049ce1f1b3608dc3738093073a44de20e8356a1b3490c965867a8ea31e4c1dd464f8f86540a1cec77f24e5024e2298e1f1b3608dc37383ff0e92024cb01835708224a0c24e88d110da0e743049608873b189c2a884e509c61f4c2a385f51d16125c8b787fe81271d2431396070ebe0ffc3e984f1060e125493993ed0676155cb01810b27221544272878106321d441ce83a308d2569cafe856311f6252c327913701260a0486c439da4960e7422456118d9e1f32b04cd1d290a301ab02c7d320d217d4367878d0b5a1f32b01c5e92c56151ab00c4950fa61f0c3de915cabfb447c868828121c5419e830905f0502419a8aed24b22ba1122353c47508e231321cec39d07320dc4353867aabf70164a2d528388e64a0a9c8c0872721569e6448b9d290a55e692484a48dcf1b9c6ed529984b24182373c7290dcd4a0e2388d2e8dd70dc422446e78e9255e4941845307fe189c3c087fd08de1274467920909220cd499d86e70dd64a642aa84e32bb257ca94cc6270ffa1244237843b2532581c233810b2b4e3a2c18255a7844619ec3dd95f2a5071d243c195790c4e0d1c19a95a708de12449418556abf30444105528387fe1294233810b2bf24a0ca08807d09ce14d2941c3a705ee4a0aafcc8cf2412174caf9cc7f1b763844af8c19104094a0e94185512bd3147c2a25283839e14d404284e32505569e3a487832af2189c19a95a70aad57666b0811118fd569e313834708ce1f4cad3941109ce1542ae9c6610cba1f32ad3c2f72c3e510aabcc6272c0e119c3e981e3092e3a5c92594430ffe1e04233929f2426021409681bb0386066c0df85370a6a00d4948805b2a8f51f41dd5541928a221aa8ec44924960b4433d54799ac2334c6dd84732ac1510e233839928f108de11b8dda97eb0204138429590aa22740a5829501a208ac1824237846e204c5fa9223a4e60d725fac71108a60ffc25288d1241e1f7430185ff23fe2fd211bc81328860d74a8e827b060e0adc14f82b90556386c87791431fe2437c89e8e5d0e321c5c9118236aa3b510c1b0551b819a0b62a21c4f105b649cc1af827b047a0a7c15c8e1b21de450c86f913d0e2e510c11b551987321122a89c62b092e1ffa91dc5ff247554161cc8304aa071ef433d54f585a21c3aa76c471248d536e1f2929ea9ab185410554c588ea082aa61c10b24251d463a8870ea977235c25154a5891e1122a4fc8a92b4d511e02c9446a9370644a48c6150411521e08381fea90b180cada46a7899e) (ReplayFast.packedGroup 6 0x3b12398c7312cb63472398c74b0c56090e09b8556842f08a454a411bac9235143f08217101e3c6c062922f018a0cbc6a2847708a6128c468886d119e481490487e1042e203c23382db018a0c1c08d9101048610146dc8bd9189a2a3c54986032d123a540f686172c4655dc02080d30412043c39882cb02aa2082121ccab1e5a306a08dc45308ee128c468920f04865a04233849302360edc7bf817b139e274208dc4532596124c10084770946234490782432d02234c44e886d059a119c16d830704520dbc4e886032d123a543ee870501a2034c3888305059608ac4288f27144604dc08d4f2781a204c479381a12509046e840813d023601c414852cb892611dc25188cf240a32ac7ba8cc9026e4ac295ec1a51e4d351623380c5042e3514b2282959c3a04ec1bc80931bee157c40782cd08ce302430192bd1b7a0cbc66a86d9012e0a5295ecf1b245f3c7491c429588a63b1420288d111a60a54907951e9a8b031410b8eda94bf261c74a4a418bc6151a194c75b2595085e19a80c5827603141ae80c508a604ec233821708ee128c46883290fce59145dc47e7a41e21b491a922902ce1e4cb17432988a6085c23b84a311a2483c23383292ae248bc17b85f72cee56aa194c21708ee0ca406284530946233c90494c311a2483c902880f027629041218d4514be576463e8c4d0e6e4404a2c83c70fcd351695e835e94bf114c23b84a311a2483c121968110da08a421c836f13a2351491a49d188ee128c467920517b227447ba8bfd1dd64ac2121c7932c8d085e1948e1e818b0ca452f80c506da114cab984770946234443695f327a211dc22984a3119e4824a6188d110da43ec22984770946233c902836d091e3a6c0d18257044a0fdc3d586d10fd21f9c30586130e5e085c08580872b1209d468b87bf048555ce2298d631a3e4aa416088d110da2294a438469030255ca062c0c52c93119cb22c1811dad57e62fb9230818b1d7c19484532bf2358c5dc8477018a128aafcca5f06522902a13c7d705a21122520c47308ce0db422984a3119e23449049205241e3dfc60495f91482509aafcc36d091e3a6c0d183f70f561b443f4860b0bb2085c3ed81330f264af413a46e783ba482445586e7118157ce670948527a22ee252fd3d114bd530e30b95f89d973b2c1884a5f94be599aa43cd1f290a3022a13d623171d207e0d09426818b180c23382db11a25a24436920f1d2a48a43ee80c50d0e207a52fc34714bd51c603e80be94bf0ca4406967f220125263ec81ff0f260344a3895aa86534f44194966687b31c6416082e686530ca41ec836d263e56b423384530946233c4689209241e3dfc4a4818125ea521cb3b4949ad1e2ee21ecc49106da119c3e981e31d36068c4a4924b0892095c3668e810e5e0b3cb22810b026608f41d9945902f6060c52f803486530ca4aec83d8a45b59246af4ed7820e07da6a2c1672c5d29065c7811117710f66941846707b204ec22984a311a2483c5208181290e1f6c3c9922d2b5529061ec928308a6128c468886d241e0ca446792092d1a1f6c3c9845310264404b3f823d2ca50ca631584972986125c315813b07b23b5c194872f25060de43f0809308a629046af8d450abe128c4698855105e05243b68091012e1b5cb308c9494834f441ec8ed70eaa125c397846703c61f4c94188131d3a571452043d98e920f62a2cc473062a51649544f2388ce11241d9824526012906b2787cc87b30f64b37836d263e59ac52095ad08a604ec25188d1241e59d2520d5ad08a6128c4688a4110da3c8a520c8cf11a2482443695f28487114c239958925522eb446788d10c0622ac436920f1efe0c3c0f687db0fba10cc0b387930e221c3c1dc8243148159be1ec836d263e2524b37836d1ac256b423384530946233c46892091efe5a3a4a4c46709220db43e981e32a26068c92587c30f7a3a04b22823d257a0ecc0bd81831dd6198c3cf43d982760de43f0809307b22524b45557387661824115957303fd25260c08469129204ec3139672ad170f64b3355f3a1f65a3cb389321a90a345a87dcc2b290a2e3a791cce1290a2ee24a4c62b092e544cb33846912913bae099932087b304ec1bc87e101263c8caec8d610276114c1bc87e101263c8c1ec8eeb2506128a775c4672506114c468920f1dd60604a4387db0f2643ea775c3471dd543ee467920925ea10e43ff86232be53baeb3f92831dd643ec185968aacf722dc4558259080a59eab48c6270ff95a3e5c7967117f901fe0e8807f017d0f6609d83790fc2024c7918d612bb24a0c22984a311a2483c3d5846707b20604a4387db0f260d1cb3f968f1b75521e2fb9486ad1f233c45b92f506c6545c66943d9a506114c25188d1241e233c90487ab07b25a362ec860304162e3a791c7d30c56125ca898d612506114c25188d1241e1eac23389491e460f663ee83d91b753c8e0f185f71443155c0998f2292934a7c91793e70c8d0f6622984a32d16301c163c2c7059210ac10f88d1241e21b446788b705b61d7c2298603245207b474a868701b20d1c38e967f12820f64a8b83d700ea05545108814903f1c1440f89490e395a2e22984a308ce301cb44c8d1119e076c7bf836311815a1e23f820aa7eb04d49fa56858c06117c1d081ecad07174c0ea561b90261fe21edc30f08560f6a098c1312c35))) (q (ReplayFast.packedGroup 6 0x33246268cd50c564a7c90983f1230a544a626c4670c264dac8ff898b1efe2e7261ad67708ce3c8c25947958f2a56dc61a47958f2a31349168111190256dc39b8c750f6a47d2791d6752cee0d2c18a95252b0e4e9440447959fa2421c1479080862b59dc233813b0f2a0c54259836d07ea0d2c40487ef0fa61ef46b0836d07e6119c0d3819d2d263c8c224866305de1e7cb0e569383ce3b9c7858139061a3a1a18ad67708ce0c54259568d82ce0eca990c6c30f910c56b4687952cee0d2cb3a8809062a36ea986c07d017e006c09c43159ac231fc09d8259022243848308e1b0c4e0c540c481910792384487687ef21d24c84986816704b2117c301923510ea26143ee876321c54c8687081d1039a174cb499470862b11ec102887d10f622bc45c831507b61cbc990569f989a34bab4ece95094e05126abc57b1d7930d66978d571ac630d4b4dc61509063dd40c88f26989b36e46268dbd240f11fc9035699ad320a2414190c8ad333f7413e8fdaad2f5a5c14282831fd15a5e873828f1fb95a5664a8cd11956306c66a8479240d1e563ca836d1d351e56b3b834b2cea5a346dd8d612b02096487088092d2a3f74147828921ce432412392c70f2a1bd2b4acaf508ce078c774924b28b25a4e12280b321921bec14590e6ad1f0e7c224568dacea334ab3dc1a32cf63a6ab45c16703a55a268cb900b0512456aa2cc629253e5164909567f85164322b3dc3f70da209d4043820e921b2434743505b810e022c82d5677acce376ab22d6451dd559d6b3383431bb51f9e22f87e68fdb1eac3f64f2388ce11247918183260159ce04292b2acdf020447152078e6e530c9039576accf126c04954bba9762612b30c62109221f14ad55653aa4a594ab2ec1072c81596e9c785b6acb3561c9388271011616eab29d2712afe1552b28cfff050240dab27c30f08560f52978d2f10f395926315849722bd591e46892a8ac8b0dbc0ad83b2ac5f41bc0a09126ac13114c3ed55f38f8a1ffaad5c7490ffd56263e78f1caae722a443e551f88720dbca74ceeb2425273e39789cea8fb18847d1471f8e3e1c3aa3cc46728fa0ecaa2cc19b1dd50b5616a870ea6431eac3ff502f8e9e1c3a577c4e30a61252630a920c8fc709041dc47958d86544a398c16703da07ac30080dd1a1d15d6164873306250a4e3a49690818b060c1d940938276031420e8293012647fc1b04093818a024c20985751b765964166846708a60ffc23b84a1119e4814468920f10da48243f0880d1e36301c3018e950fba034493a8711060a31fc1cc8f1d0c2e3e0c485820907a643ba2bac0c5083a0a4c09d835e85274f4406280930fc2203414984132cb90a4e1ff8413083a15d414987292cb10a4e2298477094223444368cd3119e48246b082932986042c39885572a4a36ec12c919f2642301a149cdbb08a611dc25088d3113a0964a2c872f1bea1e0c04b86d7052515d620e845307fe11dc25088cf11a2483c209886d24123584a6187310aea5822398c62918fd15d62298cd30e523584603964703b6180c74a81ed01a2034c2a28575021604f409f85530a3e40ba2bac4530fba1a1c455847715de2bcc6dd8e0728f20964b3d87950aea0b24a2c87b30fc6231c45888f2852b04fc89340938276031420e809306c247fc09d8093018a1074409836106be49cc14a4093a7a2024a163c6270e923a2a08dcc950222306a049c0c50826596419a813b06f2024c70f80c50c4e1d242ab82c70872119c398845307fe104c941841d093a23444a4920f119e482409d810b2afe5a343ed87930776091463f8205031253a40e5811b2a3e0f4c6dd551f9fba0bdc8718143208153a657b80bf039d0b1e39887490c4e1ffc3d582c70aad4c8609f8e94858f0ffc209841d0216046e6dd845325061274467811b11a2483c2299283119e4824b4687dd192a2e7460d82c70dcd2bde03e8085039d252643684532ca11cc631383ff0826107424b92132506042c3988dba90a3070c94f47318e92544c3d58453093a233c669811bacf63582062c453018a046c4288469030225241b6848d25ea0ecc3c986a30e6211dc2519321119e23441369205241e0fd43ed87ab0bb21fa2398c85112920db497a846903020ecc3518223018a046c39894e91ef209040d3819d1db62bdc01a860901e207faa74c251152701640fb494990a20604234811b0e62114c549847709462344452920f1c36252468e4a9390a20604234811b0e62031422992750d4e128c46888a5241e3b6c70e8d1f1293182438c894890a32a4c1b6811b0e620314229813b06c209b47bc8e9b031206aca7484750946233c468920910da082430a8850a9d330ac63e9481171d521e6dc948117b11cc69e88730a643114c12884a300b223440ff920f0bee1f6a965c4e30aa94a162eb81d69d8b06a427485ba8e63046c06284530e6211dc549836d1d8a128a917cf831e4f481c1044ec5891a233c4689209240a21b4b2a90fb0c2e35167c194e90411090e314874d048515262f285488e63031419d87309527046cb2c4a8f85ca288e11583b88e63046c06284530e620db4511948710da234425184752caa3202511c4530e964c7cb2a8a2310da2344251847518fd288e22990fb08ea128c46792090c4e214430a89d18416273e085855690a34c845fe47318e6233546de94872492) (q (ReplayFast.packedGroup 6 0x21c446088a92e255c561fa825706215c4e215837b05c95c460b4816d10495c3e46589850fb15c3634c8252ae170c5ca1456efa4121cc2b60c7110a895a7e436920f246a0e2c914439382e20e4ab4ec38d24515a4e22b860102e207b2a4dc47b293559deac395250ffd592e06e969f2909588e43681eca89b0184a264d778d2a1e826b5cd771ad6101c6d14d77880610146bb546b80b251aa87bd69321ed58866dd8e1f2c031ed4708538b889e0b9a714ce2907754a061db805d076943ee01780210211031612080c4a17f185c24182089e5b120c7965071809e41c2398c4832c45024e398927501252abe234928082375b9402983b2812759dcb10809302361044b85411b812658843988edb1c3e59dc398848d2c42024c09d811b06c209b485f8453101e3c7478d836d2c962abcaa58c2b18fa11a44688719271622948a196ef2d8142fe62c964b1bb9024eb3b841301252abe5578c2b18b243ec22e9704955f2abc6a2845d10d6233ca42954b17c92abe6808d1f08a611d42518d45119d024eb1087312cee024c62c833b01260de4b8687e10e621d2c557811b1a0232d4b0090bf17ca0374b4e810b0c4e5c0ab86c0930e6212341b6811b1bba5c345f28469250209b4b25570d8126377408d8d010e6212341b694851a8a21aab10c4612cee103c3988337067e0db408d9621250306049409570ae17046c09d8360ae0b4924aa55677acee5c14398833f02365884b31c75b2cc55c2619693cb0ab15c1e19f8808ae0b59dcb828731067e2024ac057058e62121cb3b57038e9a155a805c28520155c0609b8552adff18ac09b96fd8eb6155ab7dc2d301e2033ab7cc47109390b7e16f87d8adef1a6434a83b8adeb138cb2d476f8db2157c3b756f39f4a1512b2dc6212cb55bc633786670f995b1638c96c4addf1a6c39656ed8da21f3290ed21d0fd55bae16980ceadd34cac3ec56e78c461ffaa94d52907a95406abb84830c2e5402b72c3b32a3e0942b71c69f0e594e2e3eb938aadc35b7499156df8d261bd40d8c6670e5906b60d881ad00690f3e23e86171f060f3c10446eb8faa1baab6ec05700b20ee27eecfe91fba0a047ed56dba08241347e68287208241347e6903f2092413c01e86850476145c9448937278d5b667f88143224d1c36066870cadaf145c89348e78d621a1401e88e6ab7b182423495bc9443544c31587d314415b5643695b4ada7042cb4e46fd8f121bf43cf47318e62106cb3b56d18ade17d2a74c629248653a2b67c44f09455b3612b83f2ad971c6439b8fb8ad9307843049242a503547c94083b2ad8f042c397942c9a8b185c2419209240a3512a8fc3b30d460eda549c6292a3d0616234818515260ee2b62c45d05d65b0e99587dea94b0db4a5256bfad7e530ab60c3b5089208ac15f82e68e634f4439856bf90fe10b2b5dc3b50d3e540ab51c0d124c13f667ec8144a00f1b3c2a84ecb890222ac76547e383061f8a398cc070c061cc46b091fd200d552e23b84a284bf098412f954a9447288c17256a189165a82a43c2c105c9288e0b38a22951f016c99147319bb6076cb5d8461151e3584803845b05825a8c398836306da0b04a43847911812a3e54796bd8916200cac04a8f88c2076cb5d8d61200e116c16096a306c60db4b5388c10e63037422d811b10d6228c3988a8ead47037422d811b076a0edc11596a30e615aee60390070f260e82b5cd30f00324c8ab5bc4970c565ad694f96b38c561d24a8993e70aa15ac608596af8c4e1d242ab56ada46648a2b55c48924255aa636787c8ad4f11e42408dbcad4b18a4913481b9036027a1d0c3a129095a8eb3e82e49cfb21e443e8829115e39f2803c11b1a39400606e969c9fe711fc2408c808e8740047f9828b200d1c7e3a1871ead43200c149569f90e222a41745697ad2e3f7c870828721ed31363608c4cad2b06848a9569385024382b46c22b2d1955360d3954caceb122425956678d9a1d72b28c6270ffa1fec3a7864eac97185c241836d07ea421c917c7ab031248baaecc1111ac11e5660287371771046eb33811b0f2a121c6ed4795acce046c3ca848b1bb5510e7759152a74b117c91a4bf589ca15523cad6671bb6046c25487948e431c84387867a8f2b046c244848506960d0c2559695274a49c413995252b0e55fc5fa86c70f294e9608d848509120d2cb4f83432d2a12ac9d2541d84b243ba94cc11125314e9687782591ac148b63ad832c9e4f120c30b8f272aed046e08d9676a3eb43bc1e39100a17f04ec04b964b1b8d046e198811aa10f0db41f95081a53e02149094fd188ce061408081f69e7b48147ba4f2383c6084c1074cc98f3e0ed263ad2c70dea313636187fe862b138c1f8411b82360c54b338ddb053e103c25882712afe022c10795d920dd30d6b28900a862b599c08d8315081e376a1f8c6210aa10c56b3a8cd30236599c6ed84b11e3612c41a590ef1e3a510c86f828104fe44f47f886fb0a561494893910f22361a44025941d1abe09646dc411bacea59dc18a8c3502360db4112834b08ce12cc40483f107ee1b443f782750052020462683b5217e4cda626c24705de0be4387864e87e3022c1f8931d2749243679e8e3282370db41a5813b192a3344626811b1836481c66a87d3183611fc12b8467121a112415f830f115a3dfc8ff8b9c989b0d2c668836d2b96) (ReplayFast.packedGroup 6 0xecc1dc844b086a1e4c91585f72c223064add8cb2932f4cdc1bc853703ae017cbd59323141a265c4db80dd2db540c6a08846706ad0fee2728749062a022440180b50efe189cb03822307f6119c19a92b305ee091cb34870f0cf61bac24889652bd20e9c28d8544874f073c1d381d487f70c5404486272c0e0d5c7d2849527da04bc18f82d507f6574c12880590a890fee111836d0826193c1f9824b07f53fe603a89c69feb3f74afe97ad1fed02d63138749016a15423a1cff920623fd4140828d0e8540c67fc828f050a1d0a7facff5050e45427fccff9206209f41448742a063464c13f90109ff3458c8ab82831ff140160c1817b1dd53fde8188ff705020a348024ff79fee0a1c8aa5031a30240c413f91a0a25b119c02d805f2a8d1c7e48c83b4816b125c3c0877f27a2189ca7996b5068e189c3a495130d9e02d428f84cf09a249b41a38749062a544c099812d026e125c0f186272c0e1c7cbbe915f2de219dca8d8eeb0dd644b494bc41d057944b61d6819b252d44ae825888da252447489690e522563f9c33f806b27b51c7e24b87bd29b62234b0e82bd0e3e587a446c223052e4d1c84340b5aa26125c2a2932300b202d4ae888512dba0af4446929eac23183431a891d241e1f6aa79c137092e189c40183572d6a078c3e9849708ce492c3a495130efe189cb0383152ea2133c26894f31dd65df4b08836f0f120bbcbd9575183c6119c92585452ea20414bb457b788e652eabdac7490c4e598424884ef0f861ffabd9c17b07755ec6bbd8dd8af5f13bc3348572af5b050cbcb57ab82f6060c9fa57a786de5e9abd4c67b0f3e088c1dc57a782f60592bd2c1a50ba616dabd1c11114a558463ff86eb2c215e8623481e1152b492c54a8448af3f075c0e685a90bad5e7691984a4af375e5c2719799abae2dc2bcbc62d26cd5e5621c87feaf2719a432e879e9993088c1148cc8af231e4ca5dc45329765822695cd2b2bcd5e3e63c85c318e134aeadd847f08f634aabc6c0fd1d19332633b866519915e2eb678c2caf13184410557878c6e49ec10557859ba617246e55783880a313abc0c47f2bcd5dfe35b8866aefb0c54b088550aa2f11e4a8b577b8b86374abbcc7490c4e01f4b038034a98b1844a625777964e56ee30884752b755dce1db87892cbd5dc64668638aed30dbc775565faa3e597aba5c1a528b219d433587ccae87049c10856a7804a00640c3529d891e3ac26dcc47708ea320241ac12723051e566cd976d2ab25db41a4879524e63584bb487950c4e4a743978db92eda3ab4ba48cd318fe11fc68e8459106936e66dc8465200536e6bb683492ed21e549398e1b19a6400c2258d1d1ac2301cba583d90e32180c45489812e1e1f7a3cac7952ab25db23cacd9b1c3e5da4bb68ead2ee20d2419e96a72e92334c6dc8bd9175a2ee43ca84552e8536e6bb6833d1ac25da4bb68ead2ee20d2419e8db919a65d2468e873708ae5a9c41ac2c1106a36ea6dcd6a72e92301468d8d5f1b72115c1608365118221acb498e04aee3366cbb68ead2e925da4bb8900308c60cf470d8c072ee63474ba593e31ac15dd67d2956526621512bb9ccd51836322464a84830c2e5ccc4c5936aaee3105c880576f845a4f8e16093e2a62f4b1c36093169d5b18a42448eacaedb5d145bb576ba4a61f72bb4d745069e2dda1f1c3e32a4a1fe2bb3c3652e755d960d3826f07f15d2eba58d9aaec74cc4a7581f687d30fa44855761a3fe0d6a906c45324195976388965caebf1a8c3d0575da3fe0d72470d72111c219eabadc67b004209524b2d75312c935ae6b58cab1946100465a5759820205fc0fb4fd58f3605c47ea5757837e4a7abaac4e30aa55d4e015802502715d462a085450bd20bc2ba7c27d21a15d362018dba91c323840178138ae9708b468e43778f1e0ddaba4c1db03ba2e3ab9fc60902fe5cfab89c453080245ec919897a86fb076cb89837d03e13b5e2358ed6ac9708b438c964aae8b024cba28d9aae8f101c6ed574581261e8c8a6970f8f36381aa0ac4892829530e24094c29267100c49942dd88aa0b741c4837b2e1d5d0e1608834ae8345ec703573f820607e2697cd27080234bab9ec4530fb95a56775969500694b3636792ccae770b0422a88288fbf11643ef522f858234727bcc48d04da120c30b8f79245e0fd23ecd20f0fb25ce6452882907060b9ab9bc71908ba483cb9997358bb61f72b92d2570e125c92b99c2c108ba2294414837b07b153a631481e124961824488924529d15cc62009612ad3b1c3443c5235ad3a48d2b97c4d50a895cb603c9160ae571d24a895721805a009c09c56cd88560d8cb66830ea9e71fbca7a864e90df11e4a79439388ae5a4c43783928f231e442b78376ac03376cb908dba86eb0dd41fa439186ca0e4290ec5e30aad486e23b921c8333486c3f54195ac0236ea005c19900160652b94c4e30a69261eb49898722f5486e22f898b13261c3490d57278e1a2342b23c70d2c8d5c5621583632e295c9632e875cae475bbc46757218802366ab8fc7c527d957ce90492050e6255dc08595f2ae3b0b8446049778a061af44bb571b8c2a384aaf9c72f065945f624895f286fb0e1c1be917d05c95c4e22a971290b322d442c56a7ad4e34bc23e8d62ae330e04172571788ea5b3ab4fd6a11bb51c3622f969e864f0c9c386571390d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1ca6944c9896a1322ad8c6212b6156e630b95b8a78b12d49e243038bf60c0a4cbc451132d57463078c86a4b7183c92d8634a30316a4aba40cd8c5a03341aa91809a6b11dc23984711a69569e22e87daaafb116c0f754a590da4a12a14c60f0c223082a02c3b7085e0fda8abcdad0f6a37ca4cbd40503dd0fc60bd83f085af183c308860d18f503368d080cd0ef61c7c90e85550efe0b5c1a5862d0a82580c28d89969feb0444bc04bf58c1e1844594470f82225a1a16bc70f05ad1c7e2f685568a6f18842db42d78ef61e048ab81d702f6060c0ea94a5019a155425f808d23421184664803503ce155ca1685ed1fea0db4242833f06a21124abe947b05ae2fd429b94291f4a1c7aabac08d09dd554e011801902110bb61768636aa8f1b4c33d5527a85a13ba390c67b05a21c82a8ec60f2549546622892a4a9e7116c0f654e1887210bc1da54dbaa4a570c13a54c59a1247f45f854a58c520334021862d2426122440640cd8ef60332a2ec4bf27b717b42a8534783c652929a1d4a105ee1512646c105191a151294bc6472b99033638780cca50f130433a866b0f9216d2942c45103dd4196ae08b869747114caa544d38d424d3a1f8c56f20c903363168043101a0d4431680cd0086203420d846119924a1494b85fb02161d7c1bc877f0f020cfc94396b90a8e151432394a12f3e059cb4b96db09a60fc464580dd1741134e269860f0c6a246c48e920910da2e8c39881ed08b63042942c41b1f0a4d0c94243f1af360fc4bcb4ba397461cc45bf53438c52581c8025297883648c40c0979f0c8d457eb7b915ea50f4d0c94345718ae2597a943c08704ea55fc32e836d0f3e540a8abc0430c5a12c4406512d8f6a376264dc47729750336066835123413236030912c819b0334387c34b2341134e64d9781184103363bf80cd0c8e134c38793230a8d1c3e06686472461139670c85c31c1d134e06687810a66134c02f8061234211842589156819b4f443c0877f234212c419f834b08c212ac6648c8d2646151427280890a9a3e9494381392cd2033438786eb099e2382943c54d097e591494f4c8d8bf651ec02195d10b82146c2a296e100b21e4c3a18b33191a183c31a891d241e48a45d04c8d97460e84646518180862032753c60f1d4d457e128915e86df0dbc8c051a18086464e316880ca30311141b8964282fb11a410b83b7076a088c0be51638c1215028afd6e5269e0ee28abd5af0771455622995dea2a3062405a4a1d8c4e125c50e929ea257088c11282bc840f1844419820694431d240f18a20943b189c24b95132b8a489c50e974a81f303e401a50f786da12441f950e58d3e5382832c36f28b93f9e23a84a29f9f021c7e74cf5810e33d4abf4d2ba1ee432a659c01b003204e255fc6272a26125c9f3929e943b19dc33687cc8ea3119ca8e404380860d4c02186270e92155c0918551143a5ed4aa98fe7023e049c085960710061dfc3c0834d029a053c2a28fa50ea21d0c65985c1157e55d40eb4cb38bf634ac60f475187fe17ec6599785157e1294468920f2aea17040e793e70ffe10e421787512c1132ce2fd862d196634ac2eb85a703921ffc21c842f08de0eec3c98c5d209717eca5d4a1d80860d4c50e4ff7833a073250ec7490086189c2a884e30bf6155c08f8123024e042cb038803250e1dfc3c0834d029a053c2a28fa509a2133c28d8a1d1fea0ffc7fb97b1094a233c90494c52f1d3fde7fb912a943b0db424887ff24da104c84387432a0606742258035143a286c4ee8a152063170c9974ff583ae07540bd81b6957f2afc2e48ad09fcf5ed49384fcf8c4e549c67ad16909221ffa659d1291fce44ac14390e497a7432c17190f8932f167c2eb488d80a2569a3decc5d2f06307a1bac4910f7a0dd2031c18300c5010e3a486270086155a372d06321e604fc821424b84961b94824813d1fc91b9609f81411f990e9e0418053017d0bb693d82088497419481c81431f9d02d630882ed0411010e9e888030e92189c3bf8781016a092c2a88749068e0cec1d397212d7209ec08580890272006c066870f0dca5ed4938854509ae1a8494b8091056e0ee40dc81c700865e14bcd888d0c2248324b2d20908a60992446cc2d20022e4a021d0d321ca412c89790f5215e010cb1c478988ea58aa372c6272c0e151428f84cf083a0af4938849107f7193c3ff43a78c4e0aac15685512d720e9ca508544874f022409c80cd03ce5ae418a85450a360e9c31d8965075a0c62125c7490c4e092c2a8439b8746546218cc7d306da1b92125c80327a202d43bf87d301120fec1259031092a4fb419a83190d9e4f9c27785a7073651c41d2c055009e15121cdc1d50736073c1d296030891092e04486270e92581c11194a10f124fb419a82d50d9e13bc3dd867b049632ca3c4d4a11d1615121fdc08910064f4405a87810efe042c31387492c0e1d7c1bc831507f640c49f68335063e0b544cb977d0cee0dc43c497ab07760ee421a83ff2c0a17dc5e9888d0a3e02cc659d3230a892f4e2e08cb318ba1844af3847b16ab33d45aa95c117a532ceadd84a511aa233463c8c198c1a18d2446c537039e14f40c496db1fea2234bd884a5119e48248fb978e932f4fb4097849509ca022431387d306da104c3de83f3033a265c05981b9006a1994bd4499782164cdc4cb85c1037a) (q (ReplayFast.packedGroup 6 0x50343af889512ba13847b24915927a20f44844897af9e1b247b485ed044612f42f387d7088e1a949668f5b055e3d8c13d87d5122a3dac44b823d2ebd24563408e2d1eb9225e7cd8437088a568cbb946d58a2214147ac8f5b0d9e5f3a205c2ad04aa390479f806b1d920abc7b1827b26b2225c910883d126a102c36a84f10a2252847ac46d5a6ae3dacad193f71d49102e15782551ec63cfc13d8ec926b2488449a86b1055a390417c840b1eca145c84f440b855e09547b18f3f04f63b249ac9221126a224493486b1055a390417c82f71eca39b420586d50a0a3d6c71895ef1ed11b5633f8f3f1d924d6491089350f561ac4bee86df1c6213863b08f68881700e433f95ec84ab0abc13d84e10daa09547a5806b25fe225c41e840b1ef600fc04f850b1f39102e13d82af1e964bfc44b883d08163b747cd440b855e3d2c035827b05ee39e401c809902863e7212ac4e1088a10fc1f982550816225448a8ec71e9a0f243b08dbe922b102c35686d504f64bfc91089352bde2254784440b8daa09ec3af834708161b8c27885170a2252847b9440b926a24ec49e9221117e20f497f8ec700d20f24205890906f23e6c7a0425589c21b54222843f07e609ec12a8347122a3d443bd8f56922b2454356806b25fe25f491084f10a22141449a86dd0cfa39ec76ec379111d39ee3eb87d504465f947cd975b0d963e0212ac915112a39ec33f82551e9939ee35686dd126a488473d851725fe3b747a84e7b9cf601ac4b64e7b9d8e0f246df49158d5a1d7c44a82551e9a3b1c7a8867f0ece01a476e86e1126a24f4960883d122a242473d4edd8a22141473dce311e8522563eb889484ab01ac0519221126a225c41e86ad111e0de476e896d013e00342d2867d006e095417c82f71cf53b7603580a3112e20f448484f10a2e1414bf28e3129423e02718c6cb2f9e3dca36ac2af055a09ec7298e3d1c621b5476e8ecd1cae1b2c72497e1122d3b7613d9359244224d403a86b1055a25f436e84f10d065f7a766c7d70ebe1d8472a889585f25b8a36ac27b055a5f3c72290730a12392a270c2af088a10fc1f982ad04f61f543e984e10daa5aa472f46d5897e1f5c3ea84470bda179c3e982230daa3d2c7638f5500d21b3c96697cf0fa21a8c7a085a71ea624247a3889510711b5603586d50d521b3c7da8edd0b9a225c910883d126a24247c38ecd1db313c4a5049098a2252aa36ac06b097e1f5c3ea87d304465f3c33d867d0d461b544848fb10fa2169c76c4fb1938e3b7276cc7d50bda1f4c2f887c90b71242636a87d50fa63ed47bd8fb10fa200fc04f85a710723e9c44ad26920b91b563ea87d30daa3ed47bd87d10a1e169c7d346d58faa1f4c28c85111f0e3ddc2d387d089c30abc222843f07e60ab413d84e12f9e1b54be588950a0a14447b84895855a5f8472446d59fae1f543e986d50f92397a36ac909112a1b52484c7d50fa61f2476e4895878a225448485cd1f2122563ea87d3112a225c1de883d26b6027c2c3803f0fa23e1a36ac7d50fa65f4a270c2ad1fae0abc222843f07e609ec3e986a90daa3d2c71e8f431eaa14143648f511db220dc96093b509c13b66282800d013e39ac01d82f71d46568c7a986811dab45d47a246d58d520ab47eb82af04f61b543648fb51cbe3b747cb85050b9a225c910883d126a3b36006809f27fe3a0c01d8fc705ee568c75f46d5855a3f5c1578445087e0fcc13d87d30daa5f541e28e311daa1f2c76685050cba1aa43ea858709c223bc49e93ff0f3e3b62beac6a9055e0ab413d93bf112a225c1de883d11de5f542c397e31f223b34724935b09e21444bf2d4a11ee15f8e15684e109e25f8428294a12f955f8627882ad1ca613dcbefd4a11c8957be33f95eeafbb3cfc7648f5b122e3db2bedd7d91c9e3e3427c8f76afb35f6472285031ee15f6627a850f1c914c863ea87d326413c0678085131df95f5e27e8f98afab1f4c3e557d38f923d52be8c6cf0b661f42be7c7d70faa088c25e86a50cf55f363438577098d5f2e7c88f7b09f2394abe4c46503ed137e279868909be000426557c78d320abc17c824eaf8b1d8c38082e30e394d86258936094771ac451d57c39fba0a3414390c8af833bfc95096f8af7f181499e442588e6128c2128312af7b1cdc4b557b58ac20444bda57bb88ea184495257b988ba1c6418157b58c2217ecbc357b38c220c0a1fdc48d07f55eb646888d52f5321b490788cd2f3f48fc914579b8c3e122494f546b875251aa721c27d1c8522164428740ad13110c21e83f28013002404c4fffad120a0c13e8ffeaf07284c50a840114215df6157977cac4f00f4b13578185ee3e92bbec2f72bf54bce35e92f2aed30efcb3750e1a196438413f8fdeaea30b8c7f55631acae47e2ac9c5c31da5459623b86132b262e8a8acd5532c613fee8ac8ffb202609f48045159a2ca0a241419158a2cb459413f91949f57113438c8faaaa0b119c2209504ad830344b60574ba74a5b869c68208adbb5c8c25256db88a61c64a9696cead6b20bc48f5669aaee448431c56458eaa189c2a8554fa2f61e6caa75639810e578aa93d5270aa9587e2408ea6ac23093412780190cba238a731c28d1cc557c623d95f0a0e3054483847e3883a1f8ab02c4652ce938be0238e2eabfb04bcb7542d58ea60b52af4c03d21a1534614394d0a9a7) (ReplayFast.packedGroup 6 0x12fc0198021005e5de42a941b5abaa12fc94381b5141502ee30584bf134618bc30784bd0a5e14c4335866315be26c405d86f49363130425f85b50cea26c43e28315261244ca56fc56115f9268e307860d0c22182c25f89fb15d615442a98749024e2b7c2b089a29d7f3afc56a959315cd3afe3018635097a12fc29886630cea3d6c2f195d50f3e2b5425e81b91d7d25760d5895c9ee31d242a84f6d90da483c9d2857d24513d8e3c981672d093d763e9861d24853d6e25e95cd0a861c440688f5594be58527a5c5770af25a127a1c4bf097a145428191c09e8350244704def9bde142485d496187be504a32ac9371286258438e86550f393cfe03381410a2e027276cc0691db13b7634286de9db300f4144809e9dab030c09e93789d9b117438c85fb0fb93b2634480449d673acc894911d09fa444a763cc790b8a31c275bceb7183d163e2c790ab0b2644622c7c5910b1e42ca75fcebf211e15dc84b4ebf8af615e48854eb78db2320a759ceb3223e14048884eb38a2613ec88a48dd89e6237492e4eaf99a6386c36c8df4899b012c26649198d9e24626d4c5ed0be216d471e8e5f1c92393c1e3858f1b513aae22f92472c292a66316880884ab2a6412a471f863e1c7a754d7cd24d224dc6544ea3850e01ac51d48bba5a2496445d407380e604fc8bb4e998eba3a3e19285529d0701cc9fc4045808a132a26fc937126a49a496084de9cff3ba41428eee9cf701b49fb4e798fae1f4c19096669ce30174a494e6d85064bfa12ac2550bce150c0ec85409cd71f4c4044e45a5b2392c2828f889c6317b42ac4e2b9f1a5f5c7d34e2982a2151a54cc2550bce080cbc0854692fb1c043b0871c92e75c4432d493fa79657847d1491580d2242244ac7d70faa12fcaa34817a79e027a12ac29704a91b463ea87d30da21f1a270c7d50fa61382354c7d50fa65aa2351ce4b0a26393a270c6cf0b4e1f1a12ac2ab04a9102e3ea87d30f8e1f242c383bf0815095612a82af1e09111eace8dca88174ebc97942698b561f1a12aceef04aa0ab413d86a904d238f472286b10d06111c724840b000201c471584e10dba3b342a78e5689c324dc93482ad2572392a205c2ad088e3924358827b0faa1f4c20589352442028c9df8e5f077e5f42205c2ad088e392404686830d6209ec96f8e4f0b52102c72f896d0dba13c476694031cad102e3ea87d30815111e13d972c84d31aa413d826900da458428286af09c2111c37144e18a0a01b4a0742698d523bbc12a827b044613847a0806b04d24bfc91089350d46145c7b946a38d6225f4223c5a50ebe22547be42699ee21f543e98f87088e16cc36793e70cfa1f4427883bf04d1138613d82551dde1a8c48a85110d06205c41e893d298e138240bc27b04aa3bbc3518915102e13863ea87d31e8613847aa49158a221a0c35686e1126e24d4934922125fe3d4c82e884f1e8e06f475145a38b461b82447d26909951a8e351893e902f01ac48444478fae111c2f685e71f0e3dc425f92cc8d533bbc44789150d5225cc714850504f6205c54c80391cd619fc3408fbb1c624e62735c03912e92a66735867f0d022a62735c27b1dde223c48a86a91c52205c2829310902f01b4be78f47102e00e473582f72b463d4c340892d126a4b049d38f550d923b547a84817902e25d417c86812b463d4a714c50500da09ec7148ea300764fdc40b8e31907a225449e94a89c53141403697cf04f64dec282803b1c623abc755853f277a3acc75f867f0d9238b475b48179e9a19fc4ba46a9911e2454282806d0d4a09ec3ea8e290d521e7c7a946a9af9e1aa440b93fe9c53245444786a504aa1f543cf827b086e11140de8e291f360bdc7188505277538c601c803b1cc92a6673f853f1f7525ce352893f8faa1e7a48ac88f0d4a0ab477787d51c7a1e7cbe782ad04f6396c34094a100f213c44b68e4b1cbe38b43648e56876301841d8488faf9e1aa435284bd055a3bbc13d87d7088e17b421f85e70fa61114111888f1c7a392410e92cd0d960fd472f8e57078e3b347308915112a370454c8e550cfe1c04af78937273a1eb42758db2922b5f3c35482ad04f60d1c3bf8f9b1caa0de4af794b31275223e777827b122a24fc4478f431f2601ac29f8f891ce2145c0a1803928ad223e49f8eef122a1a9425e87d7088e17b42f38223259a25cc71882f9112a3e6c3bf83791eae223c7e44e319e9a45047d4806b0a3225f249fc27b1dde245412a8e31127e25ce28d94a0927f5f3c36585ed0d4a088c25e85e70fae111c966808d0cfe1aa44b9893f1dd125ce33f97cf0d523d547e28faf00d614642d28a3b127a0c3441e8e99257600340508ebf12e63a0a718c67f04f63bbc48a97cf0d5209547a1806b127e3e5c3648f951c6224d449e9221107a4efc93b83bf1d1e02147368f8d0a324aec00680a11d5239c44b9c13b05ee03244b94e6d8fa616ac3e54e31af9e1aa433f893f1f2e1b24af78f94927f24fc97f4915af9e1d7c44a8e311e863e4c035867f0ec23e5436489151f2d38c6be786a5097a1f5c22385ed0bce088c96686cb1c623f143b091409c635f3c36588971f723d4433f806b122b3b644b648978ec21d947cf46d58072050c04e44e18b66102e36787c684ab0ab413d843f088a0fcc15782551c823cfc7b1806b0d62102c7b686d5112e3d6448a87d50fa6))) (q (ReplayFast.packedGroup 6 0x12fe2e0862e806700cc33586750f56442c27d8ab9160a11dc05d8af5097e130456a85f9016a06244ac92308067442c27d8ab901762bd401984bf138a56ec08595b68cd7442c3358b048ceb1eac33a8b0501762bd455c8a9f15aa2a0c2fc844d08025f0233ac4fb097e13040d58afc8ce3104ca34466b9e864bea27dc66301762b0c2eb84fa8cc72ae458284771d1e00cc338866b0cc612fc33a83150aaa15449ed810b0bde256c470910b0e624bec90489ad119e476c52584a324721134541495b897e00cc2aa810b157202ec57a895b1efa56ec885524381763df457a51db9572473e23b96cea387123c0d18413291944be09295c6a2173a3c50350fb88ee183c7c0c5fb1f012ae60108ab8a11f158431c4fd78c1e2b7e2ad8adf26d53df67eb89c48cf3114433c4021804247fc847440f890a103a7b9c60f26d53d7624097bc9e87042c01984bf0aa93a3e01984bf28110fa61f4931a881f103ca464afd8c4216fa573c7192f65279e61a827f051a46924f0cf5d21bd2706b6a891c9333077424196be897b542c766402180420d5425f80330ce2198c4cc4021804200cc338866b0cc612fc33a84bd138244bc304846503f6241c0e385330dea0cdc01749c1806612f425f89c121f649f24e0c02101762bd452584bd0c1211948b1923103f63dc40b38711006612fc58285fb08ba1f7418a94090aaa25e44f3810b2ddd26663969296805f3d042aa4021958600847a18f7280430d544cc8033097e008425e802f021249f24ccc9c12d92182c25e91630e223f5c56184fb0b8202ec57a89990aba3df47b94999933211742fd89d990561f724e0c03328b926b654f8b050f6a2b9a4adc5c1138125662f185be806712f40199163211d1daebb5957680671dd4019908f0fa6442a37cc4730945108e07f926a80672bf433586710eba12fc019861b1d1d00ce4d6866b0ce21d748e186f90b821cbc57a8b050ac2183c0199669097a18242a180d122c61c448e7876b13c2256c45289590852108c17540338c72246c902957700651dae25e91630e221daa4d6c66b0ce21d7437c872f135a470c2e084bf097a04a4a0b85530a86186c07e8af5160a281c4ec84830bfa496a4dac48324b500ce01989b4a39f12f430481070a85470e25f86292e0144be3388663097a43ec3968544a25311d422884a2a24304948c14f8188a64ab27b9cf73097e12f48828f81222127ee2fe84512f7527ce2fd84532f75279e4fd89f313ce170c2b5954ea23b17ec889c453265d27162fe85f9138900a631384bf005200bc96a8550a217189cb645107a542128284fc0430525423e01989d892df17f44b7507384fe4342810d27b0c65406e20784b29ee312fc3138f70a02f123c0d1948c9faf12f430480fd0a85216642c838e9f2711847c94fc9892e57127e3c6092b153f1627c8fe89f77118420d834f2b0210e41a496e49f73114ca994fb588b2491c8bd4fb1a46645ea7d4c6252f493e9e05c81d69f2b49240f64f9386da103c1db4f8786da103c24283f29ef7120492d4f6d877607241da4f5d9fe209fc8774f5b8ac218da7a5d12f21ea0e248694ef7ad324382778c91d241e45ea75fc60f2a912b7e8908630938312fc25e8ade8df31be433586630de6241e33184bf097a14c437c866b05761bd237cc4fb097e12f42978ac28c5f2b0c27dc62f09f612fc27a8507222113ee25f84bd0c5e441427d91028c5f18bc25e86f913820aec4834eb38bc607ea74cc6ab2bdd270625f91128df312fc88984f10cd6198c37c84bd120f241c8e384f723b5241e27e84f3239d18be75f84bf097a18bc80d902109e64092317c4bf097a18bc27f850b238518be25f84bd238e13e48e842ed8c2211ec17640bb8c0a00cc48380bb0c5e1dde2ea92b68c5f18bc4e086071eba19c433584bf0982186c2fa8e9927b502ee01980bb0c0e276205dd33d1dee00cc4838eb3017612fc25e852f0eee3bc277bc62f15853bc630d96069d6712fc2f68f1d0ef61542505c61b0be9241e0f089d88c5f12fc25e862e806712fc25e80331e9618be3178ef11d66241c77b84f314153bc625f8ef909ee13cc7be8f049d673bc431784c11d6618f431f85f49d6712fc7bd8f7d1d653bc631784bf22363d6c27a8a0b226518be31784bf097a3bcc88791031de213ec05d91069e9712f47a5910500663d2c7be8f6d1f0313dc88f4f6d806612fc7a58f7d222a143457a8639123a3db456a4f7da24e13c433586630f021bca7bdc50709e6444a7a5c0331ee63d6c3c08f4a9ee712fc25e8f73220613f48844f7389e6142488a4f4b9e9600ca7adc4bf097a443c279911a9e9713c47a1c66b0cc61bca75fcebf097e12f47a1901709f640627a1c50709ea407a75fc50f1e852bae30a8475041126c610f8221105106d623f97b4806706d457a80331362282e77d8efd0176449a4d8c9b10066282c88e4adf817214c20dac9b1006606d431c8a0b9e962b520dac4bd036926c6019862e9347059c9d2462f897a4412019c033158502ee31f863d248500ce05d891d0c5e00cc2e08603097e2bd431a860b0c22183c5038b052812154c3a4812715fa15844d640338c5e00ca33cc477094100ce0198af48c5f18147ad40bb897a02ea019c4bd00663afc0dac91d017721b49078e952d825852019c4bd097e14c430586110c1e268c05d81b50cf2) (q (ReplayFast.packedGroup 6 0x49c449f87d3066e0cec40544e1864249c2022c045000e09543ea8437088a1aa400384e08a0345a41fb827089c3140412a8445086e0ed46c2873f1dc501fe01e8069013d0116280807f01f2001c12a80451e563d7c7bb87e50b4620e449b889527ce3b4476c84e11c9d225612a8f2b1ebe0a2c34295f51f5d168e12a8f2b0096168a3f2c2551e56012c7af828b0d0a3e3499489370b4749a495c8f98808b140403f80f9000e168c5418ef31dde1a143ea85ed0fa617c414594d9008a225473787e5009649a495c8f88912b392472d936d06f21e8a022c0451df11f9649b95f513123e5a022c28b28aa1a143579329126e24d493492c1249a1f9483880448fcb06e47614045808a3992351c7651bdd168e541807f044a225428080f9000e3c7427086a30fca1d7c73c8ef30516012ca6c867d112e1a6c7e086ab0b45225e44b8f0c8fcb37e42f3877f0a811a8e33e8f591c82012c14686a312721dec3f2493980961a8c33e8e790fcb3da435594728d471d7c73c8f690d561d8445d8f650d363daa280c0f900fe140435186d71c55140628085131f121a8e27086a280ff03e403f86a301f21b5c003825500fe0af43d7ce7f197901fe2f38f1d0f5e1dfc03f834706a61f9400380f91e0224e42a384370bce013c0fd9322927306e449c47e59e3a001c07c87af1e021dec3af8e7f04aa3b8c7748f0d1d121a143f2407f81f23c0478e800701f21ebc3bf85e7127206e403f854092733b0c7748eef12a63c2203fc0550bce151c0a8807e91f31004b7c47af8f5e3c723e7c32f066602fa3d7c5ed0bce1f4c52540f99e3a3c143c080f905761bea39fc7af1ddd09a612a8f6b1e6e09f47a940f99e0a3c743c0800701f21bec1348e4f1c821e0412a87d5086e10fc22282a30f9e396c6bb873f07661b0c362949707ea5f646d447cf804238f412a8e391c821f5c3ea8437087e11143c98389076a23e472f86c30f9e361453f867b0d2e5f6a47cc7ab078e0fd46b7426984aa38e47208437088a50dc50382a3076a396c71e826907124c844e28e5e81f33c1478e8781000e50dc13d80f9140e126c7888a831dde00f41c48741111222fc20647cf887e11149f383f326411ebe1c48f108e6709543998f251e6e0e2c75047339d760e241c68ea48e3f2fcc6c389871bd91aa6a4b86a107661e822b1d26f25c21b52270c2a121821c7a1f0c06b2c4d0f463648f0c858b146465e4267863e5892003cf1d04aa1f4c13380070d0a19fc9e48f2e800f138478e8ad5000e099c3e785631dd201ac1df8255058a0f4449a893d258220f435483e11e711aa603582550fa61aa43e5858725e63ca41f0c03d013d0f4635887d307c21b7a162c26715aa001c27087cf1dd226b439983d104ce2b5477486b1043a4a24162939c8e67001c56043d195aa001c13384e10f9e1ebc2b142c59e3a2b5457e800704ce13843e785631dd20f341e883ff0fa623e465f84b11b9a114c24f88cf11a2483c1628d0b065e0d1c6a58dfb05921ccc71288c0858b0b1438a9735118123e635882550dc224d449e9221107a397439c82c91f423ccc712803d0476025479f845529a11ebe3e987af1bf91f3e12a8287051a3c822b1c4e104ce001c78e8ad515fa09543e985631e663d4425886b100d64efc910880b126a1d7c76e456389c2099c0038f1d04aa1f4c35587cf00d64efc2b1922121a224d42588765278e202c3bf8f2e8f9f2b5477445638d564efc91089350fa63b741f0c75f07c113862708267000e3c7456a8afd1c9638f472b876504aa38e414086b11dba24e447c8e4b09621f3c316856289c3099c0038f1d15aa2bf42f684e10aad1f9618680711475138612a84370bda10fc03e81bf029e12c415b8ec3253e3ba477e8f0d1dc601d4a0887650d0a0a041838a3a84cf29a4782400794d23c1456a80071e8a2ae428b81cb1c79001e78e84b115fa09542f6843f0fa61ac400390d11f421a141408e851016099c3af877f0dba3e7c49b89352512488411c8e730396391472592771cba3a441838089029a214498740079e3a29a425887cf04ce001c27081cb1585001e78e84b10f9e099c28b80070396397a133c5ed0bce1902003cf1d0fa612c4405877f0a2e179c00385410faa1a843cf40079e3a1f4c258880b0efe2bf41ff8af50396396c3c386b1043a09543e98e571c72388c72a82810e0257bc49b893525124e749108007001e2c0c55b80950476099c3f28453093e0e0c582d73b11a12bf6258877b01f12bd612a86850d023cda351c6a30a2e14647cc4ad59e3a2b543bd8e7895ab0a7c38f93da958739147ce8e5309fe3e4238fc71f28f52ae67a285131e8d1dce3b99724953f15dc6f44a8384aa3b8a534cf1d057250da525c641101109a63ea843f0fa611141fa83f30d8609a2503c7d50d2a1e7a4e2c3c71add26b649b94c692b719743e3490782be491421781fa8ceb186c3ad90692cc64d342a887c30f8a04d4277466b88ea11442fe965703dd198e2a38e930a8518be954920b298513ee2b092a48983122cb7344bf888210cc1d942e981864de207cc7d3101503b611682e88177008407680f88067008407a935e8053101c2524021897e02ec57a80331d1e281c308802111aa233431a92430051008655c8021255229a2010c0bb00663dc40108eda897f17040198f71120e12fa019c6630066) (ReplayFast.packedGroup 6 0x28ac3af8ba31e3a001c46990770ef61e0427888551e120cb4782868b02163a8c0a246e5882e04ec183835683fb26ec51489c9148e037474280d1006219dc11481fd0fa61b944ed89b90c12189c2fa8419263e15ca4edc1fd1d0a272452380dd0276276c56b918301a2418c09e81111fbe2d5c4d949db892219cc332822313b62f4c396877f0525276e2488027005a04e49b9841507ca544c3a4835c8dcb04ec0f1972113b507f64e4813b03fa0804b908e8501a21b944e481fd02760804b908ad781a20adc12549f1822229924edceed1c6e0adc71941fd9392291c06e8e8501a25a944f189b314121824930848103fa27c44f549c9948e037474289bb01a212344e4927515b60cdc4ed89b313d62824304847703fa27c623489e51f6a27c24edcab5089e11d424e88cf1d1a276c30481fd08d22a147da8ad69d1b123411282272be52b6e0688225044e3ddc4ee8a2b24c2120c50a8f6f2be6233a4e4c48d148e3a144dd8225044e49cc3ad971f065a042c4e48337095e3a324e4c62724ea1f4c06e80310cee3e644e48f95136527263c486110c2a2b6c4e48f9f8cea3e6e2ea930a9f3300c433b89bf1f2b078430496428f131e242524e859d0a291a746c0d11d1a3dda742cf7107fe26ec74280d107fe036c11183bf29ba2d5c7ed814321a12d5e11282290c122d5c0fe81b9085e0fca742c0d12ae2199433b87a7044a08a43048b5703fa448c217814307e606e47f649bb9d0a26ea7bec48508ca492a4ddcf7d0ce6199411282231376432c69582e321f21df439649bb81ba09ec068813b0826105c1ab8361091a26ec7ca8143044a088c7cbd07321c526ee09d82270452088c0e28b571f2e26ec1168f991dc611227ccd6192c053e5e5ab846c9f2b08941118fdd1fb61df4ba84f7d84f63e244ef8f8d1ef93e46256924a9f1b04ec11282270826105c517835706c228cc2468475089a127446792090e9a0cb40858731041629343089273100228fa7c4c48f2b9619b411286770452068c91383fd0c561f1a742c27b0276007c0138223044a5a640688f8904f604ec00f802704460894b4c80d104fa0a2c74290e69f13432414290d51d0b506c9f885451d0a49f27bec27b01a204ec112801f004e088c0168d2b21c2506c9f886e502720c9493e4f77941a03744db4f7193aa03745234f6b8e961ffa136c26d25193d7e042808d282d215e0a488570c6d2dae0498b6a9eb31884baa4f53ac2608227a3c5ff1185370623a964d0e1d34c623b84731b8244846984f45824e454a7a1d65b0aaa3ce60c4872f1e4d3cde71589789e57119430390c31e0207ea794c60d1c8106be2b781af0b713c963e087bb0cf53c8690086789e035e6c72b8fac8fbf5ce43ef4efd8c221c3a77cc4532a5a128a779c48929d120ae30785f9105645ea775c4e30a6d3b462288f950cf13b0e0b38ebd90da4e9275dc6230ff13a9623b8ea69d431d543a7867a9d3f142c2b14e93807a09fc0359633277d3a469c094cf231525a63a08787110625a43dc49a5ae8a2692747c2bb0cca4b1a742c2bb0ee139ce05980ab0069399639682ff0a85397e357868309ee1b6a72dc27b050a4dba484c68300d60a1ca6489089caf032402b80209cab143c0504e53a42610bc0fe4e4f9f4a43942a24579aaf256d2266c6910af21332384c7090d9619ea725d12520da05047f744a7828a129c0f74e498a8a3e6c8684e4588a63f9a720c5f90c6938f69d28ebd1d2938ae30b8e2a9c7321ac4bc8e309c5b180c4cb8e2d1d5538c674a96151c5b034438892669c57120c90492050e621fac085872f269938962b5860d0b35388e30286429bf706740d380ba9b531b34190896104e50c663e683190f8d0086010921487f700841fd417d804205f23a8c0210ea11c860108720842f008410b4d4b80424012685c0212f552a560108a94997f0084bd0488d804222320d6c0210359327e0109694903f008440f4afd8042510a57ac02128a52b560109458952700845494ac38042594255cc02127e929a60108eea826300840984a4b804245ba51dc02122b9193e010864e940f008497641b3804206ca392c0210e4927660109388938b0084a9f49ad804255124c4c021260119ee010867a806b008401a496d8a16497249cc6b100d60a2401e809f0d0a4dc244bc77d28011ebe03594d307c11cfe40497448a03050496e440b80ba51421e8c297289d03e6b1e94be808b54dc2a3400787a2140402280f9000e095421b843f088a3ba47718eef112e3bf428b85091c6a3bcc9ae9419076a1cfc1fa89c51e2d0f46280804501f21b5c003825512721ebc15e8e7f04aa3bf47748ee31dde3a24342807112da3c5ca0c8ef91c5a0f442054939800e03e42808e7f0dae095449c82bd1979254e2fd860f13b124e6048810b000e03e42808e7f008a095421b85e70fa611140a781c7076624e47748ee31dde07ec74f86b1256a0e1c9448d87178a35c449b860327fe326a49cc255088a10dc1d985e71dc63bbc0fd8e9f070e327c5e28b4b068622568008ce68f5f001c07c85010f5d168e03b91748a0322540038045087e11142d180810542070428045a39e3a001c07c80450b46095477c8ee31cc638d244acf1d000e225402248979df213f477e48958b460c8418f8e308fcb15ac354c5ff2a9d168e2228fa30b4e10fc369918107ee)))) (q (q (ReplayFast.packedGroup 6 0x399407f83049d0b05f455a4e6585fe3a14339866d122619942aa921d02a616f47324ee7837e072c2dc4ec3a2a619b401381530aaa069405c84ee9d0b0d14255846f085e053c0a68e849d3705f44074e85844e088c18291ff0216049c4ea87112c2a180c4bc92091d0a19b411282231df22ab450a926b261652244f84e859df25e244f54e2d88be17ecb18838d29752bae112822704523b9c8778ee9297928f625890ee946f117c25188d5119a28f4ac98a368cb71e643cb865a8f8f1f1c4ea4ad1af3a48f20bec17d12e7174430c95428f8f2b444c38a7e8527180c22884a312e652ea10cc22704523c2c786844882fb08644ea817d100219b433b933b2b320a4a0bec17d1c5a11d42388a032a0e2a6a0bec3ff15c62be47428a470f8e29fc386840110f22a6ca83817d140606245754e858c065b6ca40847508e626a47428a028f8f119c3e34e85a9e229924cac22904464f52136c41104d925ce3c988d11d860ee23e3c22904460ed47b183b28433275433686770f8e3c44580847715c6184c7a586130c06265423b84510432541c50195df1ea63aac7428ed1132e233c0c4818f0d0e48249028e9b04163e0cabb8a7f01861ec43d6870112e53d2e112822907fe0fe41fa8189085e123c6648a0314fe5a741044f1196022b8c54d8f058f6a4592776c60526053b8e4008e969d971874acf4ea3a3ea453a74dc2250826421c2178cc894af295c5184e8d8bf65822742d6ad09412d5e0f18b569cb711d423889e89c6f1b944684e318c1e1faa5e9c2c10e6e3b2a5abc7d3092e492a56dc5fb2b4d2b5e3f587630c6d2a1e13d8a858cda199437a4a578e322a5a51dc50928e5284640397be93fb1c6451f43f3844a088c89583f293ef19b43328225003e009c11180bf0dee27c6be18fdd21ce09fc86a4415a1be44041c3841493df21b4907870d246a432a4f2c0dd209d276e38c89de8dcb21b49078e3087270d941c9441587125a121f9c743142107f60c490be83e7100c2038a86828b20a4b07402f844a08a4111841503e61e4c01781fd07e605140dc83b8828b051453f41fd828a00bc04881f30f2610540fe82230922123c24694e1150a279451d8a4f1fb2530a0a2c02f0dca02f40a2417d8cda089433b822907e60fe424887c6828b00bc0f98793082a089411482231d36276c0e081ab1e9627bc20a8225045200bc74d89f1021607cc4ed81c1035605f401780910dca07f419b814510aa291c55a88d32e2d27c620a8229044a07cc0178e9b13b607040d5817d091a089c196875b044a123420a822907ea19b433b87c682fb088c3c98f4b02765c840be89f1022227be4f789f70b8e4c2c4fe49f194ae296c2e3930b14b9276e20a8225045204ec74d81f304464c6cb90817d13e2280a0bed0630712417a017c415044a08a401783f326361214248848f14ca2ad4580862f140500be11186e5044a10540f9827b03fa0efc017903f2082410c7e6868f071200f411d88831116488441e93811cda411c82a93e709e24e62017c13b0dca10540f98223044a0af43c9801f004e00b4084817d005e1bc453f8af9148e19cc33282230e5a1c6487c838921ad00be1118225057a04ec3368665004e08a4379833b0ef200bc1fa848f2e42549a017c13b0ce619b4332867727ce00ba4abc01f005a4f3408441f392ae07ca45ec387117a4ad24abc6650cee1e7a0f9c02d003e105409d81fd20a6042478889db12ae07cc248848d2e4241ac56b97a313d52b5e5808a030c5e299251dc9e50222293a0f9c02d003e009c0be8f110446436c87e8f0f044e08a40f949c9919e1764a124957805a007c013817d1e22088c86d90fd1e1e089c114848f03e711240f99097070e29fa20ac6e504f604ec33282250cee0efc208841513921e84875895705720adc89c8fed0d6201ac9df9221126a09ec93a822521d61ac411190db0d0a0d743af86df145f145c89149578dca199433b84110f42272451d8a2f060e089487586730cca0ae415b833b064a44e47f6872d228a1ac472e8957227d28ee09d9721145f41ac15b8fed0282448a4e4c6e50822225e53f879b15a11b9609d81fd0dca225c1ff8f891f1a277a44bca0d044a007c0138223005a26ec084860913923bbc69590e113b64fc444b85409393007c01681090c1228344e48a3327a2101c51749db83c23df2372c6e5145127260f0866d0cca08941148223090a11942598d4307e6492c0dc8ee31dd2001c71a84f112724e0c78246e58dca07f409d8225003e08a4111802d137604240f08609139212142328d4307e6492c0dc96991ddd272600f802d0212182411280270452088c1ab8361091a4c6c1fa89c921965a6472d90d527e21df42a049c9803e00b40848609045a48c453f49bb844a088c81f904104fa410a372c1fd0276089400f802704461b9481f904114520a0413f904d1f9a506c9f89047208a237482446e5945204ec00f802d02121b9423481f3082e199433b822306c226ec84689c91fb6072c86987a121b615ec56849c984460894864828721aa1e0486f49bb8276007c01681090dca11a41168a7e8dcb04ec00f802d0212105c30481e10cda199411286770452088c0fd86e506ae123451d8ee31dd209fc0e28e348dcb04ec20b81e10dca07f43368665044a089c33b822904462854507848d14761f4c7718ee906c2) (q (ReplayFast.packedGroup 6 0x1e489d87af1fde09fc7fc8697165a050c82a805b09ad3fe634b84ff0a2a4464a4191308f5f01f40a782bb27e101e603c905500b6053429f91410ece1ebc7f7807d1ff213c428980bf22620adc9ae81c1038e421c87f4ff980fa053402d82810d621a1436f8937126a4a2491091712232147c05f82b721fe4ad4a3790728f5f01e482a853f22821d9c140806b007a145c9a993c680f3042c78980791fde01ac28b81432c1a1eba03cc2810d0a01f40a78ff9223201e48ba84fd228e0c94846852922620a0488c80790d0a45d48a384fd017a41dc87f90b7229d423602a80bf056e43fc83b913126ba07040e39087a29642cc9a09098a0ef0a043588e43287241ca7fcc055029e01f414086b10d0a153c28f9147017e3f7415b914121fe1a7496991310a2650e47fc9073a13241460dc90b2a09f153c836504d8a7e4502824c50b2249411e886904589e64492821c5a922613966355876504f61424a06893724d21a0c51d925d007e43741568fee92fb0a3c7f744dfa182451c35590ff0516437473b91410ec225f42948523221a446489284df1cbd25f614590dd1cee450427890c1228e0a8481f8fa51cb20b6c49b894312f940fe89886d7221a14bc2789125207e43b43588281050a437487f8e7705624504754914aa07f1a0c13d90c128f6451c18387650d5637bc36d9055126e24d4934894b11b21cf484c8701038a450487f81d90516437281cc1b92131401604280890b1d400620b87ca9fbf00fc28794cc9fbb1a2c11c95412f893f6e22e979d0fb9272623a96cf13925b6a0ccc4770c1e06627ecc1710fc93f3622892ac9ed70a3ca5749c780ea271a712c5c31c490f4612a83d0881709542054915851e24524bec67f12f907ce0f99782958746145614f3b84aa526214ec255053906be31281ae9e6712547b54e8389fa3a0a15ac25505693cbe39194f49e4b09547974ea384aa3cca747c2551e7539f622a973885bb0b8c16e437d88b60df212fc21d04bd2c0623c8e7c8dcf11e43734427884e5b3257fc4272e290f6e23c83da899301242644ac988ae48d24e3c285138d2b0e36694da8e432bd4390436f88860dba54bc2f926850f6622e83d890770a2441d4a9384aa4f621cdc2550735031620e80c494f708a45494a5b89222b0a52bc6231e4a1fea4ffc55d0ac232ea4d2c6212e05266e88386348f9b089c11487d3091611222b2c6072a2912b611290ef0446437c186906f069a0d4c0a7814d1fe2415c893827f00d65834506913d05c61df48a143e5844a43bc11190df07ca1fd4186906f029e05347f89057224e09fc035960d1d3e1ad489e910f2726446a1f2ceb1064627fc1f286270ffa089c78e8f1b0452112411290ef0446437c78c847308a6126c183866d0cca19dc95488cf11a2482490784ad20de0c2446087cd1c465824576838323ee29ec1e5875113362a5c208835887cb0c8c11290ef060e19cc336875d15fe4524186972325510c8e95488d1241e1d7c11190df1e363c74239849b060e19b4332867704520c8c1f287f50aca0d748ff875102fa275453f8e2d134915963e68565224d1f362fb85fb0bfe4cf456445658ebe19b433296db2e7a1d9c89e86f5068a291a256c201044a43bc013802d0216153c09c820b224e446c09d814f0c22159427f8ff087cb4aa4468920f119e482411290ef08e60c3410585d92e7a1d8c89343238ebe0c1c339866d06461d74580914886471d7c11190df1e363c742398665044e19dc1148627064612b424884490f9a0f94880899b0f4245341c48a7e9337088c234829313a91f36248937314050c8e3fd83230ff112b633686770f9a3f245014415844e3c7478d82290892088c23284611372293c25684148fef29444f18027006206dc52d819121691fd619191490956202c24a8789085e47fcbc6835c8f133a1440943238dee0c8c3f9880a8def19cc336848b26090c8e339866d0cca08947e6913d06461d7424584910fea1bdc396835922860ae47518a568def089487786730cda0c8c3ae87f5229e1aec3fb8491092e122c7e6913d0446437c237842f044e0b6c37b9143060a1a2c3c4835f1d1e0ae47f88ea31d251e2611190df044a43bc78c8151068a05347f8906f04fe3f6237bc22321be0894877866d0cca1e2413d827f06be1bdc7f88525029e154a3c4c2ff20ae453c11290ef1e323f6c7f8899b068a388c50a8a1313ba3f641e38788933708941af9721057241bc751813d13353f3611190df044a43bc140846f0ce619b4191875d0916125c24887f5229e3f6c7f88fcd02765c84b174fdb844a3f6c1af9721056e41bc751899b14a204444f44fdba29e08948778f190ce619940a7906f1fb20d1415b872d1d46295c8a14fd9942a283c5098309079a114c96292a89f9b088c86f868500d600f4b6b95f701393f06339866d044a43bc48990e8952317549814789894a233c9048789040a18441e98a909f5f500c2a94fad8baa19127d0c73704b2469a7ccc4752e62526a7cad21f2af53e3622884750c2227ec251813f2c553e261128223207e410481c904d20a20c341408a0e9efb183ca194f6388a258c27a5cf4b094926f64de80dd146129c623b951c83e707cc538840514d9173e2e792b69e972a6c2008a7e9e2311dc2398a6a9e1b12a48314b018e6e2c02785c5612f79399621782270446) (ReplayFast.packedGroup 6 0x24e2270c06121fe4264046913b256a222c41e82531f6642cc0c98ed884cf018487f8253011a44ec84c8f150d5e1ac4355911921da451c28d83d11f663e8c860832121ba42cc2c38fef24e24ad40348155077e1bfa030c08d2276018403fc6af0e0a4462030c253011a44ec84c8f151e2e1384876829f03963fbc03f803b21ba01843528fbf07a22a4ca2382512232021c82a82ef0a0a41b46d4813d0c9101fe12984e121da0a7c0e58fef011a44ec342828d04ce4c748a3892b00fe146c88c912500da45d203fc4e121da0a7c12981cb1fde099c98e9147011a44ec146807f20aa14fc8a087010ec21a1484c80470436286476e893725124e74717823b0f0a452c1bc86a10f49099e046913b051a42640238087011e41b488c8501224901fe27090ed053e094c49d914b26ba3fbc45e8e6300fe4fec859906d20b6099a49dc4e121da094c046913b213238bc441886312761464278829f0a0a4464a0393cb1f465794859493ba13238bc9448937011a4ea489d44e1811a44ec84c84e121ba0a04495893b1fde01ac4b3805b20aa3a444ba914a9d23259c02d905509c24374046913b050224ac49d8fef00d61b54731c08d22761a1484c8047107220f4944893d012a08e436f82db22821d7c9b149759c5e222c41e86d58daa44924b3c4e121ba023489d8281125624ec7f78685213225d48a589671c5d25d6046913b0502426402382530d42135c28d9125223201e4280906c9277072c129492b84a6146445ec08d032644ea270c253011a44ec27081cb0cab064c7f744e18d4a094c046913b09c20a1c9698fee89c3018435282ab288e4154a51914b04a6023489d909909c214660e58fee89c31a04035804126a61b82129c08d2276426478a913104a63fbc28c86552232138487f8705117a437403094a307a2452c8768681050e4fba45ec08d2276195488c84e121fe1c1489882531fde146484c8685051a22f49f790ec917b023489d82531fde0a3434286552232138487f8705213244c428c803b280e023c14f90b3263a51ec0349147063e4494725949c8e0b1ac435590ed228e023c2d2c29f2639138632a9119011a44ec89882531fde146484c828f0b4a437449c9439117a43b435583bf09c2451a2d2c08d227644c41298fef051e195488c851921323c541e890ed0d624aec41e893d0b4a1b8c8a0875f05f244943b29313228d195684c913104a63fbc046913b0a3201b432a90ff051e1b6e97e8e7a8cab023489d86af213244c41298fef0a3200ec78a8e6321ba0184a51914b0d0215ec4ba9445050e42cc876808b1525094e898825321ba1c1488c808d22761abc32a8685213224ac87f893b11de24f437086db050243b48608963a28e250e3b291249277023489d86af126b49340df90b292570a2ca1c4705a262094c86e8655011a44ec84c870504f60a8415b90ed287a43fa382d13104a64374046913b00aa195428f870521fe0a2c65e4705810602fc0a78cbd050243b4860947d1f4643347734655811a103489d4253a262023489d8253081b144c8924253a262094c88c851f2941094e73b91410d4a0ab402a825306f2094416d808d227619fc84c86af224a1d9c20690ff0562452c2bd8655214110363b386af0cfe3c4c36d8937126a24ec4a19221258222fc38e93b91d061c148a3906d230a43b41429381081a0f042298e90846b4bdc87641938a2e449204cc94512c5023611a8697011a149c04c8fef1c9a24aa04cd099046a0234892906d0132064c9e094888c9351dc8a341938d2e520a04cc1410076019c13d82b9055e0a8c87f90dd21da0e1c04c883903264a24859823b2692192488c850189fe1402046c235011a3fbc28ace4d0d2e14ac495408da26208d484c80910076023428a82b903ad14568368091224a392c28a8fdd223241d43c0914e9fbb019c04d883725824bdca3b90ed26ee451a046d099226200ec11a906d00ce02447ee90b3011a022c88c90ed0a06392c9ca4fdd812206240e74887a0da019c048808f2232163c725850327a508d684c823500fa02240438fef223243b401d907721ba3f7489890050a06221c96d92f29fbb0abc2938f3ba86e453a11ac23521ba3cec898852729413cee78a823521ba16bc88c8f3b21da42643d78fef0076140ca458887aefa415403588678136050c89245af8a3a528211ad0990b5e4a4c8764009846a221c4458845107a00222d7c7af1fde09fc84691190a3a4a6c2a78587228e449435b8ff9029a41547ee9141291e0ae487f85af10ce145482190b2a11b011c89290878d7a1ebc7f7827f1ff213fca6550778f5e3fbc13f803d0d2e00640428089216644647c591310a4e135a7fcc07922761ebc7f7827f1ff20ae487f907709e213fc28a911922624a6c2a7937f0b52161c8a390992efe42ca83bc07922761ebc7f78ff9057243fc13f803d00d6027c41c883725121d048a590772132525c28e9072a0ef01e489d8ff9057243fc3d78fef007a01ac13f809f106e20e4944838704761a2c8a0877d272641ce8b891188b5f1ebc7f7803d04fe01ac04f883925121d048a588372582488478a8f170b0e4bcc88c851d292e153c2a69099228e0e1c35b823b28de1a2c85991410b5e39d27fcc07922761ebc7f7827f007a3fe40359073106e027a839c07922761ebc7f790730a3a44647fc9170a0e7))) (q (ReplayFast.packedGroup 6 0x34886850b007e019c0a08e9f013e415441b805710964f8401a408d9db20a244424039801a443401c949521ba449404e95e328f6019404091191fde13e426e808d11d1027601c82530072525486e8085224a01860a0800d221a142c190914700c201e692e8763112500e6006910d21fe00e47f78079252641b48928e4b0a16027402e8b2d06823b041908cbb22821d8c8a3409d801a44342858067007e51ec9e9911880f300e47f790ff1e2a01e488c8521011e51ec898840b00ba4374949800d221a3fbc8928e4b1caa025641c808da4d225b203cc4f1001a443401c8fef007e01b403c96391c964f4a03cd29321fe00e47f7805d09e201e202ecf151e2e0a2486e805d28b65c3418e839f246d01e67f7806d001a443401f8e4b279e027201cc1b90102578c363966f091a3c5415a90dd216651a41fb803909e2149488c807700f10216949906c80f3003488684dd11d249a492e40619242450201cc051044a0204363966f06e600d422095e3091a3c5478b82a913b254f2006c039227600347f787af0a2900e60068fef00c206e40068fef007201e4042944921d902160068fef21660234478889900c217340e290fe80f3021486e8039223200347f78193224a1a14030807921da06e486081c52166451c26f85a2811b00347f781930a5244c4278803922321abc030924d20a102160c9800d1fde0184042914b017a52c2042c19309e200e488c86af001a3fbc2949131010a42cc92688ef127a44944968ca904f6080c8a04085801a3fbc0dc8060807300347f78e4d0a3e064c89d400d811a44ec04290dd001a16bc88c400d80c2023489d808521ba525487f8f1500be0254859829d21da0a0c035821d26fe44c411181671e2612dc281823920da395c0109055018200e4006881b12ee538c41c88370b12210c910938107860f040ac912502860384071845b058210b211cc08521ba023489d8f1500c2017c04a90b3053a43b435e949521fe0a0cbbe9055224a00e4280409580c2023489d937f010a4374a4a809103120752042c061011a44ec34b805f010a391c88c4085807a0184046913b26fe44c40488503010a09fc14490ed21fe4a4c153906d1c96221c7ee408580c2023489d937f2262140c03684d9007a02142c78816810b02148768061011a44ec9bf91310a0600f4048808b252641b47258fdc810b449401e8061011a44ec9bf91311f161af4859850120da0214843408d811a43b411c9119032613c40488061099e449404a90dd04f20a5c04390ff20da392c74192db2c51025604690ed04724464357828d007a1404836808704f102360c984cf05320184046829f21b90236892808d106e488472e8307107a24f441c928905320a1c358819309e2024401e80951dba01e416d875f0ece453c8a084b10a7e054c1ae408d832613c4048808d21ba0f8489280791c95023614c808d00c10a7e1558e7085330a1c0c984f100c243fc49c90dd04460a7c14c905505ee568c8a58681138e42cc72b84f10122392c050429f8d62064c2788061106e20f4910893d0b9a4ffc859914b02b6568c8ff83b0853301ac27886d48473023c11c4297853239c213cc06100be3c5413c828f051a43fc54990dc84f308e488c86af044a064c27880611e2a0a7c8a386cd06424c7414b90dd007a4494280906d07a204ec0a190551cae084c13c930e87a300f4aee429f84724464036912522ea1ad433f904d20a908e6112819309e2018478a91250472451c355876507a24374146803d1dba24f441e8f3f20da0c7ca3d829f21fe3b6400690b31cae415211cc23904cf09ec98e42398472169487f42398326449411284f100c23c541e8832121ba49c4342803d077e53748a5823922821d9c9cb86e320aa24dc49e9289107a08ec76c83792166056ca5a42398d42281c29d854b0f15064e030805f292e452c133864904723fbca5090dd007a1d0494489372a6e45040c986e3081b1d9c892423989c20184206826700be54dc8a086a5047241c482a46a580c2017ca9b9141081a099c94489371d3219568609146881b018420694a121ba43b43248267292e452c32a8fef007a1d040de8883216648842e6465580c2071c206d131081a192436b8061292e43b48a582670d02271c859865503723fba32ac3ff197a0244a5082bc8c93018487f864921ba0236155808c8c9343fc3248655053e43b232ad0ff0c920adc32a806100be54dc35291408cab192415b86548c9319247f7819304ce32f2352cfef00d61ac401e826700c2525c8a58681224a01e43b38e4b262919260e2806084cf018413d826721fe023486e828d04a707147f7408d8d4a39c2030c08d2276018487f86db04a6099e14584e084a7099c88c86db0c9242cc03b86dd00c243fc046913b2132094c8a58f6b26823fbc87690c1228e45d489242538db6099c88c806121fe094c046913b21324d747f794a10a0a39ecb1a90dc8db7099c88c806121fe094c046913b213213c42948fef051e01b436d46498c921b76046913b0d0a1382324c2672232018487f8253011a44ec84c8f6b03823fba133c2530a36099c270d4a121b9099e129851b04ce018487f808d227642640238685256a0a2c944893709c23fbc9ae914b0dba1924859934121da537436982a12ed119268c086cb12c5138603090ff011a44ec27090ed117a) (q (ReplayFast.packedGroup 6 0x43fc0e2909900a24464357800d221a236446d92c1126901ce028911900ba43b402980392276003488690c120e224bc8a3905520da44943b2807280a301748768fa30b0e1b4ca3e8081044a0034886803922761a0c150907128464f2ca3d906d077e57f4042913100a2426446c88e5104e030402990dd256a43fca0590b300de4f12060c081044a00d40d583732b09014602881b9006a057c2dc4085a0e20a84a3d95fd063a4f2c1df86d3284641b47d185870102089401c913b038e16a484c90b302aa01bc0e590ff127e0dcc0cb803510ca014c94492b521b9017601c913b001a4434358805d21ba021414290ff056239dc8a59141224a072c7549130813b072c8984085810a450402e80959cee4372042c05d21ba00e489d86b1001a443434180850dbe24dc9348ec920aa025488c82ad02a20e9a04ac00d221a00e489d86b10d0645cc042c039081a44ea02ec03922760a04042893700b90186934864a80bb00349cf910c80af0034886803922760a049d1403980ae3fbc0309099038a018484c80c121ba017402b8fef007243b487f81592262025429291191c86414204ac0c121ba00e487690ff04fa018484c805d013a015c7f781b90129056606090dd007243b487f827d00ae3fbc02e809d0a5a070404acca72165018601c90ed0182437402e809d00ae3fbc006910d00c243fc13e882328aa220c89892c10a5a025403c4061807243b406090dd00ba015c7f7800d221a018489884cd11b64b040ac852500f1056604e8f3a8183015c7f780c12262072c0ac41938b96451a0acc0571fde030489881c1216614b402e803921da43fc1fc83c51b5903e60e39130818303e4060909881f3015c7f7809d28c6446402e803921da003488690bd25ed030601c90ed00ae3fbc04e946322321af402e800d221a52c48a58577288a414202ec09d001a443402e91310a0e449204ec05705763fba02ec4f100ba437434c809d28c2446204ec00d208d017603090ff09e20034886805d012b0034886804b007243b413e80571fde1b149a481c726a242cc84c914b02aa15f49f9406180ae146202ed0452231015e006910d2092015c87f803921da0034886805d00c2025484c809d21ba1a6415988ec813b01ac348827f01f10256030805d00ae43fc01c90ed292a437404a82b90d2a23b204ac27f001a4434035809c80c30034886803921da017402b90ff00d60254a4a90dd04fe018404ecfdf2295018601c90ed00ae43fc04a949521ba451c03091410e02003488686890d6e087425a809d0f0a249c46d896d224902761d58d76812b00e4876805d001a443403091410d124264a5f806b01f209fc86e977d20aa00fc472883f10cd018602b90ff007243b4035800d221a00fc030827b04fe4374a4a877d2f8e0be484c83a92296213c472883f013604ec20d836080c3017402b90ff007243b4035800d221a018486e9495213203e4346914b07525f1a030d147224a00e4876806b001a44343be805721fe0ae435b803f0ac64bac82a906d05fe0534030963b06b5017602b90ff007243b4006910d2262017486e82b9224a02548a3809d2906237488c409d807243b435b827f001a4434348803f043a12d434986952282452c4b6870111b6239449388270f2e08ea04ad13100ae43fc01c90ed00ba437489282b9001a44343bc86fb12da148483988da80bb015c87f91310d320acca41911900ae43fca4a909905661a6401c90ed00d60034886977d20aa44940a188ed228e4bdc8bb88e90ebe1d8c93486f52282213c33491fb2295015e01c90ed00d60034886803f0506015c9a2803921da0a0c035800d221a00fc9f5803921da0a0c006910d007e0174859892309950176006910d012a446402e90dd269244c482e914b013a2da484c409d855e52c204ac03921da0a0c035800d221a00fc04a88f1107e027a04ac0390469017602b805d10720216934806080f34bdc88c4061801a4974886405d807243b4035800d221a015c14194aa80af0034824910c80730a8c01c9099001a443402b8fef224a142c030805d21fe20ec86e804925265df4836905500ce030c04d883924d2210c26580e10c9a1322030d2931c95017602b8fef054e42cc034800d221a142c01c90990092026c41c9269109e452c02e905528d625b486e405d801a443493790dd07521e8a02bc00d221a00e484c80491e2a0ad404090dd2bc60c1c02b9055252641b40619125027e43048a3805d01c60b8c8a08ec109e21494174911880bb1a444238845128e237cbe2926f228213c47604057a52641b4892805700ba4464292907080bb42cc037800d221a3c5415a90dd0d221b1cb3783bf0072426426c84f300c244c40e5805c80c3163c9e2405d8072426436381d100ba14b49a8914a80af00348868f15056a437434886c72cde00e484c94df223213cc0e0913100ae077a02ec00d221a13cc427805791b64b049d58654807300e42c380571fde071ca1a91310372163a02bd125001a443478a8091007e142c02b90b300d2017486e840b2962021c8a58e4b0d1a026c447883880bb015c859800d221a449428580910d8e3c5478b805d21fe4a4c8368e4b00c209cc1ef83dd1242450403c9147229e4d849eb90b680bb0034886850b012a3b6202bd1250d8e089478a815b054e022cb3690ff08160c1c02e90dd010a) (ReplayFast.packedGroup 6 0x3e444dd406180c2019c405806700d6018403c832f00ee28544fb88130c3a025630285d50c8101de03b806700c2020203cc07700ce018403c808182fa204a03cc7d300ee01ac03089a90cda199433b8229137e294c03c8aad036a27ac0f184970ea229fc4c38aa680f301844d48a5300d619cc33686650cee020403c89eb11c2044403f82fd05f6499a03cc7d30452078c03c8b56810b4ba42fa408180ce19cc33686650cee244c24b88e1269901e617882fd24cd019e03389a880ef47fc035c06b01021994339872d228501ae0358a4680e725fc4c288b511ae5552035c06b00c20d7433286730e5a007c11380270cee00b438c880b242e1f4c65f87a1112e44fa035c06106ba26a4035817d00e501ae0358073946652044df406b93aa520451f856113f60302030c9a900c212bc033d7bf2e8a158489340618ce619b4332807700f2021404a87cd24961d7400380610e5a0d6c03389e314125b2c4ef40678bda179c94f8225003e088c01685470212255c2a891630a3e14740dd82bc80c301dc04a86730cda02143e6875d068601845158a0f0e6e0862030c08500ee025492585ed00f21f341a18067000e179c339866d0eba08940358e7f00c201cc04e87630bda179c2a8854120ea3e72039c22504460bfc2a1855120ea147c3a1406b896201aa033c9e31412277403384b100e5025603c81e31405021603c86730cca0cc4396808503c6276c78340858cca19cc198872d00f201dc112924b010a025404e8719018349d44ef409d9e4a3d3413e8f64812b0cdc93a89dc810b199433983310e5a0cdc25880731f7a1c6450640798cca19cc03c83310e5a01dc042924b01023c1a042c6650ce60cc43968f0901031c645234079840201dc4d486730cda199433b88e100f2044403fce871d12492a03cc225044e088c20a84b100f229742fd85610c2218dcbdc891d123e28b490788550686283c77b80910296034418287112c2a47fc4dc4079882a19cc33688050eba4d3203bc6770cca19cc244866d090e238424586f7095626a403b83430e5a01e450489e313be1cdc38c91f280f301e4a3f8a2c80f3044484590890e6e1c6452640778cee199433984890cda121c470848b090a1bdc25589a900ee01e411289e913ba3e844f1407994ca044439b908a80ef08945508a0914d628ac088825920f901ce3368665044a3d5c74782810dea3eda035c22503c6492c2f68f571d1e4a7c13f81bf1cc1019e339866d044a088c3f0875d0e6e01849258f671e9e09f479840619d463da413e8f5080bb11a40c089572ae100c62a0862903c600c433b87d314421d249d683150ae5015e388854680a317ec77c4049aa623e0a01fc3eb07ce112201cc15500de205200dc06f01862072006c03922760034886801b0a12449200dc00d221a00e489d80491fde00fc03b805d21fe00e4006804900a214cc892910d1fde00fc00d913b1e7e245483690b300c201ac87686d3063e59b402b8e59228d018600680491fde443401f801b013d017601c800d009244347f7803f2276018401c800d00ba443400d90b922750166759929e80af019c827404980360034886803922761a0c02b9141224a1d9c02c86df14764b9449b804900964154934909921ba0bdc26395a3229615dc07c4059807244ec35886ab0caa43b202bce7721ba01648a390c121da015c01c913b0d620034886804b00360144039914b117644c4291807880e71dd4006910d00361a6c92b82db10c10166006910d1cee4374025801b007244ec34186ab28e600e44a1913a803701648a0801b00e63fba00dc07f21da09ec01c913b1e2a3c5c147828d21fe006c86e407380a200e489d800d0102437414580728103016473b914080ff00e489d8287050202547f7405980a2003401c913b00b243b414382851fde01ce03990fe80b301440068039227601fc02c90dd051a3fbc039c1cb207d0166028807f04f60034886803922761a0c78a8073263a451c35587611526016482a90bb1d9101fe01c913b21fe137c4be407384f600e489d800d221a3c5478b80230032021c040808f20da3fbc88c828f21fe3efc03982f705de41546d481931d9101ce7df824d04a20e6432e865f121609cc16c896080a301447f7807300fe449200dc69f05f255bc127801b00320e8c1cc82771216199c16c896104e101fe01c913b051a437414390ed04f601fc3b28767228e450413380192add01fe03f9119007244ec006910d007e397c49b9269257101fe01c913b051e43fc02e828d21ba0a1c876827b001a44343418f151e2e023c9c282670602451c351905480e70034886803922761a0c039807f2232021438286e0810b003488680511fde00fc01c913b00c3018449b407f801a44340288fef007239bc89d407380a23fbc01c913b001a443403f80731cde446203fc00d221a01447f7803f007244ec03bc061107101ce89290ff001a44340288fef007e00e489d86831e7e245483690b30a9e451c35587650dc237bc49b905524d201cc89894bf2732426487682251cad01ce0288fef007244ec006910d0b523e8c48490ec80bb00e403f913a80a301440398cbc80a301cc01c913b00a24464357805d21da0a6c15290dd21fe01dca1c903880ef42cc03b8039227600348b0910c80e700e489d807321ba0a2c87f809d007244ec03990dd0516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c2ad913d05763fc40ac83e1029a20e471d905682b3088c86f803d0cca19cc39691430d16449c11290ef1e3a3c6c837807102b21fd4925846d06f252da0c9cab107ca29820acc763061a2982030c03100ee012403c80611429020607e86090c52049c7294061944a007c33986650646283c199806080ef00c40248079003e19cc332834f06922894030ca0d0e5a51fa018c04900f2007c01880771cca0ccc1a28a15141e11cc040871102b201844054159942a26dc3018ef8810303fc113822302fa0c1423387c680ef00c40248079003e19cc332872d02fa020419c812900ee3a6c50a4081806201e4040815915610206018801f0cca19cc03c872d02fa02020acc031003e199433980790e5a05f44ea8a330e320564b0a417d81fa59020acc98511ae00c40ac8a33255228b20acc6650ce601e4396803108ba0564933881282b3261446b89811152034417595570852128c5294031809201e400f86730cca0cf41a78349095e12acaac8a25141a283c3968031136e1c6422e82c10a8e5854068932c809301e400f86730cca05640c9815100920d2425784ab0e5a00c42a3404980f205640c9880b003e053c13d87890fa601dc0be804906b105f600f84ab02f9064e03c822504462a1c4f8417d9cca0d620afcfff232e45ac13f901482b309ec03c822504462a1486f913d050243ba084c9fd15d903e613e91a480ff46fc8cb828122d501e603c810900fe007c33280fd0c12151c2a1877501f216f42aa407980f201fc00f8355069a0d04b578159145a294c4f189b914d611740be8ba30c2e2974bd68a5882b30564084801f044a088c87790df095a0a048a487792279056603f801f0ef61dfc90e8e290f020424112822313e101e600f8eb1021201fc111807902a23b0c397877b0ef23f0486f82812279042600f8353145101fe00f835300fe28a207cc22504461dfc3be80c193ce30d48ad8287231901fe00f814f00f3089411189e10f0227c203bc225044e1254916406b89023c2a033c4810bf63c2a030c7d300930784235924a8063179c2f4924a805f18446e0402da40a482430b80490411009e2b097b8803f1994112867700c200c41a88027096212bc255801f03c2492c66487a7112e09a4514401f80c200c41a5801f005a042401384ab095e12c41a889a915d600bc0f1924b15063bbc734827d1eed00be4d4806100620d2c00f802d0212009c3bd878106a20cfc339866d0cca19dc4708f711f11009e030803106960cfc4d486730cda1994112801f0cee00b403c88e100ee00bc013810900d6019c4de92992c6d019e7338067095226ea035c02f044a277c4f189b300d627a2013c9a900c200c41a5802f00f219dc3328673067e19b4470807706a20894232807f004e0444a0e89e8804f19dc33286730cda2384112801f004e088c3fb89e11eb202fa03fc2250446418482f807f04fa3c3203bc34b06a20cfc50789dd03ba2834160845d022200bc7438e8914261b9c4359485136e119403b924b145612a4a618b0120c501e6030803106a228a44d4806100620d2c24481e3003e00b403c81091ee2019a03cc48903c608942329605249617b45418ee9253e09fc0df8e3480d7037412c904080bb17eca85917a80632ad403c85fb01f20184111845321be00c41a3833523fe275402e8a0f08e652ec71696310f2629fc0b3899480bb0184018834701f2088c86f822521de007c01389e10502449c89e941b27e2446c46e910e806301e422985fb01f201844d4802f00620d5c0ac805d08e2128ca5d8ef9119e2344904920500d5017611190df142628c4116805d14d901ae388822521de114c11180c100d60f341e583c11d7e42d48fb9101037e27845158e9713b9030601782250446283420289e124e61d3488081cb149a03048994159805e007c01689d50212415c7c689bd01ba277c23892bd146d00c64d4802f01f2088c03c90df044a43bc030875f003e00b401889d50212415c4de84711c5a29fc0ac83ff052500c6030833b135200bc07c822300f2437c11290ef1e3a3c6478d84530bf61d7c0188a4702b20ffc0af8a4f14da11cc16092a907824b120afc01f044e009c1148223005a11a454a83b508de5e420acc27b22020adc15c8ff111ce44f2018c061067609ec4d4802f01f2088c03c90df044a43bc2fd875f02b2440401882b7057228b45188ff1227a098401e86852bb5056620083892f6e2942018c0f9044601e486f8061067626a401784530bf61294468920f1d1a5cf43c983830e220b8c99a806b20ae07d478880311cb501e603c8af081f301e4578806100f226a44068ab501f200bc0218f4b11a2483c44b8e8c81f301843bd86730cda199400f8677066a189c50e88e10aad0306332801f22c6135c18a80c1158e01743cd8a7881833dd42e18a8c80f301e4aca8e8480f3225c0308ab502fa181ca8a845300f2199433b87a1135219cc3368a7f14062b8c7cc8a9b005e0cd44708a65013b04448354079956a05f4a83861f0cca19dc3d080610ce619b4112801f004e088c30393030baa174427784d70c861e043bd807903f610bc10a929f10a23d040e0833b0e8607cc50b8897235646f428491b680f3089411181bd0392071c94f912b0e8611bc0f98a1514363ed41f9407783c211943e6406180c22be2035cf1921be53dc8a140679cd2) (q (ReplayFast.packedGroup 6 0xd244d044b78d2e09fa23ec01503b612e425d83f30bfa18442f088d71fcd003e1f98611001e00542fe81db097612e422f85e1118a0c0443a8983123a48a491f8ad8886f003c58143e79f0a2812007c00f07e6183c00a85fd097612e4ae781db22f221e44c584df1f0a28141e0d5772d8e1cc2007c3e708fa28141f984bb09720054ae7898b1d7e17f40ed860f22f2114421b800f10d20f0223ec3f30c1e00542fe84bb0972573c0ed917910f2262c4f69577086e1cc43978aab021650b21f3c3e7253a0f9c1f9860f002a17f425d84b92b9e247431b81db22f2262c23e899d0aba2a94b2a8a550902132c25b447d87e6005425d84b92b9e234423e43e78a020fcc00a84bb0972573c46883e708fb1144aa543e787e6183c00a85fd097612e4ae7891d0c6e076c4c58a89133a11f41f3855d1556132c552450187e6183c00a84bb0972573c4c58629024e3ac423787eb0e5e155a00fc74f003d12d6b508acc80af034402b42018f8a3cca00ac201002a2bca250c8132e890f8631384b4802b00544eb43d1919e5b3a081c0f1020600d2064c7191fb500561f080c916061404569400f802a003c25d84b903ba11d446383d1119e065c1e484a08a0317ec25d84b909be3f249e88a0515020774308953481930f8406484df95ca13362e18ad2886f12ec25c81dd29f6120c21b44b79556170c55440c987c2170456985c9099a3e140d295c52b9611bc06484b709c617ec53a8aa515161e6c20082fa896f183c25d84b7097216ec3d587e913163bd47a340c9842206940c0957107e2073c064829b158113369e884df0c1e17ec25d84b9118e1332270c18107e255c401981a9014a073a26fc1dd140913364bc917b15010f0625d84b903ba230c1e044cb8fd61cbc18a42b3825a0aca206c8cd211d0f864eb8ad3081a0f82264ca81081a2b4a25ac7fb0ffe1d2440944ad833a069c019446d91ae5b3a21fc489044d083e2498131041d10362ff840c82430484ae1440b8bf618d21f9caf304035efc4b98ae507e6275c20586130402201c56981db0c0211b4180897913162bec9b5923d14ce0cc4524440b887e08021f9c201100a07a430382771a86059c58184ad0402102c56985ff1f3612d425d84b9158228142e281dd07e512b64b98ae488db12ec25c8613118d10fe4028b02881725cc3098617139609dc4fc43a39c5638e2100c201156d0dce8c1854f157d011630292732d5e0b1c659804524d5080630283731606187432083731606080425d84b90746275c0ed86030ba22b9441a8a050c2a102a1d1c2010b8212ec1d14373840212ec98585c106e60e8e7e3978d02ce11a454086a915a50dce98585c1096a12ec25b84b913ae076c2e88ad315ca180430988c9120220b42c0857f0b3616640b381710f2606243d587b515022a741b68413280908061b9861f0c0a190c4b9930b040220045818ae50b820e8c569443d80b648921d1c3a30bfe10341f089d6886f0f44216c5931f05102e4638e3887ef3ebc9a6420193560dcc30f81e315f63e6c25b820115822c0c2af860526161f4c9ba85f522224d2c974420186e608041fb930a86e728144d58373071a2c0a1b9c60508ea10b41b98615081510b690488cf085a4aa4533442d9f3619d489489d686e71c3c105837314cd105646b8678881b12d425d917b0f364b5a205d51515c90f963f083bf07c90fee3e5800c87ef1f842e88a050c3e489c3e5800d15ca1ed454e43f3a8da16021f5c17904990f9e25d84b90c2653ec7ba43e58f961ed400643e1a7a22a021efc36d08264c7a1d1c60303b612ec25c861307450f7630293dc87a3077425d84b90bc2220410443cd88a652ec251857b11a23af44eb43c38b2645921e0c4750cb219444c5887911a23e0c10493c32bbd0ec618a87ef267d0eae3e285ba875302e40a943a38bc2235c5d1439989c63d0a1c6cba31c56233a1b9c10b0eb64d32191c6272b55051623b82c1089e0512186d1bf206e0a0c8d2430388f25582180c4b90976230a17fc45f06050bee22994ed2c110bc687a83c9215d0bae044929a85d35c3c6cd40a384fa028a171c6811ed50b66307861118e50ad631b860f0c22321a159c6290c120864159843f086e4a7c01081fa8567078448385f4856311947794243a40a48243a6824318ce1cc485f8f83021606243d597030aaa50b4a3e925128750abe2278a70855b2dac6c042ab86ca53f2154c439249d0a9e0a79470854b235446688cf240a11dc30785fb15ae0142150c61b0aa10a7e2b095be853b0e34978823a803f007c52b429b803e39ca14cc01f1bf50a5e00f870884ff007c7504279803e3c0213bc01f1e5500ce00f80328177007c05d4273803e2462010c01f004109a600f83fa84cf007c3904261803e4362129c01f1a95094600f8d0a849f007c44641ad803e06b2126c01f193d08e600f881e846b007c57e4229803e2bd2113c01f15a9089600f8a5a8447007c55c4219803e29a2098c01f0261085600f864e8367007c0d94203803e1c920fac01f138907ce00f89ac83bf007c33d4035803e00d20dcc5e3253d064e291941682b3181c9ef4109889a29c203cc481243101de0218e9680c3126454a404988d25e32018c43d0bde1ff200fc0312f7e007c03b804900f204ec3398665044a088c030834506721cb40be90ef21be449c8a181090326) (ReplayFast.packedGroup 6 0xf5e1eb858f23fe1b1c600452188ee15f21ebc453092e18ac9ba92270b120144251871111a221b436e8c011d2a034411396b309a21512158cdd916ea114c1eb85cb09462344907852108a6172c25188d110da47fc1588e951f1a31e21ebc3d706b91626239858887af37645ba85fb0daa1ab42c788cf11a2234c31488b710da483c41792271d1a5cf469a91ff0d023a549d285cd01a603641e68db707ae3572356cdd916ea1b7c6008d5b1c2a11cc35646df892e1b7611386db88d65d6236acdd916ea17ec36a862903720d7c9138681083a08f469a82928dab119c0f1849726ea460c0cd88131d3a4abc1af86c90432107411e8319030612fa017c4531ab600bc63c46d3980217ec4398d188d8f114c70c860f2f5a3802333c667277114862908d59005e31da290cecd0a4230a2356c453209658c425188d5119a423c2bd8e008b9b364c4c38dfe87af1a1c2b083cd0e262ba46cb8385080205a43cb85cd04be0f5a2e6c5cd0e6a1ab43b646b7a47a1ad699589308d5f581420f835a8a97040c930453fa4a645ea1bec0ef0bca093411c8164849309241be8dd88a3b36543cd8e0086fb0cfc1be45199006565a1bece1106620df45ba92750a32184463b8c2929022e3228cc53f0a390df65ba854b066249d40f0830716ea18249e88d4302f21abc16b837d0a311abe3e993ed0c4e55b42fa464f913e193a355c6410c9d14765ff802717550df62fd8637123a483c1be8ecd15ba14ec70b437d9a1a45ec6754327892a427a124c2491bb20c9c7088b750696356c1be8c790a3a34621becc0127a231e46ca8e011dfa21dc8bd43279c222dd41a586ab06fa356c20b841b08be076c35a848903c61f4c40191831f1e3a74957878f064e529a1becd5b16ea1aac1a585fb09125a843579581220238642408d19058203741be8d948d5f07a424481e316ea12bc3bf86af0d6e068c91395c71482554c10946b788be076c35ace190902346416095c910d623046da83651b291abe22f81db1c32120468c82c12b920e84435879311820d8c94082268d570d2c3558c010836107c23296a10c124984bb190011a8600340bc81bb039207140818c63010e02242588a3d216a44cc7f889e12236140c48b46abad42300430493d124c25814b9f8d4301e20d443c081790472040c631807d010e0754b4b85c1199e32844158cc08a3b1a8c77e44b98c525cfc30482b322a612e472942499bb20924708851d16e90f8e25883e314791a9638786a3a71a5722341c28f20150ac63418bfe849338445ba85fb0492202478e82b10d0214fc24482270c524a7c23181050966415c0df96d88d1b3bdc346969684932dd4124854b224d09263e982b10912089cb358b75096212bc124835b0a7e2edc5ff8bd717560b04013847908ba3b342ef897911820d8c1b280c5179109263e982b10912089cb3596490c560d0c60086a30ac215746658df101660922351d183044e042c315869f0d463334124cef72d2e092463a46a388be0244029814910a627bc6ca469f820a094cb4082450d370ecca3c872b269d1a065ff868118050bd617782f508911a4630888331df9147628e8c788d1b1a6463a468983020742341cbb7036a2e32340cbfd00d62eda33fc17f02025f2233dc73d129e194233cc4cf0a8119de23b84711b6d19d63ea928e8ce711dc23a8c7a8cdb11d463c4667928a194226fc4df09ad00e671b92a8801f003c01c401b801e006a332c00f1c79097e007825e8cb7003c6ab4017801e005a32cc00f1049195600788148027003c0094651801e23ca327c00f11ed1936007939c8c97003c47a4649801e249a320c00f104117a600788188b9b003c3db45cb88ea11cc61945afa4ce54dc93545a5800e4fa22d1c45d2475166e907973d0b364b0a24ec45308e6127446896db0e320b047d5859b8bb639f22c7d2a9174635722c4c4711a591606b2e80508afb11cc6ae413182625bea2b1c3652a2d152e2b08e148a7f3464a408e1486331bac18c4099a77202643ce453b801e117424185fb0c6e25ac48d891d240a483c7c195a70fba1e1c35986870e2a24a2296c453005d14967c6866a8a47034472745218c2206d40138cde8a3b38540da8d5a8a3330a40138c768a2b55fc138808b18c5141eb7d80348a0348f49198f6e83733f449189571030217940778239037210e40b2824c89bf00742b944cdaee2260a264c47724064daa25dc6051d6912e60788238854b0a9495444b588e64a9223ec45f14e110de0378113082321b4007845f0c064e940f78155008251d21e7c48303ba482490283cf118110361b684111ef10fce00786170906113425188cf240a1fac3f486b32096014415287970f324f92061c00f08ae128c468886d0c0652ec77c8e95274a1c0406197110cb50f361528ba286035a04a829236802b22dc455847104b2593a007c40d0602003c00a83f30bfa07a455b843715a64af45338473079910de1f984df081b11f457d8015001e2adc228843706020fccb7f8a6708e620d425189ab081a235223ec301086e125c1f9909f09910f9e24887c507c1003e00a83f30bfa076c25d84b9001e45e430683011f0a2b92007c00f07ce2b9426683f286032814007c00f07e6184400a85fd03b612ec25c845f0bc223141808875130624749148637247e11f455484b507e6005491e85611472))) (q (ReplayFast.packedGroup 6 0x15bc88d81af062a3d6404f832506bd06be96487a323fe45343a5805f2266067c31085b70ade17ec0d78187040e073c84d81d100fa02a42bd86e108424aac70741af8bca04143db854282135e142e48d8f0212383a02fd2c90f46067c8ff84e309d613b402f914d035e06ec103c1870dc607440e782b728e106ee89984e3000e13b431087c3052a14f4893910f0aba158454f41afa29a44cc3db910f0aee06bc33086f3227a14346f541af820a1c242a2405f89c613b496491ff257a017c22381af0f5606ec3dd84d50aba449a0ddc4ed00be111c0d7862109d64b240dd854f255e489c3e441bba3063b3c3e4405fa57a078c271800709d6067c964862123fe04140dd87ab0b5a081c33087850f761efc379927100be39d426a855d23be1c148e6405f806e1e8c2a294a100aa017c06084d50aba477c8f390a521a247ac2e4868b053913562fd871f09aa34dc75389932f0a08fe46b928a840f04142758709047e081a2dcc5e50e121eba14ad057052a41bcba9912702861f3c7f844d58e3e183c69b87e8888f08643714207a57a081c958423f8e1204142a785451e5e13540ef4207885e10ec182823f06bd06ee08286210e5616e42b687090a8d067e8ff92c90bf6161c0c481ab033e06a40d291330f4645343d287cd2236081c2be86e301e604bc82b81bb013e0d7a103c7a3229a44cc08290570f8e06ee0c487a5088e44040df81bb1fe2426c09e81430af6081c63047cd89c656446c247a58aba1e923e3c4d1016614c23e1c1e52da11ede02a805f039d1ebe08285468f4f1544770827e813f13c413d80bd1fe201b426e88f1107e027c9fb8037030e426a3d2c5c91b620bb4638439388020e4a3d0cd8717e605c46f6479d8ac2320a3c7c7a322991b8e37180f300691e363f785548f175284a9b83048f1359e4bcc44b789c60c5457784b70a69198e3318ed68efb247490787248eeb11ac0fd47638c225e1a3b0cc93182e06d466246638c12041c331475d8a5a31c23a8c58918e11d3e20e835e8de31bc405e972887fb46141fe474b9af61e6c6e946ad83561ab2396c06f0cef4814abb867716c51cae2f294668e4b2d448bd8b708e471e8c8a68b710f362d42390cbf50c6a246c9048b272b761cc45b243fd86da0ff2384c72b0e46077a371c6e300691a0e341830c8e0b14348f146ff84aa5a3a37bc5c90c711b8e4c480ce8dc34e3c29b85bf0b821eac75246dd81de15f236ad17b130a235c72246d3889a23e22bec1a90af91b1ebc286ad89c61a02080c0ef02011a062dd87ab25f6042cb2d4677a40a3e0c90491f71d1a5cf48aa87870d0e3cb4009466d88a617ec538466b8ba63b12317cef10c6d17360d495208b975494ac384c08b1f1f140d5840e8b131e6c623457d833e00d2290c19f02f20742126c5d3049910564c48448849b00d414d959a82bb571421c8211034a04b412683eb2b0900ae015815d29590fb65478540804b009427743bdaae6530a119c8a5089a11cc16097192e7504060808034846308c411986aa832f065c180c3bd002d05863c681610ae50ac670b94ff1b6504ae1f6878f2dd9023e48e89250e1a105202cc19b02f20162022c45703dd00be022812b067e0114095808f005e0ac419b8b750602385468c8ccd2c96365228ec66128550c0619b846108360c04068851d0f26297c914451d8c0a14742a09781076a186c1b7451d8e220764b0a83b91306059c41893a486030c043c993632452260c41893a502ce15147d286a12b5d0c0693386050e2258544c18831274a059c1dc8fa50a850ac60228331025700bc02286052a12023c022802f02560f741588e17074631da158cb751c32356c9038c78825700bc302804503c6187c244979b21020f740cd8095000e17d42b997af26d20a82047c02f008a04ac60081e12b2a5394a7c833f2e7e47fc19b80f1266205e401a81670c0a186c98587770446154c2e081c9038e001c37d808f0bea1d0c2b48cc10d523282095c02f008a04ac1ee8c0129f205e4a7295950c0a186ca8687771d16001c9b4950e825709dc6004045805e2dd402282b11bb2114c2be85210c06114c0f1861f0926541c909929f0cee04ac11c94bb10e63be425187930e222344436928501a2147468c83350602202c78e457d9bb200bc02282b1180249d433995950a3a52ec2ff8e008a4319cc12443d788ea0922158d2751bb20ac437288d1225231e2158cf9f1801011601782b11bb20f5c0228e370b1d011677188012a56175402243d79bb20ac401783d718022dd4aca84b90a421474a5d85ff1c0631ac3178d4c87af00bc0ac8c0085ab202cbdf42b1aeba00bc6ec845318020ac42e582488563300422995070b12092671b84a2805f00bc24d8248805f38441248453005e0c1c5ba85fb07ae0ac416b8673254a13ec028904b0946233c904857d18f60b5410593d1027e19ac601457da40a1a1c75f87eb0f0e1acc380873d129a254432688ff043e27d41e787b885630f5c1248b75005e0ac42be83350cda300422984a311a221b42fd88731d2a3e34614457d9db600ba158c3d7049200bc76d866d05610f5e93a802e85ab365c3cd8e0285630144388874b27da189c16a96650c125c0c3e182150a8204d42a884cf09dd00be7088dd916ea0ac40178b750b9a0f5c290857c8b9b2dd41eb862b244e16242bec4b90da5) (q (ReplayFast.packedGroup 6 0x1ca4099805e84cf1b1c6f1412f805a04bc5b142359a7a3bf462d412f834a00b489385611bbd04b622f898b2f522642016c1a5005a04b411a81a500be00b478e8f1b062a138c7ac87590ea604bc19583f10ba60a6c52584cf0a6108d62fd858724ea49cc5fa97990c6a1c8448d891d124a483c46b8b2716fa19dc23a806f016908462339240834b18b40d2880c836717942a041a580be18b40218812805b00b40d285c1025a17ec02f8729234204140998bf50e4218d4085891b285a48143978b272aee2df2099c3f108ce5714108843b24820862082c62126761d242d38550805b06942e0812d0bf6017c2338621020a04cc1b695cb17ea1c8431a810b12360fc42098b2716fa11d4adc802d09da51ec06286e2826704140d285c1025a17ec02f85870b6a04cc5fa87210c6a246c48e8925241e235c5938b7d0e5a02d2099c2110e9e04ca082c62d034a170409685fb020a06cc31081a5046a169c2a94235a5920694096862d2556017c2da83e11d7610e411a83f10c42091c122827f0dc615b427681a90b7d08d62338f6d0f26412a0d9c10b2eed069611a9133034a47fc096805f03661eac1824235846a464a114c62104ce08a42758550846b017c09691ff1f920f7c2dc81a50086017a0d2c62d23fe04b402f8625102244cc0d28b7d2f322c9c35685b8834b08440d283f1046a094cbcc80b3039d1896096805f23fe3f241ef92c90b7344cc2da9799162a2c9c7ac84510c22042cb26820a8b6b11c42398b428a5306fc7f841b3af32138c2bb81b30e3e0ffc0d2821104a60742182d79909c64cec2dd81a50e3d0986987830483672c545be8f211d7d04de36786c30a6904b60d983350c5a47fc0969589036604dc292845100be14a44088f1b24720a4c13084a311aa2334370452983660fbe3168eda852711dc2388c5084c331bc1e68260836704b409b852508a20a4c09b85fd11a221b494288d5119a04b402f862d036603442dc82b5027e050c233880d1e363fc48378621068e4b8c65994710e521514393831509c6151c29482290bca1bac2da8eeb07de12622dcc6230e520d1c29ec749008615442a2939b0f050a4e37c8c36836704b409b805f0a4a30dc239835f047a1074149412d8a7a0cd42dc8137025a572c2288d35094504b6ae5813711a221b48fc81670bfa4a1406885b90a7a189402f84670e52151c2a2812d294251e41829505087606941dd88510dfa1caa096cf5909a204b410c8a7b036656122dcc53d00ee017a29ed2750a7a04dc22895cb1a6a4a8cae58d35026e1144251813708a217f42dc86e191a21bdc2b086e08def1144710860f2f591b8643691f9241e18e42bd8e8c8b73382c2b08a711c1d14f63168105a30604b429e810503664dd229ed18326ea04b40d9849710260f8495787c10f7609fc384972e8a1b15847be42bf88e211cc6994137a3fe143409b892511ae246c02f85b90c5a562490485b31db6204478d92390d360afc29e84a48d370c541928f588cf3132c1944133825a04cc23383f104a600d412281050d365a022dcc91b24120cd42d9cbbd1dfa2e4a29ecbdb1e5a2e4a286d1ff026e249446b927525522ef215fcbf3172a15744f941378bf60afc8ff81370a1a158460583150aee1cbc3a685b8826f0afc02f91ff0a7a15842d983151eb204dc39785b9981e2ef4307847712be4aa22d9c497213e302a29ec05f23fe18dc3078f5909c6303cb2283f11f5208642b685b88a1b18dc3088b92857f47fc15f85f917da15741948638857f47fc19486390c6a157430882bf17110ca65f885c917f10afe8ff82bf0aba2fc215fc1e3000e017c23391ff0c5a18dc307850d0652460c24b8bbd021604cc096909f07c211cc95488130f821eec82588cf255e1c243c988ab0e5e323418982bf152914365f98bfb0aba1bda217c7c507f108063118200854f315461d9693170d0a762fe85f917c109865fd852518e5081e0828544830f37546be969317d504266d086e11c1d027e6e28bdf2d2635c202fc05f23fe1ca40848207062a1d243a6862d101a027c2e99132813f1e8c316880d229a3d646599753030e426c271911b0b0e17042bd8af7013e4c3c2a2944d266a363a103c10900be47fc130862d0bf62034893853d0efa5e6477f820684c31ca431087492cc25abc2a884ed25660cd41638cb32ea615140c3878b085e0d1c1538323084216cc0e6410980be1ca431081e30212138c18a87450e8e06942e98fa90b7617942f8867904c104268ff829d00be1e8c19a91ff0c5a1e2440681090e961e94286410982121e143d7882b130e303a3d7d0fb1c1d1e962ae91ea8f0b43ec6d041098bf604246c28785130e37aa3c4d6b700bd1e162268bbd08e61c8e25188d1241e45ec5fc471f8c4217045938b7d0f123ce4340470596e25a4c58a46e1ad26303a084c55d021115de3a483148a7b157438f850d08a611dc307853d0aee1a2ebd684a28aef2f1436a8b888a7b2fb42928c608a1b37145ef89871ae1081e1038b7289ab482490284478e62273cabb405f80be4b24391429d962a2dc44c38b50852b2c54b498b50840f2c5c4c38b5283772d3c5b78987162506be5878b67130e2d2a0cfc19f035e13dc7e241afa22a14447f1419fa20644242828fe080bf017c2e9862d1026449c2ae85611bf1017e31091ff0b0e4b240cf805f0b6e) (ReplayFast.packedGroup 6 0x118480d47458902587c46587ad0f6210aa1fec25921910bbe4099222842b0bbc25f41ad847a1f4c2339347059e12441b681e3284e091c1228215035a544c1fe8e808d931b2418c464b85a61b0a215c36b0c950e3e226822d271610ac1c7472d80d6320a393c5e910991c86397921c8e3f44b46d247099eea313a37fc55b0c711bde955820110251bd69078ecc8dc3498c76646cd938218e2363c16d02d2006a361c48d25dd1af62278b808d5b307c1168c2c8d1321b4084468583125d2a340c4812ecd19de1a4851e899b15842668ecc8c4b264426545f1ad42321a2dad6a1181d156618a8c66880b138c20245499d5a30da202c6212b710a5e13d957f09620a5a00ac40500290fae0bf83ea8a7b0eb437f452f88361a22295c5c31e510f962c383e4811b00f4046429388ea0a4a294c6070eed147e00f802e899f147ca17426d891a09b220ac4751ea50f8e22f97ac878b0a2ca6e43ab8bfa18ca1d3c451099101e6085807886ef11cc23a8c36865711cc23b847518710bde2388d30858b17f4228899a84cf262c43c83c084c3120c271862124124814105820902160624965938f0e5e1fb42df420788e65b3a0ddc44f12f506be41a8c5c825f007c1ae405fa42610ec067405384f61a32016c4592671007e0168331005a0d2c361802d08c6014c80182c700be007c8778f8517ea04bc0d784e30ba6099c89e8b7d164e0a1414386810a5244020d7c6fb227a2dec36c8b6c825f47fc097401f805a014c24586230ffa007c3fd87bb0f8256043618f8500be2ccc0d784e30ba63d6438484cf0d0a14ac29741af8df647fc0dd81af0db244f2055c4b10a79014e54c802d0fa6188436180530756172c103917d0bca17cc8c295b080a700b402f86c31f0a2ccc245862108c6014c27185d3058a1a3405582610a6e0bdc35e42618c42313437a86990d2619dc9718260858b12c40164053805a017c3618b330916188437d84b10d1a14dc1e2805329420be417b83a7017e06a42ac85490ded099e3619317062904be5988b2b025e2cd2103c2c70c4251ec8be86cd2cda1bda0e2c7371ef504ce2ad8f5c825f2cbc584812d1ee503e61bb841480ff2c74b498b0680bf00b4198805e80db0c54271826680bf1b0c07c83151eb24614085872f09c600b41a5806d08c63e148ff85d304ce024497180ab2c5a4c3c09781330a5e133c00f9369065601fc17c85470bca017c4ae933e82671dc429540f9805a1b0c09983c501f20d2c1034133805a01b43108f8506961b0c09982c50b6a0712162c02d00da1b0c1a586fb082e0b1c2f841338bf63e141a584630266071480182c6838b17ec37d8625061a1b82099cf850df6105c89e906f1fe20b1c3568a3c81f300b403686210bf6122c3fe872f25561b0c2e58f8506961bec09980f9078a2a5c06040f980da00b4245846301f212ca099c9ff058a1d8409986c70b921db4b5a863881f300b403686210bf6122c3fd87bb0ffa1d5438492ab1f0a0d2c36186fb08360f8c89e906f0f4645343568ff10396071407c8751266a044469446ad850e050436382c48b771ab42dd46fd9f2e3f92254c57d00bd04be20b841b095206fc09742678ba6099a00fc48b003d19d624286748c83043c0868640825f04bc02f406d805a0cc403646f78c461fbc2df43aba8f659640d583aa8dc75dcc20746b18bc61502133c5350a621a5c963406d805a0d2c358806d00fa099c016862d1f0a174c98788090d7b138c31083b10bca13762b687a680db1b0c35884dd0c4200b431684b1095601b4346880889bb18842da406d805a12ac25886b104ce1b0c316806d0ac2335a036d0f3101213c42c38fe509c6444403684dd11e222642c7868521c639b435e946f001a16ac85646b19eb2099a342c4e30c4214d45778c4d276d16d6a3d91850aa1163e8c28fce878b3e1498642c599221a4460a42678d8600b41a584b10c5a1b8c37b930d058a099c40442c5805a0d2c37d85b484cf0d2c37d84b105b643cc88f8fe5051e17ec1628639123a483c133858f058e438c3588a9721a21a1449c8e931d6e0f1417642c5851e0b1237bcf8500591b8e31086c3005a5aac3718621005a0d2c37d85610aba27fc6328d470aa6044454b947b20cd1b8e01686c30c425aac1a584b10df619dca3d853d0bf61b8664c8691183d1b1e75b869119311b0e1a1802c8d5b15b43e44683859e033a33bc6210aa5189618689fe8be32a5c4f889ff224d16e68cf974f237114ae295807d261e151229bcd2b0a6e0a14b3f4537a1aa09f487340f985de0bdc1d394a100a61524067857d0a6d01fe03f80f9050a0a2c8ad430d861a1a0c80a8287232d0a068688281051609f48cc4281a3660a048c840f981f246322dac9ff152e4cda29ed11f21e60a14871432b8bf650a43b088570ac22e7c66c8c1d025a55da182c879241221b4907891b2f3d0a5e8798fe50506438a103c621285a154c98c9369010616f414b8207017d0b1e938957f2a4a56da133c2670452305c8bd8c1284cf324c8bd8c8e845318448108efc834b16a4a0b4133992e1a4460e412f8be21e44224405f8ba63baa016c02d16c604bc19a81a5005a04cc893855d00be44cc2e98dca80bf017c0d2812f058e3c6c01684670b825e1462e82671eb206a4b3981ab261e126439386eb04510b1e3948621068e0b1c29e4133825e)))) (q (q (ReplayFast.packedGroup 6 0x1c049028ebf0f0e1ecc33d437f88aa11fc0ba42dd86ca115446882dd11660e421bdc60307a23aacb8e899685bf0d9423c885885bb233c46888c1241e0b7a00ad6c305cd004600a801106aa02be4048794810345ec3cd81712b49004600a808100223ab46214011810200541aa8d99067a349c1a48ced2ab22f2c91e898111520f641158979069e328c38c801103b60b0422e848b0fa611fcaad88c10e5e0d8c3ca8627015e12bc25885570892053c3858ffa8103005475682dd002a0d3c19e955906920204085837b1836287c6448b9d00ea32521bdc37f1ac1020600a95592e920b742458355069e0d241bd87950c4e12c42ab872f0fde0e3c60d8c89173a116423f82c10e3248f40408979115a230457f87fa871f00541bd955905ba0d241bfcd1d2ede301a1bdc015067a358216ec01506aa386a118d0d12aca392200ac0151bb5020622c87d880eb11fc160871903ba1164301923d1eaa035c0408979130221e445688c111520814993830f0aea0da41b383d900ea1cd411840e1832254a4af8408188b2483c3ef401590320054070808105ba203c1998d271b32367439b91ff1796180c23980ff08a6132477c91490c161c4498c81270aa6517c2de815285bb20d4070408181c249d440c801519da03840408d2708e636640928bca81c3038416e83450f8d0bde23a92a9119e2344904820b086e082216ec015188620646cc8ced04662f2c07e860905ba5cfc094817d0a860ea4a9b42dd802a310c16e88190ec2366216ec0e105ba0ce43e342dd802a349c40c8d99188633b41198bcb0c1203f423a96db2552189c0be85430bb2233c989920913a108ce23a81258c065b6a070c01501c233b48ff8015188611d4229849f11a2483c5e582e92451038600a8c4308ea114c40c8d990e3254bc2ff8d8a819354f4061c6ab02a50056064834523fe1f1c06180c90666005423b847301c1005625288d1241e21b440c80c301920ccc0928345089a005440782331d562b2438890df289a517a119d7430f99005625288d1241e45ec467834506664dd40c4966b2306042c6618d4f002a36ba092cd5f08e63ed470240e1a50659ac6b140c98186206407080c906720494ae38d6a819302040648ce12c8e2eb2064c0c9046611cc954973711a108ce94e8d2e8193346c6af80c9040d0386061881901c2020425288d1241e45ec43688cf0466343c5688c068467113468d8c0503b658549148e95274a0b841c288c1225e0bda070c081094a032468e849d15a22ee2061c81901860d1419c80e082eb0b0438c837f06f60b74a6040e1ab5a113425188d1241e45ec0708d0f02ea3814b9b8d4e82eb1134ad684a311a2483c8bd8d0f02ea12746b04175889a56b425188d11a36357c160817d0e22166a070c44d2b5a128c468974901c21c345d68bb92e663012070d5ad071e1294064c8d1241e45ec70240c3903e36e4061881d06663ed440c8e050f7e31b2061c819103e36e422684a311a2483c8bd81751c3631fc40c881f06b2030c30480fd03d236e422684a311a2483c8bd88cf241204ec0ee89b1025205f42a19313285a08cc104820b1986343c45988a50e3203842cd40c39b72113425188cf240a482446897491362032470e8c7d180a5b7485f8f832aee01bc35980c2819336e40648c2b0a022e3a064c44d09462344907917b0192140468740c981922eb240fc81f066656b440f881b103b1134203881d058718247e140e1858603821c7cd1d0a02301a0bac407198503861c780ed0082003c07040c9889a128c46881dd1362483c8bd88b3114a233c90480c915a2272438c85d9173a166c1c780ed04160b0c020800f02aa216c0ba481f90321f241ac481d973a5c9c251437faace0dfc40e48199b360d4c66988191bb52076b7482e69033101c40c847310373ed47034819868235820b2c43102c91c9e00e8019036d163e2c78727050a0a3c8044727a3460a0c819458fa376404c1439194815f51ec2c78554814f02bc0538034822f51ec3a1407180e21c9c08b481783a2073405c85d68b7f18842be85be902b02b411c481188b60b0410388cf079e180422d88cf11a248244368731217e4a140f6806f01be035c0cb47fd839a02dc08d43c1a41248141e047fb99460d9465546818d02262a3fbc153016e0d623facd631b7a096466a41959c3e1f2c0ca800c8fdb12c43ca4057a716015c17247cd98121f343098bfc8f9f05540b7801a8467185cb8d41eb90da08cc0f547cd981213245dc419782d6065a3e3c49b0f8d1f2631381292df91f1e1ea8d9a81c3210407047bf9c123e546a747619a4e33b46ce844f0ec11eee05c96828b5707342d581d68f6f08b4655411d823a02dc1c581cc8f5f047c1c546c983c6460c24b8e9d255e546c36447a588a610042cd960e8d57048c01a41f59d623d1421d819b034208e40fa953c84b7096c12e86aa804300840ea42d185a240ba31dc41d0c751e4605280348f130db455743d5ae8e334a1c5c17b030600d21b5c1892d15097e22f836502d21e5c1c5879910520f54164825e859f0b3ca9e4221843e0884460401786d6005a3c2cf45024e3d7c3c1d21d2806505a3bed49f13011dde39b876a85d70bac2ab47718c0621ca3b6c47308020d9458281ba828b10041b281448ec3185c264466582aa19923acc7191d9a1d4e99580ec8e8f) (q (ReplayFast.packedGroup 6 0x68c308841b08c214346ad85b908ba17ec76697b91306156c4188d4903da059c1ad462baab2068a2dcc3551ac9068e6a9841b08c2068c28f93d1177a14362e186111c82246c48e92091efe526c1b68d3283472d1c3088ce3004e35949e881a310da247429596a11ab6099c6b342f5a462179c0c081e108361184242836d05ea45b2218c4d304150d6e2e98fa681f701dc07d8c371a7e354c308847506b614345de435b9aa644742e085c30b92356c6a484e106b615dc6b340fb8bf601dc61b86110862298c69f8d6508ea114cb6d896519c647dc10580fb177a1434269886d11a23912286c4530d15134e037866503d910c661b8d3f1aca2d1c2b089f2819f106c23082090416062408581cd0ffa02940568441019e085a176c61124123cb48fb820b132e3b440c582ec86b718441ad8261119d0d6e00f971719c5065e22d957d01ae07b40208196860717e427d42ed8082006a14bc19105d90a064da96c72bcd094e22785f9265d06161bb84a2820b04148994077830a01dc129818500ee34a469f82811f0a5a940664281891256047c2802f083659ac4018281068635949e88bbd2c9218345a385fd2306042c315856110ae02443468c988503460c08593d1177a338c6b287cd168d094e7568d3e83472ef4ae48ce2819b356c3e5800d1ace1ed4699407780ee3ab41ad407780ee2d440668077030a068c36f851f0c1a094c6bd83432cd6460c0858bcf0bfa367c2b0912710ae024414b8ca484a703341a5835a834701dc6d08077019a147c00f96a50f9600343da8d6e819b033403b8b50819b01dc06681a30972460c0858bcf1b3e15844b78cf08373094cadf41a380ee03340c284d2819b01dc1ad8f85019a06e4017850d0346094e2b08d9e837318b440486ae83471834adf8cf0819b0d6c1a8835b091201dc25c8f85005e0334314921302165a9421f855d194a5dd4129830303463bdc25889e0834702440598894819b0d6c066841f034503361ad848900ee18a465280cd04a65dd4bab86fc834703341a8835a819b0d6c2448077194a03341408515244e068c0dc8f230efe2902140c7812eea0a02066c4892cea10c4b3d8515019a51042dc450d974a2f442868bcc86072e945e88b9717820b047ba898f06051a7e23287be89a75a846bd43ab974a009c5e6435b80ee06146bd42b38c52119448882b32d55094e314947b158615420dcc0872b8503360af94e7061901de06684971d6201da062c3b909a6018a03bc0cd018a119c03b841b23061a7c21f4077818a061406680771f925ec45b18ddf0ac200bc30681b917d20eac48e874f0fcd090648e852a818b033424b86c908c2106cb35958123065924401835b087e094c12080b1018a1f8c15e83712dee1e7a364c0cd030a01dc364918302161f62364c62d1f922fa4315849708d2489c364407780ee03323eccb631a061f346ef47bf892e1efa3e6c56112dd1efe3e994e88e8b1334605415d8ab65ee2066c185019a3ab40ae8de28de337642e38dca82bb0474ba187be819b06140668b630de205746f185fd0e891bc65b18de302ba1204378801f0f9a1eac8e1871e8f9b17f4bd88ea68de312040ae86f106ae10743e687ab202e1c7a3e6c60f0fd2262c43695c91a051bc60ae83570f9a170437897848f9b183cae08d0282bb03340ae45e3869620221d2c5c317f1033624495810c5a20243bf843f074a03320aecbe91bc606e40c0944b0bc6489c0ae87bf8f961c7c006415d88d257140ae8439018a0d5a3a2c06b1bbd143638c850c8dff1ed45ad415789020b0422d85fd03b63b4c92d961f12a6246c48e89250e721ed438d88c110da26c43a2815703d919ee2e18d8e891f2f242e18bc688773ac421d8f451d7254f440a418583420612090c71112a501c606b8070823b123c1b695c70826068cb3d8121023919b62e486fe8b03344cb6d8e0a86335d0c70a41ad889e521a0d0c1270c525d0c7a2819b0342154c05d85570752500a038c3110626087403841858b0234a42c08b470b02126c0f1862d0bf6114c0c2849700ee0f844098d65255e1584397875524221c64671801f08ce147c18c860d254e18dc238891d124a34cc90788d7035a3a34252879307fe58720c2c5811ace19b45de8477030919b623b84530bf6183c27d88730cf6338a2c0c66d16a219b423987bf0a3e16043068bcf25520f8c6c747bf897219b424d93390df223444368cf1290a2f3a3d9cd130b923422364c3e110265bc4364470b88e63e02336d3d10cd9061624d81848cdb19b4239870b0a3e007c3b0c60d08a617ec316936725591c2e2398453094617ec58a8b3f2db62dec03b8b7d16e2183c1f1466da7a219b20c2d04b0f2606e489b81848cdb19b428f801f08e617ec306845309f60b6c95680990b86139403b8e0a8cdb11cc22984a311aa23342fd866d005e183429584fb17f247f404c8d2500ee3482336c47308a6128c468886d119e481424d866d0e161cd67078c0f1ec23492336c5fb08e6183c3f5866d0e5e157418a94c48e1701dc1ae467b8132147a2cec7b51eea24142ce4185a5ea061453d46678bfa11dc43945d98bfa114427d409988ee17ec87d85c308a6183425194bb00a2233c902868722ca1fac3d680988aeb2dcc7ba8b58893b17f47e6438f8e02199a17dc60f08e2114c2fd93a12df20bec90d8687119e) (ReplayFast.packedGroup 6 0x22a4418836307b25a340f640338dc218d2010c03100420d5401086c9015600c4b5e93d1003e106c019807904ce21b490793a51d2a5854914816701a21c443c9854507720d447d24079803e18445be870f10f221b439a40338bf611fc3088b150e1e3fd443f83291322132c2da4021806202ac3648079019e11fc1a480f5083600cc2fd802105020d241a784610c5a202437d90032202449c89e82c7017643bc0748513050a32e2140cc0d0e9e0a0207ac34f004218b440486fb224e44f43b2876722925c948a140cf89160d241ef8623069e59dc23f85fb019e008437d80f501760bc670580e98b9237e2067c41b0bf6122c1a483df0c460d3cb3b847f00421bec07a80bb05e2344c245834f0df6106c1a4847f0c2203a431b855b019e32e2178c6fb0b92342465e80cf88621a34291853681770fc430895e70c6a042c48d891d0dbe482443680bb1346033a07ac021083600cc2fd848b06920d3cac083df07e2184419495e70c6a02d4085891b03121b7ca16920901761fbc0a980cf001a393c0e3853705e22e62074c91d10da246c904845b2afa07b4068866480670fc40c0957101d203d4019857d014a073203cc6c9006202ac9e883050bf60ec425f80791c150ec627584dc80f3007c308842516e62cecbcc8737058201e47ac4305803e184436480770bf61374275830507622dbc3528d10876317ec245847f084a5e641d8958089d7007c23f8611020a3bf41058b7b167e042c3578f5916d913762fd8b15084a302a182c47f1fea267c18242038c42154474584eb0406151a25fc47f097e2dc4308870f2412246c31c855d0ac237a225fc6111eb20c54085872f0416482443f891b132218e4abb8b730ac238321d8c01f1eb2137408583b10b82579a055c0310d9201dc05541d1815a1e42055c57b06aa106c230862d01562024801834f2202008416386fb224e320c877913d0ab60a1460a40aba7a2106c24583df2b020d3c2e5834900421bec0558c83185a17cc76684310b8226044c180d1115220c41ec93a50456059c25f81d703a254f4056857c8be73b344c08983115223341ec86390456156c29b8c1481572e445bf8b890ab602aa2bdd3d10af6007c20d84612d7a2c9c6168b930742572406e82c108ba076c3c9886b10e222a4172822b076a0d8c1b688c108f2120462845b3aba257022bdc57b27a21ddc3968b268af7007c9e8857b190a2ca46178b950ac217f4ae4886d123a0ad22bdd3d1003e16cc2bd8b27185a0ca4a408c828af74f442d985c10916007c2bd45b3803e30b459384cd899a320a2bdc4dd0762560226ec7d30bca17cc26e443185821ad476643e388a21844239820707a223441f1920910da10c48fb430588be1844af380b50c6a4994269410588be0c12018c031020a04bc36485b327a200bc1a685fb222611fc308857b0416042cb5784e515c2380468c8811180116ce0188dd8888f0b04ab0417d8c1205f407e9538845315741144031820a04bc364844700624f44385845308fe18440ee85fb008615ec10591f7021604547ac83290b5a099cb8289b1241e07b40f781550cb658222d6ce0f0b9237f2021c47f0c223e02018c62108fe18443e980432d5e1d2499d810b006215442d6870b04164fa4304857b88a6184443c920910da483c467891b040e3a345d8923f1a25111e3648105025e11fc2bd86210c2217ec22386352f0a3d6418a810b0e5e082c43f89912aee378a223c91b241248142238de28af75abc2bb810b0bf65e14af34105825e1b2403b8c7918ba11cc2fd93d107e21c2c0828c2d040e233ca5d92090b662c9c28683290af63d8a2d9d1fd0b651c2e1a6851e8a1b174c286410598ba0414ae8870a820b010c08246bda55a127435e47778bfa17e45c5474f97ee17245f741ad81a206b21b5c97913064824418820906d64e92345c71908ba1dda212c5610d2104be2128e150d9204bc024874f084a376423f86110276114c25188cf11a2482443688a5041647dc0898115180217f47b1928502aa01041f1817710b6217c32a884504360f6407145318bfa11fc30880b52bce18d40378113123a483c3df44258d921d3c09780490a621094605845108fe18443458e0a884b11fc308813b223a1704212845113f6128c2ad88cf2412082c8fb810b03125bd41f18abb0f9b08cc17b44258c220ca423f8f59062a042c397820b10fa482445788cf084914c66ef87cd0b825e141f8850d89c602e47ac85310246047c28647cd8c5a204c364847f0c222fa42fe80b52bce18d4037810b0226247409d8f590f9a156c89347cda41e2a8c3dfd23d08211d3e03b8c7900ee1b24097804918ba320c3a78b930bfa11cc7b194bb0af715ec638474f88e62e4c2fe84510946235446686390ab6319cb6d806d068a30b2036c0b900d91bf65c58c7305b20e9a36fc6212b0513763118f5909c617d4b5c84dc825f04bc01746c981f634a2357c5c9034518ce2e4855d0c651a167d380b902ce1a140ea466582ce033a14bc561052d12b61b68469030255c425687fc8c57114c2fd90308b7318442fd89530c6a246c48e83cf10da0b8474a435b8bfa11d4308891b123a4824436835a8a1b134401a435ba3ee082c8fc87cf2509068e2fd8ecd0ab6542a010c0b908360d6c7ac85d30306047c01040fb81f601dc61b81a30692354c3158bbd19c6))) (q (ReplayFast.packedGroup 6 0x151472785ad00aa58743ad82232e1109a601785c3050e0946b508e0a839f0724017818b0f6507262e18d12811b002c316808d1e3a0cfc735403b823600ec00597b12f0a062e1f880b38166088c7ac40ab807649d462e8c2d1726572443a8985067e02aa08dd3d1023617ec01d8b6308c2106c0c586110c6a24744928b1510da3a5490781dd08be3dfcb0a836306da2cfc17088cb08f62d6a0c5d27502362c9a0a0d5c11725046e9e88140811b106c230836d011a046a0a0c1410c2200ec00581b70316570419f87448317072420d84610c2217ec31a891d03163dfc5d8418b8bf611ecaf3810d016a062c3088635123a483c43681dd060e0d8c19f8bb1148a348422f8e952c2a1c4c41480d90c820b2a0e4c4870836118430885fb0c6a2474907891b03925704ad3879317b60db47c983b504aa02320e4ccfb06da351408d8d250fa602320dbcd032b822fa20a0d3d1007649d462e8c2d1726570426685b30c16146201dd3d1001600ec0a081b708ea07241f884750c2217ec2298b152f320a6c25188cf11a24824436820b250a042c06896ea83931d8401741b7828205ce93a8b26828300ec22981410c2211d429284a3119e4824105810b074a00bc7ac8328828300ec93a85fb2f1e126c5c98c2d056a199c3de83df190d00ee229803b0bf64cbc24d927521f60a0c594403ba23a00ec307849b24ea050401781b70f7a0f7c5ca85b3185d0506229860d007601a62fd932e8077126c93a85fb0d7a18d423b81731239002e9e8814100d200ec005841b07fe0724bc2839b06c1072630885c108a611d48aa8415119e23440c4920910da073c1058167021647e4b7a83288283002c20d83ff24ea0502034d3d100d2184401d800b0826106c1ff85fb0c6a249446b915516aa11ecaf3810b134a0d82034d3d10016106c93a83ff00d2183c0db82832b6506de93a85fb094a23440b9c86d050615ea0a0cb930bfa0ad2034c7770c6a249446b84a504d100ee1bc800b083600bc20983ff24ea0c1c3168283101a1f2c7f8800d007609440db403ba266070c0e490b52136055403485970076446c9e590ef07a61aec135889110ba05cc2fe8140856b2e4c5938c5d0af230b2134cc2520ca2c7a128c2511b4a5a6c6f14251894a233c904949b23ee0f0c6e141b7990e31747828c4e82bf064420a41418c1a050431a891b124a482446b949b0b9636920a0c5fb0c6a249446b85cb18b9002e3168269056a050400581d70302060c0ea826922663fc4880815f05a60a3c18f4141a4ea002c0eb818104d218b415a8ff1036e2ccc0a0825120dd0b4e24681ab0e8e16da15ad707101906de2fd81b705690a1e272978f0b865a6c6d8408d86da5534046838a84d3002c0eb818303aa1254141846104d21d6c9f6825124fe0cb422082d30afa574c9369502850718b41938eda84d30db4aa687d3011a0e2cbb993ec836f24744368286801718b4005828308c2121c25988091cd609a493a83ad036e188c26085d30d1a238c37d831703524cdc0e6890d0a7906de0db818305ae4dfca2d8ef7064257fc49095d30d6241a216bd3372d2e4e441cf83212ba60b5a0dbc1cd036e1c9c8af43ad8c5a002c1418461090e12cc40482690b8249d41d6802f0eb64fb42d585a704a21552141c2690016170493a862d102649cc14143ad8c1a17ec31a891b123a482490784eb293632b2134c36d2a9a1234005862d06c211842598e6b101202341c5826885af242c2f7906884d30db4230951f091a5dccb2f928d2e1619bc33a83210bde09a2005c5c124ea0c9c19f800b05050a1e2dd8c8a850718b44068ff122021ef414381cd03120b5c141828f21de0c7e268913c85af17ec05a848308f632ba143c611030617ec31a892511ae0a1c1478289227a516c86f4287996e5c5c645400b867e002a046c1e70c95002e193862d101a44047f895890f12170493a83070bf6002c0c481ab05ae175c278808d196e0a0c143828921de44f486f831f06424d24afd906f2292446c76a9056811b17ec31a891d10da246c90491f71f0211dc2bd400ba2023fc478d83bf0b820de431681cd216a0fa422583af075a453486f868f007a0a24046823b09e2220c44485d710c622fc2c3800b265e10222e5c5cb094906de99b9697011606dc471801d28c9172e88e87bc87d30db41f486708b772e84ae48b328b6f00bc31684e52f620e942e184770bfa4d9c4398d1285f72e8c17d8f2d119d031e0ee86351236482448e848324b63a9c39890bf13621c0435987ad0b2a19448bc80c7116110ae359920f24521e1c907845f2c2a48a44d888c10d0e1c04215457b972a2ca4ada8c2e87371d3418a431d8c1a0b5c3e4802e851b059c21842879e360a3c143828d220243bc86f831d073513063ab87c10981148e0948f588a0f088c2ab426f863e09bc28344eb8156304226ed62312390e6e18b839a89a3022c94a44bf8116238a0afc30d28b6057a218c45b0bfa07b21d8c6e90dde077a182c5bb0b6d0b1e39a8b7c814f134405385452dbe14ca142c6610cba1f42140c5fb0c6d03d63e986270be9033e6378ecd184d02ee48e920f19063b3461640ab9d9a320a03cc079004200c41aa802e80f300c433b80770d9200c40108c791c2a346405585fb0836118403c8c0081575564017407988b60b0423f81dd247a25e44c089831182) (q (ReplayFast.packedGroup 6 0x11fc01d80790b0e18b4af38ff5016a042c58a8189030248c429781b70326175a01dc379001601e42c3807701f6010cbc78ed3124a235c616820718ba0de400580790b0e01dc021978f1da6247443685fd185a53cc0b3803b0c5a118420d80a9011a0db42428f93069e5dccbc9966d07e902363168379001601e42c3803b00ee010cbc78ed3123a21b42fe8c2d29e6059c054891b240a183438487271f76321c40180ba808700ec2fe8379001601e4306858701f611fc021808d0b82171c2e18acf1bd60f8cbd8841b0d0902360218379001603ec160847f007617f403c85870c5a3b4c05a891b123a24940c48191115621b446b94f3040e059c0548da50826055c6f1849121ee427c12b88132d221cbc188404386f2002c07d80790b0e02340c580431a0502360f48379001601e42c3818b011a247443680fb08fe17f405a8189007618b44d180a8802f1eb400b40a98836205a01dc379001601e4306858700ee02a4bc7803b02e502a62fe8379001601e42c3807701f611fc054836d082602cc09697971da602d448e8925031221b446b94f3040e059c5b184610dc504b63519670816717f40e440a988fe17f42c380a9025a02ccbcb80b503222d6a059c58704da02ca096c587025902ce2fe81e901663fd2136c5fd0b0e3fd4b5082868393161c0c58ff5167d05ce1bc800b00ee30b2096c12d03922d6a096c5fd0b0e18b40c880b503924d9a054c47f0b0e062c7fa80b503222ce201dd5c1164d002e01d804924ea04b42fd826d00760604234800b083a05cc6278471015230b4141978f183200ba054d275007604b4136800b01520ac461640a9883a170405442b188e20a0c2fd8eff0642321a141c46d124909b6096927504da0cf462e426d825a49d4005833718b906de0eb81cd0b824542096c03b036e04b4ad49230836f04b419d800a82ef114c5a084fb1a4502a61f8818108d256f430481ff01e2040c2be80a882e70db4bb9826c825b04b40db812d00160cdc141412d807649d4096817702e6120c16c831f2f620b8491885f70562104c25642b1850e1f2c00696db05610b860b99275001600bc206828685b304b42e0803b030211a41f884e10016107430481ff020606a4054c0a903a5087e6ef802716c505ce2e0803b030216b40b984e482ef170401d818103161ecc0b9c4e10c76002a096c03b025a0c7c0b995f905c105ce30885fb0c6a24749078ecd1bbd04b618f911d1a05046e2e48c6f05b2156c95241198bfa149423a82ed043e0f3a074c5250bfa11d430896cf1ec6233c468920910da47dc105957d00de055406f80d702ee0464425885a807749d40748c2d01d22ec40748d1306f20c1c2fd803b01d205cc08d831508ea184409686110f663494265818a82e705cc190c49b05050c5623a845f0c22077431a95bb016a247443689b106b6134a0b9c0e90076046e59f833d1a0503a693a811b1726046c0749275062a05cc87d8c8682e705cc19e811b24ea317218ac327062905ce08d803b02e50c5693a803b01d2046c18a833d0c5a204c93995d1017717ec05d8634862b116c5928b231d9a1c644c18953119a2ca4769866d0eb62dd418a8b2083fb183c23b86bc823707f41a0811a802f184431a891d1236077405a95e7136223040378016823703a40fe833b02350b86308863505a7249446b971683fb03a42fd86110c6a2474907803b1d9a302c3088635123a483c22e8ecd265e07f45b7833d1ba107f622e86110c6a2474436920f0fba4cbca79957d05c23b3448d81dd06f205ac5bd833d0f9237842418ea724b616e421540e983fa03a401d927506822c9a0fec0e9007649d40fe82d3019e2c8c6398985067a235c8e78c5485a749d401d80e90b922c9cbc7852318cd07f63e48b2681d303a401d8b15039e148c19440e981d207f41a0803b16e107f619080e90c2204141a0803b16fa07f41694321864e03a2169c5c100765e64005841d056b02f40ea40e9807617ec07441418c42099c2a984e31b9903a615a8141063e03a416997b081d30c7c1f88129064211d411985810a1a03a2190c5c12f0a0e646f14141801605042068b7c863f0cf419b800a856b0ad40db979685a708cc70585c31c290ad61ef8141036f0cf414141418c221704bcc8b5b001602f423d841d06d648f45bd403b827605040db813b00760ad419b80aa856b04ec01d833b064204ec01d831f065202f420e85c1036e0c1c3168809066e075416982b48643125484f813b007618b419b8eda863f04ec01d81b70a4a0c7c190813b00760fc431183a10f261f8c3ad8506863f06dc292813b00760c7c190c3372f610c7e2fd95b510d606dc292813b00760cdc16bd785080a378a165c02717ed0ad6308802717ce30344e982fb1b7d09aeb8b83c1119d06de09d927502825e3c6168b93290231c464185c90e9a15620a0c00b066e17ec0a086110c6a249446b80ab2e2e06da0a0d2750282183c13582b505062e5215ac2830b6509ae1418c2e828305046164269a17e006c39841cf874a30020e4c6112b9256fc435856124123854a4d8dbe8317072468c40b3af6200bc29283a481572ec42928d02811b3b4c2958ba8801700ec08d800b2f32062cbcb403ba7a2002c08d80ab007602340e784870836184493a802704d20fc431080b322b20ca41d0839d2b921e4c388886d04ce) (ReplayFast.packedGroup 6 0x195c329873b0621065e1a086c882372ec408d8bf882bf10040af411b8262046c7d8820682370d045de405780e21844090813b0236066c0cb805703fa28d40f68d150f920bdc66e41ed88a211d413284750c22482490291f71d7e1fac2c9872f285a343202bc0710236015c22885fd2e2e234443681ef01a21f243fb405780e2046c090819703fa114423a861103ba04ec1078e0d03da015c6a841ed959611442fe84750c220c1cb8b88cf11a2482443691f7041607b436381ee841f01c4119811a83fb11d40b88f62832f066c005819719d2170c2e48ceb1eb2339a0cbc19b0bfa184400582d30c6e07f40cb8d8d0ab635fc7ac867b1b11065e09d85c90b8611442fe84750c220774b8b81eb119e23441609209115621b48fb820b00de189c2ab872f062208740cb83cb105107f62288611001607f46c88d8d099203a20fec6110336114423a813b0016170c2e481fd03d63d8c26487a11eb2365a0fec5c90b86002c6c18f591b2507ae22885fd08ea1844b8b88cf11a23d8c904886d02d605bc8fb820b03de006c5398f5914ed066e22885fd08ea184416280b50c6a0ffc0c4891d10da507c0f6411b80e2046c0cd8ba90b8617245d58f59174d066e038819b17ee5c5c37a88d08337046c36a800b178e170c2e48bc91eb22f1208dc08d04a2083a038c08d001601c408d96af0562076c2288283190e183c23b819b184e07ac6188057840e0b0446788d11ec6230490288a507021fac390805683d75c0c310978e833711dc30796930b8621ac90287eb0e5e50b463c411b811a5abc14a81fc80e304ec046819b058e113408d82b103b60b6431385570e5e261c6138c31040e0b0423988cf11a23d8c45581eb02da05a403842d986563d8c0b88c6f0dfa30c208dc08d058e11343bb87c905620b646398477023631847ac978e85b30234b4985c30b9221b4468978b08ee19cc7ac8c6885632e2c2e185c905610b1e0058283987e170c2e48c411eb230f20cdc08d0336094c1418ed30c72261c6378c6b0ab63d6463042b197123d645c6419b8eee002c6228c2303361f2436484732db508e619c8ba082430484b578239053a17040468c5d0c2218d448e886d241e0ac416396931ba23b3467f42c78b82184431a891d241e002c6bc8ecd19c90ac65f482398b8208e4128812104725abc04687770b82094c1418ed30c6a18e416382b118590b1e6378c6b0ab6174c63042b1ad2621b446886d3040e0ac4627971f186d0ac618e8c32847317040b984750c22023424e820e82e702340058c4682431704046800b04720a74ad9863512362474902886d030e005c0b995770e5e2fa422b804501a248740908546802f4814904829d0276002c61d8d731786339453795770e6242fc218957d08b61cbc0aa816f003650b41608d75079e005a11cc5c10472094414ac08d0eee094c6438eff05072474436969318e1094e0468b9284a317ec226932e84731704046820f0bfa1144997819b8016066a107c00b178e2e941298b8483fb002c3bb819b83fa31220b9cb872d2631520b2c5610bfa11f2098c00b179d0166b9f8059033604c411c40598926083c94f817900b217ac0b2408d897205cc141808d1f0a374a046c1a1011a05cc1418b71005e2fe4689860d2b820a7c12897b0850749d40b981a116e2344c5fc85fd23fa354a136d6551b6105ce0b99275130e01da0b9c26d1f0a2fa41368f85011a49d403b862d07ce05cc7d884a484db49d403b81a1005e0726778852a825b14ac48e886d00160a52046c08d039217f40968f8524ea01dc22b826d0506183c1588cff1a725724adf848110d6157490284cb1b890ac630785fd08ee199c66e86f9119e5464902855d09963412141c2831ba904b60e4808d034204b4158802f2d4a0b1c1f28cf6858f572443592051eea36c2158ce031a2a183427295c0825b49d403b81c903b602340d08b4516ea04b459d42839a2a47f46aa426d811a06845b841c997f202360d081c9050609b4307808d2d2621ac4369205123a14ac7209275005e3e1415884cb090234fa158cf852f0909b6005826d10da2474295802f1f0a378a141c1c924ea01dc0b8828308ee3d8a141c0772d2621b446884510df2359a136d69316a63d8467941c9ad4a07241368f8517d109b62fc81a1181e183c0e78635123648140178f7517b50726314922724ea01dc0e485df0c1e2ecc5ee876d177d072693a807704da11340d084a311a221b44679205050600bc2fc81c90cf20b1a141c5f90c1a170c0e4426d88e611dc5df41c9889a4ab20c9cf7524021b4a0b9c40117b5055e0548c0e825b5a945b98b590d0215d205dc561097902ce2e187e481531ed45ed408da4ea01da01dcc0f00762f6a021c7f30dd500ee0c8859c802f11fc05a818d2bce044c00b961e80170de400580770076010c9e88b92808702340218379001600ec03c804917f218ac5f4408d80860de400580790b0e03ec2fd808d2f2e14b4bd8408d86f2002c07d80790086183431a8ff5124a2d8c46b8207167d010e01d8379001601e42c3841b008602342e081cf0b8e170c0c08fa71bd5023602183790bf6002c07d847f007601e42c3862d2bce02d40858189032202a40c08bdb0c5a1184801840f1f0e0d3c1aa947b0f1a2022021c3790bf600ec00580790086161c9e881ce80870de420d800b01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec27d96af19de45ec688406980a2004c016808d00d230b430884750bf601c4692863510fe062c31287b280e318442298dc108ea0774105810b0946233c468920f00e2088403f83f322f6345203fc00b19d21b2429589a5005d01c623a861108a617ec27d8dc102ee01c452183f280e311d4308800b19de0c0c6744069802602346168475047e2492028c013005a2cfa009c0710c2211d40289717119e4824105810b11aa23342278dc1002600b400b860903c217ecb6d840b13e601a42ae802f1eb25abc6fc40698b86354c3ad90cd01e90146009807108ea00b4169805100d217ecb6d97990aee2dea034c6111c822dc2028c051005d004e038802d001601a430884752e2e233c904820b021647dc46a88cd223a113c6e0807f0b0e004c067407f805e0f0c272406980d2184439289791306233403f840a819f033c7ac85ac819f423c7208e0d134a355204fcd49048637e203fd79904c22df2034c44f2f2e01a2028c52b16e1004e23a80510e3607742279717119e08848258611004e4824105810f23ee48146e08ebf1c620bec3c3801280e300b400b860903c20234005862d00e203d404f874900fe00bc1f380ab8ada598c101409f8016023401680710c5a0bba038cb27013e17ec038855d18e2162464d904b18d21a6c195409f805e01fe638852b123a483c8bd8c4680e30abc643405788060e42016c01700535e342198fc702f25cfc07e953d01920a6c0be401b80163b343ed80cf0f36311200bc02900360234005801700e2002c5b1874b074202aa00bc0290036005c02b8611025217f4085800b005a01fc3a589871a721f6c23f823680ff18446b986c9020a5a1a038cc3b130e315202bc01b032d0116241847f1a8100a65f4801b8052006c3088071002d00a6022801b011a00a40748b18805301140468029003611442fe800b00fe0612014c057008a006c2fe808d001600a403fc8d110da56d403f8b228053035c04680450036005c085800b02821b4c014812102964fb462787c5063a027a0a5c47706763082090c5fd0241050622885fd163a0374ada96cf0af2129c438842911520b94144833b182504864398b2681af0234022801b01ae2c9a022c01b002e01143088071821611d41059209119e44a2022c01b011a01c4616808d02e604844688044824311440ed886d0e1a47e4b498c3108e60554825409f8da617f404f891d0c6a5e3c10089871895027e38684a480e304a400b401b802e042c129861108ea082c90488cf2e2e2ec200bc01b1a06023400d809f2d5e56cc09085fd002e31740a595b52b8256fc435886d0aba48249028141005e01c46f1414b802e006c5b1409f8036027a090cbe9003705ac00d8525011a005c00581212d5e052c61784770a4a002c6118f6302e2309a0a5c5250bfa21cc2bc86670656312419d84071841048604680d701d3149461640d78a4a17f406e95b510e615e4438886d08e20ffc42a891d19060a7c2b0908f0c1a052c2e0802f012207540d58c4e803705bc0b580170016035c00d8b3703fa2cea00dd6af08a217f4005801b2d5e2d4c23a932f0946233c904920509aa47dc75f86210b262dd206bc01702d605bc06b86270aae1d6c1ae40d78016035c5a08b37167a184422884c908ea17f47b184a302da05a446788d10242529206bc00b01d2006e0c384750c2211442fe81db265e3d8c25180d702da05a446788d12412088443691f70416006c942418788ea3d8c0b88b7281d318442288b53169e132406f80e90b8617240f5416f811a005c593416b801605ac129861108ea05bcb578187175e2e942b0844d094623544668280830f17ec308844f1b82189cb57847509f65bf45dd416f976217ec1298017181e18442278475255a5c5c467920923ee481475f826b0b2600ba0b5c017162905561c2837a81bf18442fe8635038a246c90490bf123a21b42fe845b086255f406f8155024348240ee8483044209a2037c55b13f5015e0468c2c808b081c61b401780ae005c022977b1b9e01bc7ac8dc480df13c4bc24045802e015c0b781970b92170c037800b008a5a4c43696af02823762022c19b1ae1005e02b816f032e184414e8121001618d448e886d241e005c6b98be119fe115c02280d106a632c4bba822d230e1f743888a410ef6155a00bc05702de065c308829d0c6a2474436891b240a07740058be92d263394218845b02d6005c36482c108fe5abc0c395772c3e0f3c21540178016015c0cb8611053a18d448e886d1236023400b87c91af9065e0468c5c82df015c04fc08d02de027c62a8cff0c225ec46e88f5902ba371204fc16f0b92170c0cb809f1bae3d646e4409f8016027c43a89851bb23d6491e8cfc813f027cb49819b9eb235d20cbcbdf1eb22f8a0b7c29d18ba374c3088635123a21b40058be92d2635ea08dd209240a01c621690be80df2fa402bc07100ae046c0378119028b261c6894119801633c2037c11b00de585c0fe816f0682354c06bc11908a217f423a861103ba081cb8288cf1ec607bc9049205044205b40b480d723ee082c3f48593022a0c049d9411983ba051422886d30232233a0b7c1fd2d5e383a037c11b0016363c228875f08ea184409d96170b92170c0cb82070582233c4fd8f630ace4824455816b02de23f447d91f70416218c4a5806f02264ecc2f483cf043a) (q (ReplayFast.packedGroup 6 0x18bc678403b81be005408c8987002a2ec2013c45700d9006e0468c2d002b004c01396a10026006c00a803b004e01c42328acf1c1e17ec02b855d0c1249840788deb03f605e4081829b00ca139c19f8d5302223fd497d85c10d7214d43c0911a804f006c705801b007602346388611004d01c600d808d18e1005600d801500260234638803b00e25a8403ac61117f25724ae0886b10da383c08d8267005d01c6046801b18e200ec30882cb053e382a01dc01516e2006e009801b007601d403884650ba61824b9f926103f603c40bc829b0afa0174081841709d219ac09b96a10c420c12038c0750076006c0098071013e45ec4bc89831062572412984050b69027e2fc8013011a002c04f8bcf2b6a21acb5084051b41027e5c28589074101d601d801500260234005802f00ea07242e185f9188e3fd406740758026027c00a802f001601d204fc015005e04b40e4860d0b865704098403b803617e400a8013001600ec232809f0c2202ac0138d9f0c125cfc93081c903f603c4017816702f209341ff8417055636fa055c01516f602cc00d800b0026005401d80ab0ba61194304973f24c207ec06880f102f21d6401a857d2a422cca059c00b002a2d42055c02f00eb2d4403a80b2813f0234641808d0026005401d800b0bf2006c6238b27013e174c055841f0177148402e40ab983e5a8c3ac409f805e5e3c30680ba80bb5cfc93080f1049900ee00a805d0c2201c401d898700ba18440388027181500ee00581b9007501c6005801516a2261c58a405d802a02340058b2700ba261c5c9405d988a52045c2401b80260234005807100361e8c02e875f18ce36143cd917b229a25e440192091bfa3bf404f405d98ce36146fc84550ac22b9a00dc071002617e42e4855d0036184411480ab0c220174067c33f0d9102ae2ae85f90b9218c448e920f001601747668d9e8037002c038855d0b92004c046801b188e017430785f08037002c009801b011a17246418c4703461774354807582ce23aa038c01516da0054009801b011a002c0388b2716a2575c232872512f24814304973f24c203c4b5081fb16fa059c0bc8f830d5202cc08187ab0ad22dd427685be80e30054aeb808d164e18440d18b7a8037002c03885c9003501c6005801b00e217e42ae86cd04a6184402e813080e30054046800b162a116c5938b5100db17e40b880d680770eac586401580260d5400a401b8156361200ac0132ab2004c00d85c100ea005401d8bf90c22033c03680b90f7601c40d5847b1b61033e705815d1bd501c62fe8611036e07540b381892dc210c201dc0750076006c00985c900e202ae4c38bf080db107c03640158076004c046834f002901d605586110076006c009808d039e261c7058e01159e057438c8deb1eaa033c06883a90f92042c03a8d52819f170427282870236105c435828d1f4d02ae00d808d2f1d00ee00d8013001600ec6c785c91b0a01c61a7806c807700ec00d4051823625e201dc00b0cf63652019c6ad0155006e03880132d42004caac8013069e002c046803b002600cc2fd80150c22033c2fd8c0b00a2068c20b81ab0f762fc200ac45d0bf6320c5c986ad003631c438c817112fe1e6c45a8395002900ce2fd8033188d037eaac801281af184426e863480e3004c1aa807080a311543d48bdb1742014492a87da80e3004caac8070814f5a9c0e64071801618b440480a701ae1e8c09d914d00e21ea206bc5fb0065029e009834f0bf600ec04680d7082e06ac3dd833d014d035e0058b93188e116c60f822d22fe02ae0408c70814f321c6418c371fae319a01dc0132ab2004c1aa85fb011a002c05586110066033c005808d015617ec01980130076105c3088c0b17f230040d18ecd01662fc44bc81670172240c0e68189034e067414c8e25069e0ea426c811f014e00d201dc6110bf600ec067c635130e247437a8e0a807711540ee8c0b00762f6c766847b06ca25e446082c10f922ef2019c6110066367a055cc4718e231e45c9807f82e202ca038c6110bf618d448e886d02125a4c06f8e0a80772fe401d8c0080d3120caf3859325f5015e30880270d2214ea028c455045a015a016c3e71019005e2e18e0a8027004c6818071005a005c30481e1011a01a403f8051002600b40674069811a005c016801300e2035c5b1862300a21f4c30481e101ea15b403487c30ba6138c25b87a701e20a6a034c5fb01d218440348633015503a662d8c550cda314a06bc051002600b4017860d0a5601a45af40ab804e3722034c5fb1eb63742028c071005a005c30481e1011a0144034807f81ea1d24b3080aa80d3014448d8903241201c4009802d002e18240f0802f0c1a01a431380f52d5e1d242a8856902161364105846f06461eacbd8859880a32474907891b241201c4009808d0c5a014476d8ecd046901c603880131a0501c606b800b011a00b400995b300e201fc62e85fb0c6a0b5c3a5897915b5035e046802d002601c403f80cf805e14ac6e9407f96c61d7cad9891b123a48249028de318ba07743878731217e3e0cabb810b021a1cbc35980cf0bf6230c2ca807e819f1c1c39e889f12a901fea16802e80e3023400995b3005a087a034c08d00263172028c013005a2d8a009c013011a01440348c2d0c22046422684751fce233c4689209241e082c085800b08a6) (ReplayFast.packedGroup 6 0x2d1c5a880cd01ee2dec2fd81c908b211fc30881dd26d61cdc3458f5d038a262c4c68991240a3c9c3b5855b0b2616442c6920f1362063c0c680690e2e1c4c3b388c50fb6044c29c88b10f2e104441f88490cb2237c3288003098e1afc184825d105202841c28383009903de01b8b7c81eb359c01bc10d01ea03dc0058037066a01da01bc0f7021a0c9c07b800b001e007c28f80f50d9200dc087811588e618342fd84532f1e4ab2087c10f006e03d429686c8821f003c593803701ee002c007801f2f2e447201bc0f50d9203dc0058037001e007c2fd8b6318ba5ec47fa40f781ea03dcb7f807681ef003c07b80f50d92043c5a8852d188d0436086803707dd043e01b80f51af5043600780f50d9204342398077021e2c9c3ce8013254e147a087c0f50d92043401b8013021e47fc316881305b60d7c11e90df043614b430882f71629043e2968b50821b003c07a8077006e317408685fd01ea1b2401b810f084a377a087c03716c5043601b8be901ea00dc9e88d7a804f170c013410980be004a082d1ff002503f65b880fd0e09040e5f48dd300265a4c28f80fd90da090207dc577102503d607a80f7806e004c3169273066a204a07ac01301ee017c07a800f0026007c01781c905b603ac6a9807b8c1a11642fd8473255213ec46788d111aa3be4a5d92a7255a21b43cc8797074a076c7b181ef044205b40b4838501a6050c09f882905921c744a088a10c92195446384db04c6163403d40f781ea003c009801f005e07246a9875d16e103d601b800f01e7004c00f802f0392374a01bc03701cb0cc400940cd8a3e004a01bc0cd0026017c0668077001e3e140178037177a01fc6a94037819a5a840098077001e59ac21f80372306042c9ba81891f0a00bc30696490686039407985610bf611640e486371236247448f88b7241e21543ed814710da2fe46d881db01a64e9423c825e81e73e14007802f01d707245b840e59b7e335c49980e384b228f2066c01323fe004c066800f003e00bc070c6c90392354a066c0cd01c25a845c981b518150386066800f0026007c017860d0bf6189c23196a10916038464185610c6e0bfc48e871110da483c1688e95274a48a406881670f26038c623841b28f20edc123837104fe077c80387fe81c7072463840e18bf606d400b8ff4819b03340078b14819b003c0668b27001e004c00f800f134e5e5c29840cd801e5a845bd405780ae0aa202fc0cd02f20fac02f80230201033636d8227087211ac0fb837d03f5017e314817f02f20fac10c805e8167055c600409ba66253ac0ff40418dfe2df2018c4030ac500860598de2802b0334286400f80260ccc009834901e6039401080e10276003c5598ddf0a62374c4c385c3006235ea007c02101ca11fc00a861101c202e427885fd0026023409d845109463d8c24e88cf11a2234c0b385c1241221b444e91f704164a140c48115022601040e980e307fe0d144208843001e20e410e821b144e026c14840e581c21b2406fc9871aa500860098349002601bc61b80e118ba11cc06f837900f20084306978f0939037e009806f186e317423980e101ea037a066c01d01c901be0fa80f7087500560098333002a0384009808d027601bc3088d49157a0bdc1a48dca80df0054066883518cd0056009833300260d24070813b01e600540378379025e01c42e3911d1bbe2acc298406f802a184407080f30bfa023409d806f1a7e377c559847f0ab61d8c31b81150226246c48e920908220822037c0e1002a03cc075806e81d3261c705406f80de367a00ac0f301c2004c07d8379025e0054074860d18ba0ddc24e40fb819a06bc06680e1106a311c1bb80f59ec605c463840df802a311a066c0df067a03346fe80f3019a372c1e68df881bf037c1a4801281bf03346fe80cd01e603843078d491b960e9c6fc40cd81be004c1a480f301c203346f18e210ab627ec0d08c86819b03cc07085fd019a03d469f81331bbd03d630785fd08a203d407586c909920bc499740eb81d6156c0fe8e0a81eb320c62e84c9186d033630780f301c2004c00a845701ea4a7406684c91b7e064c18c40cdae86033207ac60f01c217f469f8ddf15be5d0c37840f3869a004a075c4570bfa5eea074c5c700f2311a070c013069a038206bc3650806035a070c01306920382073c06d0d5503962b784a881c303841618012818701b406140e197d2302c07080e508ea113439140e58bf6038406f80e5106a2e0c23994bb0f362e2a072c1a117060a945ca40e19816038423a8611002603942fd845312ca0824105818902160ccc36484b5223a156c2e08bc52dea123a072c0e10c5a037c364807901ca204c2fd801308ce11d4073836d0826089412397910769039e23a8965223a526c2e18bd481cb037c03c82a50c562fea070c013002a2e4a06fc3330025035e23d80e08103115c04040cf89360f52059c5870e3d015e3688056815711e4223404588ea0112010c5870041027e897811c811b0b6c009407986f201e2039c0f30d0501c61bc80fa80db03ac16740658c4e1e9a02bc441025500ae0f2802a80371134039400381ce000c0724015866601da009c0151a26004c00a801b0076184400581190f461e6c8bd8979130645340e488cd100634647208d25080a1eca01dc0151a4200ec00d86110bf200540058b3f0ac2))) (q (ReplayFast.packedGroup 6 0xec001837900e21cfc404879516c101c600980170d3e019a034c05f0025019e00184a0808b059c1c381ad03f1004e0348c7100d2019c643861300260114303832b0ad61e6c2ff917b12f225fc90289010fd61cbc30d92b70b8201c2034c01300d2019c5be804506f21c945b8897912fe15ac3cd85ff240a2404294861b2aee2db439785c500e33a2cac6858280cf01140ac8067002601142c38c8306ee30dc638856b1f6a01c42948c6680e331c48bd898111523b1c3548167070e4c1c1ec81071859019e033801300d3185423a84591b82128c7d88d5280cf2c9c022815900260114303852908ea07745bd8b71168e2db42b585c51f6a1aa41bf81670eea2cfa022c00318fe004c00b80030c2a11646e08d608077000c24d802790265db2009c0270026543401d402798ba374c01d801302b234fc2c3806b0076004c8ff8b6306f21d2c0ac80450ad61854303811106ae1064aaf85ff0efe45ec4bc897f2412240410681890a82130c03340138076002c0018c7f00060de43d182e90696005c03a80770006358423283790b0e5a843e5807106a25d8c009918f00d2000c01340778006576203ac00308ca116424284172006200c03a89792e8101d6001861503ba482445580371fe604441068189084e48bc460407180065882034c47f03ba11640c883650f6a57c4ab4887910fa21ec41488af11720c2c1ed40678b0a50842bf403b80ce00ecbae8d5329f2059c2b586a90b8a14a46a440678076019c0388c8323fe5394068956b190e184c0348c7080e33174033c06700765d7403891ff29ca0344ab5861500d2481c70740698f3617fc03a80691a4901d616096c480e3382ca7c81670ad614a46fc85c50d51019e01d8067163e2c6c592956b16462ca430980698a7e4daa033cb4700762d8cab591ff16f62df45b88b3f0bfe1a2a01dc00318fe000c6b08017000611fc088861503ba11646ed8e070e7e45ec2458979130a482445595f1041a36ec0c48417084e232c16091ff1a3900de0018d60804f1edc67c401f8006381a00bc00316ed004e0018b791902358c3fa8cd51b7a044406b400f8006387a005cddb0007000c93a80130016000c19a800f002e007c03380130016000c198801f001e005cb4d8dbf079a369200fc0030026002c166833108ce00dc316880f1e363c74361400f8026000c0058335003e004c0058003066218b400780170c1a00dc4078f1b1e3a48e40138b29190a317c14985d8804f004c0058003066218b40078037101e3c6c78e9239003e17ec00b8027052614945ae89652935009e0098017001e002c0018331006e2d946f082971b4d007e2fd8013002e1834001800b0662041401b8b9517d611d422992ad0b862fea009c00f0076009c307801f00d2004c0388b4d1b1a0a7c674867b0a3d01c62e180168027000c0098331003e009c03485fd0c1e18d448d9205002e3dd4038891d10da0414001965500ea2c746228165054d01d6307801f090612746bd40719ad22d240b28d6c80d3041400f8bce804f00dc6d0801f801e01a40138071000600dc0098017003e170c9b297b109ca14940c9826d18e101c608283a5002d01ae01083fa804f003c2fd80270c1e18d40358069011e03ca035c10517f220ac013c105006e01ac00b80271da501ae082803717f6072400b406981ca000a033c3e5189d00ee00983350007000c00bc00f0199000e07080030076004cb5280690276147c7c28067002e01dc01b83e50f960034054807f1b6100ee034813b00ce005c240860f000601dc04680130a3e17ec0e4806b00ea01c464d8ef922ca233c3cb87990f62481401d87eb0e724ee44a089c30c9101d60338069000601dc09d810280d3003c009851f000603ac03b40678212000a013c6891239005e00b8013006e18b42f1800300260d0c01b8cdb08c6122480184b31b8614540714017801e004c28f808d000601dc082802700f6003c07b4003801e005c61b80170006004c28f801f00cd00ee0ed84810c1a4aa48b2849d013223443d687b10b160664ae787390075019e00981150696317201dd20f10da117c74a92292c2a26c40504027806e378a00bc037020a005c0338027007601d466e403b8076147a013c0cd0d92009c0344067802e04142fd8ff500ce17ec7fa8efd10f221b403c887f1322184423f87eb0e72044497d86b3241e0774009851f0f5a162c46183a5159e3a5491496150143034c343864e80f300dc5fd95c91a2a007c27240678b86033200bc105002e1b245a289871615005e08280f7002617ec00b851e80771b245de80271aa5005e23f969b0c222d6c9b280fd162a02d47538b5103121eac207849d16c5000e0018c830076005c0018067186d00ee001803a80e3113437c403b806e321a00bcb270007000c0388079002e00ec77e9209123614ac705403b96f6005e0018071036a002c16d807900e2184400b936b0e6e262c4c88f2710fe23340c4818f0e6214ac089899f0bf607141e684110b822d7c2978b10802f01c403c8037135e2dcc2e18531020a2c5a001c0171aca033400185610076005c36486110bf61164bd986370e2e246c08d80c680d31b240e48bb4807703d400bc5fb0006005c01d404d83ce04e200bcff5240e004c00b851e8077000c01b804d007617e4706403b9fea00dc706803b0b86147a026c1b50007) (q (ReplayFast.packedGroup 6 0x322207cc003183503de0018cb481eb000c5d640f380062f92076c003181103ae00189cc81d3000c5e540e580063352071c003173903860018cd081bf000c5dc40d7800634ea069c0031809033e0018e04819b000c70d40c78006377205ac0031a3d02be303923100ad02a630c8f45024e069432140958c3e1e1404a40a1944607c204ac643106a202a047c08309dd01fe0018c0680df000c67c87b51a2d00ce008801b80de006c16d8835089e01fc047955d012a02a419c8032812b076c2278377015230dc0508c82811f311caae82331b3d01feaae8bcf181601fc5de861d05b60ce404a8ba12eea1bec5f887a30f5208b436c918880ff1c6423982c10f4a166c5ed88d12a0e06ec5c981dd06fd01be0d0801b089e01bc03f808f068202a46418c870c061c6423b952f080e0ce460f40a9846603a2019cc1f080e00ca050c1750a01023e03f808f130e31c2047c37707a2261c7158e0e80ff311c6d084751c560f42037c01b181e2f3c5c9806f177a02a411c406f83ba11dc5fc8fb5080e0dfc5d083531815006e04780a10036004600180108037023c03f801b29e220d4a8382bf1b8610047da8e0e8037023c03780af0276006c05a8c2c803704ec05a8c710ea205c48bd801b080e0d1460f40b58c2a261c56782f71aa501be5d880b500de2e4a05ac47517f23ed420383451741026607f9266811f01fc5e78d951b42023c41a8c46811f29f4678813b0c2a026203fc08f00fe028660089871c0101fe03f808f0fc21d7c40580a10c26113426480df015f261c1998d12815311dc2038fb517f1028600197bf180d023e5e78d9519e2023c3098a7d19e204ec04cc2f7066634a203fc07f19e20d346cf408f80de311a03fc07f028a2ec203fc34d01d2302a02cc0031b3a45ec7044057802600bc2b2802d811a00b43c08812805b000c02c8057039602641ff87a305d200b403f91f123da002c0478d811bce37dc23b8fb4811f144c8f5407f805a016402b8013005e4aac03f402d80b2015c009802f005a01fe15b842080af000c03f8003004201641ff8013005e20347e482e90132023c02b800305d21e8c7f68a2f2271023e047880c8133000c17487a3229a004c01780fb1019023e20c86f706ad0166001805900fd0236001807f85d21e3a03ac1ab085d01660018013005e1e8c174802d2c0243f202bc0031b8e341c6c08dab0d4e01d2029c0032ed9008e0018df48043004c0178565004600841a58003015d008e001805900fe014c010867f002600bc3e9848b06961f1402b87ed08d60784290824d004603e202bc00306961e8c174805680b30d0c010405380060084009802f0f460ba403f805302f20234080925f0bca4cfc02c408d80fe004ca88802e80ff000c01087a305d2004c01785d300b30d2c02c407b8352071c04181fb0bca256202cc34300af000c75786fb2271014e36d846b03f607dc36e872a80430084028c607002654540174021802600bc00b800300ce1e8c174914d101a5984b0090fd068e1082009c0132b2a0112009c01300a60084232848729f205e40bf86070b0e0784294861b000e088c2ab85f506364b3c2b940218042014c009805900a201ec623838d1b4101466bd80218042004c02994f902ce5394068956b066e0cfc13b833100a2320c60f8c7100ae30b2028c0d100fe02340288e0b198e1c640768e2b114501462b5917b00a21aa2046cd130ad61aa42e285291a1101fe7108e0f19b6015c692402180a6004c03f8ecb011e008404c80a124ea0232050c059190d026622680131d9618540af8dc31b621e6c2ff8c9a8043023c029807f00263b2c010858707f5023e009805300fe541c0478099014245ec63840a19d96321c23b844d130a235c24f84070676307a04cc05300260e3476586d51c1d023e009805300fe541c62e81dd1d96378c241861315661d2c6e9856b0bfe45ec4bc897f240a231c48087eb0fd21c1c3d687b10ebe0c1c294930b0e7a090c2e0894d0afe1314326408d8326313a03fc05305aa01ee0298f9f0025014e00180531b3501c60018daf1b7e015e8bd87190ea5014e00180710f460ba40098465066e015cbb1805300d6005cba28079045a12c4ba6916680af004c198807080a7004c038846520060cfc19b8417090e161c0f088090c125cfc6a181790a9609bcaa6976506ea4ff43f8805700fa014c03cc00319a501d622c849f00ea3ee203bc0031b7501d62ed82dc80e3004c013800b0676000c067805918fe11d440d406b80063472013c003004d017e0018c7e8027004c02f95951a5201a602f9595002601a413b956b188e3684035950d1b3d01ae6c785ff0d1647fc67840698972017c009806900d65654623861502224832035c05f002656546bd406980be56540098b5080bf004c01d80458006024c5bb403b8006366a009c013008a354a009c013007601a403580452a0e017a035c2771dc60d7202fd17b12f2359c79e8d32808b004c01d805f00d60114a838e0f032636c2022c06b00d2004c01d95070ad6181c95b85c10d5245ec4c088a908e65c4c7da804519f501ae009803b2a0e09dc2c3806b00bf09dc771805f06b900ee0018d610006004c2c380710076004c00193750312126c1bc966b2c02125c22c897b119e22dc1f087ab121e36ea01dc0030076004c2c38071ad4a065201dc0032d3e) (ReplayFast.packedGroup 6 0x18140014005869200241a68ddf06920024001952317d201840198003002a18fc1a683450baa1bec2e88005066603fc0a980430e2200f2021c099000500f6301845f0db2001c3ee8981105e1da4935872f00e60a82019c34900120d1465b4009869a000c004834519ae01942114009869a000c0308349002a202c41a85d12a460d14199813b00123adc36c8ba11932289c66686150f99002600183492a461744019846706f20d342ea8061002a202c31f863d068a1bec00282db027601b405294a101fe054c004803d0542010caf58e50807b153c044808d09dd00268689059204e00f400440a5869a000c2ea8061068a1bec0028fe9223e142c884406d80060d342ea8061068a1bec002833300d90236bc986cf2f2a3db2032c34d000617541a480151016548c2e88033000e18fc31e83450df6001419980ff02a601cc032918519e901962ea94a10c7e3d24021c46724ce019415082f3008501cea50947b01123d2427793e91dc219a426f406d9fd2447c27f850b222a4424a3d94a113e1018600185d50ba2548c19982db027601b40d08bf1157a319c6f980611a9101b61a480030baa372a00ad7bf00050016001814f02a207cc1a68349000a202c32285d10396071c0e0868300da119c00a406d8f464534019874a800b000c0a78151017207cc05680a5069a0d1419983490df602a4a8a953b0396071c03680bb0a8a39dc00280730f461d2c0469139051643f2039c349068a0d340f980b902a2053c00180a92a76072c0e3806d0666029405686fb0176151417e81c100e6005205dd53729424b4ca3c865d011a09d429b406d8692000c1a680a92a7607040e381cb2a2a07cc019846700da005605680a503a2085c00a40a98172053c00180a9015a029431f9417269a01b43f794030afa1caa054c61d0172029432286430ba21e0a04ac029181501d61ac93630fc501c641a80231d5a1d7c40580950152191201fc04d006e0324069833100d60cfc062833d012600fc6cf8719290203a400980e1005e2604417876f0256174c05d403f867e0334062803f045a432c20180e3067e01d4b51807080eb0cfc09484af067a004c4888609005e350c0bc826f00ea04ba071d48100fd03866cf85a30219034e0268078819f01dc201803a8197017c159807e8193032401b40c5867a020201fc33d007e02062588052807f0cfc19880c52662539ca759441019204a42579763007e032c040810501a6367c06e80e102e2033a040d4ef01965104a7594e704561c6407a810f020602043cd8fd502e20a3c85340e1a07a40ec1478fca8197038438c80fa807f03240948331018a4cc4ab284af288200fcbb194e70196279407140cb9fd643e41479134807f5594783944129d6539c12a80fb0b1e0734b088317007d032619e8016818b0cf4022404d866e013401b40c38c0a0fb4933404d866e0d0c671804d2f7d0306aa9940325cd01361a78337009a2d1a051c65d0361013640284ab01460d3c1a183370182030cb01877305424d34044804c81870d3c302930b0c3612bc40284b109560d0c1a88337018611143ea87d704aa0ec406282a10a36150493593631d160ed413c87331a51031612a9725263239e42a092d30579030e30285cf0c3617d4061972526d2151c2b980cb02c61122061d30b0c0a0a849a680890a361504935851d25d2084a060d30b0c36181422e8719000e35246a9855f0bfe484439782a1269a022402685f50b3e5ebc9229752809b078c02640a386a20cdc6b2408d993a32c44c38b9a80c70ee406896f2805b20340464027808a009c0058131005a0cec03f803708a21be4468870d0075018630a82f6802b15c4bd3400381fe01b40088003030605ec0e880c280070d240058333034200a400a83ff00c61c440518002802b004400a81a10182119c1a4833301fe01b410a80c502a642a42a980a5015a17b43138060818b004423380ff00da048c0a780c905f20ecc0628216819300540eb8011042a0ccc1a280c12ca6119c1a4834d01fe1514108878b0a4e204c18680788183119c07f836d08260ecc17c82450a8e505c0a78ff701cd000e00184532a5d028e301807e80c70ccc008834907fe005407f81a10a8e002c2fb94170006042c7dc8793191a039c1f880c0802b00441a4833301fe068403680a300c60be412382450a8e1514005921d0b7a135c0858123002a146c1c581d707fe03060018453093e233c904805f29aa046a031c0a30022119c1a48333069a03fc0d0806d01ee054c06081230a9a15142a192bf00c60e2c17985e50bce032410b8a952f4e0ecc1dd819d2522586c24c40f7814a02b40a781d1049e085c86697a7037e0eca060c345069a41d416d81a1005203fc199834901463cbca3d801108ce01b40a981230a9a0e2c06088132d221fe421c82730775030609d880f0182038c07b80f9020203f4072861705ed028e00880ff00da153c0a980b9014a07441f8940280030f1c3c389690f7200044b888990145000e00195ac8263000c3e3412f80061cfa096c00305d104ae00182ac8253000cba2412780065d22049c003012504860018bd8823b000c6d1411b8006384208cc0031c2504560018b8e8227000c62c410f800633b2086c0031b1504260018cf8820f000c68041058006346a081c0031a1d04060018a1e81fb000c64a40fb8006)))) (q (q (ReplayFast.packedGroup 6 0x26e04d80a12212037c88a40a181ee03a48814043801e009c022800b00fe010c252409f801e011204dd111220a038c88f408985821ada028c13b00a1004e009802e810f447c07f910480df408c06f902a807b04b401e406d8c360fda030d41900c101a665687b519b501867d183f880930d3c002804919160124aac800f07ba01bc7568069069e307c66d8ba10c061a2a024c00f2f7e003c302880509620d541a7833d000a01b4030814d02a24d349738049262e045a036c06d001d01c681a91e101de475a037cead001e0d541ee806f19060e8c710406faab20d54605406d86aa0d3c98582a12972003c1a7833d000a4d340a782a128f601243a14069801e018c402833d1ace1524aac83a31779018ebdf800e80c35c942a3403986aa00e4508801680933e9484e81d924d500e65088031807e0d2c024806100da02841bc803f06960d441aa8031082e5a94bba80390c1201a46a18179005e017c02e87a3025a152c088809720f201f47fe4039869601ac050806100625a940368459007e018c075811500725a840764039822211fc22c803913321cc406d80d506d20d9c43c887d114a22bc05c82e7061e1c5412d403180c201b4050837906960d44018806f2eea0d441a5803f014201b4030833f06aa0de40388271010e554ca18823080e31164038806300fd01c61fe810880df00fc03784590c12350c930816701a201c406782df072e229c084407186f204b2037c379024e1824232809b0f4604b479a403180c20cfc1a882b30a2a00c40ed80c51dc900c67c280610142116401f834b00e20424037847906ca558c01840718566018403680a108b200fc19f8071018a048423c8365080621bcb9d889b114622b41489487027a02aa038c0a108b200fc03680dd05ca228c437807680db0d44036807880df1eac037972b016901b6050822d00d9018e06e94872cfa5212030c35100f100f63d18fec806f202c71140338d9655d2008c77d0fb9003e01980cd068200dc0088033019a0d54002800f02ce00f49e880bb08e6128c468886d274a01fa01ec033019a0d54005400f803e001401980cd06aa02ec008835327a20184160800f00ee104c04f805f08fe002c2ff803d00fd003e0308005006603341aa8353003e004400593d100fe068416080bb0bfe018c1ff81bb00be233c1e786e72d62003a031c479058202ec01ecef9094652ec38888d10f26018c0384033800a02a4030810d006600f423f805e807b043400f85ff000a00f408287dd130222a4aab80d107b208ac1608979115648140838033024e00444608363018e0d3c23085ff0fba2604454955701a20f64115897f120225e490283070066106c1d983b50306043c07280892ab5039607c957b01c902263c9817b0306059c39787370112130c91285850a1a15ac08c40898a8649f490e80890f5d043e230875f0fa6122c9b18f070892151491286a107521e7c337951a818f0b0418380330ebe004406581132af6031c31380b7883a02dc0a9810b0246047c189830f07161cbc12b9551039a15449a482bc821b0434083c005007a00cc083410d807e002a083c06b00fe08cc02f410588be11745d8401b8ba2006a080cb7b02022cca081c8011f590056287801482031b6400a40ff8a22005204bc097002903f62af801481f7142c00a40f78a12005207ac505002903ce281801481df13fc00a40e989fa0052073c4f90029038e27b801481c313d400a40df89e6005206bc5170029006e24d801a800309f400040cf86f2033a034c30700d102be09d80ae81a716c40b040cb86b200141af40c383d2032a060c69d25a50286049803a808301045ba407b8a66067c00a4071914a21b40504039877a521a011c61b0eb64fb41508557026a3c7a010c0c30a8e03049a64015807237f400a8dcb08ee008c010807b17e1008601180391bfa00546e584b918ce38ac4678663239e342200ac023004237e400a950d17e100560108df9002a0d2c6844015802a037422f8603004237e401c8dfd0046186c25d8c6703de21ac90487312986042cb818d488043008c0388c670072187caa186052f36078c00385a12a0e0082038c0391bfa00549038d490662342422e871900e2563c3ee4071804600e479b8dfc802b2db400a833d1a9100565b680d300e2319c01c8dfd157a0054aac8bf081a70d546fc40398072008c30293dd004655746fc8dcb08a6008c6338475094623443728bf123fe3424ac796da8073008c30296ff1a9212e45f893dd0072372a03dc451049100863e5800d22ae37f2001c021000600ec03f8987003d000e00180448043000c33f80d308c6008400981812ae20bd420d802f01de0fc42be80350a5e073403d807d2ee60dc498495a081a704a40018016802b180c34580148193201c7d640c58242096406f40bb88a6117408340b988ba08bc38d82e6815b19844ad40998132043a054c71900d50296663879b1949026638c8d9e811b181450540018d760002039c647267901b61a5806a80cb414c97c933280930b04035404391a221b401d9693003d00ce75680330022010c02480f2808700cc7568005020e117493a80d7247a25e441a929d018e2f4c08e4033806611cc021812500c30014035404380fe00f60248010806749d401b40158e6e55ec7939501086e262a004c59f2f5d00160028003256e) (q (ReplayFast.packedGroup 6 0xec00e801b223e448c1718fe4807b00f499d407b8e52021a039c7810ef201ca038c02500c70144035801d223e02d493c4049800e0104024800900be3bec71980d71e064c940384049801e017c00ac01500e100de0248062804b017c00a806a803b025407780d72229002601580251cea54dc00e8019001100ce019803680e30104175806a80d300140174065a63201aa02bd0ab216203a4856403b812600ec8d680d7235d00ee07a80ef2365007e02b807b003e00140e081c300765a94a50933716660284037403b800e007c0d3807b0056010401d405780f600dc035403b80b6135cb058661010900de7d9934b158a014c974802b0b49007e021802b000e01ec00f92250e4e078c01b922a803f070c03d94a1037a0ee40038069007600140e0943f014a001ca5084d7003a006439381e3006e17d406997af003e015c038810100ca3292034c1c1294238fc3a1808b11c619a432e92e909ae17d401b8726807701ec0e094a100b610f426b86610cba4ba48c080070086025c9d6803b050a070c0de83b9003e12fc3a1401f814a01a400f409789ae0704a508443086a582c7b6808b03861d0c0528f0e80f7070403d85a926964ba47d193e71c4e001c04040959fd203a47f14093a01e403407490108093012407d80df1fc50096005808100b6135c330865d004a15ca00fd1d9003e47ba000c6c5000102363608000808f011c1e2405d80560172001c10300050226064800280db01b400140238046000a010c0210005021e84e800281030234001407380e6000a03fca91000501e6776800280ef02bc00140758746000a037c5af000501ae150800280cf38ac001405faf7e000a02ed515000501669ef800280af55740014053a69a000a028d2e70005012e9358002808b18f400140438ba2000a020c61b000500fe2ea8002807b2004001403b8c3a000a01bc61f000500d64028002806318fc001402b8c0a000a014d30b0005007e07480f52059005e001861b0aa60c94150400ba4ce000a000c6fb00021bca001c003000a005a001c003006204ec005800380ce00a403f80670006007c066402980a200ec049813b002600fc061847f056600ac01c8307019a02040149207006a08140c4803701fa0524429920f0082016201ac02910fa21540a480fd017a00f2014c13b002604ec02880450f4601440968029007e02740614029805200d42e98051012e01e201ac10b00a204ec2328337083e00e40298809006a0102014c8eb23fe01440bc854b0b9a00a2015c02b007d00d693088eb122203c40ad80350352004a020c01326ea033400b80930f4604b4835975300ba03f4891403b807e0c1c01c80052ec100de2e982b4805b4dfc0e64029800a00fc01c8ede804f1f2c020800c803f5204035400b808a00b400580050072004c021400b813e5a84b30800b000a015a005c07f0076002c00f839300ed00569aa80011bc900469e880568003000401b800500a5000601b80890c4e1bbc15c80290d321a5c34a865d0022005400b90d1004e122c15d82a3009a01d41b9805f022207549f395750ffe161c2a78000804f009c043402b8222017a00ac6ed069e204a008c6ed10260aec01486d700221a64014869701760224245849b21a2189c37780070d261a5432f867d04f60054815806f2692431c0258379070e428c1a18337095e00ac0d994d70a89012e11d8889117e4e1c204919d07923e8c2d391e8802b005434c802921a21bb41c480050686005c0498098802b126c34c802921a20ae434b86930d2a1bbc32e827b236a47248f2804b07121d0444488bf05760a8c814919b01ce00549c380a881131a4c37688090d2e4272043c2bb235246c400a900e80c7018c8824001a0fe41ec8418001210901d603a91c7203203cc8e0407580ea005407391d080eb407c070902480c73f94073911080933f84077910280531a5c376804900520332024c0050dde03f400b80378d2e00a6349909c801f02ac0078fe101ee3fa2007c0d7001d006e849909501ae3f4a008d0f30572447a007d10901f6021a002c1a10092001400786050022006caae8ddf190634847058475012a113c2ff8fe71df22344388886d2c7e151a00dc00f0c36031c06a4011806e00a40d0800f018a018c638875f0baa0124002861d00361f2403a80cb01a205340a8841d0aae154c3aa9181039a059c0448bb1170e00445c140898c02117c0f88875130a48f4616401b801e181401481a1018a018c63895150b82012400d8c3b18ae3f645c3406380521d7c0248037019e003c3af80c50baa0124002833901b6018c2298089177a3f9c468886d1d2a034403a4089800a018c229800f01120f5c5d8408980c6036c19c823300231c640028453001e03143af85d5009201d406880110bfe2fe203ac5af00ea499a031c00f0092036c19c80c500c618f40028d031a7e2fa4160847f247a02249f1897901a208ac45580b681b7003c06286052a2a1704024801b1bb2374c5f48fd91af500de024800f0ebe0314031863d006d03560248037001d033e3e480ca818f003c30d97bf0efe1dec933814d0aad0316985800e80df01bc8ea902b01ce472a05dd0d12bd2012c80c406f80de4714077901c80df03ec03740b98f9600344f8806980d2333205ac0f51fc902ae0438fe4815347748e991812189028612583251965) (ReplayFast.packedGroup 4 0x1bea005c02b090e00a402e84610836560419883372d7601141b74003801a000c013801d001a022400c807718ba378c5f4848308be180c00d948503de340c06887290015006e0068089003a317400d801910d64824b3894d51a7e042c3a68052804f114c013802f08ea128c03388ce804f00bc23a801b0032003404480770ebe009c607402f803a0034044801b003201dc3af8c870c2611dc5c98a01005e180c5d1916505b63be4a5d88cf0f621eb43439205071e1faa017cb930ee230b2013c4510946233c9049491031a252430a80270ad6383a013c45109462344907886d11ae233c0ed86032976521474a96150442178434380d90c821c0c4a3871c803b003401f8078803701740344019800a00340018b7d00ba004c006802b00fe2c9c03a8b14801b00a400c800d00360074060800a803b01cc031401b80e6026a00cc01d0096003600c802500190066006805d000a4a6c00980192aa64df403d400d803600a4068805d003a003c04881cb03825064041803900c200f400680050022009c05996d300d9007602e84cf0091006e014805d013600ac02d922509ae528402c80ad001a006c88b9111222a433c00e81cb0382071c878805721220f24023401b8052026c015805900ba016c26b80ad001a4894002802f0b2e015c0e181c1037a))) (q (ReplayFast.packedGroup 3 0x13c02540178016000c40540138016000c02f93751015002e02f8013005200fc02e8003006a011400380170032002c0e080708017000c02e8029007e004c01a8045000e005c00c800b00360194969401b80060174014803f002600d40228007002e006401680628033528401993931f46133c00482bd2d1202e200bc029008a0014005803f00ba000c00b81c1282a0064047804b0d963a2a00cc029007e009404d4017806e000400740138962017a006c0410011002e02e800b067a004a005c05f000a00ac0068029007e01740018337066212c400b801f0042028c9b1800b011e029c277400d860e00a401f8003009a) (q (ReplayFast.packedGroup 2 0x38ca005c03f000e00140218f0300c60034007400583820014005801100be00c401f80430026005400b8055099e0304028806f004251c403e832f261d005601f80430029005e01f809b007e010c002801300be023c0419403003202c49d8803f000e00c4029854301024c3c01180168033020c01f8005017e) (ReplayFast.packedGroup 1 0x14803f000a000c046800100d50016005803f000e00140218063001e01040048efb01ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39439 : (runProg 6 (evenMask 217) (s39439,get4 s39439 0) p39439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h76 h80 h88 h102 h103 h104 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3298,Z6807,(R u1 Z3 1)⟩,⟨Z724,(R (R Z4241 u60 60) u124 124),Z724,Z724⟩,⟨Z1414,(R (R Z5180 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2336 45),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z117 65),Z3467,(R Z7127 u64 64),(R u65 Z117 65)⟩,⟨Z993,(R (R Z4459 u60 60) u124 124),Z993,Z993⟩,⟨(R u29 Z1568 29),Z5306,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3710,(R (R (R Z7443 u16 16) u64 64) u80 80),Z290⟩,⟨Z1138,(R (R Z4726 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z497 76),Z3877,Z7546,(R u76 Z497 76)⟩,⟨Z1315,Z5058,Z1315,Z1315⟩,⟨Z2158,Z5612,Z2158,Z2158⟩,⟨(R u88 Z2884 88),Z6556,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3325,Z6849,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4295,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1461 u124 124),Z5207,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5870 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3525,Z7213,(R Z166 u12 12)⟩,⟨(R u88 Z1021 88),Z4510,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5346,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3762,(R (R (R Z7464 u16 16) u80 80) u104 104),Z331⟩,⟨(R u88 Z1181 88),Z4774,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1852,(R (R Z5503 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2764,Z6352,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z543 76),(R Z4023 u106 106),Z7612,(R u76 Z543 76)⟩,⟨Z1343,(R (R Z5085 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2219,(R (R Z5651 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6616 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R (R Z6933 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z923,Z4352,Z923,Z923⟩,⟨(R u93 Z1493 93),Z5241,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5988,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3589,Z7318,Z194⟩,⟨(R u29 Z1044 29),(R (R Z4579 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5397 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3810,(R (R Z7481 u16 16) u80 80),Z360⟩,⟨(R u88 Z1237 88),Z4812,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5541,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R Z2812 u39 39),Z6412,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u76 Z600 76),Z4152,(R Z7733 u104 104),(R u76 Z600 76)⟩,⟨Z1362,Z5115,Z1362,Z1362⟩,⟨Z2242,Z5704,Z2242,Z2242⟩,⟨Z3042,Z6692,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R (R Z7069 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z954,Z4406,Z954,Z954⟩,⟨(R u93 Z1527 93),(R Z5270 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R Z6028 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3637,(R (R Z7412 u16 16) u80 80),(R Z269 u38 38)⟩,⟨Z1105,(R (R Z4681 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨(R Z2652 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3843,Z7515,(R u65 Z447 65)⟩,⟨(R u88 Z1253 88),Z4854,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2050,(R (R Z5578 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2841,Z6510,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4196,(R Z7805 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1394,(R Z5141 u106 106),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),Z5749,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3211,(R (R Z6783 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3311 u124 124) u126 126),Z6813,(R u1 Z8 1)⟩,⟨(R Z747 u16 16),Z4250,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1434 u12 12),Z5186,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z5846 u106 106),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3493,(R Z7166 u64 64),(R u65 Z127 65)⟩,⟨Z1003,Z4471,Z1003,Z1003⟩,⟨(R u93 Z1582 93),Z5322,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3725,(R (R Z7447 u16 16) u80 80),Z294⟩,⟨Z1160,Z4752,Z1160,Z1160⟩,⟨Z1830,(R (R Z5470 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z3881,Z7554,Z512⟩,⟨Z1322,Z5063,Z1322,Z1322⟩,⟨Z2191,(R Z5632 u106 106),Z2191,Z2191⟩,⟨(R u113 Z2921 113),(R Z6572 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3329,(R Z6858 u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4302 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),Z5216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5958,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3531,(R (R Z7293 u16 16) u80 80),(R u76 Z175 76)⟩,⟨Z1025,(R Z4527 u106 106),Z1025,Z1025⟩,⟨(R u88 Z1637 88),Z5357,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2575,Z6200,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z336 103),Z3767,(R (R Z7468 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1193,Z4783,Z1193,Z1193⟩,⟨Z1859,(R (R Z5518 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u102 Z2776 102),Z6368,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4038 u60 60) u124 124),(R Z7689 u104 104),(R u76 Z547 76)⟩,⟨Z1348,(R Z5095 u106 106),Z1348,Z1348⟩,⟨Z2224,Z5666,Z2224,Z2224⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6636,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,(R (R (R Z6938 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨Z928,(R (R Z4359 u60 60) u124 124),Z928,Z928⟩,⟨(R u93 Z1499 93),Z5246,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z5996,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R (R Z7398 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),(R Z4654 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1734 u38 38),Z5403,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2612 113),Z6252,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3817,(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1241 88),Z4826,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z5548 u60 60) u124 124),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2821 103),Z6426,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z607 76),Z4166,(R Z7743 u104 104),(R u76 Z607 76)⟩,⟨Z1370,Z5121,Z1370,Z1370⟩,⟨Z2253,Z5713,Z2253,Z2253⟩,⟨(R Z3047 u124 124),(R Z6712 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,(R (R Z7078 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z960,(R (R Z4412 u60 60) u124 124),Z960,Z960⟩,⟨(R u93 Z1532 93),Z5276,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3644,(R (R Z7419 u16 16) u80 80),Z275⟩,⟨(R Z1118 u24 24),Z4689,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1800,(R Z5436 u106 106),Z1800,Z1800⟩,⟨Z2664,(R (R Z6300 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z465,Z3850,Z7520,Z465⟩,⟨(R u29 Z1261 29),Z4862,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),Z6520,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z671,Z4206,(R Z7815 u104 104),Z671⟩,⟨Z1401,(R (R Z5145 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R Z5770 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3315 u124 124),Z6833,(R u1 Z12 1)⟩,⟨(R Z772 u80 80),Z4262,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1441,Z5193,Z1441,Z1441⟩,⟨(R u45 Z2386 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z141,Z3500,(R (R Z7193 u16 16) u80 80),Z141⟩,⟨(R Z1010 u24 24),Z4494,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1592 93),Z5330,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),(R Z6140 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3735,(R (R (R Z7453 u16 16) u80 80) u104 104),Z308⟩,⟨(R Z1170 u24 24),(R Z4761 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1834,(R Z5490 u106 106),Z1834,Z1834⟩,⟨Z2734,(R (R Z6340 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z531,Z3885,(R Z7580 u104 104),Z531⟩,⟨Z1329,Z5069,Z1329,Z1329⟩,⟨Z2198,(R Z5637 u106 106),Z2198,Z2198⟩,⟨(R u113 Z2939 113),Z6580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z6863,(R u65 Z31 65)⟩,⟨Z900,Z4322,Z900,Z900⟩,⟨(R u93 Z1485 93),(R Z5228 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),Z5968,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u76 Z181 76),Z3559,(R (R Z7301 u16 16) u80 80),(R u76 Z181 76)⟩,⟨Z1029,Z4538,Z1029,Z1029⟩,⟨(R u88 Z1650 88),(R Z5366 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2579 49),Z6210,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3774,(R (R Z7472 u16 16) u80 80),Z343⟩,⟨(R u88 Z1229 88),Z4795,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1866 u104 104),Z5528,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2789,Z6386,Z2789,Z2789⟩⟩,⟨⟨Z555,Z4048,(R Z7705 u104 104),Z555⟩,⟨Z1353,(R (R Z5099 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2231,(R (R (R Z5690 u60 60) u106 106) u124 124),Z2231,Z2231⟩,⟨Z3016,Z6664,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R (R Z6942 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z932,Z4374,Z932,Z932⟩,⟨(R u29 Z1503 29),Z5257,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z6006,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3615,(R (R (R Z7403 u16 16) u80 80) u104 104),Z247⟩,⟨(R u93 Z1077 93),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1751 102),Z5408,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2616 113),Z6268,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3822,Z7490,(R u88 Z391 88)⟩,⟨(R u88 Z1245 88),(R (R Z4835 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z5568 u106 106),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2828,Z6436,Z2828,Z2828⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4172,(R Z7769 u104 104),(R (R u76 Z614 76) u80 80)⟩,⟨Z1378,Z5126,Z1378,Z1378⟩,⟨(R u76 Z2275 76),(R Z5734 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3051,(R Z6747 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,Z7082,(R u1 Z100 1)⟩,⟨Z983,Z4426,Z983,Z983⟩,⟨(R u29 Z1554 29),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6068,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3651,(R (R Z7435 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u88 Z1124 88),(R (R Z4698 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1818,(R (R Z5440 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2673,(R (R Z6310 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z478,Z3857,Z7525,Z478⟩,⟨(R u93 Z1287 93),(R (R (R Z4886 u60 60) u106 106) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5598,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6536,Z2867,Z2867⟩⟩,⟨⟨Z696,(R Z4226 u106 106),(R Z7841 u64 64),Z696⟩,⟨Z1406,(R (R Z5154 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z5775,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3243,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R Z6840 u104 104),(R u65 Z19 65)⟩,⟨Z830,Z4275,Z830,Z830⟩,⟨(R u76 Z1447 76),Z5202,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2409 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3506,(R (R Z7200 u16 16) u80 80),(R Z162 u12 12)⟩,⟨Z1017,Z4499,Z1017,Z1017⟩,⟨Z1604,(R (R Z5337 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2552 113),Z6164,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3756,(R (R Z7459 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u88 Z1177 88),Z4769,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1838,(R (R Z5496 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u62 Z2749 62),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z537 u12 12),Z3992,(R Z7606 u104 104),(R Z537 u12 12)⟩,⟨Z1335,Z5076,Z1335,Z1335⟩,⟨Z2210,Z5643,Z2210,Z2210⟩,⟨(R u62 Z2964 62),(R Z6604 u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z6886 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z906,(R Z4343 u106 106),Z906,Z906⟩,⟨(R u93 Z1489 93),Z5234,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5976,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z3575,Z7309,(R u76 Z185 76)⟩,⟨(R u88 Z1033 88),(R (R Z4544 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5375 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),Z6222,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z3795,(R (R Z7476 u16 16) u80 80),Z347⟩,⟨(R u88 Z1233 88),Z4801,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5535 u106 106),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2802,Z6396,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z593 76),Z4134,(R (R Z7711 u64 64) u104 104),(R u76 Z593 76)⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨Z2238,Z5698,Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z6676,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3408,(R Z7010 u104 104),(R u65 Z67 65)⟩,⟨Z941,(R Z4394 u106 106),Z941,Z941⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5263,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2502 49),Z6018,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z258,Z3620,(R (R Z7407 u16 16) u80 80),Z258⟩,⟨Z1091,(R Z4671 u106 106),Z1091,Z1091⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨Z2647,Z6284,Z2647,Z2647⟩⟩,⟨⟨Z429,Z3826,Z7496,Z429⟩,⟨(R u88 Z1249 88),(R Z4842 u106 106),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5573,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2832 103),Z6496,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z618,(R (R Z4180 u60 60) u124 124),Z7794,Z618⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6770,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z7092,(R u1 Z104 1)⟩,⟨Z988,Z4446,Z988,Z988⟩,⟨(R u29 Z1564 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2520 113),Z6080,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3670,(R (R Z7439 u16 16) u80 80),(R u102 Z286 102)⟩,⟨(R u88 Z1134 88),(R (R Z4710 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨(R Z2678 u124 124),(R (R Z6316 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z3873,(R Z7530 u64 64),(R u76 Z486 76)⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨Z2151,Z5604,Z2151,Z2151⟩,⟨(R u88 Z2873 88),Z6546,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z719 u80 80),Z4231,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1410,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2330 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z6800,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3299,Z6809,(R u1 Z4 1)⟩,⟨Z741,(R (R Z4242 u60 60) u124 124),Z741,Z741⟩,⟨Z1415,Z5182,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5842 u106 106),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z118 65),Z3488,(R Z7149 u104 104),(R u65 Z118 65)⟩,⟨Z997,(R (R Z4460 u60 60) u124 124),Z997,Z997⟩,⟨(R u29 Z1569 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,(R (R Z7444 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1140,(R (R Z4727 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1827,(R (R Z5461 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2687 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z499 76),Z3878,Z7548,(R u76 Z499 76)⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨Z2159,Z5613,Z2159,Z2159⟩,⟨(R Z2887 u104 104),Z6558,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3326,Z6853,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4296,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),Z5209,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),Z5874,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3527,(R Z7269 u104 104),(R Z167 u12 12)⟩,⟨(R u88 Z1022 88),Z4513,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5347,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z6184,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3763,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z333 103)⟩,⟨(R u88 Z1183 88),(R Z4777 u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1853,Z5505,Z1853,Z1853⟩,⟨(R u102 Z2770 102),Z6358,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u76 Z544 76),Z4028,Z7618,(R u76 Z544 76)⟩,⟨Z1344,Z5087,Z1344,Z1344⟩,⟨Z2220,Z5658,Z2220,Z2220⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6628 u64 64) u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R (R Z6935 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z924,Z4353,Z924,Z924⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5990,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,Z7323,(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),(R (R Z4580 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,(R Z5398 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3811,(R (R (R Z7482 u16 16) u64 64) u80 80),Z366⟩,⟨(R u88 Z1238 88),Z4814,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5545,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2815,Z6416,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z601 76),(R Z4161 u106 106),Z7734,(R u76 Z601 76)⟩,⟨Z1365,Z5116,Z1365,Z1365⟩,⟨Z2243,(R (R Z5706 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3043,Z6694,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z87,Z3422,(R (R Z7071 u16 16) u80 80),Z87⟩,⟨Z955,(R (R Z4409 u60 60) u124 124),Z955,Z955⟩,⟨(R u93 Z1528 93),Z5271,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6034,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3639,(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z270 u38 38)⟩,⟨Z1114,(R (R Z4682 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u103 Z1796 103),(R (R Z5428 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2653 u60 60),(R (R Z6296 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z3845,Z7516,(R u65 Z452 65)⟩,⟨Z1254,(R (R Z4856 u60 60) u124 124),Z1254,Z1254⟩,⟨(R (R Z2051 u38 38) u39 39),Z5580,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2843,Z6512,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4198,(R (R Z7807 u64 64) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1395,Z5142,Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3228,(R (R Z6784 u16 16) u80 80),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3312 u124 124) u126 126),(R Z6817 u64 64),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),Z4252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5187 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2382,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z128 65),Z3495,(R Z7169 u64 64),(R u65 Z128 65)⟩,⟨Z1004,Z4475,Z1004,Z1004⟩,⟨(R u93 Z1583 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z6114,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3729,(R (R Z7450 u16 16) u80 80),Z300⟩,⟨Z1161,Z4754,Z1161,Z1161⟩,⟨Z1831,Z5472,Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z3882,Z7555,Z524⟩,⟨Z1323,(R Z5066 u106 106),Z1323,Z1323⟩,⟨Z2192,(R Z5633 u106 106),Z2192,Z2192⟩,⟨(R u113 Z2927 113),Z6574,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R Z6860 u104 104),(R u65 Z28 65)⟩,⟨Z883,Z4310,Z883,Z883⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z5960,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3536,(R (R Z7298 u16 16) u80 80),(R u76 Z176 76)⟩,⟨(R u88 Z1026 88),Z4531,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1641 88),Z5358,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2576 49),(R Z6204 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3769,(R (R Z7469 u16 16) u80 80),Z340⟩,⟨Z1194,Z4785,Z1194,Z1194⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨(R u102 Z2779 102),Z6376,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4039 u60 60) u124 124),Z7694,(R u76 Z548 76)⟩,⟨Z1349,Z5096,Z1349,Z1349⟩,⟨Z2225,Z5667,Z2225,Z2225⟩,⟨Z2999,Z6638,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R (R Z6939 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z929,(R (R Z4360 u60 60) u124 124),Z929,Z929⟩,⟨Z1500,(R Z5251 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2491 49),(R Z6000 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R (R Z7400 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1065,(R Z4657 u106 106),Z1065,Z1065⟩,⟨(R Z1735 u38 38),Z5404,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2613 113),Z6254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3818,(R (R Z7486 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1242 88),Z4828,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2020 103),Z5550,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2822,Z6428,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z611 76),Z4167,(R Z7745 u104 104),(R u76 Z611 76)⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5714 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),Z6714,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R (R Z7079 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z962,Z4418,Z962,Z962⟩,⟨(R u93 Z1534 93),(R Z5292 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6052,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3645,(R (R Z7420 u16 16) u80 80),Z276⟩,⟨(R Z1119 u24 24),Z4692,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1808 103),Z5437,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R (R Z6305 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z466,Z3852,(R Z7521 u64 64),Z466⟩,⟨Z1278,Z4863,Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6524,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4210,(R (R Z7816 u64 64) u104 104),(R Z692 u16 16)⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3316 u124 124) u126 126),Z6834,(R u1 Z15 1)⟩,⟨(R Z773 u80 80),Z4266,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u76 Z1442 76),Z5195,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2394 45),Z5856,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z147,Z3501,(R (R (R Z7194 u16 16) u80 80) u104 104),Z147⟩,⟨(R Z1014 u24 24),Z4495,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1593 93),(R Z5333 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6142,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3737,(R (R Z7454 u16 16) u80 80),Z314⟩,⟨(R Z1172 u24 24),Z4764,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1835,(R (R (R Z5491 u60 60) u106 106) u124 124),Z1835,Z1835⟩,⟨(R u62 Z2736 62),(R (R Z6341 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z533 u12 12),Z3886,Z7582,(R Z533 u12 12)⟩,⟨Z1330,(R (R Z5070 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2199,Z5639,Z2199,Z2199⟩,⟨Z2946,Z6584,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z6869,(R u65 Z32 65)⟩,⟨Z901,Z4326,Z901,Z901⟩,⟨(R u93 Z1486 93),Z5229,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2457 u16 16),(R (R Z5970 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u76 Z182 76),Z3564,(R (R Z7305 u16 16) u80 80),(R u76 Z182 76)⟩,⟨Z1030,(R (R Z4541 u60 60) u124 124),Z1030,Z1030⟩,⟨(R Z1655 u80 80),Z5367,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),Z6216,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3787,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z344 103)⟩,⟨(R u88 Z1230 88),(R (R Z4796 u60 60) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1867 u104 104),(R (R Z5529 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2791,Z6388,Z2791,Z2791⟩⟩,⟨⟨Z556,Z4122,(R Z7706 u104 104),Z556⟩,⟨Z1354,Z5101,Z1354,Z1354⟩,⟨Z2235,Z5694,Z2235,Z2235⟩,⟨Z3017,Z6666,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,(R (R Z6943 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z933,Z4378,Z933,Z933⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5258,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2498 49),Z6008,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z249,Z3617,(R (R Z7404 u16 16) u80 80),Z249⟩,⟨(R u93 Z1082 93),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1754,(R (R Z5409 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2617 113),Z6270,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3823,Z7492,(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1246 88),Z4837,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R (R Z5569 u60 60) u106 106) u124 124),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6440,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z615 76),Z4173,(R Z7771 u104 104),(R u76 Z615 76)⟩,⟨Z1380,Z5127,Z1380,Z1380⟩,⟨(R u76 Z2277 76),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7084,(R u1 Z101 1)⟩,⟨Z984,Z4429,Z984,Z984⟩,⟨(R u29 Z1555 29),(R Z5297 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R Z6072 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3661,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u102 Z283 102)⟩,⟨(R u88 Z1125 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1819,Z5442,Z1819,Z1819⟩,⟨(R Z2675 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z3861,Z7527,(R Z480 u12 12)⟩,⟨(R u93 Z1292 93),(R Z4888 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u106 106),(R Z5601 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2868,(R Z6540 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z714,(R Z4228 u106 106),(R Z7845 u64 64),Z714⟩,⟨Z1407,Z5156,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,Z6793,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z6841,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4286 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u76 Z1451 76),Z5203,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5863 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3508,(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z163 u12 12)⟩,⟨Z1018,(R (R Z4502 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1606,Z5339,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6170,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3758,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z326 u39 39)⟩,⟨(R u88 Z1178 88),Z4770,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1846,Z5499,Z1846,Z1846⟩,⟨(R u62 Z2752 62),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u76 Z539 76),Z4002,(R Z7607 u104 104),(R u76 Z539 76)⟩,⟨Z1336,Z5077,Z1336,Z1336⟩,⟨Z2211,(R (R Z5644 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u62 Z2965 62),(R Z6606 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z6906,(R u1 Z37 1)⟩,⟨Z907,Z4345,Z907,Z907⟩,⟨(R u93 Z1490 93),Z5236,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5978,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3581,Z7310,Z186⟩,⟨(R u88 Z1034 88),(R Z4561 u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5378,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z6224,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3797,(R (R Z7477 u16 16) u80 80),Z353⟩,⟨(R u88 Z1234 88),(R Z4806 u106 106),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u102 Z1967 102),Z5537,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2808 u39 39),(R Z6400 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u76 Z594 76),Z4138,Z7718,(R u76 Z594 76)⟩,⟨Z1358,Z5111,Z1358,Z1358⟩,⟨Z2239,(R (R Z5699 u60 60) u124 124),Z2239,Z2239⟩,⟨Z3037,Z6680,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R (R Z7053 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z942,Z4398,Z942,Z942⟩,⟨(R u29 Z1508 29),Z5264,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z259,Z3632,(R (R Z7408 u16 16) u80 80),Z259⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨Z1785,(R (R Z5416 u60 60) u124 124),Z1785,Z1785⟩,⟨(R Z2649 u60 60),Z6286,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7500 u64 64),(R u65 Z434 65)⟩,⟨(R u88 Z1250 88),(R (R Z4846 u60 60) u124 124),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2047,(R (R Z5574 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u103 Z2833 103),Z6500,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4186,(R Z7797 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1386,(R (R Z5135 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u45 Z2301 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6779 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z113,Z3463,(R Z7099 u104 104),Z113⟩,⟨Z989,Z4454,Z989,Z989⟩,⟨(R u29 Z1565 29),Z5302,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6084,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z287,Z3689,(R (R Z7440 u16 16) u80 80),Z287⟩,⟨(R u88 Z1135 88),(R (R Z4711 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1823,(R (R Z5451 u60 60) u124 124),Z1823,Z1823⟩,⟨(R Z2679 u124 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z3874,Z7532,(R u76 Z488 76)⟩,⟨Z1309,(R (R Z4898 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2152,(R (R Z5605 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u88 Z2875 88),Z6548,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z720 u80 80),Z4232,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1411,(R Z5177 u106 106),Z1411,Z1411⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5785,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3260,Z6801,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3300,Z6811,(R u1 Z5 1)⟩,⟨(R Z745 u16 16),(R (R Z4243 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1418,Z5183,Z1418,Z1418⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z5843 u106 106),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u65 Z125 65),Z3489,(R Z7150 u104 104),(R u65 Z125 65)⟩,⟨Z998,Z4466,Z998,Z998⟩,⟨(R u93 Z1580 93),Z5309,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6102,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3719,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u102 Z292 102)⟩,⟨Z1146,(R (R Z4728 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1828,(R Z5466 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z502,Z3879,Z7550,Z502⟩,⟨Z1317,Z5060,Z1317,Z1317⟩,⟨Z2161,(R (R Z5614 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2893,Z6562,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,(R Z6856 u104 104),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4298,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),Z5211,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),Z5938,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3528,(R (R Z7271 u64 64) u104 104),(R u76 Z172 76)⟩,⟨Z1023,Z4515,Z1023,Z1023⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5349 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z6192,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z3764,(R (R (R Z7466 u16 16) u80 80) u104 104),Z334⟩,⟨(R u88 Z1184 88),Z4780,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1854,(R (R Z5507 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u102 Z2772 102),Z6360,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u76 Z545 76),Z4030,(R Z7622 u64 64),(R u76 Z545 76)⟩,⟨Z1345,Z5089,Z1345,Z1345⟩,⟨Z2222,(R (R Z5660 u60 60) u124 124),Z2222,Z2222⟩,⟨(R (R Z2996 u106 106) u124 124),Z6630,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R (R Z6936 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z926,(R (R Z4357 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1495 93),Z5243,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5992,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3593,(R Z7372 u104 104),(R u1 Z200 1)⟩,⟨(R u29 Z1051 29),(R Z4649 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1726,(R Z5399 u106 106),Z1726,Z1726⟩,⟨(R u113 Z2604 113),Z6238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3813,(R (R Z7483 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1239 88),(R Z4819 u106 106),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5546,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u103 Z2816 103),(R Z6420 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4164 u106 106),Z7738,(R u76 Z605 76)⟩,⟨Z1368,Z5117,Z1368,Z1368⟩,⟨Z2244,(R Z5710 u106 106),Z2244,Z2244⟩,⟨Z3044,Z6696,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z88,Z3424,(R (R (R Z7074 u16 16) u80 80) u104 104),Z88⟩,⟨Z957,(R (R Z4410 u60 60) u124 124),Z957,Z957⟩,⟨(R u93 Z1529 93),Z5273,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z6036,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3641,(R (R Z7416 u16 16) u80 80),(R Z271 u38 38)⟩,⟨(R Z1116 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1797 103),Z5432,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2654 u60 60),(R (R Z6297 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z455,Z3847,Z7517,Z455⟩,⟨(R u29 Z1255 29),Z4858,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z5581 u60 60) u124 124),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2846,Z6516,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4202,(R Z7809 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1396,Z5143,Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z5768 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3229,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3313 u124 124) u126 126),Z6830,(R u1 Z10 1)⟩,⟨Z750,Z4254,Z750,Z750⟩,⟨(R (R Z1439 u12 12) u60 60),Z5189,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2383 45),(R Z5849 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3496,(R (R Z7188 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1005,(R Z4486 u106 106),Z1005,Z1005⟩,⟨(R u93 Z1590 93),Z5326,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z302,Z3732,(R (R Z7451 u16 16) u80 80),Z302⟩,⟨Z1167,Z4755,Z1167,Z1167⟩,⟨Z1832,(R Z5488 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2720 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,Z3883,(R Z7556 u64 64),Z525⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨Z2193,(R Z5634 u106 106),Z2193,Z2193⟩,⟨(R u113 Z2933 113),Z6576,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,(R Z6861 u104 104),(R u65 Z29 65)⟩,⟨Z894,Z4314,Z894,Z894⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5219 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩⟩,⟨⟨(R u76 Z178 76),Z3538,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u76 Z178 76)⟩,⟨(R u88 Z1027 88),Z4534,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1643 88),(R (R Z5360 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2577 49),Z6206,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3771,(R (R Z7470 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1200,Z4789,Z1200,Z1200⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨(R Z2782 u126 126),Z6378,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z550,(R (R Z4040 u60 60) u124 124),(R Z7697 u104 104),Z550⟩,⟨Z1350,Z5097,Z1350,Z1350⟩,⟨Z2229,(R (R Z5669 u60 60) u124 124),Z2229,Z2229⟩,⟨Z3011,Z6642,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z61,Z3384,(R (R Z6940 u16 16) u80 80),Z61⟩,⟨Z930,Z4366,Z930,Z930⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z6002,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7401 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R Z4659 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,(R (R Z5405 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3820,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u88 Z382 88)⟩,⟨(R u88 Z1243 88),(R Z4831 u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2021 103),(R Z5566 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2823 103),Z6432,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4169,(R (R Z7747 u64 64) u104 104),(R (R u76 Z612 76) u80 80)⟩,⟨Z1375,Z5123,Z1375,Z1375⟩,⟨(R (R Z2268 u12 12) u60 60),Z5716,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3049 u124 124),(R (R Z6716 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,(R (R Z7080 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z967,Z4422,Z967,Z967⟩,⟨(R Z1552 u126 126),(R Z5293 u106 106),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2514 113),Z6060,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3647,(R (R Z7421 u16 16) u80 80),(R u102 Z277 102)⟩,⟨(R Z1121 u24 24),Z4694,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1809 103),Z5438,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2667,(R (R Z6306 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z476,Z3854,Z7522,Z476⟩,⟨(R u93 Z1281 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5594,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6528,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4211,(R Z7831 u64 64),(R Z694 u16 16)⟩,⟨Z1404,(R Z5150 u106 106),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z5773 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3237 u61 61),(R (R Z6790 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R Z6838 u64 64),(R u1 Z16 1)⟩,⟨(R Z774 u80 80),Z4270,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1444,Z5198,Z1444,Z1444⟩,⟨(R u45 Z2395 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z148,Z3503,(R (R Z7196 u16 16) u80 80),Z148⟩,⟨(R Z1015 u24 24),Z4496,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1594 93),Z5335,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z6146,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z317,Z3739,(R (R Z7455 u16 16) u80 80),Z317⟩,⟨(R Z1173 u24 24),(R (R Z4765 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1836,(R Z5493 u106 106),Z1836,Z1836⟩,⟨(R u62 Z2743 62),(R (R Z6342 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z3963 u60 60) u124 124),Z7583,(R Z535 u12 12)⟩,⟨Z1332,Z5072,Z1332,Z1332⟩,⟨Z2205,(R (R Z5640 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u62 Z2952 62),Z6588,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3347,Z6871,(R u65 Z34 65)⟩,⟨Z904,(R Z4341 u106 106),Z904,Z904⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5972 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z183,Z3566,(R (R (R Z7306 u16 16) u64 64) u80 80),Z183⟩,⟨Z1031,(R (R Z4542 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6218,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3793,(R (R Z7474 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u88 Z1231 88),Z4798,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1869 u104 104),Z5531,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2794,Z6389,Z2794,Z2794⟩⟩,⟨⟨Z557,Z4124,(R Z7707 u104 104),Z557⟩,⟨Z1355,(R Z5108 u106 106),Z1355,Z1355⟩,⟨Z2236,(R (R Z5695 u60 60) u124 124),Z2236,Z2236⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R (R Z6944 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z934,Z4379,Z934,Z934⟩,⟨(R u29 Z1505 29),(R Z5261 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2499 49),Z6012,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z250,Z3618,(R (R Z7405 u16 16) u80 80),Z250⟩,⟨(R u93 Z1083 93),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1757 102),Z5411,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2626,Z6272,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z3824,Z7494,(R u1 Z408 1)⟩,⟨(R u88 Z1247 88),Z4838,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5571 u106 106),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6444,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4178 u60 60) u124 124),(R Z7773 u104 104),(R (R u76 Z616 76) u80 80)⟩,⟨Z1381,(R Z5131 u106 106),Z1381,Z1381⟩,⟨(R u76 Z2286 76),(R Z5737 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6761,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,Z7088,(R u1 Z102 1)⟩,⟨Z985,Z4431,Z985,Z985⟩,⟨(R u29 Z1556 29),Z5298,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z6074,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z284,Z3665,(R (R Z7437 u16 16) u80 80),Z284⟩,⟨(R u88 Z1132 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1820,Z5443,Z1820,Z1820⟩,⟨(R Z2676 u124 124),(R (R Z6313 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z481 u12 12),Z3866,Z7528,(R Z481 u12 12)⟩,⟨(R u93 Z1293 93),(R (R Z4891 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z5602,Z2146,Z2146⟩,⟨(R u88 Z2870 88),Z6542,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z715,Z4229,(R Z7851 u64 64),Z715⟩,⟨Z1408,(R Z5173 u106 106),Z1408,Z1408⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z5780 u60 60) u124 124),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3255,Z6795,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z6845,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4290,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u76 Z1453 76),Z5204,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2411 109),Z5865,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z164,Z3512,Z7204,Z164⟩,⟨Z1019,(R (R Z4503 u60 60) u124 124),Z1019,Z1019⟩,⟨(R (R Z1627 u16 16) u24 24),Z5341,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2554 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3759,(R (R (R Z7461 u16 16) u80 80) u104 104),Z328⟩,⟨(R u88 Z1179 88),Z4771,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1847,(R (R Z5500 u60 60) u124 124),Z1847,Z1847⟩,⟨(R Z2757 u38 38),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u76 Z541 76),Z4007,(R Z7609 u104 104),(R u76 Z541 76)⟩,⟨Z1337,Z5083,Z1337,Z1337⟩,⟨Z2212,Z5646,Z2212,Z2212⟩,⟨(R Z2970 u60 60),(R Z6608 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z6911,(R u1 Z38 1)⟩,⟨Z920,Z4346,Z920,Z920⟩,⟨(R u93 Z1491 93),Z5237,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,Z5980,Z2467,Z2467⟩⟩,⟨⟨(R u76 Z187 76),Z3582,Z7311,(R u76 Z187 76)⟩,⟨Z1039,(R (R Z4577 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5379 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6226,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3799,(R (R (R Z7478 u16 16) u64 64) u80 80),Z354⟩,⟨(R u88 Z1235 88),Z4809,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u102 Z1968 102),Z5538,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2810 u39 39),Z6406,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z595 76),Z4142,Z7720,(R u76 Z595 76)⟩,⟨Z1359,(R (R Z5112 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2240,Z5701,Z2240,Z2240⟩,⟨Z3038,(R Z6688 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z7054,(R u65 Z69 65)⟩,⟨Z943,Z4402,Z943,Z943⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5265 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2506 113),Z6022,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3633,(R (R Z7409 u16 16) u80 80),Z261⟩,⟨Z1101,Z4677,Z1101,Z1101⟩,⟨(R Z1787 u39 39),(R Z5424 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2650 u60 60),Z6288,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,Z7512,(R u65 Z440 65)⟩,⟨(R u88 Z1251 88),Z4848,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2048,Z5576,Z2048,Z2048⟩,⟨Z2835,(R Z6504 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4190,(R Z7798 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨(R u45 Z2302 45),Z5746,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6780 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R Z7106 u64 64),(R u65 Z115 65)⟩,⟨Z991,(R (R Z4457 u60 60) u124 124),Z991,Z991⟩,⟨(R u29 Z1566 29),Z5303,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6090,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z288 102),Z3690,(R (R Z7441 u16 16) u80 80),(R u102 Z288 102)⟩,⟨(R u88 Z1136 88),(R (R Z4712 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1824,Z5454,Z1824,Z1824⟩,⟨(R Z2680 u124 124),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z491,Z3875,Z7533,Z491⟩,⟨Z1310,(R (R Z4902 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2156,Z5607,Z2156,Z2156⟩,⟨(R u88 Z2879 88),Z6552,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z721 u80 80),Z4234,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1412,Z5178,Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z6803,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3310,Z6812,(R u1 Z7 1)⟩,⟨(R Z746 u16 16),(R (R Z4244 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1424,(R (R Z5184 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2359 109),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z126 65),Z3491,(R Z7162 u64 64),(R u65 Z126 65)⟩,⟨Z999,Z4470,Z999,Z999⟩,⟨(R u93 Z1581 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3722,(R (R Z7446 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1148,Z4751,Z1148,Z1148⟩,⟨Z1829,Z5468,Z1829,Z1829⟩,⟨(R u49 Z2693 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3880,(R Z7551 u64 64),(R Z510 u106 106)⟩,⟨Z1321,Z5062,Z1321,Z1321⟩,⟨Z2189,Z5616,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6564,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3328,(R Z6857 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4301 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5215 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5954,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z174,Z3530,Z7280,Z174⟩,⟨Z1024,(R Z4526 u106 106),Z1024,Z1024⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5353,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2574,Z6194,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z335 103),Z3765,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u103 Z335 103)⟩,⟨Z1190,(R (R Z4781 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1858,Z5516,Z1858,Z1858⟩,⟨Z2773,Z6362,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4037 u60 60) u124 124),(R Z7629 u64 64),(R u76 Z546 76)⟩,⟨Z1347,Z5092,Z1347,Z1347⟩,⟨Z2223,Z5662,Z2223,Z2223⟩,⟨(R (R Z2997 u106 106) u126 126),Z6632,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R (R Z6937 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z927,(R (R Z4358 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1498 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5994,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z207 1),Z3594,(R Z7374 u104 104),(R u1 Z207 1)⟩,⟨(R u29 Z1056 29),(R Z4650 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1733 u38 38),(R (R (R Z5400 u60 60) u106 106) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3816,(R (R Z7484 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1240 88),(R (R Z4823 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5547,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u103 Z2819 103),Z6424,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z606 76),Z4165,(R Z7741 u104 104),(R u76 Z606 76)⟩,⟨Z1369,(R Z5120 u106 106),Z1369,Z1369⟩,⟨Z2247,Z5712,Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z6704,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,(R (R Z7076 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z959,(R (R Z4411 u60 60) u124 124),Z959,Z959⟩,⟨(R u93 Z1531 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3642,(R (R Z7417 u16 16) u80 80),(R Z273 u38 38)⟩,⟨(R Z1117 u24 24),(R (R Z4684 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1798 103),Z5433,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2660,(R (R Z6298 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z459,Z3848,Z7519,Z459⟩,⟨(R u29 Z1260 29),(R Z4861 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5585 u60 60) u124 124),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2852,Z6518,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4204,(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z5769 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6786 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3314 u126 126),(R Z6831 u104 104),(R u1 Z11 1)⟩,⟨(R Z771 u80 80),Z4258,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1440,(R (R Z5191 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3498,(R (R Z7192 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1009,Z4493,Z1009,Z1009⟩,⟨(R u93 Z1591 93),Z5327,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z305,Z3733,(R (R (R Z7452 u16 16) u64 64) u80 80),Z305⟩,⟨(R Z1169 u24 24),Z4758,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1833,(R Z5489 u106 106),Z1833,Z1833⟩,⟨(R Z2731 u101 101),(R (R Z6338 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z530,Z3884,Z7564,Z530⟩,⟨Z1328,Z5068,Z1328,Z1328⟩,⟨Z2197,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z6578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,(R (R Z6862 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z896,Z4318,Z896,Z896⟩,⟨(R u93 Z1484 93),Z5221,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2440,Z5966,Z2440,Z2440⟩⟩,⟨⟨Z180,Z3540,(R (R Z7300 u16 16) u80 80),Z180⟩,⟨(R u88 Z1028 88),Z4536,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1647 88),Z5362,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2578 49),Z6208,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R (R Z7471 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u88 Z1228 88),(R Z4792 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1865 u104 104),Z5527,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,Z6384,Z2787,Z2787⟩⟩,⟨⟨Z551,Z4045,Z7699,Z551⟩,⟨Z1352,Z5098,Z1352,Z1352⟩,⟨Z2230,(R Z5688 u106 106),Z2230,Z2230⟩,⟨Z3012,Z6648,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R (R Z6941 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z931,Z4370,Z931,Z931⟩,⟨(R u29 Z1502 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6004,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3614,(R (R Z7402 u16 16) u80 80),(R Z244 u101 101)⟩,⟨(R u93 Z1076 93),(R (R (R Z4661 u60 60) u106 106) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1750 102),Z5407,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2615 113),Z6266,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3821,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u88 Z385 88)⟩,⟨(R u88 Z1244 88),Z4834,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u103 Z2022 103),(R Z5567 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),Z6434,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4170,Z7748,(R (R u76 Z613 76) u80 80)⟩,⟨Z1376,(R (R Z5124 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2273,(R Z5732 u106 106),Z2273,Z2273⟩,⟨(R Z3050 u124 124),(R (R Z6733 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z979,Z4425,Z979,Z979⟩,⟨Z1553,(R Z5294 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6062,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3649,(R (R (R Z7422 u16 16) u64 64) u80 80),Z281⟩,⟨(R u88 Z1122 88),(R (R Z4697 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1815,Z5439,Z1815,Z1815⟩,⟨Z2670,(R (R Z6308 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z477,Z3855,Z7524,Z477⟩,⟨(R u93 Z1286 93),(R Z4885 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6534,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4214,Z7840,(R Z695 u16 16)⟩,⟨Z1405,Z5153,Z1405,Z1405⟩,⟨(R u109 Z2321 109),Z5774,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,(R (R Z6791 u16 16) u80 80),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z6839,(R u1 Z18 1)⟩,⟨Z776,Z4274,Z776,Z776⟩,⟨(R u76 Z1445 76),(R Z5201 u106 106),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2398 45),Z5859,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z160,Z3505,(R (R Z7199 u16 16) u80 80),Z160⟩,⟨(R u88 Z1016 88),Z4498,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1595 93),Z5336,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),Z6158,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3741,(R (R Z7458 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u88 Z1175 88),Z4767,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨(R u62 Z2745 62),(R (R Z6344 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z536 u12 12),Z3986,(R Z7587 u64 64),(R Z536 u12 12)⟩,⟨Z1333,Z5075,Z1333,Z1333⟩,⟨Z2209,Z5642,Z2209,Z2209⟩,⟨(R u62 Z2953 62),Z6596,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R Z6873 u64 64),Z35⟩,⟨Z905,(R Z4342 u106 106),Z905,Z905⟩,⟨(R u93 Z1488 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5974,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z184 76),Z3572,Z7307,(R u76 Z184 76)⟩,⟨(R u88 Z1032 88),(R (R Z4543 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5370 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6220,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3794,(R (R Z7475 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R u88 Z1232 88),Z4800,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1870 u104 104),Z5532,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2796,Z6392,Z2796,Z2796⟩⟩,⟨⟨Z564,Z4126,(R Z7709 u104 104),Z564⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2237,Z5697,Z2237,Z2237⟩,⟨(R Z3020 u60 60),(R Z6672 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z936,Z4382,Z936,Z936⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2501 49),Z6016,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z255,Z3619,(R (R Z7406 u16 16) u80 80),Z255⟩,⟨(R u93 Z1088 93),(R Z4670 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1762 u106 106),(R (R Z5412 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2628,Z6282,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3825,Z7495,(R u1 Z414 1)⟩,⟨(R u88 Z1248 88),Z4839,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5572,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2831,(R Z6448 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4179 u60 60) u124 124),Z7784,(R (R u76 Z617 76) u80 80)⟩,⟨Z1382,Z5132,Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u124 124),Z5739,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6766,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3460,Z7089,(R u1 Z103 1)⟩,⟨Z986,Z4445,Z986,Z986⟩,⟨(R u29 Z1557 29),Z5299,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6078,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3668,(R (R Z7438 u16 16) u80 80),Z285⟩,⟨(R u88 Z1133 88),Z4708,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1821,(R Z5447 u106 106),Z1821,Z1821⟩,⟨Z2677,(R (R Z6314 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z483 u12 12),Z3868,Z7529,(R Z483 u12 12)⟩,⟨Z1304,(R (R Z4895 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2150,Z5603,Z2150,Z2150⟩,⟨Z2871,Z6544,Z2871,Z2871⟩⟩,⟨⟨(R Z718 u80 80),Z4230,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1409,(R Z5174 u106 106),Z1409,Z1409⟩,⟨Z2329,Z5782,Z2329,Z2329⟩,⟨Z3257,Z6799,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R Z6848 u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4293,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u76 Z1456 76),(R (R Z5205 u60 60) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2412 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3524,Z7206,(R Z165 u12 12)⟩,⟨(R u88 Z1020 88),(R (R Z4504 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5342,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3761,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u103 Z330 103)⟩,⟨(R u88 Z1180 88),Z4773,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1848,Z5502,Z1848,Z1848⟩,⟨(R u102 Z2763 102),Z6350,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4021 u106 106),(R (R Z7611 u64 64) u104 104),(R u76 Z542 76)⟩,⟨Z1341,Z5084,Z1341,Z1341⟩,⟨Z2217,(R (R Z5647 u60 60) u124 124),Z2217,Z2217⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6612 u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R (R Z6932 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z921,Z4350,Z921,Z921⟩,⟨(R u93 Z1492 93),(R Z5240 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,Z5986,Z2473,Z2473⟩⟩,⟨⟨Z190,Z3585,Z7314,Z190⟩,⟨Z1042,(R (R Z4578 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5381,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2600,Z6228,Z2600,Z2600⟩⟩,⟨⟨Z357,Z3800,(R (R Z7480 u16 16) u80 80),Z357⟩,⟨(R u88 Z1236 88),(R (R Z4810 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u102 Z1969 102),(R (R Z5539 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2811 u39 39),Z6408,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u76 Z599 76),Z4146,(R Z7722 u64 64),(R u76 Z599 76)⟩,⟨Z1360,Z5114,Z1360,Z1360⟩,⟨Z2241,(R (R Z5702 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3041,Z6690,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3415,(R (R Z7068 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z953,Z4404,Z953,Z953⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5267,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z264,Z3635,(R (R (R Z7410 u16 16) u64 64) u80 80),Z264⟩,⟨Z1102,Z4680,Z1102,Z1102⟩,⟨(R Z1788 u39 39),Z5425,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2651,(R (R Z6293 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z7513,(R u65 Z441 65)⟩,⟨(R u88 Z1252 88),(R Z4852 u106 106),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2049,Z5577,Z2049,Z2049⟩,⟨Z2840,Z6508,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4194,(R (R Z7802 u64 64) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1391,Z5138,Z1391,Z1391⟩,⟨(R u45 Z2305 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6782 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R Z7120 u104 104),(R u65 Z116 65)⟩,⟨Z992,(R (R Z4458 u60 60) u124 124),Z992,Z992⟩,⟨(R u29 Z1567 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6092,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3691,(R (R Z7442 u16 16) u80 80),(R u102 Z289 102)⟩,⟨(R u88 Z1137 88),Z4718,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1825,(R Z5457 u106 106),Z1825,Z1825⟩,⟨Z2681,(R (R Z6322 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z496 76),Z3876,Z7536,(R u76 Z496 76)⟩,⟨Z1311,Z5057,Z1311,Z1311⟩,⟨Z2157,(R Z5610 u106 106),Z2157,Z2157⟩,⟨(R u88 Z2881 88),Z6554,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z722,Z4238,Z722,Z722⟩,⟨Z1413,Z5179,Z1413,Z1413⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5839 u106 106),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3263,(R Z6805 u64 64),Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39439 ok39439)
