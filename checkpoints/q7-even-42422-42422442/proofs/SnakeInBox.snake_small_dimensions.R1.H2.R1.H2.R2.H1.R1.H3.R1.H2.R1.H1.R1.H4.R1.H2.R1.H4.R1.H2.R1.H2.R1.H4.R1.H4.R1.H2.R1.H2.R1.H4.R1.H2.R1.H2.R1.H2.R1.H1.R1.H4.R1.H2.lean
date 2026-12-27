import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s18437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641602578033813061672) (lf 57349) (lf 57349)) (node (lf 11745435793) (lf 9002902902068126203924) (lf 11745435793) (lf 11745435793)) (lf 15101321425) (lf 3293443)) (node (node (lf 40134926016521) (lf 1080981570527821910) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953559213) (lf 129755526299716) (lf 12953559213) (lf 12953559213)) (lf 16577781927) (lf 3228009)) (node (node (lf 5704687637) (lf 1130511268676403222) (lf 5704687637) (lf 5704687637)) (lf 936859236700815496) (lf 16040943791) (lf 105564660326444)) (node (node (lf 8412526040113556504708) (lf 16846340214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12544308438262509879316) (lf 8121147507) (lf 9298275985030361579536))) (node (node (node (lf 1335435) (lf 1008911880922333224) (lf 1335435) (lf 1335435)) (node (lf 1080969475229286544) (lf 17181098006) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 1892547) (lf 3490077)) (node (node (lf 11476787339) (lf 1135030264285593696) (lf 11476787339) (lf 11476787339)) (node (lf 1613893) (lf 9076870049835984470086) (lf 1613893) (lf 1613893)) (lf 132506789404873) (lf 3342711)) (node (node (lf 12282159239) (lf 1130511269750145062) (lf 12282159239) (lf 12282159239)) (lf 129757137633420) (lf 141303419347177) (lf 116561118781524)) (node (node (lf 57727112241189) (lf 8560027915313891016712) (lf 57727112241189) (lf 57727112241189)) (lf 135804116164759) (lf 66528440393833) (lf 1008900885134966828))) (node (node (node (lf 10000343173) (lf 9298059827641410191404) (lf 10000343173) (lf 10000343173)) (node (lf 103915996881045) (lf 135250937036836) (lf 103915996881045) (lf 103915996881045)) (lf 7852564549) (lf 3350935)) (node (node (lf 10671480967) (lf 1130534357481406472) (lf 10671480967) (lf 10671480967)) (node (lf 12027736550504384708614) (lf 1153052362060709992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9150666052579047833768) (lf 105564056190992)) (node (node (lf 19059671060) (lf 138005084799032) (lf 19059671060) (lf 19059671060)) (lf 53331750363153) (lf 68727329415253) (lf 1117024657037197347)) (node (node (lf 128104447385737) (lf 135249057988616) (lf 128104447385737) (lf 128104447385737)) (lf 1827027) (lf 2056427) (lf 954862087652933684))) (node (node (node (lf 2617434119) (lf 105565331554356) (lf 2617434119) (lf 2617434119)) (node (lf 135252212498582) (lf 1071965570347876408) (lf 135252212498582) (lf 135252212498582)) (lf 7047274567) (lf 3359067)) (node (node (lf 114908697059465) (lf 140747891376140) (lf 114908697059465) (lf 114908697059465)) (lf 44535120437257) (lf 16175177957) (lf 123158389833824)) (node (node (lf 1368227) (lf 1130533262130511942) (lf 1368227) (lf 1368227)) (lf 16174948497) (lf 139104933028053) (lf 7379454313390888255504)) (node (node (lf 15906218125) (lf 91268994875406) (lf 15906218125) (lf 15906218125)) (lf 16980353237) (lf 141304224751809) (lf 1008916278297755720)))) (node (node (node (node (lf 548871) (lf 819754099502645288) (lf 548871) (lf 548871)) (node (lf 16174669969) (lf 127553281785876) (lf 16174669969) (lf 16174669969)) (lf 17248821457) (lf 3482023)) (node (node (lf 9740205152083120300036) (lf 963880284305670216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16980091053) (lf 17181474884) (lf 16980091053) (lf 16980091053)) (lf 66527500738633) (lf 3178861)) (node (node (lf 14295408773) (lf 1130538756467507222) (lf 14295408773) (lf 14295408773)) (lf 1486246156182241290) (lf 62129856946281) (lf 12215238819)) (node (node (lf 1324114368157466630) (lf 140754334580840) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 134704470204565) (lf 136905775538391) (lf 105564391850024))) (node (node (node (lf 1089541) (lf 105564794617900) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 936838887815708708) (lf 12282388627) (lf 12282388627)) (lf 1925283) (lf 3260709)) (node (node (lf 3020038157) (lf 698136016694919176) (lf 3020038157) (lf 3020038157)) (node (lf 14295834821) (lf 17181573200) (lf 14295834821) (lf 14295834821)) (lf 132506789388489) (lf 3219847)) (node (node (lf 118209782145171) (lf 16845684774) (lf 118209782145171) (lf 118209782145171)) (lf 14966988943) (lf 16175177937) (lf 123158390112352)) (node (node (lf 31338833158153) (lf 8560036922513145774088) (lf 31338833158153) (lf 31338833158153)) (lf 999917328870719638) (lf 1693419988264583272) (lf 98967724736564))) (node (node (node (lf 11074117765) (lf 105565197287476) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574692) (lf 1044926379994841126) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443580645) (lf 3162439)) (node (node (lf 1187857) (lf 698139315498287116) (lf 1187857) (lf 1187857)) (lf 127008023060679) (lf 7449960523) (lf 1134996725959720976)) (node (node (lf 999886538786652302) (lf 1130517868833275972) (lf 999886538786652302) (lf 999886538786652302)) (lf 1843409) (lf 66528305913909) (lf 810734804009386000)) (node (node (lf 11611234443) (lf 1153012773467504652) (lf 11611234443) (lf 11611234443)) (lf 1728667) (lf 1711436585663037532) (lf 1135006072748081204))) (node (node (node (lf 10134560903) (lf 963875885453852724) (lf 10134560903) (lf 10134560903)) (node (lf 1405189058262892584) (lf 1071971067906097208) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 7449927719) (lf 3408225)) (node (node (lf 9731940489) (lf 936833944174329870) (lf 9731940489) (lf 9731940489)) (lf 12101532530700077006856) (lf 16175177901) (lf 138549405139068)) (node (node (lf 88253503491431971867082756) (lf 13959913552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14430150867) (lf 136905641074869) (lf 1135002773273673744)) (node (node (lf 11745452175) (lf 114358739402766) (lf 11745452175) (lf 11745452175)) (lf 778327) (lf 141303956250849) (lf 1008922875367522388)))) (node (node (node (node (lf 1204357) (lf 9150395800859894513704) (lf 1204357) (lf 1204357)) (node (lf 16174817453) (lf 7305658333195195957270) (lf 16174817453) (lf 16174817453)) (lf 106994141370981130044981282) (lf 3293449)) (node (node (lf 13490004101) (lf 1080980471687282772) (lf 13490004101) (lf 13490004101)) (node (lf 1597507) (lf 127556637229126) (lf 1597507) (lf 1597507)) (lf 62129453998121) (lf 3342703)) (node (node (lf 1237015) (lf 137999715598372) (lf 1237015) (lf 1237015)) (lf 14832771213) (lf 1657386792527921232) (lf 131954482987120)) (node (node (lf 6715398561535624495238) (lf 140754334695542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1098995421161226388) (lf 136905775308983) (lf 1134999475678314536))) (node (node (node (lf 4630585349) (lf 900819992575541292) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 107763145932836) (lf 31339638464533) (lf 31339638464533)) (lf 1876069) (lf 3260711)) (node (node (lf 774698310208405636) (lf 85221278416904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 14295801989) (lf 129757942218856) (lf 14295801989) (lf 14295801989)) (lf 128108474212521) (lf 3506557)) (node (node (lf 10134659209) (lf 1130537658029604902) (lf 10134659209) (lf 10134659209)) (lf 16040845455) (lf 17248952529) (lf 138551552901244)) (node (node (lf 11342766245) (lf 107761266884616) (lf 11342766245) (lf 11342766245)) (lf 9076798001593970114710) (lf 141303956300009) (lf 116559910781012))) (node (node (node (lf 13221798021) (lf 109964049104968) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675319459988) (lf 1153030367398641702) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15906676933) (lf 3342663)) (node (node (lf 44531361882121) (lf 85221546852364) (lf 44531361882121) (lf 44531361882121)) (lf 1646665) (lf 68727060930667) (lf 98966986539060)) (node (node (lf 15101075615) (lf 1130533261996294212) (lf 15101075615) (lf 15101075615)) (lf 16174948553) (lf 112434528969722038816768052) (lf 954849992085504016)) (node (node (lf 15771984011) (lf 108861046964236) (lf 15771984011) (lf 15771984011)) (lf 794717) (lf 9445872513900345131228) (lf 109964048973896))) (node (node (node (lf 11208351879) (lf 1135012671294242868) (lf 11208351879) (lf 11208351879)) (node (lf 2056381) (lf 16509747256) (lf 2056381) (lf 2056381)) (lf 16040927463) (lf 3514795)) (node (node (lf 14026940553) (lf 1130493676355878932) (lf 14026940553) (lf 14026940553)) (lf 128107132035271) (lf 16980484269) (lf 107214062026792)) (node (node (lf 99517145063557) (lf 140754334384208) (lf 99517145063557) (lf 99517145063557)) (lf 14430134419) (lf 134705544077493) (lf 9297969740255699828752)) (node (node (lf 96218744414351) (lf 82473304375316) (lf 96218744414351) (lf 96218744414351)) (lf 14967038111) (lf 1157563659344281792) (lf 1080981568917209174)))) (node (node (node (node (lf 1204359) (lf 1080963977402253352) (lf 1204359) (lf 1204359)) (node (lf 864786797510852752) (lf 114359276273686) (lf 864786797510852752) (lf 864786797510852752)) (lf 1876163) (lf 3457297)) (node (node (lf 1138699) (lf 1080981571198910550) (lf 1138699) (lf 1138699)) (node (lf 680003) (lf 17181491270) (lf 680003) (lf 680003)) (lf 108807751456828358694338600) (lf 3178869)) (node (node (lf 14429642899) (lf 140748495478820) (lf 14429642899) (lf 14429642899)) (lf 129757137731780) (lf 16175194345) (lf 1008913530995081268)) (node (node (lf 8486322024707295297670) (lf 7305586267904576503816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65426780905495) (lf 1117028513516011702) (lf 105564660285484))) (node (node (node (lf 2483200005) (lf 963875884916981804) (lf 2483200005) (lf 2483200005)) (node (lf 1387172460663054372) (lf 114360215797796) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 7047258149) (lf 3178809)) (node (node (lf 96217938911371) (lf 10402988040) (lf 96217938911371) (lf 96217938911371)) (node (lf 56630687899719) (lf 17181769832) (lf 56630687899719) (lf 56630687899719)) (lf 9150666052579048063176) (lf 116561319460899)) (node (node (lf 1302683) (lf 138002668585016) (lf 1302683) (lf 1302683)) (lf 130856783577230) (lf 16443662547) (lf 1080980471888609364)) (node (node (lf 15637749927) (lf 114358336749576) (lf 15637749927) (lf 15637749927)) (lf 1827037) (lf 140754200477928) (lf 136351120081016))) (node (node (node (lf 1543577607) (lf 131954281660528) (lf 1543577607) (lf 1543577607)) (node (lf 135801968320663) (lf 17181229094) (lf 135801968320663) (lf 135801968320663)) (lf 15369543845) (lf 3391829)) (node (node (lf 79724190736521) (lf 1130533258238197772) (lf 79724190736521) (lf 79724190736521)) (lf 57729796874311) (lf 16175177963) (lf 109964250300488)) (node (node (lf 123158188507280) (lf 140754334285892) (lf 123158188507280) (lf 123158188507280)) (lf 15101206729) (lf 139104664576213) (lf 1116979578671136784)) (node (node (lf 11611234445) (lf 1153049057351761932) (lf 11611234445) (lf 11611234445)) (lf 15101305045) (lf 9335178535360133824700) (lf 131954281529456))) (node (node (node (lf 13356032135) (lf 117660630564950) (lf 13356032135) (lf 13356032135)) (node (lf 2056363) (lf 108864805060676) (lf 2056363) (lf 2056363)) (lf 16577847527) (lf 3309923)) (node (node (lf 14161191059) (lf 1130538756333289492) (lf 14161191059) (lf 14161191059)) (lf 114912455598217) (lf 1648379043718709350) (lf 1080956277062172707)) (node (node (lf 6641602578041397330052) (lf 16846258284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 64327135158341) (lf 9150688575524852891828) (lf 1008911879311720464)) (node (node (lf 12953444525) (lf 7305793440084505690132) (lf 12953444525) (lf 12953444525)) (lf 193520556818524) (lf 3187075) (lf 1135030262003892320))))) (node (node (node (node (node (lf 155653) (lf 819749701456068648) (lf 155653) (lf 155653)) (node (lf 16174669993) (lf 114359142055956) (lf 16174669993) (lf 16174669993)) (lf 17248821471) (lf 3326211)) (node (node (lf 9740061023700435124228) (lf 1080987068085960800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16980123837) (lf 130855037943876) (lf 16980123837) (lf 16980123837)) (lf 15503777959) (lf 3260777)) (node (node (lf 12147925139) (lf 1130512368188047382) (lf 12147925139) (lf 12147925139)) (lf 1044945627757707400) (lf 16040911023) (lf 1008900885470511148)) (node (node (lf 1368103) (lf 2097307) (lf 1368103) (lf 1368103)) (lf 102762974726246480931749908) (lf 8121147479) (lf 774711505488019496))) (node (node (node (lf 1597579) (lf 8855392010868080934952) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 747687701855387684) (lf 12282405043) (lf 12282405043)) (lf 1892515) (lf 3522845)) (node (node (lf 765696608578928779) (lf 1135043458425127032) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11953940559313576148996) (lf 1153055658313941062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132506789404841) (lf 3424633)) (node (node (lf 14429642887) (lf 1130512369261789222) (lf 14429642887) (lf 14429642887)) (lf 16040730823) (lf 132507057856721) (lf 116561320345684)) (node (node (lf 31338833174537) (lf 1153011673687425032) (lf 31338833174537) (lf 31338833174537)) (lf 135804653068487) (lf 66528440393785) (lf 1080958479173025836))) (node (node (node (lf 11074084997) (lf 8265105209906579554348) (lf 11074084997) (lf 11074084997)) (node (lf 134702859460757) (lf 17181212708) (lf 134702859460757) (lf 134702859460757)) (lf 7852564517) (lf 3547567)) (node (node (lf 11745222791) (lf 1130538755527983112) (lf 11745222791) (lf 11745222791)) (node (lf 14430052551) (lf 1153056760107286632) (lf 14430052551) (lf 14430052551)) (lf 9150666052578913616040) (lf 1008895936393117712)) (node (node (lf 19059671052) (lf 17181139000) (lf 19059671052) (lf 19059671052)) (lf 62127843385361) (lf 68727329415221) (lf 756691608480841744)) (node (node (lf 15637749897) (lf 17180983304) (lf 15637749897) (lf 15637749897)) (lf 2056415) (lf 2072701) (lf 1008905283181477940))) (node (node (node (lf 4764917767) (lf 900819993112412212) (lf 4764917767) (lf 4764917767)) (node (lf 66524279119913) (lf 140750776483896) (lf 66524279119913) (lf 66524279119913)) (lf 7047274535) (lf 3391835)) (node (node (lf 1187983) (lf 140754333827084) (lf 1187983) (lf 1187983)) (lf 57729259970569) (lf 132507057823917) (lf 131952335372400)) (node (node (lf 1400995) (lf 1130534361642156102) (lf 1400995) (lf 1400995)) (lf 132506252353737) (lf 139104933028021) (lf 810743600102408208)) (node (node (lf 130303739076749) (lf 140747018272782) (lf 130303739076749) (lf 130303739076749)) (lf 2072797) (lf 141304224686305) (lf 1080973872335814728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790095776350248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953428137) (lf 134150351650836) (lf 12953428137) (lf 12953428137)) (lf 1153045214564942032) (lf 3514795)) (node (node (lf 11342520455) (lf 1008916280579457096) (lf 11342520455) (lf 11342520455)) (node (lf 1135012671898681516) (lf 1153049061109858372) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 57731139051561) (lf 3244397)) (node (node (lf 14295670933) (lf 747687708499165220) (lf 14295670933) (lf 14295670933)) (lf 15906513093) (lf 62129856913489) (lf 12886327459)) (node (node (lf 100617059377319) (lf 1130537662727225452) (lf 100617059377319) (lf 100617059377319)) (lf 1098999269653364932) (lf 136905775538359) (lf 900812295054622760))) (node (node (node (lf 872488965) (lf 864790096044785708) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 11006312484) (lf 16308953267) (lf 16308953267)) (lf 1990851) (lf 3309861)) (node (node (lf 11610988683) (lf 738675560167014408) (lf 11610988683) (lf 11610988683)) (node (lf 15369576645) (lf 8781695128555888640080) (lf 15369576645) (lf 15369576645)) (lf 132506789388457) (lf 3391869)) (node (node (lf 118209782210711) (lf 1130531060959739942) (lf 118209782210711) (lf 118209782210711)) (lf 16040730767) (lf 141303419314385) (lf 131954281570416)) (node (node (lf 57728185999397) (lf 1153012773199069192) (lf 57728185999397) (lf 57728185999397)) (lf 1108007568553951382) (lf 1693419988264484920) (lf 12215238814))) (node (node (node (lf 13221601413) (lf 12886393006) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675319574676) (lf 140748628885542) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15638241477) (lf 3211591)) (node (node (lf 9346855575561) (lf 1130484879725854732) (lf 9346855575561) (lf 9346855575561)) (lf 15503909063) (lf 16040960235) (lf 1135014318145765392)) (node (node (lf 1302673) (lf 13154607172) (lf 1302673) (lf 1302673)) (lf 1974481) (lf 68727329169461) (lf 100066162507792)) (node (node (lf 15772000427) (lf 9395699724) (lf 15772000427) (lf 15772000427)) (lf 1126021967398977690) (lf 141304224719085) (lf 12886392990))) (node (node (node (lf 11208302727) (lf 1008911881727639604) (lf 11208302727) (lf 11208302727)) (node (lf 1548467) (lf 140751447654456) (lf 1548467) (lf 1548467)) (lf 7986798663) (lf 3440993)) (node (node (lf 1187981) (lf 10403037198) (lf 1187981) (lf 1187981)) (lf 114912455614661) (lf 16980484325) (lf 138551552622716)) (node (node (lf 88255274414894044227608610) (lf 16846028880) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 16309199059) (lf 139104664461525) (lf 864790094165737488)) (node (node (lf 11745419407) (lf 127552879132686) (lf 11745419407) (lf 11745419407)) (lf 15101321431) (lf 141303956250817) (lf 1080980469405581396)))) (node (node (node (node (lf 1335429) (lf 9297969753449839362088) (lf 1335429) (lf 1335429)) (node (lf 16174653585) (lf 91269531746326) (lf 16174653585) (lf 16174653585)) (lf 1892581) (lf 3326217)) (node (node (lf 13490069641) (lf 1117009268706312276) (lf 13490069641) (lf 13490069641)) (node (lf 565315) (lf 130855172161606) (lf 565315) (lf 565315)) (lf 108807751488355205487820872) (lf 3408241)) (node (node (lf 1252047976952643590) (lf 11007123492) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 15906513037) (lf 132507192107241) (lf 138550143377532)) (node (node (lf 8486322024707362447522) (lf 1152998479547695112) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1098999269653250196) (lf 135805189939383) (lf 95669055635500))) (node (node (node (lf 1409392645) (lf 1008906383632629804) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 108862657576996) (lf 64325255864357) (lf 64325255864357)) (lf 7315726437) (lf 3309863)) (node (node (lf 1171471) (lf 1130511267736879112) (lf 1171471) (lf 1171471)) (node (lf 15369543813) (lf 130857453863016) (lf 15369543813) (lf 15369543813)) (lf 136905372803273) (lf 3539325)) (node (node (lf 1237129) (lf 1130538757541249062) (lf 1237129) (lf 1237129)) (lf 130856783577286) (lf 1990771) (lf 1135017070347386952)) (node (node (lf 92919941079177) (lf 1153029265873731592) (lf 92919941079177) (lf 92919941079177)) (lf 778333) (lf 141303956283625) (lf 117659422408790))) (node (node (node (lf 7231862348606289805445) (lf 116561118871636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617327796375) (lf 114360350015526) (lf 100617327796375) (lf 100617327796375)) (lf 15906676901) (lf 3457353)) (node (node (lf 1224988445433233416) (lf 936833944040112140) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 44535120453701) (lf 68727060930661) (lf 12886237342)) (node (node (lf 1581201) (lf 1130534361507938372) (lf 1581201) (lf 1581201)) (lf 14027399313) (lf 139104933028083) (lf 963857191340261392)) (node (node (lf 1417261) (lf 1153030365653811212) (lf 1417261) (lf 1417261)) (lf 8389369941) (lf 9445872513900345131196) (lf 116561118740564))) (node (node (node (lf 13355835527) (lf 9150485879449511854132) (lf 13355835527) (lf 13355835527)) (node (lf 1466539) (lf 2097208) (lf 1466539) (lf 1466539)) (lf 16577798375) (lf 3539297)) (node (node (lf 1712273) (lf 137998641856532) (lf 1712273) (lf 1712273)) (lf 114912455614601) (lf 9298240007368016167084) (lf 810740302842593320)) (node (node (lf 125906229469349) (lf 15570526312) (lf 125906229469349) (lf 125906229469349)) (lf 16309182611) (lf 9298276040563618513108) (lf 105565331259408)) (node (node (lf 131403384938639) (lf 90169885884436) (lf 131403384938639) (lf 131403384938639)) (lf 1826975) (lf 1157563659344150720) (lf 1135024764445753430)))) (node (node (node (node (lf 1335431) (lf 1116992774421282856) (lf 1335431) (lf 1335431)) (node (lf 1080959579624636560) (lf 127553416003606) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 1876131) (lf 3522833)) (node (node (lf 1006739467) (lf 1117010368217940054) (lf 1006739467) (lf 1006739467)) (node (lf 1614019) (lf 8781695123058330501190) (lf 1614019) (lf 1614019)) (lf 108807751488355205487591464) (lf 3195253)) (node (node (lf 10671546503) (lf 140754334023716) (lf 10671546503) (lf 10671546503)) (lf 120960239304844) (lf 141303419363537) (lf 116561320263764)) (node (node (lf 1384489) (lf 82472499068936) (lf 1384489) (lf 1384489)) (lf 12618104422856248672326) (lf 1117028512710705334) (lf 900814494077878316))) (node (node (node (lf 4630683653) (lf 1008911881190768684) (lf 4630683653) (lf 4630683653)) (node (lf 99517816152213) (lf 8560226089090658467876) (lf 99517816152213) (lf 99517816152213)) (lf 7852630117) (lf 3211577)) (node (node (lf 10671480971) (lf 16845438984) (lf 10671480971) (lf 10671480971)) (node (lf 12027664485213765386246) (lf 17181802604) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9150666052579048063144) (lf 117660831105059)) (node (node (lf 1269907) (lf 1269816) (lf 1269907) (lf 1269907)) (lf 130856783495310) (lf 16577880275) (lf 1008923977362178134)) (node (node (lf 128104447402121) (lf 127552476479496) (lf 128104447402121) (lf 128104447402121)) (lf 1810643) (lf 140754200461544) (lf 138550143336572))) (node (node (node (lf 2617319431) (lf 136352328171640) (lf 2617319431) (lf 2617319431)) (node (lf 100617260679318) (lf 1153049059096592422) (lf 100617260679318) (lf 100617260679318)) (lf 1892455) (lf 3424597)) (node (node (lf 9731956877) (lf 1130537656284774412) (lf 9731956877) (lf 9731956877)) (lf 44535120453641) (lf 132507057873069) (lf 116559172583508)) (node (node (lf 303139) (lf 13288824902) (lf 303139) (lf 303139)) (lf 16174948553) (lf 139104664576181) (lf 1134993977180651536)) (node (node (lf 12684992677) (lf 1153051256375050252) (lf 12684992677) (lf 12684992677)) (lf 1843421) (lf 210014640652382) (lf 136352328040568))) (node (node (node (lf 1122313) (lf 123158188703840) (lf 1122313) (lf 1122313)) (node (lf 2056347) (lf 1153030369411907652) (lf 2056347) (lf 2056347)) (lf 16040911047) (lf 3342691)) (node (node (lf 14161207443) (lf 140747891441684) (lf 14161207443) (lf 14161207443)) (lf 128106595131529) (lf 16175194347) (lf 1080956277062393896)) (node (node (lf 8412526040113757855906) (lf 15973179502) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 64327135043605) (lf 9298262528114529304756) (lf 1135012668878323728)) (node (node (lf 11745468561) (lf 107762072190996) (lf 11745468561) (lf 11745468561)) (lf 1585320401457348688) (lf 3219847) (lf 1117024659587399792))))) (node (node (node (node (node (lf 90119) (lf 7379472340983537303592) (lf 90119) (lf 90119)) (node (lf 12953444497) (lf 8560226080294565445652) (lf 12953444497) (lf 12953444497)) (lf 15101305041) (lf 3416479)) (node (node (lf 9740205152082650513412) (lf 1135030263614505056) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12685058221) (lf 134153572876356) (lf 12685058221) (lf 12685058221)) (lf 9076870068535266164902) (lf 3309929)) (node (node (lf 14295408787) (lf 16845553686) (lf 14295408787) (lf 14295408787)) (lf 1044949476249747592) (lf 1080995317913796782) (lf 1135001675037114412)) (node (node (lf 10847144904496058220550) (lf 2097403) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 134704470319301) (lf 7986896983) (lf 95668787200040))) (node (node (node (lf 1335443) (lf 9298239969427482083368) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 8560036937906308562980) (lf 12148170899) (lf 12148170899)) (lf 1990891) (lf 3178789)) (node (node (lf 1155085) (lf 8855446079352376918102) (lf 1155085) (lf 1155085)) (node (lf 97926681115941660810297348) (lf 127557308317776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136904835915977) (lf 3449251)) (node (node (lf 14429905047) (lf 1130517866820010022) (lf 14429905047) (lf 14429905047)) (lf 14027382927) (lf 16175177961) (lf 123158188548192)) (node (node (lf 57728185999399) (lf 747672308692598792) (lf 57728185999399) (lf 57728185999399)) (lf 135804116066455) (lf 66528440295481) (lf 1116987276192055340))) (node (node (node (lf 13221568645) (lf 8855446056262632734764) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 1153049058962374692) (lf 134702322458773) (lf 134702322458773)) (lf 6778560549) (lf 3195205)) (node (node (lf 11745353871) (lf 140754333794312) (lf 11745353871) (lf 11745353871)) (lf 15503794375) (lf 7449976939) (lf 1008913528579162128)) (node (node (lf 10671546511) (lf 17181925432) (lf 10671546511) (lf 10671546511)) (lf 62128917192721) (lf 68727597867093) (lf 774706006990356496)) (node (node (lf 1044928033423917192) (lf 1153049057083326472) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1826971) (lf 208915598835804) (lf 1080962877219536948))) (node (node (node (lf 4765048839) (lf 900825490670551092) (lf 4765048839) (lf 4765048839)) (node (lf 171527639564328) (lf 13959299128) (lf 171527639564328) (lf 171527639564328)) (lf 7986864231) (lf 3318163)) (node (node (lf 14026940559) (lf 882790748645785614) (lf 14026940559) (lf 14026940559)) (lf 57729796874249) (lf 16980517101) (lf 131954482856048)) (node (node (lf 1466531) (lf 1130538759688732742) (lf 1466531) (lf 1466531)) (lf 1728595) (lf 136905641205973) (lf 105564794388496)) (node (node (lf 8707709974640019669132) (lf 107761669537806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510338135) (lf 141304224686273) (lf 1117002669354844232)))) (node (node (node (node (lf 1106053) (lf 7379508369780556333096) (lf 1106053) (lf 1106053)) (node (lf 11611218065) (lf 17181081620) (lf 11611218065) (lf 11611218065)) (lf 843877) (lf 3178761)) (node (node (lf 13490004103) (lf 1135017070146060360) (lf 13490004103) (lf 13490004103)) (node (lf 1581245) (lf 114362497499206) (lf 1581245) (lf 1581245)) (lf 66528037642313) (lf 3211631)) (node (node (lf 117110136283269) (lf 1130494776941264932) (lf 117110136283269) (lf 117110136283269)) (lf 14027366541) (lf 62129722695761) (lf 116561320198228)) (node (node (lf 100617059360903) (lf 140754334613612) (lf 100617059360903) (lf 100617059360903)) (lf 990909030104334484) (lf 136905775440087) (lf 1008898686111711272))) (node (node (node (lf 1409359877) (lf 8264952087519248678956) (lf 1409359877) (lf 1409359877)) (node (lf 16308920467) (lf 1044925280483213348) (lf 16308920467) (lf 16308920467)) (lf 1990819) (lf 3162407)) (node (node (lf 11611021453) (lf 747682759421771784) (lf 11611021453) (lf 11611021453)) (node (lf 13490495621) (lf 9076870055333542608976) (lf 13490495621) (lf 13490495621)) (lf 136904835899593) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 1130533259983028262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14966907023) (lf 17248952553) (lf 136352328081528)) (node (node (lf 57727112224777) (lf 1044909887320424456) (lf 57727112224777) (lf 57727112224777)) (lf 1108003719927611542) (lf 141303956300021) (lf 12886327454))) (node (node (node (lf 11074183301) (lf 109963378016328) (lf 11074183301) (lf 11074183301)) (node (lf 1098977826827436180) (lf 107763280150566) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15638241445) (lf 3260743)) (node (node (lf 44531361898509) (lf 738675560435449868) (lf 44531361898509) (lf 44531361898509)) (lf 14430036103) (lf 1126030764565946538) (lf 107213927727148)) (node (node (lf 1581215) (lf 16845930564) (lf 1581215) (lf 1581215)) (lf 1712273) (lf 112434676557187077582389332) (lf 105563720646672)) (node (node (lf 11745452171) (lf 140746884055052) (lf 11745452171) (lf 11745452171)) (lf 6510321749) (lf 141304224653501) (lf 123157517418592))) (node (node (node (lf 13355786375) (lf 1080969475765698612) (lf 13355786375) (lf 13355786375)) (node (lf 1548459) (lf 15570108472) (lf 1548459) (lf 1548459)) (lf 7986798631) (lf 3473761)) (node (node (lf 1187977) (lf 16845488142) (lf 1187977) (lf 1187977)) (lf 128106595147973) (lf 139104127590573) (lf 774711505823563816)) (node (node (lf 88255274378863047984037892) (lf 1130533262801600592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916691) (lf 139104664461493) (lf 7822230214356251344912)) (node (node (lf 16040452263) (lf 17181032462) (lf 16040452263) (lf 16040452263)) (lf 1843423) (lf 141303956119745) (lf 1117009266424610900)))) (node (node (node (node (lf 1597573) (lf 900819992307105832) (lf 1597573) (lf 1597573)) (node (lf 16174817449) (lf 10066788374) (lf 16174817449) (lf 16174817449)) (lf 1925349) (lf 3162383)) (node (node (lf 13490266249) (lf 1135023667215827028) (lf 13490266249) (lf 13490266249)) (node (lf 581699) (lf 134153707094086) (lf 581699) (lf 581699)) (lf 108807751488355205487820840) (lf 3457393)) (node (node (lf 10671546515) (lf 16845668388) (lf 10671546515) (lf 10671546515)) (lf 15906611397) (lf 141303419363561) (lf 138551552753788)) (node (node (lf 8486285992611741450374) (lf 81372987424776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1761367) (lf 1117028513516142806) (lf 810742501530304556))) (node (node (node (lf 2483134469) (lf 900825490133680172) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 8781541981979301953572) (lf 64325255864341) (lf 64325255864341)) (lf 7852597349) (lf 3326247)) (node (node (lf 148435143614474) (lf 1130512367248523272) (lf 148435143614474) (lf 148435143614474)) (node (lf 8412670170696942895236) (lf 134155988795496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789159081) (lf 3383707)) (node (node (lf 1220745) (lf 140754334040102) (lf 1220745) (lf 1220745)) (lf 122059750949006) (lf 7986913395) (lf 963886881576763476)) (node (node (lf 128104447402149) (lf 108860778528776) (lf 128104447402149) (lf 128104447402149)) (lf 778323) (lf 140754200477940) (lf 123156980547680))) (node (node (node (lf 1105927) (lf 117660630499414) (lf 1105927) (lf 1105927)) (node (lf 135801968418983) (lf 1153035864956862502) (lf 135801968418983) (lf 135801968418983)) (lf 16443547845) (lf 3162443)) (node (node (lf 1225023080250851336) (lf 10403020812) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 57729259987013) (lf 68727060930605) (lf 12886196291)) (node (node (lf 1843345) (lf 1130537660042870852) (lf 1843345) (lf 1843345)) (lf 16175079633) (lf 136905641320661) (lf 1008893187614048272)) (node (node (lf 59926403915789) (lf 127552744914956) (lf 59926403915789) (lf 59926403915789)) (lf 761941) (lf 9445872513900345000124) (lf 117660630368342))) (node (node (node (lf 11208417415) (lf 109964049170504) (lf 11208417415) (lf 11208417415)) (node (lf 1466523) (lf 140753058463800) (lf 1466523) (lf 1466523)) (lf 15638257863) (lf 3162467)) (node (node (lf 1543675923) (lf 16845537300) (lf 1543675923) (lf 1543675923)) (lf 128106595147913) (lf 1957999) (lf 105564391890984)) (node (node (lf 99517413499013) (lf 16846225512) (lf 99517413499013) (lf 99517413499013)) (lf 8929188018558074372242) (lf 9298276040563618513076) (lf 954868683783176208)) (node (node (lf 1071952929991475342) (lf 91269397528596) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1843297) (lf 1157563658807279808) (lf 1080987066475348064)))) (node (node (node (node (lf 1597575) (lf 1135007172930797608) (lf 1597575) (lf 1597575)) (node (lf 1080969475363537040) (lf 129752439291926) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 1925351) (lf 3277079)) (node (node (lf 9597722763) (lf 1135024766727454806) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 1153049061244076102) (lf 1630403) (lf 1630403)) (lf 108807751488355205353373736) (lf 3277173)) (node (node (lf 12282224791) (lf 91269867438118) (lf 12282224791) (lf 12282224791)) (lf 129756332327052) (lf 17248952559) (lf 131953610063939)) (node (node (lf 31338833174565) (lf 6125057697579801018376) (lf 31338833174565) (lf 31338833174565)) (lf 12618104422856248672278) (lf 1112522164304265398) (lf 954857689606422572))) (node (node (node (lf 4630814725) (lf 1116998272247857196) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573477) (lf 8781587017975575740452) (lf 134702322573477) (lf 134702322573477)) (lf 7315693637) (lf 3277113)) (node (node (lf 11745222795) (lf 1130531058946473992) (lf 11745222795) (lf 11745222795)) (node (lf 12027736542807803314182) (lf 135256305746036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8855486620552901755048) (lf 89620802043920)) (node (node (lf 1269899) (lf 2056248) (lf 1269899) (lf 1269899)) (lf 1712209) (lf 9224480056519836713138) (lf 1080981571400237142)) (node (node (lf 11342749833) (lf 130851011411976) (lf 11342749833) (lf 11342749833)) (lf 2056413) (lf 2072827) (lf 105565197156404))) (node (node (node (lf 4764803079) (lf 138551351427196) (lf 4764803079) (lf 4764803079)) (node (lf 135252212596902) (lf 13153894456) (lf 135252212596902) (lf 135252212596902)) (lf 7449944167) (lf 3539285)) (node (node (lf 9731956873) (lf 1107970729880502284) (lf 9731956873) (lf 9731956873)) (lf 57729259986953) (lf 16980484331) (lf 116561320067156)) (node (node (lf 319523) (lf 16845946950) (lf 319523) (lf 319523)) (lf 16175079633) (lf 134706483601589) (lf 6641584550441164013584)) (node (node (lf 11611185293) (lf 82472901722126) (lf 11611185293) (lf 11611185293)) (lf 16980386013) (lf 141304224751857) (lf 138551351296124))) (node (node (node (lf 22541129293831) (lf 131954281726064) (lf 22541129293831) (lf 22541129293831)) (node (lf 1126003272882405530) (lf 114362363281476) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 16040911015) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 140754333892628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128107132035209) (lf 16175194343) (lf 95669055676460)) (node (node (lf 8412490009117514285188) (lf 16846274670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12544308438262509879364) (lf 9298276040562678857908) (lf 9150539902853831098384)) (node (node (lf 16174669997) (lf 108861583835156) (lf 16174669997) (lf 16174669997)) (lf 193520556818512) (lf 3260675) (lf 1135039058096914544))))) (node (node (node (node (node (lf 286727) (lf 1135002774884286504) (lf 286727) (lf 286727)) (node (lf 16174817455) (lf 8781587009179482718228) (lf 16174817455) (lf 16174817455)) (lf 17248821469) (lf 3449251)) (node (node (lf 9740205152083120300038) (lf 954873085050912840) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16980091061) (lf 135253084520516) (lf 16980091061) (lf 16980091061)) (lf 1908841) (lf 3342697)) (node (node (lf 12147925125) (lf 1130531059885998102) (lf 12147925125) (lf 12147925125)) (lf 1044949476249731208) (lf 1974385) (lf 107214464729140)) (node (node (lf 10847144904496058220550) (lf 1130538761970434152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 134705007206597) (lf 13798705064518622167126) (lf 100066833711144))) (node (node (node (lf 7158066364012550996100) (lf 9298275998224501112872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 1153012775078117412) (lf 16308936883) (lf 16308936883)) (lf 1925315) (lf 3195173)) (node (node (lf 1140957195) (lf 698134917183275016) (lf 1140957195) (lf 1140957195)) (node (lf 11953940565910645915652) (lf 135253889826896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136905372803301) (lf 3187075)) (node (node (lf 118208171532435) (lf 11141341222) (lf 118208171532435) (lf 118208171532435)) (lf 16040845521) (lf 17248952557) (lf 123158187999299)) (node (node (lf 57727112241161) (lf 7305658325498614562824) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568553951430) (lf 66528306077753) (lf 1135001674701570092))) (node (node (node (lf 10000375941) (lf 9150593961442522431532) (lf 10000375941) (lf 10000375941)) (node (lf 846776247694688404) (lf 11140530214) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906709733) (lf 3293509)) (node (node (lf 6420178585566483398790) (lf 698136016963354636) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 13490512007) (lf 7315742795) (lf 1080971122617221136)) (node (node (lf 14966579351) (lf 1130512371275055172) (lf 14966579351) (lf 14966579351)) (lf 1712329) (lf 68727597867061) (lf 95668115996688)) (node (node (lf 11745468587) (lf 1153011673955860492) (lf 11745468587) (lf 11745468587)) (lf 2056403) (lf 208915598770268) (lf 1116991674238566452))) (node (node (node (lf 9597689991) (lf 954868686199095348) (lf 9597689991) (lf 9597689991)) (node (lf 1405189058262892584) (lf 1044949469739221048) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 7449927751) (lf 3375457)) (node (node (lf 9731940489) (lf 1130511268139532302) (lf 9731940489) (lf 9731940489)) (lf 12101532530700077023300) (lf 139104396091565) (lf 136352529367160)) (node (node (lf 29140078370853) (lf 140754334302278) (lf 29140078370853) (lf 29140078370853)) (lf 5839167571) (lf 136905641205941) (lf 954858788178526224)) (node (node (lf 11745452199) (lf 108861181181966) (lf 11745452199) (lf 11745452199)) (lf 794719) (lf 141304224555201) (lf 1135017067864358984)))) (node (node (node (node (lf 1138821) (lf 8855247895680004816936) (lf 1138821) (lf 1138821)) (node (lf 16174653609) (lf 90170020102166) (lf 16174653609) (lf 16174653609)) (lf 942183) (lf 3211529)) (node (node (lf 11342520453) (lf 963886881375436884) (lf 11342520453) (lf 11342520453)) (node (lf 2105537) (lf 1153035867104346182) (lf 2105537) (lf 2105537)) (lf 66528037642281) (lf 3285391)) (node (node (lf 954862087049461892) (lf 90170355810340) (lf 954862087049461892) (lf 954862087049461892)) (lf 15906611409) (lf 13577312605488510992464) (lf 131953073610864)) (node (node (lf 127005875364007) (lf 1130538762775740532) (lf 127005875364007) (lf 127005875364007)) (lf 1098999269653364884) (lf 136905775440055) (lf 1080956280149770280))) (node (node (node (lf 2483101701) (lf 105565331488812) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 140748494667812) (lf 1482805) (lf 1482805)) (lf 8929278100447367282850) (lf 3211559)) (node (node (lf 11610988677) (lf 1130494775062216712) (lf 11610988677) (lf 11610988677)) (node (lf 15369674949) (lf 1153055658985029712) (lf 15369674949) (lf 15369674949)) (lf 136904835899561) (lf 3441021)) (node (node (lf 1237141) (lf 1130534359494672422) (lf 1237141) (lf 1237141)) (lf 16040648847) (lf 16175145169) (lf 138551351337084)) (node (node (lf 57728185999369) (lf 140746615619592) (lf 57728185999369) (lf 57728185999369)) (lf 1108007568553853078) (lf 136905775554793) (lf 109962841014344))) (node (node (node (lf 13221666949) (lf 123157517549664) (lf 13221666949) (lf 13221666949)) (node (lf 9002857884217955877012) (lf 108862791794726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16443613413) (lf 3293511)) (node (node (lf 44531361898505) (lf 747682759690207244) (lf 44531361898505) (lf 44531361898505)) (lf 8486466154191170060422) (lf 1941613) (lf 11678236707)) (node (node (lf 1843359) (lf 1130531062973005892) (lf 1843359) (lf 1843359)) (lf 15101206729) (lf 112434676557187077582389300) (lf 900806796556959760)) (node (node (lf 15772016811) (lf 107761535320076) (lf 15772016811) (lf 15772016811)) (lf 8389402717) (lf 141304224522429) (lf 131953610440816))) (node (node (node (lf 10134610055) (lf 1116998272784728116) (lf 10134610055) (lf 10134610055)) (node (lf 1548443) (lf 16375513144) (lf 1548443) (lf 1548443)) (lf 6912794663) (lf 3490145)) (node (node (lf 14026940553) (lf 1130533258372415502) (lf 14026940553) (lf 14026940553)) (lf 110514274869385) (lf 15906676909) (lf 95668787241000)) (node (node (lf 88255274414891845003001860) (lf 1130537660848177232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 16309215443) (lf 139104664330421) (lf 9150395787665754980368)) (node (node (lf 16040452239) (lf 1153049057485979662) (lf 16040452239) (lf 16040452239)) (lf 1827031) (lf 1157563659344281824) (lf 1135023664934125652)))) (node (node (node (node (lf 1138823) (lf 1008906383364194344) (lf 1138823) (lf 1138823)) (node (lf 16174620817) (lf 108861718052886) (lf 16174620817) (lf 16174620817)) (lf 1990885) (lf 3408145)) (node (node (lf 7379454313395251101828) (lf 1008923977160851542) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 614467) (lf 135253218738246) (lf 614467) (lf 614467)) (lf 108807456308923179341512744) (lf 3482023)) (node (node (lf 12282159251) (lf 1130537657895387172) (lf 12282159251) (lf 12282159251)) (lf 15906414733) (lf 132507192074449) (lf 105565197197364)) (node (node (lf 8486322021408760414342) (lf 6124994647185017716744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 65426781003847) (lf 1117028513516142774) (lf 100067102146604))) (node (node (node (lf 4630618117) (lf 954868685662224428) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 1153030367264423972) (lf 64324987297813) (lf 64324987297813)) (lf 7047258181) (lf 3424565)) (node (node (lf 148435143614470) (lf 936833943771676680) (lf 148435143614470) (lf 148435143614470)) (node (lf 1630279) (lf 135255500439656) (lf 1630279) (lf 1630279)) (lf 136904835670185) (lf 3408255)) (node (node (lf 10067542152) (lf 138001997414456) (lf 10067542152) (lf 10067542152)) (lf 130855843971214) (lf 16577896691) (lf 1008922877850550356)) (node (node (lf 11342766217) (lf 1153030365385375752) (lf 11342766217) (lf 11342766217)) (lf 1558297154291384394) (lf 136905708437736) (lf 131953073569904))) (node (node (node (lf 1006706695) (lf 123158188638304) (lf 1006706695) (lf 1006706695)) (node (lf 135801968418967) (lf 127554489745446) (lf 135801968418967) (lf 135801968418967)) (lf 16443547813) (lf 3293515)) (node (node (lf 1225023080250834952) (lf 16845471756) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 40136939708425) (lf 13429734148749317144620) (lf 13087801502)) (node (node (lf 1843393) (lf 1130538759554515012) (lf 1843393) (lf 1843393)) (lf 16174948497) (lf 136905641320629) (lf 1080950781652107280)) (node (node (lf 11611234469) (lf 17181016076) (lf 11611234469) (lf 11611234469)) (lf 1024093) (lf 9445872513899808129212) (lf 123158188507232))) (node (node (node (lf 13355901063) (lf 116561118937172) (lf 13355901063) (lf 13355901063)) (node (lf 2056371) (lf 140753998102584) (lf 2056371) (lf 2056371)) (lf 15638257831) (lf 3195235)) (node (node (lf 10134659219) (lf 1130537656821645332) (lf 10134659219) (lf 10134659219)) (lf 128107132035269) (lf 7584211051) (lf 1008913530189774888)) (node (node (lf 125906229502117) (lf 15838961772) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 9298276040563618382004) (lf 963875883037933584)) (node (node (lf 11745468585) (lf 9932570644) (lf 11745468585) (lf 11745468585)) (lf 1585320401457348688) (lf 1157561459784024256) (lf 1117015863494377568)))) (node (node (node (node (lf 1204363) (lf 900825489865244712) (lf 1204363) (lf 1204363)) (node (lf 1080969475363504272) (lf 134150485868566) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 1990887) (lf 3391773)) (node (node (lf 11476770955) (lf 1080987068757049440) (lf 11476770955) (lf 11476770955)) (node (lf 1728707) (lf 1153051260267364422) (lf 1728707) (lf 1728707)) (lf 136905372803303) (lf 3252619)) (node (node (lf 14429708439) (lf 137999849816102) (lf 14429708439) (lf 14429708439)) (lf 129757137731724) (lf 16175194321) (lf 109964250579016)) (node (node (lf 22542605918217) (lf 738665109437841416) (lf 22542605918217) (lf 22542605918217)) (lf 135804116164807) (lf 2039929) (lf 963864888861179948))) (node (node (node (lf 9463472261) (lf 1135012670757371948) (lf 9463472261) (lf 9463472261)) (node (lf 134702322573461) (lf 127554355527716) (lf 134702322573461) (lf 134702322573461)) (lf 7315693605) (lf 3309881)) (node (node (lf 96217938911367) (lf 1130533257969762312) (lf 96217938911367) (lf 96217938911367)) (node (lf 98531217821732469624815622) (lf 17181868148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150634525732254580904) (lf 107212988088336)) (node (node (lf 156136825323532) (lf 138004279394360) (lf 156136825323532) (lf 156136825323532)) (lf 62128917192777) (lf 2007157) (lf 1135030264486920288)) (node (node (lf 15637749925) (lf 134149546344456) (lf 15637749925) (lf 15637749925)) (lf 1810587) (lf 2056435) (lf 900818892124389428))) (node (node (node (lf 4764852231) (lf 1080980470479323220) (lf 4764852231) (lf 4764852231)) (node (lf 135252212596886) (lf 13288128568) (lf 135252212596886) (lf 135252212596886)) (lf 7986815079) (lf 3359063)) (node (node (lf 9731956873) (lf 1130538755796418572) (lf 9731956873) (lf 9731956873)) (lf 57729796874309) (lf 15906726061) (lf 123155906297923)) (node (node (lf 1351843) (lf 1130531063107223622) (lf 1351843) (lf 1351843)) (lf 15101206673) (lf 139104933028069) (lf 819747500822167568)) (node (node (lf 15906218149) (lf 7305658328797149446158) (lf 15906218149) (lf 15906218149)) (lf 1810645) (lf 141304224751841) (lf 954873082769211464))) (node (node (node (lf 40133315338247) (lf 138551351492732) (lf 40133315338247) (lf 40133315338247)) (node (lf 12953559221) (lf 127556503011396) (lf 12953559221) (lf 12953559221)) (lf 16577781959) (lf 3211625)) (node (node (lf 1220629) (lf 1130494776001740822) (lf 1220629) (lf 1220629)) (lf 1044949476249747652) (lf 16175194287) (lf 100067102187564)) (node (node (lf 8412526037914533249156) (lf 16846323828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12544200348022960848916) (lf 2023543) (lf 9298113855443775946768)) (node (node (lf 12953444521) (lf 8781541973183208931348) (lf 12953444521) (lf 12953444521)) (lf 193520556802128) (lf 3285391) (lf 1135043456143425656))))))
set_option maxRecDepth 524288 in
private def p18437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c2044c15d00b6021e23681868003021c0008088960f05742378186960707b40044afb809e04da343c6870c691a3e2d3823508ca1a3a306c6a70c1a0212576c6650c652b1e2128504955b10cc24c4aab89322a9e15e8aa18c5a19f249cc4f3084a15ca15dc29505750ebe14e82ef12710eb61d683c1075d2a6e1b483aa94d329a40894a9385362b1a001c0590226000c0424a7180620212343c6410d0e1252534c2510c99299e2358399057d298e51d805d0d0a0214308c6650c21298623f806d059d176e0ad85da8d1f05743474a5382ba06940c389df093506160ae81a3030a1dfc042468f88c601840c3461d82ba03d40c381130c620946347861c821b05c4086824d84a209ac1264a3d87de0b0c1d3457d80f22bb20bcc15f009205e22bbc57d082e15da44ac5470a92225251dc461093128d622c818094530274058442d885a009a20ac413082a1412503c6410d0d05b60ad803503aa05b2502c09d018d166e2de85f28b33166420f859a9407165c2ca825907511a6e354869a9403058c0e4802693ff006c21749f988de0af614a82bc93d32af42d38a708d3b1a3c34e49e7844609f24f2c5a314d927860b0847d085d1dfe33a860c8ee30fb419a476d8efe1dc42a2876c8eff151c2a4877e93bf19d433e49dd8d4e183247bc941046223da32dc6a50cb524e602282b4906310bc2df853b07951aae23884ba8c0b1aac30286a38cd20fe2303c6070d450a8e14982a28c5b1a9c3244627877e0c6a2ffc15b02d914e62df85388bf70a4c21b82df054514e629c83ca8bb708c421c803902dd175e0ae8061030a1196133862d0d4e18e21c3c56f0ba907c608f83f10291076e1ef82a9063506662c185da82d30f341fb40a18b7a0f842b085d880ff0f8c2eb4053887205b2003c00700b2014c02e8a1680a7001c068805914322774003c0d100ba014c546805300b6017402b800713be03240a28b0880fb0e141c383ca80ab0fd40ac400780a6279c029807d00fe032402e8055028a02840cc81eb018e0cac194801f027a04bc096825904a6257402a8009000e2a5c54885a514bd00260b0847703720652003c0c9000e000413e828d02d207c441881db00122a8454d8a3513fe17fc5304009952e2a740048a6283b706c40ed8218801311942dc80070002002451b8439093219fc2fd862702de08bc1198231140227e422a8539070a15e2418c28d160d07c629781b9043d0666029807d00fe017406481eb065605840928a930331028605081f1018d014e02980d100b620c452948e787be0c7a418c05313c118f6111825c82d32c641e540539062094c12c805301a201f403f8057025e04744f4848302c2032402a8007000207ac1978195018e06e40d8813d014224e40b48aad147a281c5348aab0bff117c586416992720324003800111ce141c0b48a2914ce10e422e849b0cfe17ec31380a902d905a649c8007000217fc5028a3b0462099c31d85fb0c4e02a40b445ff8a0e24e422e849b0d0617fc31e8267140608c451c493994ca2a942d28aa691cf001c00089e5145224e4533843904fa117424c828d0cfe08742fd81d311cd27960038001140628e455282310872099c0b788e5960a18ea418c05301a2015c02a8b030d3d014e241805700aa0c94029883111ca1a7a473c62702d9239614e8055024a0b3c17589e49063014c064805700aa20c4129832509060a74092811d059e0d3c17588e711ca2bfc14681589063120c02a8161032e07dc02980c900fe029402b807b15f602a4418405389060a7402a8053068e0b3a029c0a500aa014c092869e80a70b0c092805296371a3c31e49dd80b2015c4ee4b1385362c4a58cc40502b12c5e14d815f00a2009a58ac369079506660b08055033212040a280c70652003c00f812d074e0da453c842108262c4e1a382b493c3016c02b89e096230f7c1e54b0f84fe056257dc1610906065c0ff81eb025e0a741a782eb11ca2bec08a8158961b10e4118849902de2c2e582867e961329441478b0788120562549c0550332120423b8a9100122a4a582c6a90c4d002652f8a970b4a00224f3c05d00ae279a4f0c32513c1277619289dc960707ac4f44053825e0a8402d805700f6015419289e1053a05840f38483032e0b3c0d8811900a6009c051c13d01452bee0b081e715f6028c0d88053004d2c06064815895ff079c13e4afb82c22bea57ec3db06920c6a57dc19708ee120c1814af98902065a57bc1050212009a57ac3df07192bce32383fa8d3f05842418198801311740044511886e10f4288468b8d3e1a2a578c5370ae52bbe2de85d68c8b1aa43224aed8906065a32fc6b50cbd2bae30f86688c8f0ffc334462b8c8e19943154ae987c60c82004c009000210dc15184990c8a1aa433f4ae7899613ca572c4730971130e20985968983130420984c295c70ff43584ae188f2165a349c6ab09aa181434985108d2b043415883928c13182434a4adf82c6059413e4add8b7a0a2427885d895b70f5c56cc5470b89187e356861e95af0a7c1e5439d86ce0e7256ac0af02ea0792569c0ff0a7e0e3a568c3d709aa171a567c223159b071c142827c95970f5c0a04ac987ae1712563c45505692b1631286758d4e18b22fcc5f90cea104207bc0f7004d18861b4838e8c1705c40e243ff8d5a1aaa1fec60b0c410ece1ff83b307f9) (ReplayFast.packedGroup 6 0x97a5f8c13b027a0a6c022802697df01dc09b4bed824a04da5f5c95b05ae252a5e7c04d179d0006015800097d30ac41c6442d827604f4215842c97cf06a40424b2583460212270cb2516590e1e1f08287070d136626c84e1085d2f961548318979f09145e74be385360c625f0c55b0ada10ba5efc41f082615e25eec4e506412f6e1e88bd495d70f445ea8aeb07f119ce1e88bd515d60fea30dc61b0ce52f661f7833a97af0d2c19c4bd58152050a5e9c4870b6d2f4622784f3084a15ea5e7c45703012f361f7811907552f2e27283189793160c1ce4bc78902064a07ec37101f92f160b38263091e28b25e1c2cd06692f061418aee977f01c40c84bbd88a605f25d3c0ff174d2b1e20f8ac69777114c0bd4bb982f6115c22985d889c7158c2ea418d831a096a26dc4e309b610ba5dbc54b0b892ed6111824a9767114415a4bb182160e3a5d7c36d01f92eb6311865c97570f5c26785c697530da41d44ba78a7e092a5d2c2cd02460eb25d1c4e715dd28462a28ac8934f115c0bd4999889a05ea4cbca11133201940318996933328444d380611331284602c805b00ba28425d0c44d008605f2576c2f515d91aa622586a8973f2e4c11988e481ef01bc07b4aa78af215cc1118aa68003000404245178a2e12f2152c37b054907ce03881f2973b01240be4b7988b22de25cdcb1b04cd2dde22c805116ed2e660268457048a05fa003c0e3051e087a000c00700012de602882b48a1711742854af9809e2be20dac1b516f12e5e06d8a28972708cc5c94b95889216cc25c4b93888605ba15ec2d70579111622282a2972314bc17b84bc971f042c1254b8d890606525c5c06116592e2616a806315552e1e22b817e970b088c12f4b8387720eaa5c0c11901f92dfe226817c96fb0da432449f993f218925bdc2310bb623964728268968311c45a04b7988ee11345bbc197032a05fc567817c96eb11640bf4b738a5e12f25b8c45902f92dbe1f783a696db01b417a809696d7011417d809696d3118c0d38b2c96cf0c6c5b2c3b9066507ce0f986a496c7154c2174b61851e05625afc3f90caa19a25aec223048d2d6e240819496b3073c2174b5787820ce205bc27f049102d605b800501692d561e283349557118421b8aaa96a711c4223851309752d4622384ba9673112423985af09752c7e0308b1e8a170af42858b38969f19f44fcc62d13f12d361ed8318969710d42d38498854b11041524b4987e605225a0c515097112760dd806b012d126e0db806b0d4d103624e840d09352ca60358b409633114418f4af987122a4a337c5a50cdd2bb6036869494cf04d41c746018c0218ca531c4470a2612f2529c437092d280e23d82ce93cb27e45768b068d6b16ec29b85b88d5b0f0419a46a783da1a9623e81948d2f120c167469588ea0b3a33cc3d107f103ee56b80fa8ce31204501466f88c6294a0c2c05b0309199616e8a628cc7118c57c446580b61192236c47108d9198602d8b288caf111c58c4643852a299a1f4c5a113c9014e0ad8052870f16f41c3419987d20662153c3df0d2905ae0ad816a82df056c0b7429385260a9a0c4c15d03110afe14a82be85830a5416046238c86188a30dc6430c351906338866e8c07190430145fd8cca17f2300c6650c01193e332864e8ca71a5c32946198d2e186231bc6a50c6d19563568654876f1ad41db43098d4e0c22208c67908210ede33083b68cab198c1db43098caa0c222fec6570611002e2fe800a8c03180400546038c06002a49cc5cb089e24e258ec05f16392c1e0328b0694c30a745304a3582be28d20b6c43f02d927e603289f883e304e40f8407f8b7a01fa2edc1ab0bb503f609d80fc8a7b16fc29e419582c206520c9c161032506060af818082ff057c0bf417b82be05ea0bec15f02f906460b08190899b170426645d58b7a17522e9c5bd0ba517462de85d0859f0a741674375853e0dd20a4c139029117662de85d884b301d412c407788fe01da004c07100111a7e03c869e95bb0f8c56e4b4784e6097208ac115004d277e2fb85610be9061e231815d13be061a11fc23f04f92d160358161036e07ac0ca4b4388aa01f41d74b41836e025a59fc0df018d124e2848492967b0fbc19c46358c8218d258fc1a5163d2cee26583328d1f06943474af9834a169404389df93be126212cc16104b22be259ccaa1092d2cde1f98332966b19a432cc6ad0cb103ee29c83cb01f60dd2599c1e104412cc60fb80b0965f0fcc0ac40f981f20f2a152c29305492cb60ae8186963f05742318186954f0a1c13e4a0788c20af205ec0bd004d27762308aa68c2b277430a4613940e184a33dc3a3163d0e9631a84110c8219ea196c32d079501de14e8077074a0b3a30ec0610c39168e1ef838e88db070c59543938346016c23685a307252cae28c84bc965308d42d18464964f03b404b4465834611940434b2589f21a4631a86410d211a861f6840a8b0f0a1c123457d82c215f21c9c0870a6a161c350863487230e441dd8392964716441d642b585360ad2043c15d010d2c8607a8112801307ac0044aed95da193a58fc39f079519261f783ca8c1b27e4306864888cf119c27c4b1d88ce0af258cc1b90a4a12ea586c25504f91aa617684bc8d43190435046778d5219dc208419782c2065a584c47505da076622584be813f011c075809f03b2)) (q (ReplayFast.packedGroup 6 0x88c0ac813917f62b3460b4ca398be21ea0c6c3f315ad0486090818c88fb11f42824c5f851e317a64acc4d0a09317e62f8176991311dc25d4c5d8bca3172635c4731912165a61dcc6b02ed24ee1d6806b1275307e2988acf8a3a0ce226dc4db187520861e1814882ef328c58081391946322c0fb8821183e07ac0fe87250e520a142fa8ca70446063c5678c4d078616fc0a4842f026605dc64a4ca783ee15f40f581ed07e60cea60fcca31602307c651887a994b03140fa4ca383f2322a641c22304b52c561eb8b148b931acc2e44c179906088c0ca8481182d328644f8b48993f0ee419d4c9d8a56145419b4177850a05da641c0711905326e161819299330b0c64b4c4b989626aa64bc3ef066505de0bb8449049126264a289890356246a64ac945131206bc4624c93890201c40ca4c8b99161ed2648c4730b2d323e0338097001e031a646c3750795322e0a688569913105c25d423b847609f2643c89f044a09f2642ca4b135606a45134c8380ea2d22640c06b16b531fe035819698fb1ab41d44bc7978e1a7c0c880750759312e4d181a1138930261118c4b159e16fc6044c7b87be188263cc1b103e931de3d08c0d0fd131d60978ba09813088c56785c1181131ce2b48c3c98e315a4637c10b049931b6259830498d7158c56e4c6987c617522b3c56702e60932633c32118462de2632c1cf0999318e161833298c30b0c1804c5f850e25ea0b8c17104993176272807e8feb1e8456887f498b7313c0ac44b7896e16ea441cad11105316619b857d03e9314e1f984ff18a5315e1dd832098ab2fec0ac4c53818a2f5a628c1651861313e08f8ba0989b17040e5827c98970a140bb856704912f4e2bf8bd2822b046c08a4c3780ce025a44fc0c1186d030e568889e817b030c05e4c498276089456640bf8a7e03fc1eb8c47028102e605f80b8988f2b8c5644c4580ea0652621c573049531060ac8c3f823a2e8261ec24d16e20e4261dc4cd085d30e608f8158986f02ec0134c3584462e9a05cc0b9004d30ce124824b009a05f2618c225004d27fe1eb89ff183530be062815896b32b7c5ac827c809301245bf4bdd97ba093a616c27d15be072c2174b1d8cfa18b458e453b8a7610ba5f2c3df17c930ae1b5838a98530d1c18e4c27814a2fe2612c34703b5308e1a3831e9843072c2664c1f84462fea60ec35b17c9306e1eb8bd49833088c60bc11d04bd3046154839095a32b441eb8ae317a930262178bcd031e09725eec27303c915062a08676979b162c2c7842e964b13ec27e842e921f0b0c1d641b38366243a555c05b1649142e16c850a923b0b54555439d87ca0e72249c45d092523a6474891c857b017415e4bbd86e22f325dbc3e317b92e462258b9096d3016c5b445fd852e17f2184c29706112dde1f68c1096070fb45bb4a6f87b62ef24f4c1b916050f4e1e98bb68d5311d435442a580760a9232bc4770cad190e03186428b4327a42d085a514dd2e861f98c0891d30a744744b7180a22dc20e0c1c117411a5e03c8696946b014451a4ba787ae187c1ff8141174e2b2260ac287021615bc1254c138316096a608c3490671303e1ed8998981b0f545ea4c09818a0522603c3e707f12c662b4838e91af2c6418d467987ca19e246ac8d711aa0f2a602c12b16912dde1ed8b76976315a45d84bfb823a096a5fcc3d702852ef61a4831e96ef0d242054b15828627fe31186b30b8d26661aa840a92b7256c19c497b89e201fa4bbc34b063d256e50280730665252e02181bd17790c5618a83ca892710cc249493b8902065a493caed07de112c1d783df1629247622582ed00f20ad434a891387be2df2487c06b09022dda485c67f0c8a09ba456c5610ba9189e4bb8047121d0bc601e82f0888b256c4a582d312d1107609983aa878b00744ff42f58a261412178c645088909be21b82a283c72bcc2e34193868e0cd20bdc04903c503964bb88ad01ca05ec17a88aa82f703940cd8bbd009a09bc22381df02f62ef445b80490a4a064c20e84f30ac6189c1a384c083272ef445b80490a4a2fe41a3862681cb03940cd897b08ee1a9c0f6801d00ea2fec0c940e5878a13d40cd8b0301ca242c17883389217066c07283c509ea0cea45bc051177909be17a819b04de09d4455824b03be2662456c8ad12ed039645b807101c922c6038892681cb039449348ad85ea22e44b981af127522ae48588ab115a0674458490f827a244a485c90f0352068c485490f923a067c4874b038a4a11dc5fc4927827a04e40f580c69227078405841e388a6078c0be42f5980e24ec60482f5122601ac58149138336249c0ce8c05122530260cd8c09088e0f14076809700ce01b4605c46d067530260cd8c0b181224ea605c525088e11dc04884bc9813010c489819d124d301e4b9819b180a244c0d5893a980b010c5de4c0389d202c25dec1df17793006226852f037e12f25ffc0a90df92e36108815896070f140048b0306752cfe01f809691d304ec09e816100f2009a469c3c5027a04e406381ef066522de0f580710d4e22da463c13d0272019c59f48b7878a229c19948a987ae171a453c0791719033645488a70196033445b48a7914e033c46948a99152231c06888e897fb04e40ac4bfb899609d42238b5313c2162c12f4bf9888e12f25fbc94b12e60b544ad4bf5853a0cca5f9c1250b22) (ReplayFast.packedGroup 6 0x166c11385f304fe2dd40278051048d2dd61a8824f060121ae59b800e8b37004c00a828717c21762127c59b03fa229c12785eb0a5a01cc14e835107ea0c1c05dc159017630c40818bdd162e2674377459b849e17ac1fa8c2f0431093e2968527058a01cc14e835107ea0a3c0ac85f30b3604e406280bb050e2b7c10c8bdd17be2dd44358c5103962f841274b75850e2b7c183828700962dd40f281cb17c1321e0ac8c3115be2f72621c3e3063130b61128277044e32325c0c15f02c20712524c225170128b65b8838d048a0e2a007c00f001a031a512c2851859288e0858c30935b2a3455282dd137126860368043012d267e1f283f880c301840c3499d934226b44cf81a1035a26724d6c9a1035e06944ce499f933e069c51149a1934226b40ce81a9133926b6524819f135926865168a2503462682618c145026d2f760838bdc97bf04e41428adf03ae05d46434bdd8206227a5ddc4550ae52dd6142804b009e2f72573c103020e02f253bc11f075121ae56f8c3104f9213e20f84130ae5211e1258537108b32bc62145658c820eca1cdc3e5073515562aa8564908702b41a688e68af310ac20c8578905b0f845ba47f582a61fd23fbc3bf194e03923fac58f029a1d523e1c44715cd1e8622b85748abf33542af842e803f007c00c80c68a772b5c29d83ca8abf0f1401180c689db13b42af85d28f1b15a45c7458f8f1a03240ac87a112f6163a3d0c84f187e1e340648cdd043d1e362c7897b0fe905e65dd8179146a330a2c7c09f0b1e21ac04f814d0f85163e2c78cdd0192088466e87a1108a1fd414185bd0f1a211c247809f105a250c53a83e300fe13ac25d84730baa2f7c53b89130b06210a3d0c78d013e059c3fa82830c2e28bc131814d0fed163e66e80c90442163c0a687a08b1f33743fa858f029a1f322c7c78d02ce027c14186170192086c51780a90b1d185e4d38bbb0ba5163e14185bd1232271c56f80d30b1e2d8c099818f0c2e268a2c7c2830b1e2d8c0c78260915b0a0c4564cdd83361e3266dc58906de0e9a418c47f10613366195831e93b327645654aa788aa2a9a66bc0ab03c93356010801b018d334e115825c99a30ee419c453d86e614f2667cb0b0929333616183048ac3158456e4c8b8c3e2732571c9cd15c60f4a4efc9df15b925ee144897a969304745a446818d02135a456c3e111591e36645878d10f5332604a8136976f0a6c0698bb6996707b419d8cb30671322e3c680c902b230fc645458f8b1e2d8a663c5370b2d1e360a68c8b03fe1e32653c4cf17812d8e1f1807f0baa13742758b6298b311d42174c3387c613944bb4b9d87c613946534b758ac217425a3c03f008e04da300c0650c022c1a3fac14d0fe905fe226817e9353079c5a347f596ea26a40fc87f496eb081c4d4482d905a098c4234b0d899e0c7254dc12507de2a6a535c043026d278e5658a2f13b308dc56449cd87aa04040a049938a8a20ca442cc530441213e43d884f03f2081c0a687f4904306b453a481780a22dd2313c61f07fe2b2c11a8ac88acb159421745c9814a0f5c2e48bf881870a7c14d838a813f032404f815901860a1c645887b044620820bbc04f048d027e64581ff013d034e01180150161027e0bb809f029a189c06980a90f41034e64580c3050e05dc1118c330b9603242de80d319960534470899315fe27243c681a31399189e0618287051e01fa069c223173a041c09780b104b6097c09e81cd1619027e147809e819f0a1c2b783e10bb1027e0a681770f4202a4061828701a601fc04f89cd19160c4c0bd8a6b145e033c4f18885102d027e0618cc7050e034c03f809f102e06bc0d189d90cae272204fc17701860a1c06983e30baa01fc2ad84cf09d6322c2de80c9062605ec04f816504e6189c03d81eb102e185e0d18c8481a705340bb87a1015205dc061814d050e01fc1f185d50ab613ac645838701a602cc6648ccd02ca09cc30b80d7067a0c6c62c829b0a0533364c98ccb826a3302664c177029a030c1c380d301660a1c03f83e30baa156c26784eb191616f40648313013e0594139862698ef00fc59446278c4e316400a850281a7034c30bc6170c3e31da313ca29016231640118502813f2e7404f862704f9331e0618cc5850e158c2f08c6899870f7c1904cc182fa010c1234cbf95a2210a3fcc4ff17ad030e3fc8c8b187e030a4c6c4d51319208609c811d17f607ac4108afe935706944d547f98192056464582070ff12c0619c833b068e01da450c2c9060922160cf81eb149520ee226844904991fe60bb87f4818705dc3fc883b1142030c6458c5316021fe644281771916081c3fc4c7d87de31f265ec36919770aa457a417d848e32bc0be445388a613ca281c5010a0610ba65cc36907be0aa41c54cb78c3e2f5265ac371079532ce1a38696996315fc2d44b9d995e2e741234caf848e115c12540fb828e03ea619c24908a630ca656c3e309ca1762655c3e30bb105c6083817099530d2c4734ca7863e328e18c8c6d809628a262fc4b30b75311e502800d145130ee1ef8318982f0fcc5eb4acd88fe165a441c53f1067311c60d47f9910620ca2e4c6230b911fd63fa87f8935305343da49a586a231b24cec9a5133a06ac4d4468b878e0ef41c6417782ee0a144bd8c5f18762b3410785f68d031a2c3404acd98be05dc2de80c91946))) (q (q (ReplayFast.packedGroup 6 0x2c7c31986750c2219f400080851696237c016898f03ba2f3c47c4203837a265c0df827704b612141e183c70752066c22d8b2d0cea19f43188b1b082606fc0de85c10b7a16642cf895d109a07dc10184f313ca14cc45e88c1117e294621985090929279622d81bd0336279445e8aad117d2796209845b030a2794133484d833606fc0de884c8a6706f40cd82dd04ce14cc1178a3493cb08bc0148180909b213416889e4909b2134510c97505ba22ea4e9c8bb12ba0b5c4a649d1929a0b7c4b549cf928a16944c8497186462522474c95d05aa2532472c5a51279210e2e085bf02be0a6c22c842e8d37118423189228aa325e4185896a8a67257c4a782d7117912764e882d5139d11b621b82d51475103e231849882d713540f140b7898202dc23984bc81bf05ac54c40358b3e16c42d78cdd006a037c207819b05a211cc5448abf1552070c4e180310aa1103e19e81c30939037e01a85b101be06e452c40df8b62037c207846d038600d2207c5b10b5e2afc20785330069103e66e85b105a201dc5108035033600242cf82330886210c15a837704ce18ec31c869b0cea103a421c029173d18860278045026d037e01a81c301be16c418689d70b3e16bc66e803503362afc239802b05a215466008cde8a6706fc52140df8b62270a01ac5b1006a037c027804508e62e441688bef08db270c54c82db15510e8e64281a3033a268a06fc03500260054004847305a212f42d8846d093a0704576858907462c940e58339085e037c2928c65001e053410c41c183822a62236c00908e60b445b94035801211cc16884bd0b6200d4236852f093b270c54482e1155111b62cf85b108e616bc0048cdd006a11b416884bd056a0f7c4e18abf130a2a644748a590346149424e833d063e21d452184a7805e2e7a24ec009056a0f7c23984bd19ba16bc2d8859f172214945478971155e0c7c474887514aa329c51c81a3173d11b616884bd13860b6c1a58aa882d7270c16b8a88806b002423985b1006a05ac25381c195120b4c554416b8b6205ac54c80e716d905ae2d88a9916da002401a80dd08e60b4425e835715da0e8c5eb8513063900d6004847305a212f42d782b507be11b40b5849d038200d457681350c4107062748842806b16c42d78aa3001211cc25e849d056a0a6c66e81c119ca00d40ce8a5100d6338a01ac2330886274c01a83770b3e2e4c314869d0aa214cc63886f3100213640ea8a9e893b002415a8473097a33742d785b10b3e2db424e8a511546274c47281c119ca00d40ce8b9e91cb0f7c23984e917220c7a0b5c46d0b6205ac43a8ce482d70b442368ce1062e33742d785b10b3e339c0e980ad16da2a8c54f843b046623940b54ce785a2039c4034ce199ba16c40748ce099cb246c48c8927146d33865b6849d14a2067443a8a3688db0b446708009061a0adc23680e9186e0cda670c2d100120ad41ef8473097a129c6704ce384122d6a670c525063d21d60ee8b708093077402444a785fa070c5b9440f8aa2103c5c540098b6229cc2d885af157e16c4226800908962a242cf8a43007a2e7a05bc0b7095e129c25688750fa204745d0814b043d337e5cf8a4299bb16c45394b3f87ce0fea40ec3eb1751204e1e0840a900f005c59f462b87be0e2a12bca7304ae290a05bc0b7001311342d88a73148606a40ce89c314b212bc239806b032e1644576844b088e12b4004849b0a7a327c19042578352270a05bc5b10b5e113422580b70862167c5448abf04ae2a242a58a73148600f4472816e84af290c55f8a73007a2e4c3158292816f12bc2d784470b62113466e8a43157e29cc40382330f2220744098ba104ae02da66ec2830ba5317e2f58c5e995b088c5c74c778ac6033a416c4e5105931761418c5c915b1784456482d8bba20b22ecc4dd099915ae275856b0bb12d965b2833689db0a24276453d81d231da116c22d0a7931962808c64994f00bc51c41e3879e078a646c9b105be26ea643c24915f2091a05dc51d01752c8e0928b2298e7042c63940bb8176038c05d852706ae3344643417582ea091a643c0eb12ed29260818a4898a30f0c19c4c3187de0ea25c6c3f5171930be1e0833a802f005c00680b097bf120c21740bb81762e761fa8b6096cb2cf41674b1d84b20e9a0e8c1d10999136e58e8492839710bc0e584da94472cbc4d2c9b116ca26ea05dc0bb07e6307a067c2870bb102ee28e80bb0bd6269402a40bb81760fd406749a5944602ea067c527051e033c2f9424f85c629f2060c13913cd02ee12785eb07ea056412785eb134a0a141fa813907e60314060834b09d20ccc5fa852d041e229c64383bd01760c62127c9a504222694142824f07ea17cc273834b07c632b4621831f0ada012c15a4b2f965e29fc16b8a9096eb2cbc4d88b6585aa26d2597c2dd05c629e24d2cb2f0bd614b4298805507e603145fa821917022692524c37114912cbe1fa8b2f051e17ca597c34b173921ae0928c828d3f11242268248896b112c15a424f849e12d41a88305049e080c10a84b5053a0fd4435869f038a057c0ac89a597ba30c2435c159044630c45fd816117b9166e32385c4849f093c4d2859b04220d4412783f5165e0cca2cdc351049e0c142cd8a2906a2093c5b285211845166e1278351060a0fd41278013002a0d445b28521094212a44358c65085e) (ReplayFast.packedGroup 6 0x241214ac04d140e017c47640498b8207b423e403b810e099c472894d086e11ac2bf8049052a01344bc8509098a124c33e803b12fe16dc29a87410bf100ee026826711ca25e4249867f0c8a253421b8003173223d401d82a284cf01244ba4213851e17d2044c1a3011105fe00185bf0b7a2e64345857281d311c428b404982f6000c1de808700920c82026c21301d20b440268b7913a505ee00183bd063605ec18c404d8862099c001804d021605fa244c48b12b910c613382d10006122426080490861122e45d82db12d510c600183bd08622dc418d85230641122610980e90006122440b89d289130ef41e38b1888630ef4274852f063d099e133821301d228844af4267842603a445d82dd12b9084e1098067078601a40a4806b000609dc133893d04b624a40d2878684cf25d4109806701d20b441e1844d1815084e001804305a2025c07782d10006010c04b80e9077a0f1c09f8b71102e2de4056821317620c7c26084cf03a725744ba82d90aa104fe4a6895d05a625aa074c2d100060ef409f88bb1342252c07880e9063d060600183bd116e21d418f413f827e00b4318894f07860a740af83bd0b8209ec22c8831130e16944958003102e08bc49f81a3030104fe31882e5027e099c0e981af034e25340af84590b4a247a133c94d11ca0f0c14e815f077a170413d8459106226020e9c00302be25345b884591086074c2d2845b08f6099c4be884308b6000c2188a51116e25e2218c67d0cea2da2133c267125e1314284868114a104fe318829d05a2170413d83c3077a057c218848b09121694418894d000609dc40b8b79027e15a412e881a8c63183416f82e305a222ec00189a101e225aa306c975005b057c226802c8b4b17042df829d17bd000e0d88002881b16fc1c4c4810b290a962df8acc848b0b54152413f886610d44c5830b12dd00a6311813e8007000c01441878bde055c2f8405d881225aa016c5c10b7e0a7462c4003909a00b40cd82450006017448e82dd08c2061c2d2840c830f0b7402e89dc80070914016893d0006066c0af83891242251c02d8463030e022433a867d0c1a0b944a4832312a629444a880878a52021a306c4630cde16965568507010e25420c3c94712ae099403b843105a2061a1c4c19b048a0b8c21b83890c221a1420789288713066c1c48928848b00b449e85bf0b7a167c2d3897f08ae15cc3d082450d150e2602d853284cb170413d83c3077a255c4a3829d106100b649e8265109a00b41c485998b4e25fa1c4c93d04ca213401682dd033624a4306802b071210cc21a898b0b4a2aaa1c4c02b0cc900b601683890b3118363068433086a236c18b898a8c1b066c132884d12520b745a7840e805b00b449445a58c22021c3428507081900b616e805d0336183401688f48b330b7415b884308b6116424381bd033616fc2de8b790ae615ec182859f048a0c341858453030a24b424ac4330cc9114e015802d11950996421845b08b20a6c0de893d0336170413d83c3077a09dc0af8265115e22d40ae883108f6097446188c10b4a16644628453010e1c7445f8433098a294433f86770b0a0b2c44044539086116c0de819b041e149c51a88bf045e29445cd868284cb09942298961010e149c4b3445384ca24f422c829b0b8209ec1e183bd02be20c44bc81df010e28d4293822f139e24d4232899084cb066c49e826512ba210c1e1845902be0a6c1de85c104f620c4219845b130224a42d28687011109962838087054222cc2848978800724f40018028830302243188b1b04c900a60df89748007000c01489290302021c27a85a508be21342bf819b00b6022431986750c2219f45288465045e114c299895088a7021c0df819b1086121451a81dd11b200ac000808305ca032c4b6832511dd06062d2845f109a066c283820f0302103424a82e505c610cc1338453129214c44ac445388a628d2133c92512420c2c49641818b4a19f434186850cea2c6c308808911fe01641338533045e28d44904029800621340cd8029030224bc28e89348303060402d866f05c623e2229c22f08c900a60c0808708a610cc014892c88a7169422f84950cfa19d432182e50112114c49746439252016c33141818b4a117c2838087005224b447f892f0866143402c8453093219f4342862d0c22190c299818088a70b8c16e818191be248a043c5c10b7a114a014c05b010e19d433e86330c22169422f8465045e2404331808500022ab421880290302077c0ee88d89203016c04386330c2214cc47cc2dd1165237e23d884312e122ce4ae894d12fa11ec421484d837a22ea2ccc5c10b7a141c28488bf08a7077c229420386462302001c1bf04ee096c0de819b000622ec494820308fe2602299c2e314e1080e02d829d0b8216fc0af8843085e10c422b820312ea1664299859c8b33263c2d381868a67016c2df83c3078e0eac2998596840725d4171894c800706fc13b825b037a066c101884313a6265c2df8003117a22bc46188b30b2e10dc299c59f030d000e2cc80030a6516662df89071212240c480869b0b3a165c1ca859f057e2a84236400380062c1c58f895e800716fc318863304a218440018085072a00c42ce89568a6716fc4958923126624842cb84370062167c33242039252116c0de8997037e066c1018479130e230c484896505ba)) (q (ReplayFast.packedGroup 6 0x28cc0da8261149e198409789fc84070a3c122417b950e119452640c7818e04fe002829d0536297c16b8a5c818f066c14d829d000a2cbc0bf81c105a2108406382d702f62a1c0dc8c01149a28c4044802f0c5e2c145c98a85172a04fc101417b800a1064210829b053a2cbc168817a827f03cc0bf40c788320a6c14e8005165e108416884b9006a0a6c14e8005165e108416880c704ca2a52063c29d152e001414d8a790062108459782d1033605fc0dc8c01149e28cc063808881bf14ac06f400582fe0014122852b027d091614d829d01bd04fe14e829b134900161688421053a0a6c0028b7504ca26ea002c41908420b4414d829d16ea26ec25c803508321084168829b053a2dd44dd84b9097a16d44da8005138226fc29a82670b3e091422082b902fe04fc0e089d301861ae439c82950bea07fc386429585220a7c2e183e30a9a0f2c34c83270bf213dc4de426785360a7406f89bf048a0dec4ca82d10832108414d829d16ea26ec25c80050b620a744da89c1073204bc4cd4005937e030c1338735048a0de40e0873b079a1cf435d841908420b4414d829d16ea26ec25c844102fe0cf44da829107ce00d40b489c10cce19b42358535076e182400284c9098e143a002c6770822192c2fe80050581099e14d829d16ea26ec20c842105a212e414e829f07de00d41d34265972a037a101c58f0d89070614d829d13a604fc0bf829f04c905fe14e829b02fe26c44da82d3137105fe14e829b04060a7414d8a7d05ae2a3209fc29d05362fac45c40bf87da2fd2016c17f017e0a7414d802d0382099c222402d853a0a6c016813e83830a7414d829f052a0704132c40508020f2a063cac5172502fe132817f017e0b7c16982e1018e0a744da81c3152102fe13280c7017e05fc14e8a8d05ae0b544dc81c31549099614d80bf14fa0a7414d8a79018e05fc16c82db053626c406ec1c314fd031e05f817f05a2108420c829d003a005414d80c7012e03740e082a314fa29e416c826514fd0a8e168842108320a7415182d305be099454842a385a2108420c829d151a0b545528265993a12f2063c0bf02fe031c4dc829d048a0b4c4da4245853626c2063c0bf02fe0a7414d80c704ca19a41d9820385c20b6c53c40c782fe1bdc04086c502961b8205fc0c7040602fc39b4203818e0cf414d82030cd2187c1ff8bf9115202942678cc30e46053436e420387ae2cfa063c34d067a080c1d9866907fe22a4267861f17f2029414d834b06420ee412280c703f20a8c60d80e90d8d0a8e0a686cc818f109c210829d003a008c0a680c70a0a0cea122c34b048a170c14d85f51511080e5718202848b2b8c19e82450cd20ecc101c34d054505fe1018093017e05fc39b8ae304b20a8a0bfc17f0405099e204898280bb01744c240bf85360a7c57a80bf0185096614e829b04b1024e04983b304060a6c334861f07fe2fe445480a5099e30a2061c3df018509661a9826682ff0d640bf40938126080a0c2c095097505fe1ed818481270cf414d829d04b20c04049818507b60a8c571817f0e6d0a8e362809f0e310a56201840715ad096619e829b07ce0a5412c8668852b0f5c1fc426f824a2b82133c0930601099614d82598c3e0ffc5fc88a9014a2c32122c61f07fe2b2c1bd8ac884071b640a6871e830b0a6c5f1831b099e06060528b1482ff0a6c14f83df071630ec18d853f099e17220bdc0350971020e065808280b301640178be6826315bc65640e989aa0f3c2e340518b4e2042026c5a7173d000e0268003005b10244c2400380a2000c016881701d215a44c285bd0a6217ba074c003005a205c028893d173216fc13885bd04ee2de442282f905ee0bac186830b0b3e22ec4ba895d12f2114c0d7849480a300b4074805108b22c4a074c003005a205c1388277171d021e4728980809b0604016c02d067a05ea01dc1eb18a100b601d817b010e0134016895f026222f2016c003089a00b445a82fd01d203c40bf8962809b021c0bd803b030a257c01d8347009a000c600893704ee11cc23b82a31245061630680878076021c0c2894711be254a0c2c08702f60614101803b12b9080e0988202830b021c0bd803b048a258c018803b009a0124491869b030a24da122c08702f60c8c4be408782f60964122845d010e142445d82670c8a0a540438433007601340af893d035e125c33e867504de255422b85a504ca0224490426f809a00c4137429582f6021c284845d048a22ec13384c5000624f429f8433090e16f40d785a7052a209441385310b750a5629f83c7077a0e2c4c285310df60af2133c45d0a12131434684f884b30914043803b128e22d4018845d0a12013449b81af1216294a122c03b026225720bfc04309ea000c1e18c37067504c60018130810f021c4bc413185e603bc4d0403b82f60134001803b02fe099c4a6893d1302169c09881af034a22ec4948481010e126c5a2897912fa136c4764131927a169c4c08461169619fc33e86450cea18b4122829511ea22ec098892904b22e2448242bd8df215044114131963e04c2024c51f00910a5623082bc82ff00ec4c0897f08ae05fc2d68984807700ec298898480772534133803b052a25f2151c25d0346205214ac437009a000c49e88e5054611b433e862d086224a40f982948863019433142a3834a012449441318262) (ReplayFast.packedGroup 6 0x16f414d8975130a14b42de81870a5a11d45ca802d037217042df85b1095e0f1434a8395127a25fc4c08393125100b629684c10b660a4419e8293005a122417086a9129900b6001827704e2092449e897f035200b214dc18909110a462de8267831225aa12cc00304b2244448b823511e1096647b8233046e23ca109c7e70f7e070657187de837711dc0dd8c7e831b16c4011403b836e126c01d41898a62102410940ef87860ef41e388d481a7000c21c8435122d017e45d82e512d500ee01d88a6806311542d2402d84662032011c5bf1921005629b8cd2800b005412c80050381005600282670b7a00540ac81390046063200ec57f073900160a98005003a04e401686cb0b7a0f8c0c6401d8d7e00160a680d303f20054018801d07ce0bcc00284270842106414e842b0abe1c441a283d1005a1c541fd85e1115a19a464f870d0c3e09144e68706803b1b9c17e82f70b3e0bcc00a8031084e108420c801d08560c3c25d8195029a157c14783d10de203bc1f38005053a0a4414d8345091e0fec5608a8b153a27bc52d866d08d2017c0ae86090312160427b851107490c3e10580d285fb07e406942f7829a0bdc21084270856106400280d303f2157c2cf829d17b2165217bc59f05e6034c2108419041607e425d86f10e22123c1478ac285e7084406941ad9896067c0d68a5a82f732dc33440ef81de05ec37242eb87ce19ca069c0150062034c19e8153029a1afc1e883e707f619a430f8bd50d990af60d781ab13450a8e2f584b30b7105ee2f2817a853f2bcc56c40d382a6001414d829d01a62d9a14ac3e715d50a4e0018914818f18142e34005800a099c063851b02f5099e0168731029a03ba132c9b3136e0b544e240ad815a2bf2122c28709c500161228005005a09941a3873284cb0f8c2de8245000a0c9c1a38ad702721b62122c4270842141413286d702a60912132c29d07e6031419a424583f2109c20c829b01a6080e18d831d07c613ca0bdc17b12f62eda0e0c0050e3d06d62828336830b0a2427385d282ff0a245d1417b86c2031e1f180c682d327345d68380806300c4394413f84460382018c031051e31743fa40f184fe2ed2070c563050e092a06ec399143d02fe1f88a76812719a41ff83d280470054394800501260f8c398401582aa02fc06e8363002a0a6c01183db0632300c18d40c785362f2a05fc0c7069e0fb4070840b07ba0a7419a80f1017d0386063834f053a0a6c18080e10842106409f85df030904fe063834f017e0fb414e833501e310842138505018a03be01686ea818f03840028421083212e458185df018d038614e829b01ba037e1a782fe81bb00140ab871e818f00b4399409b8af616ea01bc3eb075100c6016873e800b001414d80c7027e00dc0e1803080a70f741f5840a806f031c00281c3027e031c002829b01ba0b5401b81bd146100de0298037053604fc06e82d51502026c0bd829d17ee031c0cd800505a2005414f81d5093a2ca4526831107960c9c5418509098a119c3488b0680a704fc14d80dd05aa0014063819b01e228c40708053027e0b5406380df0009038614d803902fd037e0cd829b01be06dc52640dd813603740bd829b053a2fdc01b813f018e066c00282d1002a29fc4f58ab1087a06f45948a6d147e295c01e846f01c217fc3128675171604cc50d40e188de0a6c53f803d02b610f402f8291053e07544ea831107960c9c55984c5160e18bc3198645160a19dc327829302de2e4c1608377045e2ad42c28579157216b455b40dd8536037401b8ab1000a03840bd829d17ee04fc063819b05a200540de8b29147e295c1948ad7062227540b680df8c4a19d458340dd827e0b5414d80dd06562a0a06ec037053604fc16a8a8108c20014063819b0a1213140db8a4d00ca138201bc313006d026e0778004806f0014077830f053e031c0b4800501be06d41e580dd065207044ea89eb006e026c1018a1b026a282407a813f018e066c00282d1052200540de8b29147e295c0ad8600840704cc00241c1800a070c06341b5838625d206ec0c7000a0a6c06e40df818e04fc0cd800505a2005414d848705aa037c0de8b2914ba28c45268b070c5e2c142ed817f826a27ea0bdc29d053623a44ba4169800a0a7414d81c317ed04fe00280c7053a04fc0db8a4e827f0a740788a33018e001452f81c3152204cc09a8a1713fa2c7c56285da81e3031c0de800481bf03c401840c7802a00741688b27000900c60188a7d05aa2a92018c2d905a629fa002c2d10842106414e829b02fe0014597803101be12f2018c17f05360a740028b2f01be00c2061c5650d6100c614d829d000a2cbc21082d1048a2e54061829b053a0014597841908420b4425c82450b622e5409f80c70b3e066c0e082030bea170c018816905ae2a5c54a853504ca06fc519416985360a740028b2f17d605fc19e89d3003a005453c8a87150a14d41328a31036a05ec526823507261c6c1f28397079a05a459a837e84cb00bc5c98443046618a434e854e80630a6c14e8005165e106421082d1097209142d88b95027e167c0cd8beb13a600c45428265094e28c2132c29b150a106421084b90b3e007400a81b504c205ec11a812f13f500c614d829d000a2cbc20c842105a212e412285b1172a04fc2cf819b17d6274c00e801500620b5c54b8a95173e)))) (q (q (q (ReplayFast.packedGroup 6 0x2caa210c3df1839106600189888367000c0d9440f8a261f0a093c3f1024d04c61438130880b0f8c2b5440389be3082200c0031235072e0e981ca84eb09d4616439d83d632ca1b1c36905f9009620080c90b7a00941448adf17fa0a3c4bd40d781ae186433683b2804b032400980210162009205dc0bb013d0096200802518661c94380872b019b0d1417540258b7a0a0c1478adf0fee00940ff833711c100961ce828f0b7a0a0c56f8025026a04cc201837b019a02a437f423191f624641188942819b057c46883630da100960648c5d04360e7466a828307c6175445c80cd17020d1c211841b0026009425c859f115a158c2d7810f080a032c475440582c2057c46888cf11ba0d8c232440382ca057c2c3405b8586016a200cb03029e179c36943c58a0a33545bb439d827216f41ce424782ca057c14282468787029457e43b986ce05a21d7c647133d08de4f88a1f046e283a1d2c4d5067e078a1cec28315bd0e6608086f286ef0fb41bb439782ae0e5a1c9c3ff0c3e0e4a1cbc14f0da50e4e31389e286ff17a4607437b82c2059412d437987da26621bbc5e913310d8e464823111990d864a28ade86b317dc57743538b6212ea19bc0a90dd90cae0c5863c81ab035430d83fa86530fbc64d41cf839e1762193c34d063d0c4e1a083b2861f1124578412786e2049c1d5430d87a2301a17ec2c318610bde1ee82f3869e1a82178c61f07fe2b2c56985c482d30f540808168854b163c361429d91a62d5214dc091011a009a02dc6ad1479011e21b805b034e14cc309840e800b02740238004852709345b88cc2810711c45314057899611ec02f402b80ae00ac04140f7879a0fe2002c00501ed0a460028a24839700140e54279800a2f72138c00515cd099e0028554822b001408a4259800a2d8a124c0050a05074e0028b24838b001465040bd800a02f20c4c005113d02e600280b882db00145ac40ef800a3022063c005179902260028af6810f001426c4077800a2f82030c0051401017e002842e804f0014013405d8a4a2cca02cc06d05de0b3c48983ae80930f3c1f3859b07f100f61e783e7018d00ee1f386a28063011c5cb402d807600c401e802d000609c413b8915127a10e40d5804912ba017451d867f160a176c47a8af9049225fc1488b93101a00bc0db88ba809300b40018915007600c401e8161090e09c413b85a50d2e11541248061052221cc2db859110c500ee018803d005a26140018915127a2534024805f0c1e19fc0438077120a016401d40878006245449e81ab0872021c4c0845f0931017e00182f1122901260018915127a06ac21c895d009201762df83c3078e167c3388086809328ec178867e806300f40168985006223a44a682e3007700ec45d4031930a00b401e893d006214fc030800302c224540d580490b4a11444bc803b000624540d5805f11760c8c017897d172611745858a508093121c4ae846105b2074c4b5805d160a19fc528804912f901764ae84871442000c0448914806300c449e403b8b7a062401d4031806222ec0b08003122a25fc0d5805d13a223a42d28323089e25f44bc845d0a12131427c868d160a02260b6853d01dd01760028003122a06ac21c8161090e17042df845515f216944f0842f11ea074c4be845b0902176c2848087199d00c60b082dd05c625fc4ae8031129900f601684870006063401e81c500ba017c494893d011222ec001827904e20f0c1de8277078e0b8c48a897f129a2be4185830d048e23d44bc81e511aa08c40ea88008113000c24381c51176000c13b82710a7e09240c682dd122a257401782911726022431280770cea2c7c48240618b3224f202ec985051e00b42438003007a07140c6881e807b26141de803d0a4e14c402e820f042e018418f81b9807e28a2030c985007a0f0c60f405d807a2614298802d031a000c13883c304ee01744e8828f01da011461b8133026a096c0a4824702b217a4030825910110176016818d026601720c6c0030372063448841b9800606ac0d2890c81a7118c30e405d84ee096c40a403d805a261402e8133007901862df83bd0b7a0f1c2ba857708aa0e3201ec2930b7a24f44948905163e18bc3228b050bb623d457c894d007a17ec133405d80062454099802d031a034c4c2805d037224f449489050b3201820dcc5bd031201b413b825b031a0f0c1e3892908c606e450183ab054a167c148893d0bae24120dcc9d1090e011403683c3077a16f41e3828f01da17c42fa80970b6e04d40a78a61071e2cf41d788d712b60274598405d84ee096c016818d01a6121c4c285bf07860ef42de83c707520a3c2f885f50b3e16dc2ce841308f201740dc88e880bb1a6c24c867d0cea24a414d806500ba142c4be429b926e2c7c481418d8356068448f402d930a25d4296802d038613042d9818d026a0962148c93d046625fa0dcc04514ce0ad20c6c975130a14b401681c3098216c42d9818d04ee000c13882490526022613b825d127a0224494418d83860ef423b853d13d212f42258320805b00b445d4089833a2022016c003122a25d44c2802d0372066c148829b005e0a740c6808904ee09740018271049224f4119886281132504498898f15561dfc044418d84ee01dc12d818c853b00bc49e897f12ba24a44fc8b92853725d44c2852d0b7a16cc0c34291930a) (ReplayFast.packedGroup 6 0xb2c2c683ac83a7074c132442f80c2028a214cc2f1861108e0928b848823048c208441b8a9615143e34411823200821e2c21912f602ea144c14d0141086614780a18432028200cc019059d028644b80a101760bfc1f3828915d620e2144c3270fa9028644b889905fe0d1405d82ff07ce0f4433983fb107219a4144861f12f613c456e85f70142158c44789cd10d10e8e1ce81f48017094400540bb81760e8c0a687f28747227405dc0bb02ae0e8a05bc5b5006a02dc2dd43bd899e315a1d1c0bb0433053c3ea40bb878a02ec10382ff043222940fc8cbe84330bfc0fc814d04310d762fe83a284330f9c1ae40bb878a02ec208889705fe22641de821910710ef644b82ff11320d1444d83cf077a21a456d86b10c822cfa1dec3bd079e0a1408583e707f619a41ff8ac9054a21e205dc3c501761046629815881770f140ac889905fe02ec5688838817704e444b82ff11320d141e785f507ce0fec334861f07fe2b2c56480ff0a7e02ec43483d3111e304401a8888817702ec43c44018696309c4734089850a04e4111811d169231340af8088878b21540a687b2835f06bc4d543bd9136030c447435785560c62106c3570569002e106800a875f083430143a3841a10421ccca6f17662bf21cbca6f15fa003c5d9439396ae0db405e437b85420df2061c0c314210d8619e818086bb1e7c21587f086af00441ba433793be25ea198ca110c8e03da193c4e707e616f409c8add07c630cc1a58c430a72115403e80af01d6058c15a82c5166d0bfe3bb814d0ea50bb60528c2485370d1c63042998272244a10bc369042d0a5e1a38180841b08341e88299052e0f9c5af420d841a1c9c106829a854b14fc5da429b829a1b7a146c3df04890a2e1618347192d076e1a38be4800b0da41948cbb000a076a13cc2cd186109c6162805e84cf336c17f82ab01d509761e783af15b10966588836d018d092617d8a90848f12342d4424596fa0da409e813b048a048c1668ba8848b01dc5f4802084630d741ed84e50bc630cc62185d100962a4a0b4c54902d106065f284cf0302076a10bc2c3017d08360ab814f0da9081613f89e68113088c65780891709052605c8148840729d44e281a314b5074e0e98a8b05ae2a720e9c2e305ba29ea0e5c3490ee1071626e8024836b01cc34a41ad95ba17d20d0c3ed06920cca0cfc3450ce506261dd831e8027004c12c4005802600120b2c0130535015e009805682c7004c0e54161802614ea0afc01304f10456009827081e7004c13340ef80260452076c013049103ae00981d281c7004c0e240bd802602f2063c013031102e600980b88177004c07740898026031a043c01317e101de009808880bf004c0434027802601da012c01300bd008600980268037004c2658479066214ea009c0130852106c01080f301d6009410682030026009401080f301c60804076801b017610a421181b48037004c01284290042080407180f30846006c2828b64804b009437780250026081437a41518c820c3205dc2ed1701009600980ed004202ec0098025051e05440aa85f50b7a2b7c2e785cd064d05460b0815f115502ee0af81610176051e1d18a4b145e067c4d7414599a2091205dc0ed002502c60ce8a5a80b329d452581a1145d0086010802581d6004a010c0b101760164009835702c2057c076802500420c9c28c8cd08163004c1ab8059016102ee009821704121bba058c51d19a2149c075832680b3038c009402582c2057c2938525004306b46258a27034e2912009c0590026081c27f86d302c2058c6524013804a004c3978013004a01640fc828b0dd1004e05d86bd017605941fa815902ca051c118802500b210a420d81610026006c0af8021051e0a340fc814502a213cc05883370746308c04b41478dc602ee05d8147029a1caa0a3c165068a08c40a68139004a05941e783f502c217d437a83e707f619a41238adf0802051c49a4247844200940b283f50bea057c14283930e2d08c602c81f703fe1c0410cc3e7085505960128165051e0e5c2fa4165872e0a920a3c19d1289016602c8708828b0a3c4a1836080b301641de816102ca315202cc42908460864282805902c20594147828d04160dec12e8231028a051c580423182c204cc0af812f048e0e6456f88ab04621bca1ccc16102be0f1c016894511fa32ec1d183990db50ef60a7842908460f1410cc05904221c2a0a8c3bd077e2b7a02cc0590d7a0544146828f004a004c010821915be02c45ff88e084331bf438984290836058449a8401128a0674377821509e6263438741518da601660098021051601640a8821d0d821c0439280b107b60d744ff84cf063d054609c801300420a3c146815115be02c436182190e05016602c828b8272009400980210d921cbc382828f051a2b7c05882198152238a02cc3f50026008405880590176004c01080b10836053410c821d0e0220cc4ff853f099e0d2c654831d056a1c8425b85450e5902ee0a686c080b32d84147821d0a62149c28e802517fa108c20d86c1063e0c7459b83bd00b22b7c05d828a86c30a3c146836088570d140b543378dda0cdc26a89da804b00942de86c1051e0a0c4c18ade85d315f458e42598bc20a0c12c408189220204174425384a609f2115c58b0456097a1b5c36b162100d62da80350b75109e238844d037e)) (q (ReplayFast.packedGroup 6 0x7344f341ad84e609b4125417b82f60eca040c3430101011e56380468323090411d417585de09220afc5bf06d504a600083c481ab16bc187404d83560132069c1ab16f5034614380270ba9011e20a805680770b8c0234001807607e400040b388ea0e9a058c5a11569000601d814d00021d1a030ca09034a27d2007c9cd0e91000601d81f902ea003c145832903e602cc1618347007608440948001029a06b403d808d140a30940308ac701aa01640ef8c6707760bf41378a3c80c32d4c068400f87de05d401d800f02be018424d88a7067501c60d280d280c300ec0ba800f02be0fbc016828d029a084400084c102521e1402c81df0161003e01d8129005a0534108800102ea0a040e9800f03222efc03888b1114e324c03041d3829a08440c88bc7024a229c108828103a506462608190841f048c13c40f381e60eb2030c061075906be0d784ba84170af44e24203895600920eec4cb08e20bd20ebc5490fdd074e1f783ad075210a412a8481079232520d7c2c908e60eb20d6c3050602112c35541a38a2a0fbc222417f882e130a0afc14d191d04661a88ccc81e70dbc2cb4041808a01041c6406980d201b45d4408587de0a32004c7ed15b21fba000c03b03f204a44bd800106d200ec105821101e604a40af8009167232e2004c58d001212f200ac2cb08e2325a000c17f01e60fbc01d820b025206b416184a519b600541a38329086a000404280d185f6019c502831c810b0fbc1618cdb094a10d41a3817f0076084410581290502051c0ee81af19ba270c0d18a5501a22722000c1ad065202cc01d8129041605fc07984a5002a084406a8347058601ec1808329003e003c1f78cdb094a10d416882110416167c14081af19ba02140ee8817045e09a431f86110002275a042c07b072a04644cb8137021e08bc13486390c7e18b430882bb010a00bc51b41af8652003c0af890f02c60eec6338118802b2f1c6228591170a00520d6c17f01e600ec108820b025202dc22485af0f0a12f40af82cb08e211dc1dd8c2f02c6323c0a381df18cd069e1a3843517c903ce079803b041604a42dc8591178e16ec0bf82110502069c20c818500b2010c0eb8b87047a0ca4463827c834f0b0c1a38329060a02cc03d80d481e704a42dc858d0b760fbc0d380f30b820a320d3c03b041604a42dc8591178e163435a817f086a069c64780b100b21e12058c1d703ba26845bc804318ae028c21e405980b202c40d281ab144d069e10581918f0a061610181af135e069c52540b1816229120bfc14d007503561e883e701aa0d143c74175841600ea04dc6b50135057e2da85b90892057a0b1ca0500de0b341d6415f87de16e41d38a3d059612f2094c28f007500562c885b50b7211242bd841f002a3114115406182520184129403b82be00ea071c3e7066100ee1fa803b02b2038c425415f87ea316a095c28515a903f61da80f681c730140af8285044604ac07e817501c5049e3e989cd0f7902fe15880af063900ee1fa81590076085c1fa80bf02b1031e1a58332817f074c01dc055024e0d2c27483ef027200ec161828b09f613f408f80bf075a0eec1e3835702c100ee093832707a2031c0d6803a818f031c09383270aee0d2c1fa85f308820a641a08aae818f049c1f780c707be09940168244818f0fd40ac80c7024e058c1338127018e058c132834b06460a620b1c1fd07de05fc27681850776154c0b180eb0b1a127c1658485076201d4107812b0321031e1fa80c702b1099e3b5877515c61dea132c34b07de0b0c25982670515031e0938265059a031c2c881fd1095031e274811f177a10dc06380af12ed0a66443886515c62232132c34b0a3a2cda093c12707ea099410b815884cb0fd40ac81d3805a0a620d6c3ff0871049e09381ad03a625ec2bb8abf0eda1df43b781f195c61e0208cc119024610440308cd683a706b41fa85f6835b0fd40ac81ad12f6049c62787670ec62b8c3b441ad87ea056408f83f50359049e1fa8159089a0fbc0f883a906de0f241e383bb075a049c132832d0566074c23c828a84cb0fbc19d8c0515c1074e627844d07de07c41d4836f075a1154159847908e6214464b82650616074c047821e84cb02bc62b80451532270c16e8ab883e30fd40ac8c4f058611540f88325065d049e22683f5024e05641f783a906e2336c13280e305670eec21a80af03e2315c66c82b2824f0fd40ac83f508aa113419082c3005a0b341f78c4f018e114c0938311065f2144191c3411551049e13282cd018e049c2c4843505860c8c18e832503e10c8e54982b5001216ea063c0c7085d0c8613283210b120c8c0f88158864710d40578325065e0c74159c40305660092190c0af07de10dc1d5832106de0acc21a8025063e0c8c201445587ea11340d685f688a704ec65a41ad835a0eb413283ef035a0eac1b78435079210dc5de82c3059a00b4229842f017a0c941968a05063d114e2298158835b16b40d64321886e0eac190836f0869114e05783ef027217d42788add15d22d0c57d444d87ea30e2217c42f01560082222c35118c5110e20d87ec8883110443788a30a96224a220c89510e21514433443d882230c221cc7750ef60f4c3b5443787762e0a21ac4ef09be0092217c42f004106be0d782028477000c11d432d818e0dc41968c3088631294256802484cb) (ReplayFast.packedGroup 6 0xac03f801d040e1e6200ec02b00fe02443d1801d0056030c3cb401d87ce00ac03f879d01220a1c2de87a501ee199c33587970cbe181c0818bb50a7e01ec3cf801d0f32054c008407b80f6108c139878280ff01fc01580b5840e0f9c57582090e9901fe03f8091018600ac66287ca80ff00ac1e8809101ae0f9c57583f90cce197c03f875102a61f4a03fc02b01960f9c111828707ea02d40a985f700fe0f8c26e80d1031e096c435811117921f5205ac02b016a1d3206bc02b07ce2bac3a581530f95032e3ed81530eb1030e14385bd020604fa05ac1ff0021024604880b500561d140a98798816b02d4104811f016b024401580b50186054c01ec03d0fb1030e3ab803d89aa00f205ac09100561d6c0a987dc804f054c0ff80268123032404840a98b22108a048c02b0236081c1368295040e09fc01587a3068a0ecc3348c350f2d01ee0c5886a803b088c195801d1825004603d8011004e16f414380c300561d2a03dc07b1492004401385bd050e030c01583d100aa081c054817b06820d1404887e2815300ac3cb407b802201ec01580b50196081c13787f101520d1406b40cb84de028205ac02b0f3202d43cb409187de024416180bd032502d613f80b50021009e01380110056038c08583d10eb61d3413f8cc104ee038433486790195038e01580270eb6038c3ac40cb810a02ea013c02b0196009c103826c804f009c08580fb110630f207dc02b0022009c08580cb04fe3304111879681c30ffc564853f0491032e14a87988187088c0818cc080eb2bac41f40278056009c14a87a6804f00ac03a8026816b088c6654075852a1e943ce80c3068a081c3d140278fa61e644c987da802300ac1fa8b0f019616f40138011020e056407d87f7028e079c0c880e1028a195c2e94011826e047c01380cb07ea00ac5878159016a03ec3fb8011024601d42de819708ee2bfc0a2823d18d102d62de822304820a3c3fb80b4804f032c2de83f500562c3c08f8027020606ea013c0cb023e00ac1f38027037503ee0158b9c804f16f41fa8b0f044604c45da8b5d195e156c5b8824101f60484013816d18ca24e44c14121831e11fc31e40cb87ea047c2f781d30196041c0a381e704ae260c0c840cb81960fd408f85ef03a604dc0158b0f0022048403ac18505021302008c01102fa051c11280750259074e08f80cb037504860f68120835314fc2cd4145828a082c4d74145828a2084517414583520af4522412187de15f40f58c2f05d1032e1fa802b161e088c08d811f019604bc0818b8504b60f1c01682fd0819032e1fa85ef04462ed45ae8caf0006032c423863d13062bfa065c0030446157413d8121040a05b44d481e9019504861e483bf145903ee511830301f5040e1118121028a040a0ddc3e710321d7c0cf880282e31a7c25f4145827a074a08fc20702370fd40ac802b829600aa07dc76115d62012065c47f01950386121823e819730bc64f8a2c816b2bfc0c2402b81c205341fa802b174231d462981330bea22142b380b501da155c35a824d096e109a062ca73148606ac0ce8ab903762962015c0fb03362e840998c4f018a03840a6802a816b2e8408d8c4f07e6031419c833b068e1a5c34a860b042e07d2015c0a107ca0fd42f9811f13da270c06580b50055047e1e883f90cd2187c0a140fb829a2212070c0fb0ac6047c0a28171018a2e841f98c7501de03842b381cd044e03b41d1414581f6158c143814d018a088414885dd09fe051208fc3f1023e29240a4810714d6093207dcc5301f50a4629885290ba503ee0a683f50bee313c1c382870b7a03ea00ec11100390a362be893a85030ca40f7828a84fb0b6c54840b58c2a02d207dc3e30baa03ec5d04147830a2dfc0a3427b8ae2157407640fb827203ea125c027049503ce07983a884e7123c65840e98d2603a2136c7fd0eb603343d340e381c61d42122c61f07fe0912133c7a701521d6a108c00504f60212078c0f100921ea2078c0f10092099c13e821104e6054c136427d84e609f40a9879307ce1d1c3398833068214fc62f87ae84fb09cc3c987b707ce10ac0a9874684e733143dd426f87ca2baa078c04901e2099c0a9826d04de08443c9426f87ce2bac3a3426d8e8e09fc1e787b715a21e4c094899f0cd22e9c11187aa81e3012413387bb04da1ecc1f283d10f72267c33386690cbe187c3d5813102821ec407f8bc901e204442ad8b850712320a136c1530e8e000414a879284cf01243d640eb824a164c1308483075901260a58049029a2122024c14d0eca01241f38aeb1052022442540498eca216c133885d07ce0cc4429810b01d620a41428049054a212a075c13915a220cc33988590a7e0cf41f980ea84cf1d9409c85bd07ce2bac414884b15ba088c60c8bfb0ada156c240829084ab2bac415425397f222a405283bc834f057c0d340eb80be03ac19c40c78696017c063424987fe187c5fc8acb0b8e029407f84cf052508ae1ad8180800b244c0168347000a0d8a075c3f302720604153802d04b1017e27e815f01d6017c1578c3a83930f8c278822a81470724051424597561002008c011001a04b2114cc8d137104161148105175d0906111869f09763224239863c8477052c0a987d684570a1c63b8358842f073407741038206041c01041df86ce05a20dac1b5067100a6014865c83a7))) (q (q (ReplayFast.packedGroup 6 0x1e9c01a82f113b2004c51540358f2a189c3d3402b846a16aa009ca3504a5003e0078027042a003c07e801300fe00ac00283d1006a00ec2a38ad90d5e1ac431b83fd17b61d0c1318167047100ee07e807f000a0a543ad4035802200240098179001e03f403f8027000a00d401d875907ce0d84339403b800a009c004800f01fa004c0088179006a17ac62f84b3054614fc56486b107fa2f6c3a18059028a12040468207032900d613387ff0f2203dc2f584b3138e0a8c02c8017040e2d6a015c009000a004411587c8802703f40028013052a1d3a009c011000a03f4009802b00fe0f4401d875b068200d203fc02718ba003a01dcad902a21ac201ac2eb0eb500ae07e8005006a1d6401587e4806b009c002800f040e1ebc00280270012003c10388ad07a217ac01a853f02a21ac42e287ba80271efc0158748801f002400280fd001e004c01d87570ffa27fc26781da807700240028013001e03f41f3819f0eb60d840b54013801e03f4004800500261d5c1e88bdb0c3e19a44cf87cf01f21fc2009c02701fa001401d8005004e002407e800f002205e41f388ad00260a0c0cf87490e86059c5e28405097611cc03f82ff197a04bc0d7407f8b06290201dc3e703fe026a007c005004e03f401d807f07ce003c0ff800501fa00ec03f809b833e1d1a03fc75700570d04175400f800a03f401d802b001e0cfc24880e9019a1d6a01dc03b0e9d00ae07e80270012001400888ad05060f842608bb900fe004c5e282950e85004e1f3819f0eb1003e1f38791074a1e2a004c009000a1e74004800f000a009c008879515c631743d3400f800a00243d18005001200443ca83cd01fa1d141a289cd0c3e19a459f40098022001401380fd001e004c3a883d10f822f6c30f86230cd21acc004802b18ba1faa015c345167d004e00780fd004e001400880130ea20f443e087ef00562f6c419861f0a7e19a462f83e707f60d0407d4013804e31740078013000a00ae06687ea8027003c07e80050ea1003e00780b70026026c01583d30d620ff45ed402b816e003c009809b000a00ac3ff409b800a004404d841b1065026e00887c8802702dc008800f01fa001405a400f8026003c0138c5f016e17ac00884b30136115c29f859f079a03f406285c50d5e196c08183cd06ce29cc55c8a4301a60e02062c013001e02dc07e80c50207099405d40c5800a03f405b826f0eb502de0138c5d001f02dc00780050022040c062802b0ff5031606280b682071f14062c345079a05ea05bc0b7001f03f4009800f079a00140668bd50c3e19a433c87f105862c8c3e7400f800a0044007861f0cd219e417f82c316461d2a009c0050022004c0628212816b02d43a44013802603f401380c518ba0044002874f079a1efc0bd802b068a1fea062c3cd018a0d040bd40c5802602de07e800500221d240158758807703343f1401381fa0014009803b016e2734571861f0cd203ec189875a816f004403fc2950e9100ee62e8026805f00bc33c401380fe004a017cc8b0cd1004e0138011002602dc0cd859f051e29cc134863b160a00ec52180c5007200bc5068135138503160b78b93087e2afc5e88aba807728d40d881bd037e2a2452c89c300762ae205bc011000a03f41fa810316c202dc5e889a71576290c12b81d5100e275a009c02701fa17840098283018a07fc07840c594e6004430b821b1486040c062819d031e2962081c3e702050316062825682071d740cf880e81fb054c01340fb83821f9a07cc12506c503de3e481670f21038e33686530cce197c1cd8bd305cd024e049867881c3017c1c9895a81af03c44e6885281a309743d240cb822e0412013c00507ea009c0ac40b5805607c2013c0050f5a0824013404796ae011c356409185da050a013c005004e1eb4002879900221ef43ec83df07a20f9c1fc86690c3e050c052834d184a0c6c3e88a35067e28e40b382010f11009e00280110fa6049c30f83e7004d01fe4e6861f0cd20c3203dc10f027603e203acc5715e900761ef838f07220db41588148800b01d40a5801d02720014144407580f6007403f80b500ea0cf41a0814d0196024427284211069032e0c08834812304e4048884080eb05341e883e500fe0fec334861f016a01ec00880cb1056050c052883d1866097403a40cb87a20f9403f83fb0cd20ffc30f8667016a00741ef807b0a0e20b40a180a7107e22a42e282f108760d941db84c709ae0c2434440c3879e0f9401a81a907ed02d6137807e81230fcc0af805f066609c4210407f829a01fa03dc3e5029a01ec03fc14b0ee630fc3b2407b80f621f40cf882e80f7052c61f821c807b042415883908057273430f866901fa05a200ec01d00560534429402b803a00ac0a6883707ce067c6298890805700740a5814d0ee900760a583e7003a273430f80278cd203da00ec3e7029a004412a876a802308bc078801d0022009c6394011803a00ac00881530f320f4403d87dd00fe1f544cf803d048a19a203fc3df0fba0f441b483e705e21a8a03dc3f5016a01ea013c201004d01ee0a985f7070d009e1fa802b003a0044639815918e205cc0858569035a043413f878d044e089403d4011802200ac1fa802702b1004600e802b07ea00444568158802300742b7810b0022043460a8c6f035a089c112817300f703b405e8c78803b) (ReplayFast.packedGroup 6 0x2746418b770ff21a92023c5f1014e011a03dc04100ee0eec1e383ef00f60dc401080b5023a04941cc809d03960e7c09b8b2904c101de0928279019601dc09e811f82760082065cb03016901de05a8407005a1922020ca9b024a02d41b4827907b22074065802d0cf604f40108077008204da08ec155016b00bc08480b480bf130402a80d900be12e2061c10f0a42074406140d98982015457240b781b222e2021c3eb17da2d740aa8409008606f405b411b81da3262024c14d187e0122087c10f00aa2d02051c3db063d015608d84ab01460d2402a411b8386112c05184b10221028e0518409088e112c5a680a3888e112425584af0bde028c2fb40ef94fa26e40778a8c81b325a406c8972822f1024007411195122aa407e89c2821f14542604093819e024a07cc09f0812270c54c80f9157101f603e8bba821b019c04f40c9817a001406481a081270c5c290800e80ab024c02a410b818a00da02ac34d00a9037606e8a948213055c0004107988e0e5a042c7d302ae021206bc0d71549037606e8abc820b0b4424b410385a20afa027c343009d03f6170804e81f70b7c02740f985ba013a07bc2db009d03c616c804e81df0b5c02740e985aa013a071c2d3009d0366172804e81af123402740a7850e029a058c3e10161033e06c81b88137112c04d40038006033a069c03502c10346017821e817708640508bc101750336239835281930dcc07640b18ab230aa007c00f060e013a023c04f0982003a015c04701da2d5a001c02b07ba000a04fc3050162013a040c3d70a8a28441b386af0d62196c1fe837d02860a841e1404f8102013c0a787d08103055c0a68080803b0d2404f831f003a2dda062c3bb102502fe13581b70266096a046cb79190d022605e842e8007000c02a407f80fe0534044405580aa0232029c5e300a502d605f8158816326b405880b5136900ae1ee802a800b0f6c00240c38946080a060c409192d02fe0a7814d189e012205cc4eb038902de04b8c37178502d616c89ba81630b9413e40a796f205dc5d98a93195502462f182f68003024414782070001028e1418caa80ab053402a4091829a024204fc34907b6328c537401d802e280c0e54009803a002204dc2fb008a0ad2000c0010fe9024e000858e812300043da408d80021de2044c00110f5021600087e8810300043f0407f80021f3203ac0010fad01560008754809f000444540498002215a01ec04f073100ee1ee85df081500d62df85c1004900be0aa802b800208ea013c2a917ca172c1c5401d803a1f042a287c8803b151c0eb4011816214fc1f485a1156d003e114800f154a0b8453f400f85ca093a004c4430ffd00161f683ca8007027c000c005001200440fe80270012004400281f900560f3c0e3803b0002003c00e809307ca0a14001887c805700240088005038e00ec000800f003a07e43b940278012004400281c700760004007801d03f200ac43f4003868a078c1fd84cf0cd204ac30f8bf9014a07940018c490172009c0778ba080570024008800503f20fd40e4401d850a0224060811d18321034641400f801200ec008800503f20152004c03b001e00140fe8008801f00d4007886d005600bc04983e500120f3c00e800f000a0d140f183fb099e19a4336861f07fe194c5658bf9159203fc052853f1822330c43282a1010207dc405402f801e1daa015c035001e21c4004802b003b001400481f9001e0f441f383f910c219a430f8005187e049a007c03b005e01240078005001207e4049867907a219a430f814101fe0ffc004800507ea21fc564853f0b4600f41e0836d02b2023400e4049805e001400481f9000a07f40154035806a0012017c00f01260014017803510ed003e002800f006b07e4004400f800a0fd462040058092001401a83f30272003c0044049812600d40a68035009200bc42940058122026c064808501420fd403f8035000a00ac2fa804907ce21741e8885904ba0d1442d83fb03c619a4267861f018601d203fc0c9014e028c03f40a787a20f9c1a283fb0cd2187c06b40a3806a0124017885e813700ec3b24093807601fa015c3f5066d003e1a584e90056076c05f8c17005a003a048c14d006b00ec01a8b8d001100d63db807f07ca024c3a3834501360f441fd80f10f761b3c334803503c6187c1ff87b909a613440a08143159203fc053853f0a860e442d18c1105420d943d780910ca9026e00484f115ba158429f87b907a2267c2c1866b0c0e076c12387ae812701fc04d80f10f76024c3d8409b80122b7429f80f107721ec2048c0e305720d72046c0b9004e03ba03ac85107a205040a182a901fe029403a40858002002201ac3cf006901fe094800880bf11dc130405984d6097a01dc153029600240fd87ac806b0f9414f402b8696017a007c3f3001d009e05580a2802701141778a93070a01b40438b10801f04e412c4009804e004c0048005001e1e9c14b879a804f0024002800f0b7a02143cf80050012004c1e8800f133e19a430f80910f35004e00982d1005a0024002800f010a1e7a009c013000a003c0088035000a009c0078c5d0f4619e433586070cd2187c00983d1000a003c00887950f4a05042c1848d0056091a01ac79501a21e9a009c2d1005a03f41e88005004e00240078011115a021405d86790cd20ffc30f83df0f2a)) (q (ReplayFast.packedGroup 6 0x29c27480ab015e045c0a2802d003204ec010806d00e602dc0878338803304b408b801901c22c42007c11d0082003c0538001005a0844023804d009602ac25a845300aa0b34010404d81be006c0538976808f003c06f80a7003625dc08e812901be00bc6368ace801f000406f8041022202a406f8145000214b40074041823a01040d181288083000408c403d822e06d409f40338072016405680db006500e605380cb06310066090800500960ad420b841300320dd2019c40f025500a623880488047045c05f4013805a002c073803f014e04e418c8067140a111c46980c8801703bc00589b101c626d2008c471027d002e07780f701fa29e2000c02f026a04cc0088013008605241d68c3100020f1c1e4836f00660104005804705f2059400d80231466293c0ba89fd051a320401c8b23039a01345538a9480472dc405580a28017004c01780110086011401e8395026a04cc009802f0022010c0a4809b0066002c4fa8a130046295a005c041026600bc0088013008630c41b783c9078e0eb40a4809b0002011409a8395036601ac1468c81012e008459181cd01322a9c12680291436282451f806301ea002a014c02913e6282c0d5823300a100a62308029141e287c01c804c8053018c0144041802604cc01780110086052404d8135072a01044fb8a1514be29b4011c0f500c61184011400b9642056c01c800a808300cc099801100820a345234047802600bc0088043008a00f661b8138806700bc0088013008604cc09a8033007a297a021c04500da0bbc04b403d808a04741ca803d012e01a4036809b1526285c4fe8a910d1e2a5201ec2ef02ea285c03889fc8067004c0228011026604d41ca82b700ca11bc0a4809b0066285450d81a5007a0be4081801b1432193c50e868508661434082403d856e05240208b79152608dc12688088067004c09982b70292026c2378065026a0e5401982c10306193432882510c6a044c59680f500c100ce0098133056e0524000846f00ca05740088135072a27dc07a803d020605943288099075e00cc01c89cb10ea28aa01ec09b14da03c453280b514e500a607a802394d2040a008c0110027032c01140118196022c04781330036004461880010312008404e813880230254053811d005a022c0438927011e039c084801500260e7c2db80110fb5008e00d812c802b047409e811f0c91000e01e883b007a00a4524821100360474023801508e6008c66380d918d603cc0018042802b011c073802f003604741d3836f002a016c02981630241014e08d80148087025409180430601011e029803d00520844023807508e6035425f81bf049901d608e83a7018a145464b404780a6292400d811d094203cc01a813302460c0402183a7079203141b7807d0a2a00940d684cc808704741d080d5049a04f458b403d8052047409783ad08e603ca014c2110036039c01e81251862042c1d6836507760f24021813506020a8418f80470be2000c29f80a501fe02141ea80290705010e07581251492047441d8bed1992059402184ba8037047407480750296006c1b48cb90c5631ec01680b3062a04d405b401b829e13ac27885bd014e03a4073802f029a0f241b780b900560b2c09f801b01da07741d68077020d053e08e80a7017e01d40748186827b029c09e83ca802b005402440b3823a012406c80b2829b029c03a80e9005e0474107814d005a0f2c229813d053a00841658049016e021c01f8058829b083c0538075005e0474161828b147a0bf459d829d08f204940bf80d28297113c03a80e9023a029c09385cb0422213c578857306de14e451e841d009202da03ac0e70212047401d87dd021203a407380750fb103ee0738109005e1d32074c11d0a4e04a201bc03714fa29e40788a7e806f00dc54680e9154900de07180fb1521000601b80008147028c0004149903a0002085c10b0001041e083800081930324000409181220002040c0810001007600e8000818b0314000405380a600020a3c771000100160028000815b02b4000403b807600020a2c3790001050e1188000827f068400041398396000209bc37f000104c61bb8000825b2d34000412b96ee0002094cc0f0001049e5818000824329bc000411d87d6000208bc3ed000104361ec800081f317a400040e7829e000206fc3550001032e1a480008187177c00040c18bda000205fc40b000102d620480008153101c00040a787b60002046c00106be039c007407f80020d241ed84eb06ad01ee000834907da0cd40f781a080eb1eb400083ed07b6170c283807b05860a2c17985010be2336c0768431055601d203dc0410f9501de09988a080eb000416180de80bf0d3c000405995fa000202ac0f900010126260805509710006000807f009201d201bc371006d011e0d18040808712a4290851503a2034a020c0b5069200f6092803d168e02d4092803d0c422bf201ec0b5024a01dc062803d174a0b342c88c9718fa043c086403d80ee01ec111803d17e602d40628157024a017c2f88041050e04d4021403d80f600f405a807706e20084062836f07760ddc0618041026a02fc0214041844602d40628041024a027c08b839f00b2023201ec0b500f603ac111807706e20084062804102ae04741f78125012e02a409b8047007a003c087817101820e7c02c403d807a) (q (ReplayFast.packedGroup 5 0x77c1ea83670f7a002c27a81990d6e187c32c80170f322b74278853f06f604b2005c00902120a1c00680a7027e04ac00c82c50f5a073c08a824a8013002408480e700360052004c01d0011000e00e80010586000c005401b800a006c06b401d8b3e0012007c3d502822eb41c140098012007409f400581ce0012004c009001d007600480288037013c07d4019822e09d200bcc0d01f5005600487d8802700242f84005821200243ec8109000a1f6c0618126800b1f7407d8ad10f3200143c481f70f59003600481270196309403f81db0552003400985cb01620e44018802a8027043401340038212000a006c4f103b5002e02f8ccc800f032c08b8335014e333414d82ad05fa2dbc239806f00320052002c19b022e002c00e8017000e00140068073058e04ac00d801308a2015a009c01d0016066c08b8007002e004c06580a7003e0c7a00dc0cb022e105c15a80b702bd00160cd81170016007409380a7000a0b1415582ad001200bc14780d10442006c212842d01a614e411680888037009421a8c64800f2c2409b86a8800b049c016819b0016007400b80cb014e002435480b7000a008418f88d700360b3c501841f025608341588393000d008600e800b0336005c00486a90026007e43a899c803b032c053819b00720c6c00e808d00120424599401d8336032c053831b0072002c093811708ea14845a8803b018200cc02e400b803a04fc09c81270196029c0cd800b063e235c02c801f013e020c23882ad006a03240ee401f824e00bc06580a703360074005805911ae042400481390026019c5b58045003e0324068401f831a25d2005c0cb0272007c01c800b03c2033a00fc0cb01ce00bc09c801f013e019c03d8a04803f00bc09c8c6d0096039c004813f022e112c23880cd097a00d40d3800501922b1c00f816306e9007609c80cb014e066c09d80e5099e0c7c01c804b017a002408480d0803300d4155802c8027066c0094017805e010a009c013114e01e40658117073a1a9c0f58b3c802704e40f9813e80170c04005400f88ea0122004c019002600240848351001e039c04887dd010206043e9401381ce04243ed400f801e0424008c02f0141002606f8009014e25dc29381268013007401780170012051c0338020801300bc0078017002200dc05383170176039c00e803f00322a4c15a8b79082e104c2ca8133026a03741268143001100460088017005e0c5c0094011802e006400e81c300220764096402191a6045c063401d801e005c04f8019024e043c01e401981f2049a00bc00f014e005c0988018802f029c017801714060074093809302550066073802f001e) (ReplayFast.packedGroup 1 0x7380cb0212001400580090422000404282c300060a6c00387bd05420d942a48101001d002e065801d000a042405380110012008c009800d010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18437 : (runProg 6 (evenMask 217) (s18437,get4 s18437 0) p18437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s18437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5314,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1233 88),Z7262,(R u88 Z1233 88),(R u88 Z1233 88)⟩,(R u80 Z2470 80),Z3325⟩,⟨⟨Z160,(R Z5694 u27 27),Z160,Z160⟩,⟨(R u93 Z1528 93),(R (R Z7749 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2616 113),Z3795⟩,⟨⟨(R u14 Z478 14),Z6256,(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1866 u108 108),(R u103 Z2829 103),(R Z4326 u32 32)⟩,⟨⟨Z934,(R (R Z6648 u44 44) u108 108),Z934,Z934⟩,(R Z2159 u44 44),(R u63 Z3000 63),Z4901⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5368 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1253 88),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u113 Z2513 113),Z3456⟩,⟨⟨(R u65 Z232 65),(R Z5745 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1712,Z7792,Z1712,Z1712⟩,Z2660,Z3857⟩,⟨⟨(R u76 Z546 76),Z6412,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u102 (R Z1975 u101 101) 102),Z2877,(R Z4526 u32 32)⟩,⟨⟨Z993,Z6800,Z993,Z993⟩,Z2231,Z3054,(R Z5217 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5471,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1350,(R (R Z7550 u44 44) u108 108),Z1350,Z1350⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨(R u103 Z344 103),Z6016,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1791 u39 39),(R Z7839 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2679,(R Z4006 u32 32)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z6524 u92 92),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,Z2048,Z2952,Z4709⟩,⟨⟨Z1031,(R (R Z6867 u44 44) u108 108),Z1031,Z1031⟩,(R u109 Z2318 109),(R u109 (R u93 Z3151 93) 109),(R Z5240 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5587 u27 27) u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z7701 u92 92),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u49 Z2578 49),Z3733⟩,⟨⟨Z386,(R Z6098 u64 64),Z386,Z386⟩,Z1831,(R u102 Z2772 102),(R Z4236 u15 15)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u102 Z2072 102),Z2984,Z4789⟩,⟨⟨(R u88 Z1137 88),(R (R Z7100 u44 44) u108 108),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u109 Z2361 109),Z3303,(R Z5272 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5340 u27 27),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1237 88),(R (R Z7272 u44 44) u108 108),(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R u80 Z2481 80),Z3335⟩,⟨⟨(R Z167 u12 12),(R Z5711 u32 32),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2642,Z3810⟩,⟨⟨(R u76 Z500 76),Z6288,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1894 u38 38) u39 39),Z2841,(R (R Z4374 u23 23) u27 27)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z6672 u64 64),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,Z2182,Z3028,(R (R Z5197 u15 15) u32 32)⟩⟩,⟨⟨⟨Z35,(R (R Z5420 u23 23) u32 32),Z35,Z35⟩,⟨(R u93 Z1292 93),(R Z7514 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2517 113),Z3493⟩,⟨⟨(R u14 Z261 14),Z5958,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u102 Z1749 102),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2666,Z3868⟩,⟨⟨Z554,(R (R Z6424 u44 44) u108 108),Z554,Z554⟩,(R u103 Z2012 103),(R u88 Z2882 88),(R Z4536 u32 32)⟩,⟨⟨Z1003,Z6812,Z1003,Z1003⟩,(R Z2237 u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z5222 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5510 u23 23) u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u92 92),(R Z7582 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2550 113),Z3642⟩,⟨⟨Z353,Z6034,Z353,Z353⟩,Z1799,(R u49 Z2693 49),Z4042⟩,⟨⟨(R Z776 u95 95),Z6540,(R Z776 u95 95),(R Z776 u95 95)⟩,(R u103 (R u102 Z2058 102) 103),Z2962,(R Z4771 u15 15)⟩,⟨⟨(R u93 Z1076 93),(R Z6970 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2324 109),(R (R Z3183 u30 30) u61 61),(R Z5245 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5602 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z7708 u92 92),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,(R u49 Z2588 49),Z3759⟩,⟨⟨(R u88 Z391 88),Z6138,(R u88 Z391 88),(R u88 Z391 88)⟩,(R Z1844 u44 44),(R u102 Z2776 102),(R Z4246 u15 15)⟩,⟨⟨Z904,(R (R Z6602 u44 44) u108 108),Z904,Z904⟩,(R u109 Z2110 109),Z2988,(R Z4824 u23 23)⟩,⟨⟨(R u88 Z1177 88),(R (R Z7145 u44 44) u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3307,(R Z5293 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5349,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1242 88),Z7323,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u49 Z2505 49),Z3357⟩,⟨⟨(R u76 Z182 76),(R Z5734 u32 32),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1659,(R (R Z7776 u44 44) u108 108),Z1659,Z1659⟩,Z2647,Z3825⟩,⟨⟨Z512,(R Z6360 u92 92),Z512,Z512⟩,(R u102 Z1965 102),(R (R Z2866 u24 24) u64 64),(R Z4408 u23 23)⟩,⟨⟨Z983,(R Z6712 u64 64),Z983,Z983⟩,(R Z2186 u108 108),Z3035,(R Z5206 u15 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5444 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R (R Z7524 u44 44) u108 108),Z1321,Z1321⟩,Z2522,Z3503⟩,⟨⟨(R Z294 u78 78),(R Z5986 u92 92),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u102 Z1756 102),(R (R Z7818 u44 44) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2670,Z3878⟩,⟨⟨(R u76 Z593 76),Z6440,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u103 Z2023 103),(R u88 Z2886 88),(R Z4548 u32 32)⟩,⟨⟨(R u88 Z1016 88),(R (R Z6841 u44 44) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2241,Z3083,(R (R Z5228 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5532 u23 23) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1359 u92 92),(R Z7604 u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2554 113),Z3651⟩,⟨⟨Z366,(R Z6058 u92 92),Z366,Z366⟩,Z1818,Z2736,(R Z4202 u15 15)⟩,⟨⟨(R u80 Z813 80),Z6552,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u103 Z2062 103),Z2970,(R Z4777 u15 15)⟩,⟨⟨(R u93 Z1088 93),(R (R Z7002 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 (R u14 Z2333 14) 45),Z3205,(R (R Z5258 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5606 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1488 93),(R (R (R Z7716 u44 44) u92 92) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2602 113),Z3763⟩,⟨⟨(R u88 Z398 88),Z6180,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1850,(R u102 Z2780 102),(R Z4260 u23 23)⟩,⟨⟨Z923,(R Z6628 u64 64),Z923,Z923⟩,(R u109 Z2122 109),Z2992,Z4836⟩,⟨⟨Z1186,(R (R Z7181 u44 44) u108 108),Z1186,Z1186⟩,(R u109 Z2421 109),(R Z3312 u127 127),(R Z5299 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5359 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1248 88),(R (R Z7370 u44 44) u108 108),(R u88 Z1248 88),(R u88 Z1248 88)⟩,(R u113 Z2509 113),Z3395⟩,⟨⟨Z194,(R Z5739 u32 32),Z194,Z194⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2652,Z3842⟩,⟨⟨(R u76 Z542 76),(R Z6398 u64 64),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u102 (R Z1971 u101 101) 102),(R u88 Z2873 88),Z4452⟩,⟨⟨Z988,Z6770,Z988,Z988⟩,Z2209,(R Z3048 u127 127),(R (R Z5211 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5458 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z7539 u44 44) u108 108),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,(R u49 Z2526 49),Z3581⟩,⟨⟨Z340,(R (R Z6002 u44 44) u108 108),Z340,Z340⟩,⟨Z1773,(R (R (R Z7822 u44 44) u64 64) u108 108),Z1773,Z1773⟩,Z2675,Z3946⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6504 u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u103 (R Z2027 u101 101) 103),(R u113 Z2927 113),Z4660⟩,⟨⟨(R u88 Z1022 88),(R (R Z6856 u44 44) u108 108),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 Z2313 109),(R (R Z3103 u92 92) u108 108),(R (R Z5232 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5538 u23 23) u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1406,(R (R (R Z7617 u44 44) u64 64) u108 108),Z1406,Z1406⟩,(R u113 Z2558 113),Z3708⟩,⟨⟨Z380,Z6084,Z380,Z380⟩,Z1824,(R u102 Z2763 102),(R Z4216 u15 15)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z6568 u64 64),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R u102 Z2067 102),Z2978,(R Z4781 u15 15)⟩,⟨⟨(R u88 Z1124 88),(R Z7026 u64 64),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u109 Z2356 109),Z3209,(R (R Z5264 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5657 u27 27) u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1497 93),(R (R Z7734 u44 44) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2612 113),Z3773⟩,⟨⟨(R u65 Z441 65),Z6228,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1857,(R (R Z2810 u23 23) u39 39),Z4297⟩,⟨⟨Z930,(R (R Z6636 u44 44) u108 108),Z930,Z930⟩,Z2144,Z2996,(R Z4854 u32 32)⟩,⟨⟨(R u88 Z1229 88),Z7248,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3318,(R Z5305 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5315 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1234 88),(R (R Z7265 u44 44) u108 108),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u80 Z2471 80),Z3327⟩,⟨⟨(R Z162 u12 12),(R Z5698 u27 27),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z7750 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2617 113),Z3797⟩,⟨⟨(R u76 Z488 76),Z6260,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1868 u108 108),(R u103 Z2832 103),Z4350⟩,⟨⟨Z936,(R (R (R Z6650 u44 44) u64 64) u108 108),Z936,Z936⟩,Z2161,(R u63 Z3005 63),(R Z5193 u15 15)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R Z7490 u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2514 113),Z3458⟩,⟨⟨(R Z244 u101 101),(R Z5750 u32 32),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1735 u38 38),(R Z7795 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2661,Z3860⟩,⟨⟨(R u76 Z547 76),Z6416,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u103 Z2009 103),Z2878,(R Z4528 u32 32)⟩,⟨⟨Z997,(R Z6805 u64 64),Z997,Z997⟩,Z2232,Z3056,(R Z5218 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5494,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1352,(R (R (R Z7551 u44 44) u64 64) u108 108),Z1352,Z1352⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨(R u103 Z345 103),Z6024,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u103 Z1796 103),(R Z7842 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2680,Z4030⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z6530 u64 64) u92 92),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,Z2049,Z2953,(R Z4768 u15 15)⟩,⟨⟨(R u88 Z1034 88),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u109 Z2320 109),Z3158,(R Z5242 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5588 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1428,(R (R Z7704 u64 64) u92 92),Z1428,Z1428⟩,(R u49 Z2579 49),Z3735⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R Z6100 u64 64),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,Z1834,Z2773,(R Z4238 u15 15)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2073,Z2985,(R Z4813 u23 23)⟩,⟨⟨Z1140,(R (R Z7127 u64 64) u92 92),Z1140,Z1140⟩,(R u109 (R u102 Z2363 102) 109),Z3304,(R Z5273 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5341 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1238 88),(R (R Z7275 u44 44) u108 108),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R Z2482 u108 108),Z3337⟩,⟨⟨(R u76 Z175 76),(R Z5712 u32 32),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1552 u78 78),(R Z7758 u64 64),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2644,Z3813⟩,⟨⟨(R u76 Z501 76),Z6350,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u102 Z1962 102),Z2846,(R (R Z4378 u23 23) u32 32)⟩,⟨⟨Z967,Z6680,Z967,Z967⟩,(R Z2183 u108 108),Z3029,(R Z5198 u15 15)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5432 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2518 113),Z3495⟩,⟨⟨(R u102 Z283 102),Z5974,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u102 Z1750 102),Z7804,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2667,Z3874⟩,⟨⟨Z557,Z6428,Z557,Z557⟩,(R u103 Z2013 103),Z2883,(R Z4538 u32 32)⟩,⟨⟨Z1004,(R Z6817 u64 64),Z1004,Z1004⟩,(R Z2238 u108 108),(R (R Z3077 u44 44) u64 64),(R (R (R Z5223 u15 15) u23 23) u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5521 u23 23) u27 27) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1356 u92 92),(R (R Z7587 u64 64) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2551 113),Z3644⟩,⟨⟨Z354,Z6036,Z354,Z354⟩,(R u103 Z1808 103),(R u113 Z2708 113),Z4044⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z6542 u44 44) u108 108),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,(R u103 (R u102 Z2059 102) 103),Z2965,(R (R Z4772 u15 15) u27 27)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6985 u44 44) u92 92) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R Z2328 u101 101) 109),Z3195,(R (R (R Z5247 u15 15) u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5603 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1485 93),(R (R Z7711 u64 64) u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2589 49),Z3760⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z6142 u44 44) u108 108),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,Z1845,(R u102 Z2777 102),(R Z4248 u15 15)⟩,⟨⟨Z905,(R (R Z6604 u44 44) u108 108),Z905,Z905⟩,(R u109 Z2115 109),Z2989,(R Z4827 u32 32)⟩,⟨⟨(R u88 Z1180 88),(R (R Z7152 u44 44) u108 108),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 Z2409 109),Z3308,(R Z5294 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1243 88),(R (R Z7325 u44 44) u108 108),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u113 Z2506 113),Z3359⟩,⟨⟨(R u76 Z185 76),(R Z5735 u32 32),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7778 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2649,Z3827⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R (R Z6374 u44 44) u108 108),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,(R u102 Z1966 102),Z2867,(R Z4414 u23 23)⟩,⟨⟨Z984,(R Z6730 u64 64),Z984,Z984⟩,(R Z2188 u108 108),Z3045,(R (R Z5208 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5449 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,(R (R Z7532 u44 44) u108 108),Z1322,Z1322⟩,(R u49 Z2523 49),Z3505⟩,⟨⟨Z300,Z5992,Z300,Z300⟩,⟨(R u102 Z1757 102),(R (R Z7819 u44 44) u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2671,Z3879⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6444,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u103 (R Z2024 u101 101) 103),Z2893,Z4584⟩,⟨⟨Z1018,(R Z6847 u64 64),Z1018,Z1018⟩,(R u45 Z2297 45),Z3089,(R (R Z5229 u15 15) u23 23)⟩⟩,⟨⟨⟨Z87,(R (R Z5535 u23 23) u32 32),Z87,Z87⟩,⟨Z1400,(R (R Z7605 u44 44) u108 108),Z1400,Z1400⟩,(R u113 Z2555 113),Z3656⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6070,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1819,Z2745,(R (R Z4210 u15 15) u32 32)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z6556,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,(R u103 Z2063 103),Z2973,(R Z4778 u15 15)⟩,⟨⟨Z1095,(R Z7008 u64 64),Z1095,Z1095⟩,(R u45 Z2335 45),Z3206,(R (R Z5261 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2603 113),Z3764⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R Z6192 u92 92),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,Z1851,Z2782,Z4262⟩,⟨⟨Z924,(R (R Z6630 u44 44) u108 108),Z924,Z924⟩,(R u109 Z2128 109),Z2993,(R (R Z4838 u27 27) u32 32)⟩,⟨⟨Z1193,(R (R Z7208 u44 44) u108 108),Z1193,Z1193⟩,(R u109 (R u103 Z2423 103) 109),(R Z3313 u127 127),(R Z5301 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5360 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1250 88),(R (R Z7377 u44 44) u108 108),(R u88 Z1250 88),(R u88 Z1250 88)⟩,(R u113 Z2510 113),Z3399⟩,⟨⟨(R u1 Z195 1),(R Z5740 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7783,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2653,Z3843⟩,⟨⟨(R u76 Z543 76),(R Z6400 u64 64),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u102 (R Z1972 u101 101) 102),Z2874,(R Z4488 u27 27)⟩,⟨⟨Z989,(R (R Z6772 u44 44) u108 108),Z989,Z989⟩,(R Z2210 u44 44),(R Z3050 u127 127),(R Z5212 u15 15)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5459 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,Z7540,Z1341,Z1341⟩,(R u49 Z2527 49),Z3582⟩,⟨⟨(R u103 Z341 103),(R (R Z6004 u44 44) u108 108),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1787 u39 39),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2676,Z3950⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 (R Z2029 u101 101) 103),(R u113 Z2933 113),Z4676⟩,⟨⟨Z1025,(R (R Z6863 u44 44) u108 108),Z1025,Z1025⟩,(R u109 Z2314 109),(R (R Z3104 u92 92) u108 108),(R (R Z5233 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5539 u23 23) u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z7622 u64 64),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,Z2575,Z3710⟩,⟨⟨(R u80 Z381 80),Z6092,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1825,Z2764,(R Z4226 u15 15)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6574 u44 44) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u102 Z2068 102),Z2979,(R Z4782 u15 15)⟩,⟨⟨(R u88 Z1132 88),(R Z7030 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u109 (R u102 Z2357 102) 109),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5265 u15 15) u32 32)⟩⟩,⟨⟨⟨Z141,(R (R Z5658 u27 27) u32 32),Z141,Z141⟩,⟨(R u93 Z1498 93),(R Z7740 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2613 113),Z3774⟩,⟨⟨(R u65 Z447 65),(R Z6230 u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1860,(R u103 Z2816 103),Z4299⟩,⟨⟨Z931,(R (R Z6638 u44 44) u108 108),Z931,Z931⟩,Z2156,Z2997,(R Z4857 u32 32)⟩,⟨⟨(R u88 Z1230 88),(R (R Z7250 u44 44) u108 108),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R (R Z2459 u16 16) u64 64),Z3320,(R Z5307 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5317,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1235 88),Z7266,(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R u80 Z2476 80),Z3331⟩,⟨⟨(R Z165 u12 12),(R Z5700 u27 27),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z7751 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2626,Z3799⟩,⟨⟨(R u76 Z489 76),(R (R Z6268 u44 44) u108 108),(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1869 u108 108),(R Z2835 u127 127),Z4362⟩,⟨⟨(R Z959 u23 23),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2170,(R u63 Z3011 63),(R (R Z5194 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),Z7495,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2515 113),Z3488⟩,⟨⟨Z247,Z5853,Z247,Z247⟩,⟨Z1736,(R (R Z7797 u44 44) u108 108),Z1736,Z1736⟩,Z2662,Z3861⟩,⟨⟨(R u76 Z548 76),Z6420,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u103 Z2010 103),(R u88 Z2879 88),(R Z4534 u32 32)⟩,⟨⟨Z998,(R Z6807 u92 92),Z998,Z998⟩,Z2235,Z3061,(R Z5219 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5499,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,(R Z7556 u64 64),Z1353,Z1353⟩,(R u49 Z2532 49),Z3633⟩,⟨⟨(R u103 Z346 103),(R Z6028 u64 64),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u103 Z1797 103),(R u49 Z2682 49),Z4032⟩,⟨⟨(R u80 Z755 80),(R (R Z6532 u64 64) u92 92),(R u80 Z755 80),(R u80 Z755 80)⟩,Z2050,Z2958,(R Z4769 u15 15)⟩,⟨⟨(R Z1039 u92 92),(R Z6873 u64 64),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2321 109),(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z5243 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5598 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1434 u12 12) u27 27) u32 32),(R (R (R Z7705 u44 44) u92 92) u108 108),(R (R (R Z1434 u12 12) u27 27) u32 32),(R (R (R Z1434 u12 12) u27 27) u32 32)⟩,(R u49 Z2586 49),Z3756⟩,⟨⟨(R u88 Z389 88),Z6130,(R u88 Z389 88),(R u88 Z389 88)⟩,Z1837,(R u102 Z2774 102),(R Z4240 u15 15)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2083,Z2986,(R (R Z4815 u23 23) u32 32)⟩,⟨⟨Z1146,(R (R Z7130 u44 44) u108 108),Z1146,Z1146⟩,(R u45 Z2383 45),Z3305,(R Z5274 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1239 88),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u49 Z2490 49),Z3351⟩,⟨⟨(R u76 Z176 76),(R Z5715 u32 32),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z7769 u44 44) u108 108),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2645,Z3820⟩,⟨⟨Z505,Z6352,Z505,Z505⟩,(R u102 Z1963 102),Z2852,(R Z4396 u23 23)⟩,⟨⟨Z979,(R Z6688 u64 64),Z979,Z979⟩,(R Z2184 u108 108),Z3033,(R Z5203 u15 15)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5438,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),(R Z7516 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2519 113),Z3498⟩,⟨⟨(R u102 Z289 102),Z5978,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u102 Z1751 102),Z7813,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2668,Z3875⟩,⟨⟨Z564,Z6432,Z564,Z564⟩,(R u103 Z2021 103),(R u88 Z2884 88),(R Z4542 u32 32)⟩,⟨⟨Z1005,(R Z6833 u92 92),Z1005,Z1005⟩,(R Z2239 u108 108),Z3079,(R (R (R Z5224 u15 15) u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5522 u23 23) u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1357 u92 92),(R (R Z7590 u44 44) u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2552 113),Z3647⟩,⟨⟨Z357,Z6046,Z357,Z357⟩,(R u103 Z1809 103),(R Z2731 u101 101),(R Z4196 u15 15)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z6544 u44 44) u108 108),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R u103 (R u102 Z2060 102) 103),Z2967,(R (R Z4773 u15 15) u32 32)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6991 u64 64) u92 92),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2330 45),Z3199,(R (R Z5253 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5604 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1486 93),(R (R (R Z7712 u44 44) u92 92) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2590 49),Z3761⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z6144 u44 44) u108 108),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,Z1847,Z2778,Z4254⟩,⟨⟨Z906,Z6612,Z906,Z906⟩,(R u109 Z2116 109),Z2990,Z4831⟩,⟨⟨(R u88 Z1181 88),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 (R u103 Z2410 103) 109),Z3309,(R Z5295 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5353 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1245 88),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u113 Z2507 113),Z3382⟩,⟨⟨(R u76 Z187 76),(R Z5736 u32 32),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7779 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2650,Z3829⟩,⟨⟨(R u76 Z539 76),(R (R Z6376 u44 44) u108 108),(R u76 Z539 76),(R u76 Z539 76)⟩,(R u102 Z1967 102),Z2871,(R Z4416 u23 23)⟩,⟨⟨Z985,(R (R Z6757 u44 44) u108 108),Z985,Z985⟩,Z2189,(R Z3046 u127 127),(R Z5209 u15 15)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5454 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,Z7535,Z1323,Z1323⟩,(R u49 Z2524 49),Z3506⟩,⟨⟨(R (R (R Z324 u15 15) u23 23) u39 39),Z5996,(R (R (R Z324 u15 15) u23 23) u39 39),(R (R (R Z324 u15 15) u23 23) u39 39)⟩,⟨Z1762,(R (R Z7820 u44 44) u108 108),Z1762,Z1762⟩,Z2673,Z3881⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6448 u64 64),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u103 (R Z2025 u101 101) 103),(R u49 Z2895 49),Z4652⟩,⟨⟨Z1019,(R (R Z6849 u44 44) u108 108),Z1019,Z1019⟩,(R u45 Z2302 45),(R (R Z3101 u92 92) u108 108),(R (R Z5230 u15 15) u23 23)⟩⟩,⟨⟨⟨Z88,(R (R Z5536 u23 23) u32 32),Z88,Z88⟩,⟨Z1401,(R Z7611 u64 64),Z1401,Z1401⟩,(R u113 Z2556 113),Z3661⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z6074 u44 44) u108 108),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1821,Z2749,(R (R Z4211 u15 15) u32 32)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z6560,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,(R u103 Z2064 103),Z2975,(R Z4779 u15 15)⟩,⟨⟨Z1114,(R (R Z7016 u44 44) u108 108),Z1114,Z1114⟩,(R u45 (R u14 Z2336 14) 45),Z3207,(R (R Z5262 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5653 u27 27) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1494 93),(R (R Z7722 u64 64) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2604 113),Z3765⟩,⟨⟨(R u1 Z408 1),(R (R Z6208 u44 44) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1854,Z2787,(R Z4270 u32 32)⟩,⟨⟨Z926,(R (R Z6632 u44 44) u108 108),Z926,Z926⟩,Z2133,Z2994,(R Z4852 u32 32)⟩,⟨⟨(R Z1200 u95 95),(R (R Z7220 u44 44) u108 108),(R Z1200 u95 95),(R Z1200 u95 95)⟩,Z2435,(R Z3314 u127 127),(R Z5303 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5361 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1251 88),(R (R Z7378 u44 44) u108 108),(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u113 Z2511 113),Z3427⟩,⟨⟨(R u65 Z221 65),(R Z5741 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7786 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2654,Z3847⟩,⟨⟨(R u76 Z544 76),(R Z6406 u92 92),(R u76 Z544 76),(R u76 Z544 76)⟩,(R u102 (R Z1973 u101 101) 102),(R u88 Z2875 88),(R Z4499 u27 27)⟩,⟨⟨Z991,Z6793,Z991,Z991⟩,(R Z2212 u44 44),(R Z3051 u127 127),(R Z5215 u15 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5461 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1342,Z7542,Z1342,Z1342⟩,(R u49 Z2528 49),Z3585⟩,⟨⟨(R u103 Z342 103),Z6008,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1788 u39 39),(R (R Z7830 u44 44) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2677,(R Z3982 u15 15)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2030,Z2942,Z4680⟩,⟨⟨(R u88 Z1027 88),(R (R Z6865 u44 44) u108 108),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 Z2316 109),(R u109 (R u93 Z3141 93) 109),(R (R Z5236 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5540 u23 23) u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (R Z7690 u44 44) u92 92) u108 108),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u49 Z2576 49),Z3715⟩,⟨⟨(R u80 Z384 80),Z6094,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1828,(R u102 Z2768 102),(R Z4228 u15 15)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6576 u44 44) u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u102 Z2070 102),Z2982,Z4786⟩,⟨⟨(R u88 Z1133 88),(R (R Z7061 u44 44) u108 108),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z2358 109),Z3301,(R (R Z5266 u15 15) u32 32)⟩⟩,⟨⟨⟨Z147,(R (R Z5659 u27 27) u32 32),Z147,Z147⟩,⟨(R (R u93 Z1499 93) u95 95),(R (R Z7741 u44 44) u108 108),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,(R u113 Z2614 113),Z3793⟩,⟨⟨Z455,(R Z6232 u64 64),Z455,Z455⟩,Z1863,(R u103 Z2819 103),(R Z4314 u23 23)⟩,⟨⟨Z932,(R (R Z6640 u44 44) u108 108),Z932,Z932⟩,(R Z2157 u44 44),Z2998,Z4886⟩,⟨⟨(R u88 Z1231 88),(R (R Z7258 u44 44) u108 108),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3323,(R Z5308 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5338 u23 23),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1236 88),Z7268,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u80 Z2477 80),Z3333⟩,⟨⟨(R Z166 u12 12),(R Z5710 u32 32),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1533 93),(R (R Z7752 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2628,Z3800⟩,⟨⟨(R u76 Z499 76),Z6272,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1870 u108 108),Z2840,(R Z4372 u23 23)⟩,⟨⟨(R Z960 u27 27),Z6668,(R Z960 u27 27),(R Z960 u27 27)⟩,Z2179,(R Z3023 u27 27),(R (R Z5196 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5415,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),(R Z7500 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2516 113),Z3489⟩,⟨⟨(R u14 Z249 14),Z5954,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1737 u38 38),(R (R Z7801 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2665,Z3866⟩,⟨⟨Z551,(R (R Z6422 u44 44) u108 108),Z551,Z551⟩,(R u103 Z2011 103),(R u88 Z2881 88),(R Z4535 u32 32)⟩,⟨⟨Z999,Z6809,Z999,Z999⟩,(R Z2236 u108 108),Z3067,(R Z5220 u15 15)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z7581 u44 44) u92 92) u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2549 113),Z3639⟩,⟨⟨Z347,Z6030,Z347,Z347⟩,(R u103 Z1798 103),(R u49 Z2687 49),Z4036⟩,⟨⟨(R u80 Z757 80),Z6536,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u103 (R u102 Z2057 102) 103),Z2959,(R (R Z4770 u15 15) u23 23)⟩,⟨⟨(R u93 Z1070 93),(R Z6958 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2323 109),(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z5244 u15 15)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5601 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1437 u12 12) u27 27),(R Z7706 u92 92),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,(R u49 Z2587 49),Z3758⟩,⟨⟨(R u80 Z390 80),Z6132,(R u80 Z390 80),(R u80 Z390 80)⟩,(R Z1839 u44 44),Z2775,(R Z4244 u15 15)⟩,⟨⟨Z894,(R Z6600 u64 64),Z894,Z894⟩,(R u45 Z2084 45),Z2987,(R Z4819 u23 23)⟩,⟨⟨(R u88 Z1175 88),(R (R Z7138 u44 44) u108 108),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3306,(R Z5275 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1240 88),(R (R Z7313 u44 44) u108 108),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u49 Z2496 49),Z3352⟩,⟨⟨(R u76 Z181 76),(R Z5732 u32 32),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z7775 u64 64),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,Z2646,Z3823⟩,⟨⟨(R Z510 u78 78),(R Z6358 u92 92),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u102 Z1964 102),(R Z2861 u64 64),(R Z4406 u23 23)⟩,⟨⟨Z980,Z6704,Z980,Z980⟩,(R Z2185 u108 108),Z3034,(R Z5204 u15 15)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5443 u27 27) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R Z7521 u64 64) u92 92),Z1307,Z1307⟩,(R u113 Z2521 113),Z3500⟩,⟨⟨(R u102 Z292 102),Z5980,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u102 Z1755 102),(R Z7816 u64 64),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2669,Z3876⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6436,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u103 Z2022 103),(R u88 Z2885 88),(R Z4546 u32 32)⟩,⟨⟨Z1009,(R (R Z6838 u64 64) u92 92),Z1009,Z1009⟩,(R Z2240 u108 108),Z3080,(R (R Z5225 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5527 u23 23) u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R (R Z7598 u44 44) u108 108),Z1358,Z1358⟩,(R u113 Z2553 113),Z3649⟩,⟨⟨Z360,Z6050,Z360,Z360⟩,Z1815,Z2734,(R (R Z4197 u15 15) u23 23)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z6548,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R u103 Z2061 103),Z2968,(R Z4774 u15 15)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6994 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2332 45),Z3200,(R (R Z5254 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5605 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1487 93),(R (R (R Z7715 u44 44) u92 92) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2591 49),Z3762⟩,⟨⟨(R u80 Z397 80),Z6152,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1848,(R u102 Z2779 102),(R Z4258 u23 23)⟩,⟨⟨Z907,Z6620,Z907,Z907⟩,(R u109 Z2121 109),Z2991,Z4835⟩,⟨⟨(R u88 Z1184 88),(R Z7162 u64 64),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 (R u103 Z2419 103) 109),(R Z3311 u127 127),(R Z5296 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5358 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1246 88),(R (R Z7363 u44 44) u108 108),(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u113 Z2508 113),Z3393⟩,⟨⟨Z190,(R Z5738 u32 32),Z190,Z190⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7780 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2651,Z3830⟩,⟨⟨(R u76 Z541 76),Z6392,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u102 Z1969 102),Z2872,(R Z4426 u32 32)⟩,⟨⟨Z986,Z6766,Z986,Z986⟩,Z2203,(R Z3047 u127 127),(R (R Z5210 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5457 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,(R Z7538 u64 64),Z1327,Z1327⟩,(R u49 Z2525 49),Z3566⟩,⟨⟨(R (R (R Z325 u15 15) u23 23) u39 39),Z5998,(R (R (R Z325 u15 15) u23 23) u39 39),(R (R (R Z325 u15 15) u23 23) u39 39)⟩,⟨Z1765,(R (R Z7821 u44 44) u108 108),Z1765,Z1765⟩,Z2674,Z3882⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6500 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u103 (R Z2026 u101 101) 103),(R u113 Z2921 113),Z4656⟩,⟨⟨(R u88 Z1021 88),(R Z6855 u64 64),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z3102 u92 92) u108 108),(R (R Z5231 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5537 u23 23) u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1402,(R (R Z7612 u44 44) u108 108),Z1402,Z1402⟩,(R u113 Z2557 113),Z3668⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z6076 u44 44) u108 108),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1822,(R Z2757 u38 38),(R (R Z4212 u15 15) u32 32)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6564,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R u103 Z2066 103),Z2976,(R Z4780 u15 15)⟩,⟨⟨(R u88 Z1122 88),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u45 (R u14 Z2339 14) 45),Z3208,(R (R Z5263 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5656 u27 27) u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1495 93),(R (R Z7732 u64 64) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2605 113),Z3767⟩,⟨⟨(R u65 Z434 65),Z6224,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1856,(R u63 Z2789 63),Z4296⟩,⟨⟨Z927,(R (R Z6634 u44 44) u108 108),Z927,Z927⟩,Z2136,Z2995,(R Z4853 u32 32)⟩,⟨⟨(R u88 Z1228 88),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R (R Z2456 u44 44) u64 64),(R Z3315 u127 127),(R Z5304 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5363 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1252 88),(R (R Z7380 u44 44) u108 108),(R u88 Z1252 88),(R u88 Z1252 88)⟩,(R u113 Z2512 113),Z3452⟩,⟨⟨(R u65 Z226 65),(R Z5743 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7790 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2659,Z3854⟩,⟨⟨(R u76 Z545 76),(R Z6408 u92 92),(R u76 Z545 76),(R u76 Z545 76)⟩,(R u102 (R Z1974 u101 101) 102),(R u88 Z2876 88),(R Z4516 u32 32)⟩,⟨⟨Z992,(R Z6795 u92 92),Z992,Z992⟩,Z2229,Z3052,(R Z5216 u15 15)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5462 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1343,(R (R Z7546 u44 44) u108 108),Z1343,Z1343⟩,(R u49 Z2529 49),Z3586⟩,⟨⟨Z343,Z6012,Z343,Z343⟩,⟨Z1789,(R (R (R Z7831 u44 44) u64 64) u108 108),Z1789,Z1789⟩,Z2678,(R Z3984 u15 15)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z6512 u92 92),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z2047,Z2946,Z4704⟩,⟨⟨(R u88 Z1028 88),(R (R Z6866 u44 44) u108 108),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u109 Z2317 109),(R u109 (R u93 Z3150 93) 109),(R Z5237 u15 15)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5568 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R Z7698 u44 44) u92 92) u108 108),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R u49 Z2577 49),Z3716⟩,⟨⟨(R u88 Z385 88),Z6096,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1830,(R u102 Z2770 102),(R Z4235 u15 15)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6580,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u102 Z2071 102),Z2983,(R Z4787 u27 27)⟩,⟨⟨(R u88 Z1134 88),Z7098,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 (R u102 Z2360 102) 109),Z3302,(R Z5270 u15 15)⟩⟩,⟨⟨⟨Z148,(R (R Z5661 u27 27) u32 32),Z148,Z148⟩,⟨(R u93 Z1527 93),(R (R Z7748 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2615 113),Z3794⟩,⟨⟨Z459,Z6244,Z459,Z459⟩,(R Z1865 u108 108),(R u103 Z2823 103),(R Z4322 u27 27)⟩,⟨⟨Z933,(R (R Z6644 u44 44) u108 108),Z933,Z933⟩,(R Z2158 u44 44),Z2999,Z4887⟩,⟨⟨(R u88 Z1232 88),Z7261,(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3324,(R Z5310 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18437 ok18437)
