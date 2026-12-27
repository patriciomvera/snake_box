import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s30104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 7084333434206809341976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 138005084799056) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1153056755543883812) (lf 1892455) (lf 1892455))) (node (node (lf 4899086345) (lf 3408241) (lf 4899086345) (lf 4899086345)) (node (lf 61026184060967) (lf 117660629778496) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 882780299124572168) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 140753998102576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898505) (lf 13087653934) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 8855446060660679245876) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564237461) (lf 1153003977911222292) (lf 14564237461) (lf 14564237461)) (node (lf 140204310323415) (lf 9076843038133824847960) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386017198214) (lf 1135030262339436640) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499755) (lf 1130512369127571492) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 747687703466000420) (lf 1728715) (lf 1728715)) (lf 1157564759124345024))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 7896107267041817853976) (lf 7046750217) (lf 7046750217)) (node (lf 12027664485213765386246) (lf 1108015258960576620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 8560172046994641551398) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 123159664394326) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 9003056017858387312648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 9076861034940148318264) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 8855401035659521736776) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 9076689878363098628116) (lf 119311441748119) (lf 119311441748119)) (lf 7852597305)) (node (node (lf 48929945329673) (lf 112159850332176) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004373065187498) (lf 1130533259983028262) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 1098968476816900132) (lf 2089183) (lf 2089183)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 8559964864919107715080) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1062950674377408560) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 774708755769425936) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477585) (lf 7896071249239915102252) (lf 4362477585) (lf 4362477585)) (node (lf 130856783528134) (lf 6051198666989325418510) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510992432) (lf 8560262135479863541828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 99516071190675) (lf 1008900880973979692) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 1130533257969762312) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 9002749780780306956310) (lf 53332287348809) (lf 53332287348809)) (lf 14020088513050675216444)) (node (node (lf 972878684850667656) (lf 7896107262643771342864) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2072765) (lf 1130511270958104632) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 8560172045895129923620) (lf 1990885) (lf 1990885)) (lf 3227927))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 112162266251316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745161) (lf 882780298319101960) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 134148203872304) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448974183116652550) (lf 1135014318145765392) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 8264961095818015064110) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 9076536752677232869390) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577880243) (lf 9076843028238220197958) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 963875884313002048) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 1130493675953225742) (lf 4362543129) (lf 4362543129)) (node (lf 15101272265) (lf 891795194960723990) (lf 15101272265) (lf 15101272265)) (lf 141304358887615)) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 1130537660042870852) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 140748494864420) (lf 7047258181) (lf 7047258181)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 7527082313574408159256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953832472922519257092) (lf 1130533263338471512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927751) (lf 91264834207782) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122169894) (lf 139650862661696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 891787498379329544) (lf 1679563) (lf 1679563)) (node (lf 13503521126143666995246) (lf 891813886658396216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175837705) (lf 12885450816) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 8265006136212335362102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761350267028) (lf 7305649324896429572116) (lf 118761350267028) (lf 118761350267028)) (node (lf 1144050111280365782) (lf 8781713156148537688168) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 13745439023113) (lf 6420151563962208682000) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 1130533259848810532) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 8781397866791225835556) (lf 6510321741) (lf 6510321741)) (lf 1157563658807279808))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 3825508361) (lf 8855401009271242670104) (lf 3825508361) (lf 3825508361)) (node (lf 14430052551) (lf 1130538762775740532) (lf 14430052551) (lf 14430052551)) (node (lf 7584161865) (lf 140748629082150) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 4362477615) (lf 131956428636256) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 9076861008551869251592) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762366017710) (lf 7969885260326791331908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9371954907919625748556) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9076843000750429503508) (lf 119311441649815) (lf 119311441649815)) (lf 1693418338862825528)) (node (node (lf 48932092846089) (lf 138548129792016) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 140754334040102) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 7305739405685070168100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3178841) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 738665111048454152) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 891820483057057840) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 95117487743109) (lf 95117487743109)) (node (lf 91882494649641645491191824) (lf 8265042159511796252716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130856783495310) (lf 8781325797102559870990) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192107241) (lf 1153049061109858372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 810743601377476654) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 140754333794312) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 8707610882799672016918) (lf 48934106505241) (lf 48934106505241)) (lf 141304224653501)) (node (node (lf 1212556) (lf 7896125277042280857616) (lf 1212556) (lf 1212556)) (node (lf 8523358271) (lf 1130522266074546232) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 7969885242734605287460) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 138550545711156) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 1062924286098276360) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 1062968266563715120) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 13087473688) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 8855355985369596788782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078722576) (lf 140747018207246) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980549861) (lf 1108004263508508752) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777044238889312262) (lf 1135012670153392192) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115288719541) (lf 140754333843470) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905540248) (lf 1044917583902015510) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 138001997496390) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 9002983975657512042532) (lf 6778560549) (lf 6778560549)) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 3825524773) (lf 7084369463003828371480) (lf 3825524773) (lf 3825524773)) (node (lf 13758963909) (lf 140754334449752) (lf 13758963909) (lf 13758963909)) (node (lf 6912794663) (lf 1071947978161651750) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 131954818023496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1153030365385375752) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 1044936275599687736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44533509398541) (lf 13423370312) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772796951) (lf 8265042170506912530496) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 8707610881700160389140) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 1153056760107286632) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3825410071) (lf 7895891089861657165840) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 140754334023716) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 828752495148138532) (lf 6510338135) (lf 6510338135)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 7046897713) (lf 9372080980121890029592) (lf 7046897713) (lf 7046897713)) (node (lf 15503909063) (lf 7969633025762309292040) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 1153051258119880742) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 139654083887216) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062962225558880396) (lf 6051207673089068548108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946225) (lf 9076689904751377694788) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 1130494775062216712) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 6789140491931134230550) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 119307280507017) (lf 8264916043329066860560) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 16844980272) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 8707691955289546227748) (lf 140752589668568) (lf 140752589668568)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 112161863598126) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 747672308155727880) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 108857020432432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552868493) (lf 918823943845543952) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 7231862345302922264590) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153054011731837160) (lf 1062958370958999622) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516071190661) (lf 918833290969448500) (lf 99516071190661) (lf 99516071190661)) (node (lf 466999) (lf 1130494775330652172) (lf 466999) (lf 466999)) (node (lf 5973286937) (lf 1062931982679670806) (lf 5973286937) (lf 5973286937)) (lf 1139548161054703804)) (node (node (lf 4362280977) (lf 8265105194513416765456) (lf 4362280977) (lf 4362280977)) (node (lf 12953575607) (lf 1107986671322202139) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 9076689887159191650340) (lf 1925315) (lf 1925315)) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 7231952413996934955016) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590605) (lf 1071984262045827120) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 878307490654584856) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 7084369478396991160372) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728659) (lf 9076626824669780443150) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 1099005860212703312) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879239) (lf 963880277192015939) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 140754333892628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761883) (lf 1153040261929697302) (lf 761883) (lf 761883)) (lf 141304358904033)) (node (node (lf 810742502000967812) (lf 6641602569237720039448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922744) (lf 1130534361642156102) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 8781695104366632828964) (lf 15638241445) (lf 15638241445)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 3288653833) (lf 8265006119719660945432) (lf 3288653833) (lf 3288653833)) (node (lf 13758931077) (lf 1130538761970434152) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 828753596270444582) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260774) (lf 123158993305676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 1107960283043332104) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 140749837041720) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 14362001475) (lf 5436219409) (lf 5436219409)) (node (lf 93694038668630720082395158) (lf 8855446067257749012544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1062930883168043028) (lf 65426780905495) (lf 65426780905495)) (lf 7986815065)) (node (node (lf 48932092846103) (lf 98965710602256) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 1130512369261789222) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 972867685371478052) (lf 1843423) (lf 1843423)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786177097736) (lf 105564659515436) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1646665) (lf 9076464691784659927048) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 891813885987192880) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 9663963152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 8855247897879028072492) (lf 7583703085) (lf 7583703085)) (node (lf 16040681615) (lf 738667310071709708) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695761) (lf 1062957271447371844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243006692703223812) (lf 864785697394393132) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 1130512367248523272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 7969732112650693017622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435)) (node (node (lf 119309428007049) (lf 7527136352371890192400) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548469) (lf 138004682096688) (lf 1548469) (lf 1548469)) (node (lf 876647) (lf 1153022670682914852) (lf 876647) (lf 876647)) (lf 3195157))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 138550143057966) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259970569) (lf 8707610875103090622472) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 118753162035248) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 1008885487811190800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 9371954890327439704108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 8560027918612425900046) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663525096) (lf 8560262136579375169606) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220741) (lf 1144013272338382900) (lf 1220741) (lf 1220741)) (node (lf 4362543157) (lf 1130522263121756172) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 8560117995003019984918) (lf 14564384921) (lf 14564384921)) (lf 14093884496544902398014)) (node (node (lf 158336117047312) (lf 95667712540696) (lf 158336117047312) (lf 158336117047312)) (node (lf 17114325175) (lf 138001863278660) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1062939679261327396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 138550679928886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 8707691939896383438856) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167116) (lf 1108015258624950320) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175854093) (lf 11544059948) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859493557) (lf 7896071253637961613364) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564352149) (lf 9076770939857856561166) (lf 14564352149) (lf 14564352149)) (node (lf 69826975031351) (lf 1108015258624950352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819738705199775878) (lf 1080976073842098252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565532897432) (lf 1130494776941264932) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608356753915930) (lf 747687701318516772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224686273)) (node (node (lf 8412526040113556504708) (lf 8264916047727113371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 138003205521488) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9076861023945032040484) (lf 16443547845) (lf 16443547845)) (lf 3506485))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 6715425574329711493144) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 138005219033168) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 828753594659766310) (lf 7047274567) (lf 7047274567))) (node (node (lf 4899151881) (lf 3457393) (lf 4899151881) (lf 4899151881)) (node (lf 61026184060943) (lf 123158187999296) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296258696) (lf 8560172030501967134728) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007367613317292) (lf 7305793459875714990136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288473615) (lf 12080144436) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 9298167918430513791028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449493) (lf 6125057704176870785044) (lf 16443449493) (lf 16443449493)) (node (lf 140204310323383) (lf 9076861052532334362712) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 1135030259721961539) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516147) (lf 137999715794980) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 7969741127546529169444) (lf 2056403) (lf 2056403)) (lf 1157564759124213952))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 3825606693) (lf 8855337958876459368472) (lf 3825606693) (lf 3825606693)) (node (lf 12027736542807803314182) (lf 1130538762238869612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 8560181054193896308774) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 131955757547606) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 9076842994153359736840) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 1153051259327840312) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731948684) (lf 16107462768) (lf 9731948684) (lf 9731948684)) (node (lf 105015777091751) (lf 8855446071655795523656) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1044916484390387732) (lf 122610110881991) (lf 122610110881991)) (lf 7852466233)) (node (node (lf 3825410057) (lf 117657408552976) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 1130534359494672422) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1107975676205858852) (lf 1843297) (lf 1843297)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 1153003977105915912) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 1071957873766367280) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 774698305241579536) (lf 11610988683) (lf 11610988683)) (node (lf 7583834161) (lf 8265006130714777223212) (lf 7583834161) (lf 7583834161)) (node (lf 122059348295822) (lf 6051207674188580175886) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488510795824) (lf 1153040265016705092) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 1080958479508570156) (lf 10268876947) (lf 10268876947)) (node (lf 3825655861) (lf 1130534357481406472) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 9076536757075279380502) (lf 6510288983) (lf 6510288983)) (lf 14020088513050138345532)) (node (node (lf 972878684850651272) (lf 8265042144118633463824) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 1130512370469748792) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 8781532974780047196196) (lf 1876163) (lf 1876163)) (lf 3277079))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485877828) (lf 74772159791112) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127639725) (lf 135247849717808) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997189231337478) (lf 1144003925214478352) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 64324987297813) (lf 8265006131814288850990) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 1153011674090078222) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 1153049061244076102) (lf 2007157) (lf 2007157))) (node (node (lf 10256632912558071889926) (lf 1008911876090257472) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 532537) (lf 1130494775464869902) (lf 532537) (lf 532537)) (node (lf 15101272217) (lf 8560181045397803286550) (lf 15101272217) (lf 15101272217)) (lf 9445881521099734106334)) (node (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1130538759554515012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 8560262117887677497380) (lf 7852630117) (lf 7852630117)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 7896017195049270280216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 1130537661385048152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 972868784883105830) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122169870) (lf 112163608428616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 7969885227341442498568) (lf 13758980235) (lf 13758980235)) (node (lf 13503584177088541540398) (lf 8560181064089500958776) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 44531361882121) (lf 13087801408) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 8265105215404137693238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154915823764) (lf 738671708118220820) (lf 134154915823764) (lf 134154915823764)) (node (lf 1144050111280365750) (lf 9076861061328427384936) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31337759301653) (lf 6641512492847125954576) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558540946620442) (lf 1130534359360454692) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 9002758795676143108132) (lf 8389402717) (lf 8389402717)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 9298122867041077215256) (lf 7046897701) (lf 7046897701)) (node (lf 15503794375) (lf 140754334679156) (lf 15503794375) (lf 15503794375)) (node (lf 925801) (lf 8707836071577133973542) (lf 925801) (lf 925801))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 138553498501216) (lf 3288719377) (lf 3288719377)) (node (lf 129756131049668) (lf 1153056753664835592) (lf 129756131049668) (lf 129756131049668)) (node (lf 1974385) (lf 8560181070686570725444) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 9371954913417183887446) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 9076861015148939018260) (lf 135804250415255) (lf 135804250415255)) (lf 1693418338862694456)) (node (node (lf 84122774184073) (lf 139647641436176) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 138001057775664) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 828752496758816804) (lf 141302345490649) (lf 141302345490649)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3211609) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 100067235512366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 8707601867903835865096) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 107757508788272) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 878307490117713936) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 8855337969871575646252) (lf 1466419) (lf 1466419)) (node (lf 1071978770662473870) (lf 6125057700878335901710) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363565) (lf 9076861041537218084932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 819750800632234030) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 1130481581190922252) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 8781397859094644441110) (lf 5973401625) (lf 5973401625)) (lf 9445872513900345131196)) (node (node (lf 1540244) (lf 8265060158517142978576) (lf 1540244) (lf 1540244)) (node (lf 4228309039) (lf 1130531062167699512) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 8560181053094384680996) (lf 1892547) (lf 1892547)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 139650057355316) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 1071931485487235080) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 1108004263508508720) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956871) (lf 810737553325326360) (lf 9731956871) (lf 9731956871)) (node (lf 93091568007182266614972436) (lf 8855446057362144362542) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 101553901350691461164236816) (lf 7969822180245194080270) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549813) (lf 140751984590928) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615582834835) (lf 1144019869408149568) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1130494775867523092) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 1107967979624726550) (lf 778333) (lf 778333)) (lf 141304359002353)) (node (node (lf 3557138469) (lf 138548666662936) (lf 3557138469) (lf 3557138469)) (node (lf 1153027620231151800) (lf 1130522267014070342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 9076770951952484466724) (lf 15906709733) (lf 15906709733)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 8264961083723387158552) (lf 2617548809) (lf 2617548809)) (node (lf 112713432342661) (lf 1130533264412213352) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1098969576328527910) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458746023) (lf 138551887888456) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 972852292208951304) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 1071957873766563896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 13691543628) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 8265060184905422045248) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 81369229557780) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 9076870070726705397868) (lf 7986913385) (lf 7986913385))) (node (node (lf 5972893719) (lf 8855121781696298680336) (lf 5972893719) (lf 5972893719)) (node (lf 2056381) (lf 137999849750566) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 882795691481890852) (lf 8523620447) (lf 8523620447)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 7046832137) (lf 95669054717996) (lf 7046832137) (lf 7046832137)) (node (lf 14430036103) (lf 8559928836122088685576) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 1153052357631524902) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 139654889193596) (lf 62125695688721) (lf 62125695688721)) (node (lf 129756131000460) (lf 738667307924226060) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129856913489) (lf 1153030369411907652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 17047249022) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 137997836484616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 7231862349700968775702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 101715094446217) (lf 8264925050528321617936) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581245) (lf 138003205521456) (lf 1581245) (lf 1581245)) (node (lf 17181712606) (lf 8781478931584518651940) (lf 17181712606) (lf 17181712606)) (lf 3260687))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 117659421818926) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 6789149491433807593480) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 972886377069330480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11610988677) (lf 918841536031588368) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 7305649321597894688782) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 1098987168514834502) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268876933) (lf 963869287243235380) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 137998104920076) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210438467608) (lf 1071939182068629526) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089087)) (node (node (lf 6509764625) (lf 8855446040869469945872) (lf 6509764625) (lf 6509764625)) (node (lf 12953575599) (lf 1130538758749208632) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1153030367264423972) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 117659958689846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 7305739390291907379208) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 1108013059601662000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783705509597364358) (lf 963853888912908312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025331) (lf 7527091336166825705524) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 1044913185855504398) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 1108013059601662032) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 1008916280780783688) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532897460) (lf 1130493676490096662) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 9076843001849941131286) (lf 778315) (lf 778315)) (lf 141304358904001)) (node (node (lf 1026919682631049378) (lf 7084324427007554584600) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906360) (lf 1130537660177088582) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 9003056033251550101540) (lf 16443613413) (lf 16443613413)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 7046832167) (lf 8855301930079440338968) (lf 7046832167) (lf 7046832167)) (node (lf 8412634141899923931268) (lf 140754334580840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 8560118003799113007142) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 3375485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071952929991475342) (lf 131955086458956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 8560262102494514708488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735727) (lf 8560262128882793775160) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 14362894422) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 9372081002112122585152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1071938082557001748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986815033)) (node (node (lf 1677893641) (lf 100065222246416) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 137999850012710) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1044925280483147812) (lf 17114603743) (lf 17114603743)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786848186376) (lf 109962706092076) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 44535120453701) (lf 1153002877594271752) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582792) (lf 101160438923312) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9887797121270329483268) (lf 10939924496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737416605713) (lf 9297969755648862617644) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966907023) (lf 8560027917512914272268) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695729) (lf 1098986069003206724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10182836929063844724740) (lf 864785690951942188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 137997836746760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 8560027923010472411158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 828746454143238280) (lf 8855301925681393827856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 138005084799024) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 7305793448880598712356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 139649654702126) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333810761) (lf 9002758780282980319240) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016382146554406048989228) (lf 127550328799280) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298239971626505338924) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 8707601871202370748430) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 9002983994349209714758) (lf 7986913395) (lf 7986913395))) (node (node (lf 1482901) (lf 864791194952532022) (lf 1482901) (lf 1482901)) (node (lf 3825639449) (lf 1130531059214909452) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509769) (lf 9002839852772854530070) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544365527102)) (node (node (lf 1297089473536000016) (lf 98966247473176) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 17114325167) (lf 1130522266879852612) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1071946878650286116) (lf 1876069) (lf 1876069)) (lf 3522857))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 139650191573046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 9076626821371245559816) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368016167084) (lf 140753326932016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361898509) (lf 11543273516) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 8265006135112823734324) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443400389) (lf 1153040261392826382) (lf 16443400389) (lf 16443400389)) (node (lf 140204310421719) (lf 140753326932048) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963853893275631750) (lf 1135019264605519939) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532881048) (lf 137999715532836) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827027) (lf 6789149506826970382372) (lf 1827027) (lf 1827027)) (lf 141304224555201)) (node (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 138004279394384) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1153051257985663012) (lf 16443547813) (lf 16443547813)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 7084360455804573614104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 17181925456) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 882796790993518630) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 131954281152576) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 9076680864566774104072) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 882806687403638840) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 12215148598) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 9371954894725486215220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 738671705970737172) (lf 16443285653) (lf 16443285653)) (node (lf 140204310192311) (lf 1153051261475323992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 83572547584016) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 1130522264732368932) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395)) (lf 9482770506746634698944))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 8855355973274968883224) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821732469624815622) (lf 140753326931995) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1044926379995037734) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 138552827412566) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 1153049057083326472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1153052358839484472) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731948680) (lf 16107044931) (lf 9731948680) (lf 9731948680)) (node (lf 105015777091735) (lf 8855446073854818779212) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 1107966880113098772) (lf 122610110881943) (lf 122610110881943)) (lf 7047159865)) (node (node (lf 5972893705) (lf 123154966773776) (lf 5972893705) (lf 5972893705)) (node (lf 4362575917) (lf 1130537658029604902) (lf 4362575917) (lf 4362575917)) (node (lf 6510338129) (lf 140748494602276) (lf 6510338129) (lf 6510338129)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 738665108900970504) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 1098979471933243440) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472331) (lf 810737552788455440) (lf 13758472331) (lf 13758472331)) (node (lf 7583703057) (lf 7527172396562072010796) (lf 7583703057) (lf 7583703057)) (node (lf 130855441318030) (lf 6124994650483552600078) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312605488242360368) (lf 8707908145663846449220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 1080971124496269356) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 1130537656016338952) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 1153011674626949142) (lf 53332287348761) (lf 53332287348761)) (lf 114852565098911132447113276)) (node (node (lf 12684796045) (lf 8855337954478412857360) (lf 12684796045) (lf 12684796045)) (node (lf 4362592311) (lf 101160438923291) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 9076680879959936892964) (lf 1876131) (lf 1876131)) (lf 3326231))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 123157382692916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135754527523827993837576) (lf 972852292208689160) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130307900154029) (lf 17180524592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 10939990040) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 7527172397661583638574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226405969936) (lf 1153012773601722382) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566517) (lf 9076861042636729712710) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 1008913531800387648) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362543129) (lf 137998239137806) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 9076689879462610255894) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 1400995) (lf 117657945423896) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 140750642249755) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 8707836070477622345764) (lf 7315693637) (lf 7315693637)) (lf 3506477)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 1130538760896692312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 1044926379994775590) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218744414351) (lf 117661166649416) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 8560181037701221892104) (lf 1925323) (lf 1925323)) (node (lf 140203907735787) (lf 9002902921859335503928) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473613) (lf 13422362659) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 9371954895824997842998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154513055892) (lf 7969732111551181389844) (lf 134154513055892) (lf 134154513055892)) (node (lf 1144050111280234678) (lf 1153051262549065832) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48929945346069) (lf 7084234350616960499728) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 1130537657895387172) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 9076545771971115532324) (lf 8389369933) (lf 8389369933)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 9371909843336049639448) (lf 7046733833) (lf 7046733833)) (node (lf 13490512007) (lf 140754334695542) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 1153049059096592422) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 139653010145376) (lf 7583703087) (lf 7583703087)) (node (lf 112713499443340) (lf 6051171644292049518604) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856946281) (lf 8707755023276515573828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 9298240000213807661152) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 6125057705276382412822) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338057388088)) (node (node (lf 101715094462613) (lf 7379472327789397770256) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 138001863180336) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668568) (lf 7969822192339821985828) (lf 140752589668568) (lf 140752589668568)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 9002749773083725561864) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1044942872669356080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611021453) (lf 900799095143424016) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 738668407435853838) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 972886377069412422) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147957909) (lf 864786796906020910) (lf 12147957909) (lf 12147957909)) (node (lf 4362543159) (lf 1130484879725854732) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 828744798566744086) (lf 6510288969) (lf 6510288969)) (lf 1153060609606975676)) (node (node (lf 1540236) (lf 8855355968876922372112) (lf 1540236) (lf 1540236)) (node (lf 8523341879) (lf 1130533261190987832) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 8707755005684329529380) (lf 1892515) (lf 1892515)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1098953083654111240) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 140751984590896) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745239183) (lf 819744752580083736) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 9298167915131978907694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 8560117990604973473806) (lf 1761491) (lf 1761491)) (node (lf 1135041812513980596) (lf 1062977062656868432) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879251) (lf 918844288233209928) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 137998641790996) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 140747555340310) (lf 761939) (lf 761939)) (lf 141304359002337)) (node (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1130531063107223622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1153040262869221412) (lf 16443580645) (lf 16443580645)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 7379562404179991855128) (lf 7046750245) (lf 7046750245)) (node (lf 13490495621) (lf 1130534363923857512) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 1107976775717486630) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3539321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 139651399532616) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1044909887320621064) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 1098979471933440056) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 13690830915) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 9298077853035035983936) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 972858889278455828) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 9076897092324469669996) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 94567664025616) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 1130504672680280102) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 891802890870849572) (lf 8523604055) (lf 8523604055)) (lf 3260675))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 7046897673) (lf 98967589650476) (lf 7046897673) (lf 7046897673)) (node (lf 15503777927) (lf 666607514862911496) (lf 15503777927) (lf 15503777927)) (node (lf 131957033582820) (lf 1153056755678101542) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 8264925065921484406828) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 7231862344203410636812) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913457) (lf 972885277557784644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 945853788350218387) (lf 810742501865848876) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 7305649325995941199894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072827)) (node (node (lf 119307280490633) (lf 7084360451406527102992) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980123837) (lf 138004279394352) (lf 16980123837) (lf 16980123837)) (node (lf 17181712600) (lf 9002839860469435924516) (lf 17181712600) (lf 17181712600)) (lf 3326223))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 747672310303211528) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 1044943972181000240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758472325) (lf 963849490866135056) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 8855446056262632734764) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 738668409583337486) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753663541484) (lf 1107994367903793222) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12147957909) (lf 963869282075697204) (lf 12147957909) (lf 12147957909)) (node (lf 4362543157) (lf 1130511268005314572) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 140747555078166) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529118)) (node (node (lf 6510092313) (lf 9298239956233342550032) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 140754334187576) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 972867685371740196) (lf 1990851) (lf 1990851)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 123157516910646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 828737103596027912) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497500845) (lf 140753058463792) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 963877532842246168) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 7896026217641687826484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 8560262105793049591822) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 140753058463824) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 1080973874818842696) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 1130531059885998102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778267) (lf 9076861016248450646038) (lf 778267) (lf 778267)) (lf 141304358772929)) (node (node (lf 1026915284114751620) (lf 7527046284777389129752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 1130538759688732742) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 9076843009546522525732) (lf 15906676933) (lf 15906676933)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 3825524745) (lf 9298023787849274884120) (lf 3825524745) (lf 3825524745)) (node (lf 1630279) (lf 1130537662727225452) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 8707691956389057855526) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609030) (lf 3391869) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1071961176664260750) (lf 138552156323916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 8707836055084459556872) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 1153040264211398712) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724123619464) (lf 15033720928) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 8855355999663247949896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 828743700665794580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986683961)) (node (node (lf 3825410069) (lf 105562780467216) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 1130522264866586662) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1062939679261065252) (lf 1827031) (lf 1827031)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 7231799291609604079624) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033566408) (lf 972878680487821360) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9731940491) (lf 9664225296) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446957) (lf 7527091331768779194412) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040648847) (lf 140746883989516) (lf 16040648847) (lf 16040648847)) (node (lf 62129722499121) (lf 1107993268392165444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1243022086067363844) (lf 900827139401121836) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9076653868811560468630) (lf 1130522262853320712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8707601875600417259542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 972861642219094152) (lf 9298023783451228373008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548461) (lf 138005219033136) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 882795692287361060) (lf 1892581) (lf 1892581)) (lf 3162391))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 105565196386356) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852041) (lf 1153012773199069192) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091627) (lf 129749620490288) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448974183116652550) (lf 1080971122617221136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 8264952088618760306734) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843385361) (lf 8781388847497343172622) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 9076770970644182138950) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 1130537656284774412) (lf 466997) (lf 466997)) (node (lf 123709622509721) (lf 9076626829067826954262) (lf 123709622509721) (lf 123709622509721)) (lf 141304358953199)) (node (node (lf 303139) (lf 100065759117336) (lf 303139) (lf 303139)) (node (lf 1144019871287656622) (lf 1130531062973005892) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315726437) (lf 1098968476817162276) (lf 7315726437) (lf 7315726437)) (lf 3375405))) (node (node (node (lf 1677860873) (lf 3342703) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 1153022668803866632) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8855504637150434525356) (lf 140753461166128) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973577) (lf 13087637548) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025317) (lf 8855355988668131672116) (lf 134702591025317) (lf 134702591025317)) (node (lf 14161584277) (lf 9076861011850404134926) (lf 14161584277) (lf 14161584277)) (node (lf 140204310421687) (lf 140753863868496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386017198226) (lf 1135019269370642508) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516157) (lf 1130504672546062372) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 7231871364596804927524) (lf 1827019) (lf 1827019)) (lf 141303419248833)) (node (node (lf 3691372583) (lf 9297933715856727310360) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 138004547862608) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 9076897052742051069988) (lf 15369543845) (lf 15369543845)) (lf 3359031))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 7379508360984463310872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940561512800755778) (lf 1130531064315183192) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986864231) (lf 891803990382477350) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049777679) (lf 138551351017536) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 1153029265873731592) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 8560172056890246201400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44533509398543) (lf 12886237248) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 9298239976024551850036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154915823812) (lf 6789140490831622602772) (lf 134154915823812) (lf 134154915823812)) (node (lf 135805189939383) (lf 1153055659521900632) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1677910037) (lf 6346364587667236257808) (lf 1677910037) (lf 1677910037)) (node (lf 516123) (lf 1130531060825522212) (lf 516123) (lf 516123)) (node (lf 137453853360330) (lf 8707610890496253411364) (lf 137453853360330) (lf 137453853360330)) (lf 1157564758318907584))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 7046832165) (lf 8265105198911463276568) (lf 7046832165) (lf 7046832165)) (node (lf 12027736550504384708614) (lf 140754334613612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1071947978161913894) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 139652339056726) (lf 62125695688749) (lf 62125695688749)) (node (lf 112713566560397) (lf 8781713103371979554824) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 891820483728162884) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731932296) (lf 16107724912) (lf 9731932296) (lf 9731932296)) (node (lf 101717107859607) (lf 9298167931624653324364) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 8560262109091584475156) (lf 135804250415303) (lf 135804250415303)) (lf 1693418338862825560)) (node (node (lf 5973155865) (lf 131951059927056) (lf 5973155865) (lf 5973155865)) (node (lf 8389140541) (lf 1130538757541249062) (lf 8389140541) (lf 8389140541)) (node (lf 6510288977) (lf 7231952429390097743908) (lf 6510288977) (lf 6510288977)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 6789140484234552836104) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 140749836845104) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 819744752043212816) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446929) (lf 7896107278036934131756) (lf 62126769446929) (lf 62126769446929)) (node (lf 130856783528078) (lf 675618012652552206) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312604388730732592) (lf 9076843027138708570180) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220755) (lf 1135001675037114412) (lf 1220755) (lf 1220755)) (node (lf 3825655861) (lf 1130538755527983112) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 747680004737122326) (lf 5973401673) (lf 5973401673)) (lf 141304224719085)) (node (node (lf 12617678988) (lf 9371846788543219826704) (lf 12617678988) (lf 12617678988)) (node (lf 4362592303) (lf 138001057972280) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 891802891542118436) (lf 1925351) (lf 1925351)) (lf 3277089))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 131953475846196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877768) (lf 1044909887320358920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057823949) (lf 1044953867785797680) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956875) (lf 10201096216) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 8265060175009817395246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755344) (lf 1098956382188994574) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16980549875) (lf 1044953867785797712) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517546404981246148614) (lf 1080969474624847936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 466969) (lf 1130531059349127182) (lf 466969) (lf 466969)) (node (lf 123709622395033) (lf 972859988790345750) (lf 123709622395033) (lf 123709622395033)) (lf 9445881521099197104318)) (node (node (lf 1466531) (lf 123155503644696) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 140754334285892) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 8781623046772594769956) (lf 7852564549) (lf 7852564549)) (lf 3522861)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 9297969744653746339864) (lf 3288653861) (lf 3288653861)) (node (lf 11953940561512599404548) (lf 140751984590875) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 1062940778772693030) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971431) (lf 123158724870216) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 9076689871766028861448) (lf 1663115) (lf 1663115)) (node (lf 16175194347) (lf 972878680488017976) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 13422362691) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 7896107289032050409536) (lf 1499191) (lf 1499191)) (node (lf 134154915709076) (lf 8560027921910960783380) (lf 134154915709076) (lf 134154915709076)) (node (lf 1112522164304265398) (lf 1153052362060709992) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910025) (lf 7526956208386795044880) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 1130538757407031332) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1153012775078117412) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3539273) (lf 872488965) (lf 872488965)) (node (lf 3825606665) (lf 9371954879332323426328) (lf 3825606665) (lf 3825606665)) (node (lf 127008023060679) (lf 639585919246123016) (lf 127008023060679) (lf 127008023060679)) (node (lf 860233) (lf 9076861025044543668262) (lf 860233) (lf 860233))) (node (node (lf 909820592747806859) (lf 3441023) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 35737416622097) (lf 138554572243056) (lf 35737416622097) (lf 35737416622097)) (node (lf 129756131049612) (lf 6051198665889813790732) (lf 129756131049612) (lf 129756131049612)) (node (lf 62129856946257) (lf 9002902928456405270596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1130493675550572552) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 738672805482364950) (lf 135804653068487) (lf 135804653068487)) (lf 1693417238545760312)) (node (node (lf 101715094462601) (lf 7527046280379342618640) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 138001997414448) (lf 12953559221) (lf 12953559221)) (node (lf 15101313240) (lf 8560118002699601379364) (lf 15101313240) (lf 15101313240)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 109962840309806) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 1153011673687425032) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 140750642249776) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 900827137522073616) (lf 13758505101) (lf 13758505101)) (node (lf 12282405043) (lf 8265060173910305767468) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 6789140487533087719438) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 1044943972181082182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253525) (lf 864790095440904244) (lf 1253525) (lf 1253525)) (node (lf 3825655833) (lf 1130493675819008012) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 1044917583901753366) (lf 6510288921) (lf 6510288921)) (lf 1153060609606910140)) (node (node (lf 12617678988) (lf 9298077826646756917264) (lf 12617678988) (lf 12617678988)) (node (lf 8523341871) (lf 1130537659237564472) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 9002902910864219226148) (lf 1990891) (lf 1990891)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 109963377180726) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 140746615554056) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057627309) (lf 1062977062656868400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 864780748853870616) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740197) (lf 9371954891426951331886) (lf 101716973740197) (lf 101716973740197)) (node (lf 1990867) (lf 9002839848374808018958) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 1071984262045827152) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 963880282359513160) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 1130531059751780372) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 8560262110191096102934) (lf 761931) (lf 761931)) (lf 141304359002305)) (node (node (lf 125906229502117) (lf 6420241640352802766872) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 1130533262130511942) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 8707908128071660404772) (lf 15638241477) (lf 15638241477)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 3825606695) (lf 7896071238244798824472) (lf 3825606695) (lf 3825606695)) (node (lf 15369609413) (lf 1130537662458789992) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 140748628820006) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780147877691534) (lf 117661435084876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 1062924286098538504) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 1107986671322398776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44533509398537) (lf 13691805772) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 9371909865326282195008) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1044916484390125588) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 1153056760375722092) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 95667175669776) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 1130511269750145062) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 90165322580004) (lf 15101321431) (lf 15101321431)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848202788) (lf 100067101294636) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8486466154191170060422) (lf 8559955857719852957704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 882806686598234160) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797105876965343236) (lf 878285499884830736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 7527082324569524437036) (lf 3288702993) (lf 3288702993)) (node (lf 13624729743) (lf 7305649320498383061004) (lf 13624729743) (lf 13624729743)) (node (lf 62129856716849) (lf 1044942872669454404) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 738672807629848598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 119309428007061) (lf 7527082309176361648144) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 138004547862576) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 9076626836764408348708) (lf 843877) (lf 843877)) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 131953073193006) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 8560036922513145774088) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 140750776483888) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758734477) (lf 1008895936393117712) (lf 13758734477) (lf 13758734477)) (node (lf 16308953267) (lf 9298167914032467279916) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 7969732108252646506510) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541480) (lf 140750776565830) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12147925125) (lf 1008905283517022260) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542169) (lf 137998105182220) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 828744800177422358) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902529086)) (node (node (lf 6510092305) (lf 94568200896536) (lf 6510092305) (lf 6510092305)) (node (lf 12819292335) (lf 1130512371275055172) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1044925280483409956) (lf 1990819) (lf 1990819)) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 131953610063926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 8560117987306438590472) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127393965) (lf 1071986461069115440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140973581) (lf 1143997876692082712) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 8264961099116549947444) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449555) (lf 9002983963562884136974) (lf 16443449555) (lf 16443449555)) (node (lf 7986667575) (lf 1071986461069115472) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145159) (lf 1008918473160097859) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717040857240) (lf 140754333909014) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 1153056754604359702) (lf 680011) (lf 680011)) (lf 141304224686305)) (node (node (lf 1026919682161262724) (lf 7895981166252251250712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 140754334302278) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1153049058962374692) (lf 15906676901) (lf 15906676901)) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 7046897703) (lf 9371810764144247308312) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504451858498) (lf 1108015258624950299) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 1153022670817132582) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609028) (lf 3416479) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1071961176664227982) (lf 139651667968076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 8781623031379431981064) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 1153049060304551992) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724123619464) (lf 15033172035) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 8265105225299742343240) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 8560117993903508357140) (lf 119311441748167) (lf 119311441748167)) (lf 7852597337)) (node (node (lf 5972893717) (lf 109960827043856) (lf 5972893717) (lf 5972893717)) (node (lf 2056363) (lf 1130531060959739942) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 1071946878650023972) (lf 17114587351) (lf 17114587351)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 675614716265152520) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 1044936275599491120) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 13087408144) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 8264961094718503436332) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845455) (lf 9076861010750892507148) (lf 16040845455) (lf 16040845455)) (node (lf 62129454063665) (lf 140750642348100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 918841537910636588) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 1130531058946473992) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 8781388851895389683734) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 972878684850667668) (lf 7527172381168909221904) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 17181925424) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 7969876235535350530084) (lf 1925349) (lf 1925349)) (lf 3211543))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 109963242962996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 828737101985349640) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 130849266335792) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215980696489771014) (lf 1134996725959720976) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339638464533) (lf 7084369475098456277038) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 9002749776382260445198) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 8707908146763358076998) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830433718291) (lf 918839882200670272) (lf 47830433718291) (lf 47830433718291)) (node (lf 3825639449) (lf 1130538755796418572) (lf 3825639449) (lf 3825639449)) (node (lf 119311441666201) (lf 8560172038198548529174) (lf 119311441666201) (lf 119311441666201)) (lf 141304358953183)) (node (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1130533261996294212) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1107975676206120996) (lf 7852597349) (lf 7852597349)) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189316623) (lf 112163071557696) (lf 26941189316623) (lf 26941189316623)) (node (lf 972888033719779464) (lf 7305793433487435923464) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298240007368015970476) (lf 140753863868464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 26939175854089) (lf 11678277678) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 9298077846437966217268) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449541) (lf 1153052356020912142) (lf 16443449541) (lf 16443449541)) (node (lf 135805995245751) (lf 140753998102608) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026202252887867526) (lf 1135024762163740739) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 1130511269615927332) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 7305658340891777351716) (lf 2056415) (lf 2056415)) (lf 1157564759124345056)) (node (node (lf 88859811120685952352403462) (lf 9371720692151699734552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 138004682096720) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1153055656032239652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p30104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421c847cd81211308646cb482180b20fdc28a84251042209c44b88790f3e1f0c844508d902e2264845c8231fc5421e02c83f703c618647d3820b1a6e0c3c1948ddf207614644108827112e21e43cf87c3210e37540cb9089810a00140b3508780b241940c78084a10b08bc6cb50838bd618d2840cddb097a335283cc5eb20f141fe38e8ddea0fb0ca41054f8f8a22145469b81ad1f1d41ee3678634a0f318d483bc6cf1bc141d62f78638a0df0fd4837507381da0492838c033209941be019840ca0c316ec3669060a0db18647d3506b8a0210346de506983c6082a833c61903c60cc41055065806600c468585011b79418e3668de0a0c319046ed505f9b8e37541fb8515084141761fb860d0a26109282dc4ed0a7941667c18ddca0af3d9c4115055900e20aa829c185037206cc6ea8d0b0a2a04ac81f50518afa12aa292c5cf0d51148629285210b0d413e1958ddea09b0fd42f3840c8a771c8c6ee45398a7215ec29d504b8ab23e92824c0ed19a9411e36e85f90bb1411600380dea0870fd4031843f0a32410681d903d02cd40fe1fb842502ca40f68148826a077183428c8424a07306c481bc06901350cee310806d086d0ce619c8395067540d601f811b1ff540ce2f68638a06322243d8502f8a5210da816c013001e05e2815c00f02f540a643c87c2861b11ec04e4309861a0e3c18450278b3a10a429950258b2e16ba7b2c0791ec9408e0a7850a9eeb16642d941818b421a643b1417d87b63dd200dc181003605f2810c3552039407e0f0804903e140761b383631409406e24484c28d0715842d7467f8d0616fc33f50198e62163405987910cb2098c80bc8a30fc722143f147e790261f9a80ac5fd03f113f627e8586a0271b7437650118dba17e4376500da01a27a2807c8e503a2241a806c1d11509402e4ef89db06822772804c12f02f5401e2de85bf0d5140164ec81d314a9400e2bf84c2a00317d44544fef8dba3fba7ffc0a501e53ff62ce85869ff7029406c47118e6e1cd43c1470d8e1a17243884ff99cba397c3568e5a9fef051c0e54ff593d2074c554420d8c4608327f9c3d30949201645a838b102620127f8c31d115e1ffe44887fe9fdf186c3ae870a9fdb3fac7f681d713bd3fb64f38feb83a60744541424383ca090c0154fe987a60fa27f3c0eb02491e363c6882108453f9600e85d89fc71844211c3f708453f861fb806508493f7e16783a0986704146194fdd83c6187c2ec47978fa61e5c41484269fb7187c03582089fb3026c04e806702453f5e7dd883a9fab208444b879e9fa72eec7e8c71317793f3e6008fcd8e26300a7e5c45f088a2ce27e4c241052d3f1e03384c29e5b1cc47964fc58bb21ce436f85868f93184c31a41ed83ba1f240f64fc3878e0f8a7e0c8a1111f1cac3ccc799111d3efe1d3873e9f7b0fd4205441f87ee107a7ddc89710411cfe398873e9f7301a404b44f789ee161a7dbc06700da130a7dac73107561cfa7d9c5f30d961d1c33c8f210cf53ec61fa85e108a2102a7d7c5990b5d3eb6375874c9f5710442564f8d8e6e167c382876499f31ba437385d899ef1ccc37887548f230eb432c87428adf166c3c844a584820a7224fc49f0ade1292678c58d0ca63cb23c8c7370eea1d3e1ea876687e71cd43a6874f0dba17cc2ec43f183c2010c2fd82fd03ed027e1f9838d07e1027604f800f01391e3e00687910f1d33be794885699d7189c3128f8d19de33e4675853106621c3c39086dd19ed33be31287250e3e33c46778f9d8a623e727d4c3db0ed13e9e0f1832704153e9627685369f47149c21b4fa189f6161a7cfc1e30c3208227cec3311f053e6e055828d01e53e662f686349f2f18847cac6dd06561c3a7c9c2d707413ba616783349d1f3ba47478e910e323a5a774cee91dce1c747794ee98e4a1c6c7744f91902e10327c7c12f02fd3e367c68cf50e3633aa7c6c71d0e3233b23b4c7370ed13e2e27685869f1322643dc4873912e21ca7c3c5fd009e106a7c2c85510393e0e36e870e9f0304c41d0484d90f221327bfc48909593df6311820a9ef704bc0bc4f79877a3c6a7bbc159028e00aa0a9c14302a600aa7bac7370b421a9c3b34f7383c618941064f7187660fba7b7c8191edb22243d54f6b876a0fba40dc81b10df21e43dd47fb911221ba3cec79d0ff53da639a874e9ecf226440b4f658c4a082a421c8ab10851f7e44f87de908f21844234f63876607323e4c81d10aa1f22425c8171132212a7b0c3c103993d7e37283ab0e813d7631581eb1b3522a6321867a90ff21fc36148838fea2244450463d84820a6231dc63b0b7a18f243fc8a9115621fa3cdc79b11053d6e794889a9eb30ec41f44f5786de3c9a7aac4f100553d4e06a81cc9ea307940f383a09e9f090413c4f4d8916161a7a5c735077e19dc3a846c58c561b127a4cf3b07c51fce44f87f29e8f100420185869e8b3cac3634f438caa098a7a0c2cf1e7f09041db83a09e7b1cc41ac86e507c61cfc79dc89d10153ce64f08a5f1e6f0ee40a681ca8f97225c3e54f35916a0f8c408c79d1021218e3c688630b751fb644287ec9e670a2c43f87e991561fa2798c12f00553cbe276850a9e5b1b0c3a18f2b9102227644f889c9e5322ac4544f27875e0fa2792c3b704e93c8e1c282629e43035c78fc3bd03993c761e08f1b829e072a78cc48d0981) (ReplayFast.packedGroup 6 0x3e3e6d5861708e618e42f68ddd0fee281e3918dd48fef37746d58fa3216d1f4e0168045209a36f23ddc04101290bae1f082b9142e3d644fb42c9876209ca09ecd0b1b56377418482e1140d02ee6e380091892375c164813d030a1eec69b906d1b0202ec23d84791baa36f417580950082067c68542eb8c2201940c283f7033e342c09782eb084a208c44c88170fa632e401b904d0fee37723e9c0650236365c66a827f20aa05e205dc7bb1a6e06148368d810c76365c04d803f197201146de802d0026184403283f71f1e10944118829113221543d487d301760c3c81640bb8c2201940ef81ff05020a846ed90c101753e3e288817a8f771eec23d81931ba91eee0c2809b00821ee60c38d0a827b375c0048c490592371c7c8847b08f2375409e812d035e0254009804105d62644276850885d71444289904f02fd04b66ea80091892371c1fb8d3700c614540968611084a208c44c87b90f760254016804105d6342a3ddc06320a504b66e38dd51a6e14540318dd7001231241fb8d81025a078c30c820b03660c3c1948d0b1bbe04ac820413d9bae00246248dc705923e4423c8dbd08f63754049908d216a365c8368d810c22019465c803707ee431c1bb82db027a0bfc7c78ddd084a415c826413d8c22019465c803707ee342c09e87bb10f2209c21285110035431e032832b20aa377c140905d1bb6208c44c8817209a37746f090c58bda1b343e450b59bae00246248dc705923e4423c8dbd211a32e401b809308f637541fb8d3700c614540968611084a208c44c88170f7241346ee87d91a161fde17f8f6306f51f6601b82eb825604e2096cdc71baa34dc28a80631bae002419f83f71b02078c30c820b061e0ca46ef85392076209c11c871510f21f646ee87c3110a059c3fb812d02560bac68582ff141542366e382c91f22024c23c8dbd08f6375408d8d9719aa017c85a8d810c2209fc8618d37211a41541bb82db218a3dec68550c580be0fdc01d904d1bba43142128823104a226444487b90f6204ec00380dca18b14442898ddf0c2a3e0a82ac61103be0c3c19581ff1bbe1f5482a905ca11b335402f908ca187017c1fb8515084a40fc412800711121ec406e50b59baa371c0f186191f4e082c69b83290a2a14e44f24f919f2234dc0d7809b20c3010401f81c89f233e446c0861100ca418465c90b5013601040e450b587ee06e40d98dd51a1614540958035084a208c44c87b90271418601f905301353e4631d83f703c618647d3820b0c7240cc69b830f0652176c2f58ddd00c6377c6ec86db0c1a146481d8823104e226443c88650f86059c00590611bc10b266d582c91f2242d2860c4990d92376285ac185013601040ce8d0a9f2311ec0d38dd4859336ac16485db1f2211ec23c8dd51b7a179485a8dd8a17f03848188824a16b1c746f08ddf0d9e42e27c8c6390c3226da164cdab059234dc7c890b5217542f62f690b98c2a18d285ac47b1baa41fe0f1861920fe082a854c5810afa14ca7c8d0bb03c618641058639066217b46ef89b98e2e3772164c2c9136f360485c8daa8fdf0e6c14b42c99b8e018c85a8cb91b560fdc0f186192156082c1048dbd061e0b2423d8dd50a2a42a468580410fde02546ea83d70c32365c1f08dbd19720d743918ddd1bc217b431a86cf1bb212cc24c89b91eae26da3f7cdc7215636f423d8dd5197200dc09183f700c6145414a8ddb0c1210947c88822881718d42ec82490d220a72164d0ab1b7a00dc30c81e3041209f41fb863b0c721aac2f58dd90932102c40e88550fde365c12d83e1059142d66d590b52177360485cc2171b2d422e40b889900ca422a85acdab03c6186410590b508f6375485c8d3720ff0cc483f50b99b8e42d423d8dd50c32078c104827d1b5621ee28a806307ee1c8c6ee8de10bda18d435586cf0d9a37646ed86090c8221ec21250b58c32078c104820b07ae00fc6d5809b1b2e0f8485a50b78e2e377a85aca7d1eae0d7452f50b387220a5a858c3d106660e3c1f450af8c1242b68318ddaa157186483ac47920e942a601d812b081a059c40a8113912e1ef2004c1130011429e195817ea14b1604299509787fa012c84b50798a02140c83c8dbca1470bfc1bd50a185ee0bc41d0509f8912131a84ec6410cb5426e31a863b0bde11fa817c61707fe11bc817432186420e8284cc0fd19a9425e254841aa12b129c2c350858a5a161a7d1c3ff0c2a11bc7d150498c12108a089c1131b2d00266eb8009211e176c0f18619041618d431c830f2092377c8428dab1f4e34dc84a8dbd0bca41de83b8dd8a12b11d42358dd51042371a824c619209142460b981c0a0f3179c6ee432f80b24172196c32d065e0e82004c0091bad20860cb860d104100260049079210f186484740098012423a837c7151bb90026843800920de424c6de8dd50c2e41fc6d58fa7212234da837d0931b7a00cc6ea90951b02015c837881711321e840d28084a12b185c824c1e32092082a849c61708d641d2848c19700aa0fd401980850f423e4644c8f90a0930ca4466d0851b550026843861707fe376423784370c7218ec81985290a4e17142f78ddd1a6e377c6de86db00aa0fd40048209211d0026355827d0d3a376c32086070d1221d443e8899100e21943da85bb00122334070904890f720a4344885510f5421e6e390851b56)) (q (ReplayFast.packedGroup 6 0x375c0048439025a185c05d800b189201b429790332126143a297c1b31411002e844800a898b14bc842446780ee40ba186c4f90b0d08e625d8586827b0ffc03b8531086d002e0968dd70c2e002421c8d8100f202ec0f1820b06521074005833f04721f6c409882f1f22119a005c009010604b403c8dd70c2e02ec7d38d3700aa10e48198ddd03c6082c1948ddf0db60c3c104827d07fe10dc28890930c7618e46de86ab0d3a176c2f583f51bb6376430386410d1221d443b8899111221943e0800a817702ec6ea8dab061a14ea05dcdd7025a04f403680ba827b04f43de430d825a002421c8dd70c2e40ca09ec12d001210e46eb861700f236ac31c85ed1bba281c6eb8009087204b430b87f6817736ac30b800908723e8c05d400b8b76002c0b3412d827a01446e383f71bae1e5c624806900d6019c69b8d8119aa077c308812d0c2618546ed8ddf050e146418b84c4825b365c3cb8c49025a375c0048dc720ea36f421e8dd503720c3407a84390c7217ac6ec863b027a019c66a806b1b02014485687d184fe18443e8887d100e1ed4071412d827a1e5c0968c488fa3190435886888f2f375c84389b68993226443644c58f2e07fa17bc4890b0d062e262857d099104f66e383f7001210e46eb813d05ee3754225843d031631246de8d81008a41d40328611013618540c281af0366377c69b8d0b0a2604ac18b81670f8621e441384268f5b225c3d647cd911221da17bc3f7001210e46eb8d9705ee06e431d904501361aac6858013008a00fc6de8cb9103a180430c86130c2a36046ed8ddf03be0a043e880651a6e26e40ff87cd113221b483b904f84b6179424c909c93730c3c0bc47d183be018c09583170a3207fc3e888790f86061c0b3481d801210e46eb863b0d5618e42ed85eb1bb2096c24c89b9103a2154438865b0c8242b217bcd971bae312417b86190432360217bc2f7189104f609e8dc6a08b06d4504c041013526de6e382f79bae00242208dbd0bde0bda09ec13d136d26e62f78dbd0bb600ec20748cd807e32e2410c771102f166c2d94801800e058a3ecc5a11e8d04f60c5813d1ba91f1610487b181da02720c5c0091bae112c21e8c49215636f209ecdab1bae04f46eb86191b56002421c80bb1a6e375c30c8dab001210e44668c49215618e431d90331b7a17ac6ee8dd90f62026c020803f1a160c2465c82e10932062c2598a088f6337742e08d971b5606d4685830907c20b8452e809f0ee61564384413d827a377c3d885ed13711ec66eb861900120bde21c8638832f22ac400838a827b419c6eb40bb9bbe40cc4dc4009801202ec0368c4900f2423a05dc0091bae371c05d813d00d636040338cd51b2e09fc30880691a6e014408181971baa0b4e0c990c2832f365c66a81031a6e09fc308905303be11ec31d89e1030e342c0cb81ff061e0c5c1bb83791bbe0bdc30a86390b821c2c0d4c3d50ee60fba0cbc3f70f9a1f3c44c8889102e1ec406e8003208904f66eb813d0011065636e8708827b04f46c09089189104f662480bb00a2007403a8071027a01d469b82d31baa01c466a80bb0c32371c028801d01fa14540cb8b83035206540018d0b0f8a0ddc1bc820705e20bdc1e9827d07420a3c6ed90bf20911f1618783291042377a169c0751a6e063c05d906500e2335403a8d370c32371c028801d01fa06a61fb8b83010a1e94403882b207641246ef8ddb06520ddc1bc8207075e0f4c14783a105e20b4c685870f0a22065209eccd51a6e18646248dc7027a426c07e8d371892335409e8dd5030a186409281a9061e081c13e90af218506a669b88211bbe0ca44cd419580621f64042413d830a186483280fd010a1e943ec88070a2214644158ddf20920ca46ed870f0e1a081c2e0869b0c6902ee05d812d80d626da05dcdab189202ec09640ff900e1f1205dcc4900e2335405d80ff1b2d02ee6e38c49017604f46ea80751a6e14546d581a900a2413c002903f0c1206546ed504f9b8e312405d813d1baa01d469b8dab0352014404287a5100e20ac82f41958c32418c84d413d9b5604f403a812c827b36ac10e8d811b5634dc0ca906507ee01440388cd501fa02143d0813d1132205c822d07920d53e3e1878162827b0fdc02887a10f4a22644038817105604f423a8dbd081a206e2db84228fb31e94403882b08430fdc210413d8c3240cc09e40bb817601d43decd811b56087462440bb989202ec0e080511b56312469b821d1b0201c466a8619030a007483280850f3e225c3d687bd0fb201c466a8051061e41140b147d9840e1f4e13e80e2817736ac05d812d843a360205dc071213100266eb8009189202ec07a812d0c2e11cc7c79033013a02646ee8185035e06cc022803f1a6e342c6de8cb90fa6206c3ec47f7a0661fda43dc1b50f57010404b412d817603d40048c490f5600246248dd7017621ec0d781b9030a03d409647ab8f56025243dd04f08f621ec6d58dd520fe42ea43dcdab209e11ec85d8dab1a6e371c6ea861903c6082413e887aa09f03d404c87ab807e32e40868d96817700246248dd70f5602ea820c1e31ec93e466ef903320dd1eae30b84731f1e40cc849863b0c7236f435585db0bd60fd46ec8f91013600b401f8cb90932103440e881910aa222443887ab2082096c6cb50418cb602e432080a321013e460dc81b30a1d) (ReplayFast.packedGroup 6 0x37246cc8deb00be1834211882520620384050802b0b8618dc1188de292e7169c58f8973164600ac05f8ac9057236547d9c5131b453e361fe802b0182123c20d84c30bf215ec2854b1180123e340c58faf1f363e9c19f85a71f0e3ecc6bc83e11622027c7edc6cd0c753ece10b8d951f5b3354412880309d21aac31d4f9b9f363e9e6c182171b313e6e2218d95042e35fa7c6c8911f0f3df410f82311af13df66cd82171b093dce30f82089ecb3d946e4843b1b7d3d9622784431b753d7e6c1821f1bc53d0e21188251006378627485a30ad1377e38d8da29bbb365435f8dca9bab0c3c00d4dc79a1e11146844cf785c237ca678c86f001922ae2f58632913f116c2218dca9133189421b4897820a046466648918c2e10da3e8c05d0fa122263988cf0910b0eb480c48798c863eca434c3ad1e85219e358904e90c30ff4823485f87ee40ea42ac3df20411e46398879090a31cd47d6483f8b2a33da3a2c7310e89101e1fa840688130fd4204440f87ea103a0ffc1df03fd10961fb84248eaf1ccc3ab47598e661d623aac7330ea9204e3988f5e8e831cc43a0442787ee109a3a1c7310e851d6e399875a8417115410547db90261f6a41bc86110bd20b64308836900f218441647b5900e1ed23d2c8070f4920a642a8828906b221441a47f591221fd23ebc8910fad0e2e44f838a9067227c4194579915615e23fec8ab0ff91f1e43c87c69007222441f47a991321ea23c5c8970f1516ee43485ba8f2b219c2dd457990a215e21c5c803071500363ca800c8f271e4c006478b8f1600326d5c5cf0cf5365e02f90489b031554812433b87fe0cea197c44b065d34de0f090149a17078c7ed41818e6e060266ac0651fc532e61e98f588e9f1cdc3a74b8380ea3e9a4dcc0711f35092e0f2824a8ec71cdc3b147658e6e1d923b3c7370ecd08260f18208840f078c10341f983c207e20fbc1e103ed07ce0f081f283eb07840fa420583c60812326c73b0c991d3639a874c8e971cd43a5443787fe10da16cc1e705b107c60f081f08ea31cd43a8441b87fa106a466c0751ef91e5e2d08796827b188409e486d80ea41b23e1c3d91f1914ee03c8f728a630ff47c3416786ee0ebc1bc40bb8056172c104400990da14c46e380bb00ca36040f1805f19aa14ec0b380690f86002404a80e701da082410285cb02ea00aa004c009119a14c43e1853b0c4e01142ab847c8f8721b42988dc7017601946c0816700360c9c3e148cd90da14c46e380bb00ca360429d816700d226e46d58327205a026a436c5311b8e02ec0328d8102ce14ec0d787c3937236aa298c53b02ce00243e185311baa04b42948ddf0e3636ac03481af0fef026c3e2c01302f51f0e29d84711baa14c60b380090e4a1c6438f8dab1bbe377413dc5311f2d059e0b38dab0a7634dc00487c500c61f0c6e3427784ee0e4413d47c5817614ec0b38dab00121f0e3e187f71ba91f0e0b3886c8f731a7436941678a7641540358d37119a37543e180bb02ce11c43dc47c38a7623346ea81b920aa01ac0f18d3700c6016c6e38cd50c4a11c43e241678a7623346ea81b920aa01ac0f18d3701760ffc3128f6508e20824187852f0136027421b827d0f62342c01f80f50a2233540958cb902ce028c3e18b8301c1233629d905520c62332624c7c3170721e43d947b98a7614bc3dc47f7825a1fda105c03b108904b623883ff0a4e0cea05dcd97001241946ef905f017631246d5853b00121c4c6ee8de100d204b40c28b8303c60c9c1bc8377040a082c1f283e705e6187c8295065989236ac004853b20c6417e10d8d8098930d9c09649b980121c944dc8dd4817704b469b87b91b2e02ec6248d80817714ec00480bb1b56418c6ef87130e3237742818dd48177002439280bb1ba940fe2fa90969e830f5c7a0428f80d6078c7ed861f051e0a4c82f412d8a7600240968dd50e4a1c646d58ddf20c640fc6c0506380d61ef2096c12d20a9312610d80088fab201c3ea412d8a763124004806b20c636ac3de812ca0c7312405dc0090e4202ea4dcc71b1bbe188c29583311371417e1059059863e0e8282bc489095d31266249055a0aa3602503c61b140d4156004903f8436365a7c8c04508ee40e26dec6431e3131267c880090a7601ac3de8ddf189214ec7c8806b1b8e00240dc903f087210fc04d80451b7940fe29d8f9100d61ef46ef8d0b0012371c30190551a6e04ac28c903ea0ab002429d806b0f7a377c3898ddd0372078c5c18327040a082c1bb83790c3e0ebc17983d320a70e84146818aa0872094817d03101c53e8e09590429efb078c1988f7c9f2336ac00482311b2d376e2c0853c9bb30c9c00d4dd783c60ca4311820698931c646ea47bd83c61ef243ac3f710e9282631183291f0510361fa840c940f1d74384420d80ea078c198820c8a7714ec6cb49b980121c8482c49b78c06108a466c8cd001121b64368008903b078c40e48cd8e32377a43bc0ef005521d628a842490db1c946d5486583c60ca47b2485383c60cc47b2484587ea1784206482f8a3615e4422889110a504b60968dde903b0c9c7b247f78e36377a3dec62320f914ee29d8c488f2f1a9c7d4453b84660022096c7130177140c6ee400b825606340b340099b2e002421c80bb00163124096806d1bae14bc68590931b7a0fd430b853b03722074466809a8a77))) (q (q (ReplayFast.packedGroup 6 0xd0c82f8cd72192110c6694ac99eca01144b9c06b0135210630a8638868703fc00487c50686227c04e80f51eca01142f7841b092242fc6ee8123207e21042218d831bca1f446f386130c71210602d80091afe43346e6827f0f6b1af4253c0e309ce1ed442043439eca0114036809a81ff03fc25381b503720d0c6608ccf12e62b2466c861920660c247c68cde9593333c1188ccc92e7333c666821719950d0e25381b9036a42ec07f8ac90f8a25cc82a80f5010e3eb47be805f068635ec7d38d908687062c30990330612297c1a1835514de42c453e4fad9a1236a4668861920660c246e78f8d85c2297a4b9c1b5007e25cc0358cf70012062c80c861f1222082484c869d0182123c5488a8b0986134c2cc8a8e963f0ecc0e544a7a176129c66987c51986335c28a80ff163d2c8601d904c894f2c8485d80ff20aa021c2538f7d8c3208247be818a894f03fc85d8b211f1a06cc2534fa799aa09fc8214fa39a7234b42d38fac9f1b3e347d38dac9f1b00247b7cfaf1edd2c8685d80ff030a1f140048b211986336486a8cd69a1b34e42898d42964343443e280ff217601ac82a8ac91fc6418c0d981e3007e0614004818b20323ebc30f8d0b20d21a74187831f06da436409a805b1f1a433c5908d0d1bc637ac7d18dbea19f3dbc6e44fe380123ebc8678f6f1fc5436669c8d3b1a5e169c35f8b22a1a342ec07f87c521a143068608d2ca1a300247d790d11ede426e84d8de2a18334ec10d8d2ea0ab415400450bb81fe1f14036833b1122226485d81b9067229bc7c38d311b6e0c5c6bd50bb81fe01b444c889100123ebc7b78de31b06426e10d8d98a0ab04144cf4f7d8d3a18ea07fc00901fe3d940da81b91efa437c81d4f9b8d9a18ca7bec06d1122226486c84511efa36ba07fc00901fe3e6c86390789f3701b444890ba9bbb36642218d9499ef01ac04c41958c2a065207fc0ff19ee06d40d98009113e43048558f9a99ef33dc07f90c699ef415407f8009020a00240dc907d09fe0c246ee80871332426c2228cf71a1d37760c581b907fa2b2401f80090ac6438420d85bd1bba438c34e820910f9438e55484cd153543860c587c52032002483e8ac9007e02640608f872133078c30f906900560b5409a505581fe002444f84a78316406430990330a1503fe564903f007e1f14004806d0676224444c907f086e18042de841b094e131c2cc80ff036621f207fc18501fe25ce0dc887d9f0e36bc6bd821b1b2103fe4b9909920aa04ac07f8de31bea169c28b8aa081ff016c22d8de51bd6379c35c8641062e0a1c344816301fe21f2564cac9036a072286fc18b2032184c86dd0330a1902de05b9046921b037c48690daa1b343646be50dd9a6a10ec69950dba0621e4a86ccdc1043e369a865cd3b08a234ca857c5090b0212b2564c009159242bc7b290caa1af145428b8dd0a09f200c40c4f6f8b4e2a3a05bcf6f016d3d967b2806d1122413c6df84511bc52c7e00485a71f5e2c7a86accd300c614543018425104e21342d38552a1a7106c2fc850a964314542108b0f1642209c161902900163412867cd311b52433c6d650d19a5a35fc6c190cf8b4e145458f50cd8b4e3722824c35114dd40968129048a15f00248578ac92197048c4cf50c980da2242861c613031542be861806d215e431e0c5861320e9430e8578891008a17bc20d818b0c2618cc3649056a18336a42218daca17f34e42218d34a15f1f1400490bf00da01ac8579078a17f01140918098a177336482f81b909fe333c3908cdea16f2e042c350b59a76111469a50af913e06e483e81b5030a426c1fb844500be34ec65d8d851a1e0c4c09580a3006a077c0b19029001942b638d8ccea137227c6e5907d09fe1c846e750999a72116c69d49739a1e116c686481b90363ef23e2c9730f89423e034817a92e701a44b98891211d33466bf8da9042e36524e1ccd3087633424b9c9c30f8b01a43e28972a02b40546d450979b9635fc10d8d949387270c847c973008a01040d8908da03214224e1c973002601a40bd8069113200244b98013008a00fc84681b1011a3d7c7d78ac913854236034904f207622647af817aa1131f3c0ff4f5f835e06c47af8daca07740ec6e584511b7532d665d84511969413e22d844f1b8125ce4b980690012413c4488099013640e407a81af1f5e36b46d485a708862c7c2898db7119a3eb46bd50878a86153c5105085891e131a827d039209d42068338cd4a0ff187421b507d9b5e11146d4507999b211146694ddda0ee377435f9021087640fc6e050779b2a11146cd506f99b21144668506d9b0a11446be504f92e601a4004904f113e026404d80f5035e333c6d68daf1b52364402f85a720d7180c35f842320cf3f5c27449c38b4e270a827c97300d204f48279065835e026a82fccd708b6336282acd8308b63612829c6bf0d6e37c2827cdad209336dc38c8dae91571aac35e88ab19b5411e24a8fb0a077111421d8dc0a05b17d420d4f438c061afc7a150258e3a1c946fa50218d7e1af46f750198af61604261433587ae0cd27d9cfb31b3140566ca82311b953f8e6f182311b3132b605e802a96231df404f4ac9820a043c656489f913e37242228de292e701a40048099013640e407a81ab02462c440f188cd1132062c7d7861f041241a413e869d02d63e347b2897319ae) (ReplayFast.packedGroup 6 0x335441587d5020a36646c985a71962124c6ce84e7197634ba273c61100be139c1438db31b3d183e05b84390bbe002466a88252062041402f860f0d1709fc071460f816e10e42ef800919aa209481888231ece041402f8d9b0c1e366423b8d930bc210e46a2460f9b3602dc21c85df001233544128803020a107429f85a708fa32c427484910d561ae43598d9d1b3e36942fa86430cf21d1c38f8da080bb09fc083805d014600dc24a80e10f5e1eb43d4883b01720ae427245df816e10e400481050c1e35e46bf8d410b4e11c42398d850d7e13a441d87ad196a1c6438f85df1b1a362c6c7805b02ce038c1418d888c1f001c05b80090c1e11ec23990cd1b92288405b80070c1e11ec239847900d24024846460f816e183c84b84712135183e02e8009020a001c05b84390c1e169c3458d9b1a7609fc0c980e30f661eb43e3883b03b60b0c274468b8012169c29f821b138634ba307c87d212e01740048105000e02dc21c85a70d16366c13f801b00120c3c1958df50c1e1c540ff8df31bee1f3c40184e9204221e4829468b84361c6438f8da31f2e3682273cdd503fd001e05b809300120414657800708f611cc6c18d7f0b4e377428a85131a5a36340d78d7b0e461a2c6c54007995e002408280b708723614668805f0c06108c412880309ce3d7c0034cd1995e02dc69f8d40995f02dc65781b9036633442398479211936ce30985eb0d9218d2668ccaf037234fc84d4caf8012041405b8093087221f423d847308f2334466a8f43104a200c65785a71b32085c6d64caf801232c46ee84e909261aac65782170d6e36c46d985eb0f9132be7d98caf1b393d0e6c982171b4d378638d872119c2337c0b38ce29bbb3ebc4e84dcd8d5642f26e3c009020a43340498d0f9f5e2692455c8ab1a8532d66c28cb51b05341e6e587251b51340e2498fb0800f017c21c8185000e36146c18d2d0c0606d40dc84231a0635ec413812b20520d440b14007830a017c21c8cd5104a209c8189029000e06d40dc8d071a76343c6d7812b0626058a683c1051b9a087c68380e30256371a6e6c21f1a61001e0c28d39020a037c07180071b8f07f40b14dc5a09e13926e1c5e11a8b037c001840c9a8335fc2388d828f8b350423887c49a8337242368dbe9a7f02dc0498009020a342600485a710e6269265dc515196f064c4f244e78012139c2d38008996b1c946bd4cb199aa3f5c2714caf8c2a420a564c1930a2a2642275c80309d5288629f8d351387064c486cfaf13cd22ae69f8d4502ce3502439c5990d051a2e3458d8e8f8b11dc6dd468b82ce062a302c54f0a8626422efcd2d1b061c6438f8d8d1f2e362a07fc6df0e1d02de05b806b01fe1a2a253cfd709c905260a48134868700dc82341678dba281a05bc4a7199a02dc8648cd319961f14661816701fe33544128803013a03d400485df03260d0c66b45df99a6002451085150316335c30988ab1bc1129e05b90c902ce03fc3e284a71a5a27840c98d83031618ec2b486cd1ee9129e253800901fe1f140b380b7013a03d4864860519aa20ac3ea88252062208c7b3861100be27840c586130bbe40cc18781ff04fe36840c3819301be34146cc80030a0241346c9460599aa2094401809d01ea3e8c1a1c63b0ad21aac1a144a7816e43246bf8d9504fe1f1407f8167013a03d469a89e10326129c6e445df951a058453740b7816e332c66c821b1999139e31584e8816f00243e28167016e430402d80ff013a03d484b89e1030e064c2738d851af23d0c6c144e780b6335441188251ece40c406f80e3000609fc6cd8d051b32140c6d085df0a0210346c943438b4613a205bc16701fe1f14004806d013a026c07a802d008a00fc02080b68677378c28b8df482bf366428b8da2816f02dc02d89e1151a243c0af890d0146061c65740b79a7634cc65880a3092a02da0b3c0ff0012059c19d8ccb00d6226430289c286771f140b38cc3068603fc00480610676432466989c30c2217bc3e88491013a03d442085690c7633842d186ab0a32109c7eb84e6867741e466c906f067613fc670871319bd059e07f816700d61a2e04d803f02460272302c04501350c2e1c6833c82cf03fc04e80f502ce2b241a187c5001215a42d1860508761a2c18590c71af90c2e004843b0c22017c31d809d01ea431c6c9827f01c60c2c81888250f9e109c0b081fe8fa301143e5c5ef08351a2e02f863b0d56437469680450bde41d4308841b1082184c2488d431a7e139c143883b0f963eec43981ff084e1be4345460581fe0d0c0b387c5013a03d45648d351afe365413f84a780b618ec35585690b460024253830b030e34242808dbb092637343678dd28617276434e818a82cf2b2400487c501fe0d0c7c3907d02ce42d20ecc57d0b65059e04e80f5196e181402d903b09fe076465a903f20ee425c13f821b01c637bc81887d1104a1f3c6f8842703fe146418781671be9076602d903b0146037c3d987c70ad214042d18dc7030e07620b3c61b02ce0ddc280870f0dc20c2a302c6050c22372a65bcd7f088a361265accbb088a32da564c34301fe1f14004806d0676224483f84370c022b2402d809b013a011401f80f520da32d40518dc3050e37140708317206242226e2cdf508a237126e1cdf108a2370a564d0cb1a76350c27f87131a810d0e07f80091592)) (q (ReplayFast.packedGroup 6 0x1b4772853902720fdc28a88d519e1206e2ce8fa48fa701a40d780948f9f010c0f847c588e2026a3dac06d08e602623d9c5a7020a14fc68747afa11610323d4c095002300440794717889e3be2345c04508f2026231fc11b1ffd16de2db8f028c1f00f420645b7842a087c175cdf91d420fc4147c71f1e2907163c4877f07ca1da20ccc2951ee5001600280b7912e0022003c06310e900160028007016e10e42db8cd30c1e18fc66180630d16335c28a819920c6338442f88272052062c5b0806b0c3e0a3c834830f001633040208095038a048a0ccc0050b6e334c31f8cc30d16335c28a80070c1e333c0cc818b199e01ac30f8209199a0a4c1188cd90e2e0bac51447178d9a338a345c0b7000e00142db860f16c211ec66c868b199e418c670871319be214c67146f5851e062a345c005016e16dc0c5847b1bc2336231fc0050b6e334c003806b016e00244668ce10c7e335c23d8cd90d16187c834832721591a2e2db818a8c7f233467084390c7e3364436871d199d18fe4668ce10a26169c306806b0c7e187c8348ccd064e08c4667463f99ba1acc833841e8c1f02dc00285b71386335c23d81b919b2333c6f0818a8bbf0db41f445b78b6e001c0358005016e11cc66c84710c1e330c66b81930012169c7d785df144d183e40e8cea8b6f001c03580b7012600142398cd908e216dc661800919ae169c7d789d10bbf145c67087250f7a333a2dbc1af19d509ae1358647081513ae1e883ea894f00dc24a82f989ca20f441d8f671f76206a124c6bf0d66367a0edc623041105a62bd8581098d038e09a802a800b001c00290630492017c00480b70872038c23d886d02d2209421184210dea343428a8dea82d301ac30c820904fa041481740e38012001c00290630492017c03580b70872038c23b860f0c3e342c834827d064e05a421184210c061bd46fa4169820a017c41188251ece40c43d480e11a7634cc001884481c7002408280050492017c00380b70872038c6f18d990c06108c412903102d209f41418d0b1bcd05a63d48d3902c706bc6ec40e380120414003800520c6092402f80b70872169c2ef8b871bea038c38a8513051e37cc6ee8df705f20f9c049837a81c71a2c6cd400580120924003806b016e10e4082800508f6186423c820920d209f418780e30dde233430786851b66058c6df8d991a7237943d484930d7a1eb441d84e482c7041402f85a702c636446d38db109261ed20b1c05f0e46069c45585150f5231240b440e3816e10e40038249000a11ec23c86190012041402f87c51b66038c6df8deb1b32379430684930d7a129c21140e39b66169c0718db71b22369c6d8905d09261af4275882481c71c8c38e8dfd1c0217b43668634800b0024082824900be001c03580b70872076c23b863f1b5e37046cd87171bea188c466820920d234ec13e830f0322038c3d787b320623d9c814882502c6108c00285b708191c5e05b84771b820024082824900be10e43068717084637cc6fb882510061f1443c90211bde124c27247c58c1e092231fc0b7000e01ac12481db08ee0024082805f083a10e43018423104a200c3e2863f0d7e08c42728db71b4e36e424987131b6236d443c818a8f8b017c3018423104a40c408286230fa6082231fcddf1b21076e0048105087218fc81285a70c462334104827d0f8a36bc6cd83e103b51f16301872505a634c231fc05f001210740f1843908fa36b46f18d990e361c8430186bf1bd637a46f684230c4621840b388250c7e379c3e687c48bbf41ac2ef47c79fae108a3e2c2830d11076e69d81910f52076c3e387b28d1737c482990671b2d183e20e818a8677171c33c4249800e02dc307833b0f8a1a2c202862704922e0423e87cf0372418c6e887131b9e374c429c18b051e0be41f3837a8f9f189c80a440b814e092a124c0090d7e041c003806b016e10e42388625046236b440e90631a7241041048deb064609f438987a91bd237b43d6883b09ca12442498de510f217cc3a3829d04920904340433b8c1e001c03581e300121f3c2d3833b1b961864104906907ae24344298da907c2102a429c86d20c6214a486c7cf0c1e002405b85a7067614fc6e3440b8e461c746e78dd31ba217b40ca86dd0c6a1dcc205877112c90cee29f8007016e11cc510833b1b5e069c486433b8a7e20748318d3b067632da510c009020e270e05b80931a111f3e00386270f9e341c38c90631ba1214e69a819321ae27923e7c0090c1e1afc0838007016e10e42d384e910761eb40358625041209f431387250e321ea43e7881d20c6350a3e7d02510a634c23d4c05b01c51a2e3458dcb08f63722345c47108e6378a307c60f1b2a02dc2388d988c1f02dc0038d9508e6366c2efc7250e3236448318da289cf1c946c840078012225c0038ccb016e177c66b8ccd08f6139a2efc009016e10e40038ccb199a177c669860f0b4e4202307c6bf0d7a1adc66c8cdb1b6633722efcccd08e6139e10d8cd8800f177c02f8009016e10e408280071af2139c6c2847b08f2360c6be85a70c1e13a441e883b1ece3eec2118d970b6e36246d984070926361a307c0090d7a1adc6c38db31b11139e02f84390c061afc2118823104a3d9c818880309d2169c6c184771b8635f2003c009020a177c02f8007016e10e466a88252062183c23d84790d16) (ReplayFast.packedGroup 6 0x16de6fc85f10f91148e2fe804f06210c0602685fb060207da206ce79005a103478586cd1e2d103601a823319510b4e325824a8473148c28f8586831312dc11c41398be2042617d81f6817317a47de40a38bde11d431c402d9e2600d465480a3051e3c2c09c802d197e012405c402d851e3c2c0168035195239e410c822f044a04247178ea11bf221b4027804d1aea3b2c6958055031202143d188031df200d465481090d6e1254272413982723b9401a8ca921263b2c2298ef8851f00d465482331cf105763128208805f182402c802f0216016c2114139806a32a42238ef8814700d465480a3017337e41128e78814700d465480b91d42028c71782191cf102e601a8ca9045e39e2051cf131cf23be401a8ca91846045c1198f0b0be2211443681f700a201e40388d7505f63b9467e8d2b088e00c40c48d9700b73f540424035984639e401a815d1d4206e402d803f014611c423d8f0b044e086c6fc8e2f00d6025408d86f505ea04e2051c05b007e00d40ae8ea1037239e404d806d00d6019c717820f043637e478585f1218618e202ec1b90f89016e77c803502ba3a840dc805b008a11dc7ec405b9cf232fc088828f1aea3b2c1fa8037092a0b4c2068cfd0146016c05c806d00d63b94717843b00b902e61478d75197e00d40ae8ea1037239e4297809b1a56010c0958df903ba09543c587a70171103601a815d1d4206e41478d7500ce14bc04d8d2b0086061c3e98df885a700d473c843908e211ec7728f0b00c61afc17c428f997e00d473c8f911d960a3c21c847b1df23c2c088849506861afc6e2428f806a39e481c80430f6637e20f4c1b11f71057673c815d044637e20aec15d1cf2308c38b82171c5d057678582311cf1044e2fd81f6806b308c78181131bf2010c01a806d02ba3c2c1478e2f208207a431282091e8210320f4c15d1e16044c6fc80431e0607a40fb428f82ba16dc7854259876e3d3a0aec035022637e42f884730c2e18e207cc16d026900d607c8ee51e0600d42218ef8806b308c0898df90e2e38bc02185f103ee00d473c815d19fa046c12c828f076e044c6fc82fb038d05767728c23022637e438b8e2f0c22010c0ae803501ea3c0c73c827f05a6085c6ba8ea10f5f01a48324717808601ac42245e78be207d2147c1131bf2010c78181f50be217ec1478f0a881b07d40f4c5fb051d0576772815d006a02240898df9008639e4611847d108a17c471781f703d2096610b8ea083d305747658439022637e41f882fb1e2a34ac2f3803b0f5d057623c80f981f23c2a089ce790226057423c871682bb3c0c01a815d1df2044c08d81e904ee39e465f825504b2103440d425988da12f412c8e791df23c4c35b8f0b0da6116c565415d9cf2057440dc7b31ae920062768ffc82bb33f4089803501ea3c0c0ae805b1df2169c40088531e163dbc2218ee510364322429c2271cf1200673c843908da11e4772906b1e1510360ae8f031dca14e428a8443158d096682b87d0822709646ba8f031d96064c73c820f1c5e01ac1138f0b0c3241a4187820904fa00f42f481e9006a3be4227811319fa046c65f827709661f4c12a849501262b12089cf03089e064c01a80f501ba205420640dd80b61eb4089880101b91f4e76581e91cf232fc13b84b304aa12544fa42598f6639e201ac03500d239e461187b31bf2010c3e98ea10462085c12c47b3844e083c1118f0b1c5e21b47504717844e3c2a136cf5b0eb504e613681f081f303e47814035806a3c0c67e87b31df100d601a8cbf007e35d47818e7900ce026404a8439027238bc03087171dca1454308842510463d9c10b8ea1036634ac10780f91bf23c2c1f884791e2a2c8476547179cf211cc10d8f0a8273019c01a8cbf007e025405281e302723b941ff8625208200ac10483d705aa0cdc0d982eb89e204d209cc06703323c4c01a8cbf007e026421c80a51aea3c0c61180630a2a182421288231ece03e47858479108a18647658df9041217a401e8fbd051a124406c83bd04e9043628a8443084902d63098f9a806b3c0c01a8cfd016a019c0588e79013201140218ecb1bf209dc12a8717021a26b205ac03519fa019c0588e79016a04e4772846d08e63b2c7858ef909661afc24a89cd0da6086c0cc8e2e82733c0c6ba80b5083a145429c813901f23c2a09cc0b108f23b2c77c84b3092a272207cce790462089c17540b5821a39e201ac0b51aea04e4048808b10a634ac095803501f1214e73c8c2303663a841118231042e37e412ccf0b108a38ba07cc08b1cf203e405180b104b20722422c6190be20c46834820903ee3d040fa4259830a016c73c81b31d4222e445e8231042e1e3c7858e2f0f7e18647c79068827302d473c80f91aea3c0c09c8ee50a722b22128c5fd03ed04e6058846d1d963be42598495134102d673c80f9016235d478180b5027214e40368097008601046fc82771a5609540c689868273267c2a88547132102d673c80f9016202d4695804103663a841f0899d02720ec41f4839704f104e673c80f91aea0f844ce81391bf2307c610899504b209441888f5703e10c461e183d307a20f544cb899b13560a0c18888050ead04e607c80b103d2095413b8994816b061473c80f9014635d402d80b1025600d409c8df904ee077412a88c3016a3db43c941399aea04ac78180430132)))) (q (q (q (ReplayFast.packedGroup 6 0x37c44f088611a6136be15383e907a6293a698c2db0ef22a443b783b5147618ec15c835d0c5607ac6988daf1b6b07cc2fd85f70ea134c654a836d1b3629bc0f986f30b8216f43858e728ce32b1c5658a7d076a218451d8f690cd619c45488f75151e37c44f08d31152a0f541f6836f0c7607cc52f862b03d637da698cacb14fa0ed45638f75151e37c44f087b314de34c46da4df1959629f40e9899f1bab033c7b14d319eea2a3c2c98ac7159629f41da8f690cd62a443a686e3079a0d1c3158d30958f2b2c5458ac7151e29f46e1c77b1ee932a61338dd505d92b1e6548859159629f41da886114763d8478d8ac70396278452f80471b862a543b78f690e9a17cc28181f31be1370e2c483b50b26370c52789c90ef22a442a784d30b51370e52f83b5147609f46e18f690e9a17cc28181f91be3153c0f58dec9b87293c3bc876f15222a5432b84d3054e1a1c2c98c21197532a64308a3b1b862b2c53e87df106632a43bd87790ede2a3c5488a950b12195c269849f0942101424385771bde293c6f88a8f0b262b2c53e83b50e6a3c6c40089e1210e2a342b481d30b521bc4283899f10ae15ec0768f29108620fc28d8685083a132a6f8cacb14fa1dec547876f152a164c1da87350dc6072c0a78801158e27848438a8d14be16a4378835f111e216a6f7c23f054e098a654cacb14fa0ed43a68acb14fa0ed46544dc381623d82654c6e30fe62b2c53e809f067e072c09b82ff1952297a6dac85114bd32a617482cd1b692b2e4308acb1952267c0c281d7151e3ce41ac8dc29bd719642c687449bd30f047b44dcf8b1a1e426e1ca3b133e0aec6f58dcf0c9e37a45458dc315260f040e587510a0a12242554dc3874a19545488821152a0f241f1880910163ca444e88130ad636046e14dcf9bde02c47b08dce9bd71b946f54def9ba604dc0e583c11b9f2a4c6e78fb49bd337a46f5cf1d1525374e1d28dd29bd3163440986591b9d374e6e9880b07c60e141c18de784c60ba46eac7f50fc1374e3ef87f31ba92b2e6e98a8f159606144308a3b029e3c6c79c81c9078202c40678a931516162c409865911461f8c15a83a51e463cf26f1c3a5057a21a41c28f3c9bc30f8c1c182e89bbb1a7407684c69ba7334c565c86113c207545478acb1526374c4f083c106ca3d840678a8b0162072c51d83a51bba1ddc3b68a91152a195c1e483e310161f7c1338ac71bbf07ac52f4ddd8e9a376628185b49bab098c1c482e89ba72b2c54989e103aa2a3c4308a3b057a2a44683c7771ee92b2e4f081d5151e218451d82b51ba62a541e483a5159615ac2c68a8b1b02033c54681cd0772297c1ab83e310123ca46834acb9ba62a541e483a51baa0ee452f835707c62b2c4054dd59ba62a541e483a5039a033c5458791114e20441b283e29ba70e9440b877115220d9415e86551b9e1cfc3728a5f1ba30ee45634dcf874a228445188a70fea1f8c40883e3070a0e0c13180b1039a07241dc813714be1b94174486190c23de46968ca88f3b0ba4395879d112935f62478d7c8cc319a433085d89b930f246e3c5951a0d370e3ac86f1151936fe3788db787921d622efc3d10bbd36d65378da987a20fba69dc6e51a75369e3be85630b6936367408dd71c2d21864308a7c9893214c4b28a6e90c33de44f083b110c2267c0e98a8f18923dd265accbb0d8615cc65a888098930ec4430899f1e422a2c3bd877d15262a44624858d1b1a204c6cbcac714bd363626b8ce391461e6c6714d898c561b1a695cf2919fb164c4b24243877a03340e3813f0296021c1218cfc8cc70efc2cd876d07b23da43b287670cc634aa661c3bf198535fe0648d7e9b0b090407686a707b60a726c1c6870eb535fe05f802a9afb039c0574d758b6a35162d7859b0f01350e7a487409a830f8c79d87428937230c24d4d3f8b361db42d84d3b859a33ae1d58cea9a7317e420d4d358c3e081a699c69b07b60a64038829c9a631bcc3ac8a210e5134b61de88609a57186c1f94d0f85aa0baa686c2131c19342e10080e9052d330e3bb8cc29a131ddc2da4d078de21d6267ec0cd038e09e4139814b19e317dc0fb4ceb85d21fd4450874099c718ac16286c699c30f541d8876f07dd337e0a6830699bb0ec44e44cdb819a3d8266cc1fd0635335e09b81ca8abb15747d74cd38ac63eba668c0710055333e3438cba9997135c4444cc38cda3da2660c8a5106e16a265fc66f01a209e265dc87f0eb532de281874c996b20cc2504caf8efa3dd2654c9e103a2267a624ca910ca62a2a611d01704bd30861e78a4e983f0ed44e44b8191060ba25b0c8ad159722744094ac9873609d2563c15b0395289e3958a218f3222ba4fac79113a33d6c4b249c987a60fba4e1c3d3053926b637c87589323058418e4965879a1bcc3ac45978b2e15542d8490d8c32081a46ac7991141211e42388b2918720b445248b98bf607ca455c6e510f322843cc872e90eb228c41a84a090c303340e64245848a19e2429c3d106d23c9a40dc04d03e11f4e2f881f28f8b07cc0f885bd001e08223d9c3d106da0fb23d3c1ab20111e2e2f8804303e91c5e23990c88deb1fb4145464b80de3cc22dbc13105b1103616983a0806b135c01a419980e20662147c5fd009e07d201ad08b1f7900b601a8ca9005a39e4206828f1e1608942db4139809a04e2307c5e90c1d) (ReplayFast.packedGroup 6 0x1e240be4f6b8ef23daa668c299053a02946684ac9876e2b24182508da11a131a84bc6771ed142367ff807309814226024827103f10b8e171813aa10f1c5c2ce84730fa213b417b508189122002836cf6720d941f60688678a0f311442b750778a7a16cc2b44fe5803e3f92837c4830add41b62f08fbca0cb0124832506b8bd641ea833c62f0add41962fb827103e9417e22c856ea0ab1104211504f888215ba05ac46b0169413606d84c2a0931b9409d415d80f20572823c7e3101d410e35a8974a07737141a1502f844e0022812c3ff0981408621f856ea02b1adc2724ffd84e619fa7f1c6190c69173e2e7868090bf190c7ee405b80b6217a7ecc43b0add3f562e386809f7311742b74fb38bf614327d8c1b90f613eb602280410a113e9e6e28fbc9f4b21c47c28fbc9f47149c19b4f9b9f0a103a05dc1e301753e5e10780088f1b10e43c648518776214232fc65f0cce1762324c73b0c92161a7c7c1e503c60a5a7c6cf61008e3b927c3c4ed0aae14227bec24705392c5e2c88593162d10be318842f08f9099e2c0857d0a6d0986133838104c13dbe2ac8f149bb716746ed84ca9edb164c5444f659d6e32542208ece9ebf03ac219818a9ebb14042564f4987821d326f5c58d10ea37aa793c3a505463c9a7a1c0cf1e613d063fa8a94853f17ec0fc429b853e0e5c14d4f3981623cc60a781c894df0ee45374f2b81da1a7414e47918b1233043c84f27847e098a791c66b09553c5e34d8f0e9e2b053c2844f1382e20702393c6270e4d3c3e1ed87669e1705347724f03819e3d8277cc59b0eda16ca772c3c103953b2e15a83e29d43033c0e441fb8d0a07ec1e98298840f188c1034e798162071a739c58b102538be11f82a5110937fe09f8dfd89e604d26fcc433203537c61da8f689bbf0ecc78d4da780e208126c6c62b1e1d337e11f81fd05113126372872a962341040c54acb87aa1dbc1f64a95875207ac1ae82ec9527123c0574a6f829a071a52fc3d31ead293e3bd8f68947718ec77645258b9214924fac58d0e851b0631586c093a30ae47ae488384020dda430c6e519d51e7639b8800849f093c17246f5854e333a2dbc6e10b6d099605882648ce3369473d81f38bee07ca2b7c6f50ade0d9c4f0456f8ade2a445658a7d0ce2369c54746718dea15bc5488861147619c454983ad159629f42c5833f013e1dcc54a859306ba297c1d78c491eae22b41ca889d0e821b8c66f46f593ea22843fa889b1e5221845658a7d0ce22a4c2b78a910dea1e7454789d10ee62a542c98a3b13c2220c4b28a6f07a20eb41f48f57071e297c0f586e505ce0e0c3ac86ef0de20cdc0b98a8c93eb15bc5488acb14fa21843388a930dea1e74547858b10263ce24e8c86114762b2c53e867115261bd44f0856f15221e74547809f1107162c1d6836f06da297c53782cd03d61b9440987e991060b9a3cec9e114760eb43be8b1106de0db452f8a6f059a07ac37282e70fe23ca441085b3152a163c4b246f58ade2a445658a7d0dea1e745888a8e8f3b15bc5488861147619c454983ad159629f42c58df115160ecc32c81a907d22a541e885930e86274453746f58ade2a444308a3b0ce22a4c1d68acb14fa1bd453783691bbe1fa452f87f50dca22843a0858b151e3d8c1d9877d0b6a407c0e585031bfd1bd65658a7d0ade2a4437a8861147619c454983ad1bf21e7452f83af149e1df43b98a8f152a162c6f8859313ea2a2a527c9c9149e07f41508d8c8f3b37d437282cd0f3937e637786f70de62a3454a859f07aa1dcc3b247e9875a0da46ef8a5f1bea1b9417646f58a9e152c5478a8d0efa165a2b7c861147619c454983ad159629f432a86f5067e15bc54a8df914be0dbc1b487e913c229bc54786f30c5637f43cc872d0a9636045464dfd915e22844b2856b0e8537e619f8daf8caa0eb4372873f1142228c3fa87e31b5d37d609b8b1e8adf15bc54787e914be19c454986f510c228ec32a83ad0b161d0c45187e311421fd419f86e51b5d37ce25085730b5136be15c81eb04be30861c482e68fd319c45498acb14fa1bd44308a3b0caa0eb42c5874311461e6c1b789e11be20ae43158a8b09a61b1a2b7cacb14fa19c454986f510c21fa43ba856f14be0ebc4e4456f959629f42b786850ce22a4c4308a3b0caa0eb437282b90c561cfc79586c08fd328ec6108a950caa0eb43f487430b162a3c40bc775102d1fa65278daf111a308454a82a7047e19541d688a30fc6097c6ef8a6f079608fc15388a30fc6097c1ea833f03d61fa452f868506de15bc4f08a8f0b4218ac2a787690dde1cb26efc3691bbd308652782a70caa0eb461086871b5e22b43ad856b0fd21d0a6d7c655075a1f7c6cbcdef158f02c47b146f58ce22a4c4308a3b0caa0eb45658a7d1be636bc1f483d307a20f545378a950dea267c6cb88ad113a2b1c3a14d978de6365a6f9cacb076629f26cbca4f184234c634387568fd308fc44d88a30fd21f8c3cd828904be08543604ac78b1a07340678a8a8deb218451d8a4f047e19c45498655075a1a1c61086f50ad61d0c796889b020a1fa414546f58d0e1d6c65d88b1020a1bd2338cacb14fa218451d83b50ce20ea46cb4671959629f41da886114762b1c338877b0ef22a3c5488df113c234c452f836f1b5e18ec3158853209238fa698cac7159629f4338877b151e)) (q (ReplayFast.packedGroup 6 0x26b2665c2911fd90fb679d8fc285232aac1f6914519ba2aa475282911e42295454c86870566135c2c68653196a332c36180f707023cca752c36914aa44dc3438f211532332c1d58a649443288439643eda28a2aa41d883ed07a2337452a8a7506a207f47528d351c3d45165549145013e0dbc55591a31481451655483b314822aac04f833f234a29d48a28dd114c945165208aab0caa0b6c0f5918913ce0b3407a86f9154220048409144a34b0da48d1cdaf14c943be1de90ee959f0ef456751a18442385a8b9c37b1c8d42ee1de80d3217534de0f58ad4917322e40f9901f1a6e206c8b9474b917207cc3a5519f8fc6097a39fc6550e7d45361438e16a233195479e510781aa0722875cf290e66441c87550cb874e1d0a4b2cf29229a15d44b24fc580324462596c6211f891cfe372873e964f19bc865474587561d1243fc68705662a6469884d710fd2b3e0a790ee915322a432191928adb15b45938ad70cae2cb22b6c56d0ca62b3a2b6c56d15a9425e1df9096a33b0efc1d0519b8bee19e237ec023003a03ca34fc3d90b421bf434f87688dfb16842ec86fd0d461da2172c13705c90b9e16682e6a3331dfc66e4df18cda1de46f8514d859a45328cbc3ab13e946563298cb4a32716f435446f982c21be28c8c3b107dd453639986f321d52c361e283c91619442e38287969fe30f648854aef8c2e1762148d14d15c20f3457740ab852202aa37cc3cd0df23fc44d6504b8e0a412a8c7c2d5074146361208f4f04ea462e02485f103ed462661381f31721461e02181f69d4b1a1c75251858bda18d42e486eca3071e6c362518182e61674825431d859a22b445787f30ffe1e64174831d031a1caa128c04f04a145fe2f686ec965709e413a81138092044a585cb2b16162c32595c6f30dee2caa296c6a70a5945f63b7817ca2f70f4c7b551799e5236da8bbc3a504c545d63ef82628033006400780d8a2e712c42c0850c860745a40218302964b127c4618dce8adb1964592451d8ada1472129c2530e7d433e8678ac3057e2c628b8c16115412c46588829aa2df155c276850988221422387c6230e1d45b60f281e30531458e43b9162891b1234400516ba02e1cfa8b4c30322b207d28b3c4ed0aae104428351658bd618d42e3867aa2c70a6c7be8201005514b629684caa2c312247d55145891e4372169d1451e9102ae05582d293231bdc4c8515f89da14342858557207d211e423851aa2bb13cc2c3515b9eb6445a8acc3030bf60c1a8abc48f01b145561d68263202e1d12875c3cb1e521ff48758196a1db0f548765153847e09722bbc5770a3945463bc83ec8173124c05c428b879e1a1c14546c78c521b1a8a7c6210e1545361e583cf16191ede3db813aa29708ac7065149879e2ab28a3c5830a1143b63b990eca28b0bfc7724cb589ae0acc1e786871969450e16082c5163144f677282ff0ea1343689e8d9b1a1a319a89ed13d044208b46bc51419a6a385a698c3cb1a6144fe6378e170426369289ecc45042a314289dc35106ce284a89cc5a10ece1d9434f86fc90a31de4428513785560b145755135845e08cc10c8e1aa26710ac0c54b0b8de22c2a898c6a70f2e188c7d4512f887e3222896cc5d18de086c652512b89ae1282894cf291359449e01f8094a24b448c59a8231167d448e5998bab046a2ed2890cbab17260874599511f8f9218d430a8768a23b07f41a88e02a23710a42ce84c0a23300fc04b510fa21e31723d4c0670f51445e1e78dc6959307bc5645115853a0a5c30f911380d641a201ac5e9007a00d2888cd352221376e03a8ddaa22314ec6d3818aa21f313c10a8ca4a21b0e9c3a0510b8e0a1da2884c6990ed1441e2ba87589a631bcc69850eba1d61d5a85ac395216944162ce8898a20719bc13b50f9877643e2880c6ef0f2d43fe1ec90ed8d3243b287ec76b02f943ee2d0909e8cd719ac7b450f98dd61d4287bc429031543d6101863ca1e7019c04c50f1869a391a877c0d7039d43b62d0876684771564276902281030204317823aa1d70e24142831a90ef03c443b50e98abe0702873c1550605055e03a8208828b05140ab802aa1930f1c52a4acf8caa2b3a381c4112192141a37ec7030df93ea614c90df05391b7e20884808a5b1cdc7d485870c421b7c296870ea1cb012c24250dd839643740e650e3878a29d2870c0490bcd437e0389068a1bb011c06c50d9839a072c0238ffaa1af17042de870ea04b100481250d580d60812144c3890511434620884aa849702ac12550cf858e0aec56a42ef85de0e82866c15b039d1bf637e85d89e2b159478a50cb877a035c13c4f278fc63c9a7a2c65309ae3d144fa50c98b0212aa4fac65313e9431e1208f24a1870a3c0fa8043090910b6216818a8d1f1a3c34a85d88d2f167426346918d221a5c2ec46f5879e1bd201ac4dd0069090e85682429bc719546f144a78876129a171c03905c5360e1e78d82816b17bc05a505580b241527b7c4ed1edd36be1ae8dae805f111c017410d80c604324d6c3cd135902e601e80b895970ed4565507188ae41c23d3c0690f4d3cf61d38f3c8d131ac430482830c821a22844c5f72111293e1da8a4e8fa311e43e8489980f2226269bc04f1a6d43060e68f8d01b142fe0e581cd014a3dda85dc159039d42d61dd81550dd60c1a4d6c595135942b60668a6ea137) (ReplayFast.packedGroup 6 0x15fc1ff81e10e7616142fe8b2d1805482639c873717b62f849048be297c31c6c3898bc122822f82356c6410d5a196a5bacaef0c5e2cfa56fc71316890c561ff873b0e72078456f85d9086a2b7c18a845108aa116421c8b7516754566598821b16652dd60f083ff073e0e742c1804318ce07d45fc9039208a04d40158d7f1af92bce82281b9060d2b7e18a845108b2101421c85fb16764814600804300da026c0dc8721178d16ee0ef86db062e16ec3ea81fe862b2bbc9088b3f00862b7c2fb85fb182e304c21c806d013610142c2839307320e745fd84ab089e124c6039039208a06e40968b75066e2dbc8ac8bcb18320c541708af295bf2bbc9088b3f087201b4021809b07fe1cec2c287390afe0e641ce81e1238e2cb42ec8c190c3a2fec2278c07207206e45ba833717960c5456f4aef83c217c4577521188a62fea7d1d0411f4622628e3c73b0e720ffc8e351d38a02474a907c7390e6e188c384520d8e721cdc904514f8e721cdc8a7520b8d7e2cea904c6210a4e1c228a0c7390e6a0bf48a04aef8e761ce41ff8aeea3f31cec2c2857f17c62f5c1ff8b2c979f1c4c8fc84ff179d126624c8fbca40f0e4c1cc87350e6e0fa43c05205a40a2f6c2288bf8a40b115422d8bd8a407300c38d8bc6a4032f8c38d8bc0a3ff47fc222845117ad47fe5f4843f17b147b68f68bc895bf2ed45cf839f07320a6460a8281176a2f2c1c9839907d20f8456f51fd8b0647ba8fdc4710add47e638d8719179147de39d873903c20ff42fe85d88bc7178c2498406a3df17ec2834bd38e4a1c645e951ed8e3630325b1c21b16c527561da91ee939f17e48f649cd939e275432c89cc939f195c32a89cea3eb0ecc0e345e98876124c2f2842300023ef20f6c5e903d9044e17e8112a3e7033c2594fe18422385a7d2c067012d36c6235813c9a6f18447f04c79893200dc7d28866960334dc58043eb83d60d6c6c84305875e0c141f5440f881e312c63c821118b1103e2078229043a361a207cdb1042638720f6c1ed081d47c60358208a3df1dec3a651ed8aaa3cba37cc2cd0df147ae1da877b07dd44367e0910ca3d30af41f151e7876a1de433551e583d60022351c6a30b4213028f1c3591e693e7e0388f9e8d2f1a5c0c551e18bda3f8a668d16d19a10be621d82f8a3bf170c31c51dd844e083c7124ac98bda2b228edc3cf1201472629491c8a14b167485241418a9e275a07cc14101f1476663182131c11470e8e18d0ca3af164c2c88aa6a3ab140425551d389fe0c1a8e8c5931355473e44c818aa39b15fc2c284c6a3971b340c545358b3a14d2265c57b0995472603b8436a38f18942ec46978d2e10da8e2c5931b6d0c161ca838d06090086010801301b1470e0048c55841e089462a51ad83c246b2478c1d711e1449668682ef176a2ccc1108b92a247449489151c18afe161426050cd877243320a4c4f102914496892822f04662f2a62bc1450395314662b8c50a35b079413a5191a35a0b048c851bf8bee1a028d4d1a9132946f67b080a5218144d62f685f10609382e6cc8e0b0426319262bd13518ae086c1188c5298af44d462b821718ed173e2e085ce9f4f124c2f28fa6841b083429940f989e203e2587c54d161d46ee51f8aa50cb22a5a065c0cb00550b4624484ab212613020a4c2d1029146be2e285d30d0103e616880f89fab16f47ea5191932a0ad48d650f3871a1da2649cecd1dce113464950a5a14a1302706d191235d038e0d981af01c5319e036804301310bd602190f285df0bd41774c5198ce380c706823518a1319e8dd8c67043e317a8ddc221043a38fa8dcc58b0b122a728dbc4cd0f212c562c58589162946d60368124a36718bc39751b1819e07328d7ca4d054228e28d6ca39056e26728d5c91711fa373c49651a99b9e26a28d3c0cd024d46962d18fed130a07544ce519185520ad451944cb8b02132a867c54f0e5937ae32c83ad1bd523c60e988f08d8f133c3634f3587923cd46e3467187922ab20f9ca650ce20f548c881f28a3b14744094cf184f2013467846718ce2299266fc2b90d0e337a338c67115591d2e1bb809e8ce32aa433881f319ba29d452a82ad0d0e433a0f9caa903e60ed43a591a5148136a615682b9156919c65328671076a36a28d2c1eb05723692338caa91b520ec40f9ca4103d60ae46d28671051e07cc80f84b30ad9468e67c874ca313080c352829aa2e30a444d251439b063d6c4fa42919ba20a441de917085230a448b883c11fda299452081eb0522450c6d2867103e2052c2b65171852245c2787d01f1036071a18fc3a1063e0a5a148c29107663c3a8b8cf1b1fd9441e8838a74a28b18a42b751418bf61bb289bc3a71e8926e64dc832c8023019c0088096a20f45c44f3440d80420b5420650d59ba20dd284bc04301293c3e1ea83ee99b3167c7874ca98fbe0972148c291155921fe372915485230a441e08f1b10fe3fb2144c1fd06a20a2466c4075840a435403a81ba90ff2aa414883b51952425c66e8de90c9e0fbc52a83d110fe29d2654caa919520afc5204ca98522027c19f8f491bd23b947b082d30dc6193c09b80b1148229940f583a91951433e73e81fd2281332e1c68f1a85232aac1488f7919950a461488aa91996433c89b83c914823cdc88c8a648297052c8835137a19e2b0c32a8f3715f607ac3384ea59e6a))) (q (q (ReplayFast.packedGroup 6 0xe641ce805d20820be418ac06d08e204b404d903903720cda17cc1e100ba47f48e3405d80860ffc39d873903c20be430e85d90bf601745d283150e3e2e7218ac06d0b0611c4822850c80bb01b410d821f17762eac38f805d17650be65d1821b17710bd607d83ff0e761ce40f08b3f168618742ec85fb168a043e389871f168e483459e40fb81f62ccc01b80fb166e124c59f86af0d0a193c65f839f0732043c3698ae909920a6489180730f7a450456f8b4681f700dc35786850c9e0ffc65f82d107260784021806d05ea177417c86d3062a124c63c8b1d08e2132425380fb16b217ec38f8b5c89931a141cf8399053a0574574828316c50c5603686af0d0a0ffc1cf839307320c54253829d02ba086c5cb44a78236029404a802b027e072a18ac64f073e0e4c13c8b55092e096c56842f9806e32fc16882f90bf61abc342864f0b062eb43698493163a11c428342f9806e1abc342864f07fe32fc168873b0e7207842ec8bad0da6124c2158b1c81f7000c0f080fb008607d4126857f07fe078439d8585165a1774036803709261ab44388f850686340c5af803b0e322f645a6847120890bd601b86af0c9e2f742498bb50d0a32fc16885830da62c7423891ef05a232fc58e8685073207848e390c3173e18f41408ae88463180430986150c322fc45fa8b990c821b6c0ef88628223189c891410f84fa0a040ae8b30820f08cc5d740fb97c247e201bc00317d22bbc5fd803700062fa45778bfb07fe1cec2c2857f03c217ec59691412405038639d8735237d00de60087130e3e300c9068bf88007000c01b8bfb01c230045d882330462086c59d8bc71736418c7e640e1976208cc1188b3b07e22f1a01bc41d2382000c2f887c90d9a3012001cbc1197e0b4439d873903c2486401b85f10c263f942ec80170bce07dc07087c9073e0e4c35586cd04f2041c2498bbf00062da40cc831501f62d22083cbb7200606645d08219168203ee08d8f37224d038639d87350d9219e201bcbc1006e124c24a80e1182641945ad40e1a4322f0401b8495094d00de90c8bc1197e1074168803717be03846098be3176a036c0cc86bd173e2c7410b847d09022f2c03381b9212e046c60d8af316b5038665f803717be48645e0841d05a22f8c0cc81110686205440c8fbb1006043c66a84e50d722e8201bd219006e03848328b5b01f604445a540e1806e1aac90c8bc1083a0b445908c13176a2d6c0018b6703322e7c10c8217167e2f2c033811b212e480417a40038bca017c08384e505f220f441d800309923d9c7dd87ad0bd203842dc82a10cb52c8690c8037094f10742c2857f0986044620e8199022201245908b93046608c459884a717292c86024841d0442086c10f8b331756129e033811b240a425a088cb5304362d4207dc41d0b0a15fc8264037a4322f0425381110db21aac07d82d10e722edc5da8b650bca00dc0cc881517263eec110821f1a6e2ccc5d5851107e2281c7e94111894e2f0435580fb243232fc16881110db240ec579c0b1073e0e4c13c87390e6e304c5b385e5006e096c0cc881515a62e7c7dd8d370a221bc45038c18894f486436585f72432451c5d484a704424822253cba9177e086c59f82d10436085c5e583f1009a305c5798b6f1642306207dc05f01f6129a5b1cb6716c62d928a3c41d1f9716142bf914697bf1cec39a919a978332fc20e873b0e6a2f045ee85f1242e3f2c5ef5217a42e486620e91c0a42f400c3278bc117ba17c439d839f0e720e4c0f086130bb2005c0fa827917822f742f881e10e721cec30985d9002e07dc0cc8b971fca2eb410c8b3702363cdc84b5003883a2f8e2c2900297832eb4118823304362f0459b8b9700d61ef45f15205813248060dc847ca28f06642614be397c22f8a7eec613238112667ee91c0805b1cdc6098195005900de01b84989f9719e436491c096432c845ee4c2b84662e4a5edc7390e6e188c194870a96432c8440a8fbb17b6188c66a8b9e97b71ce439b87090e1614441948d37173d04261108ba8809b01340844bd98e260c046054af398361c4c61543018602451a470c8e10ca6234a18acba904322efa168c43915e60b44298831517b6111c2208bd897b72cec21d8b36862b2bcc21c82d10a620c5459c8bd708a62fa2168cbdb087215fc65f828f23ee184c31d866f05a132fe2c284ad20ca12aa5edcbdb15e60c5459f8bed088e2fea5edc31515e62f6a5f5d1a51fda26925edcfcb167611345f44af395e6019c2bf83150b0a130a5e7cbed17ba10ec5fd4af38872010c04d8393073a2f3c5ed8af304a12f3e21c8315179e41141c981ca97b710e40218099062a0e7c1c98bcf051e14c465f863b17b62fac5f4844917f52fae22d844317d92f6e5f58c07088a2fe25e7cbcf17b62fac21d8bf897b7113c21e8be8979f2f5c5ec844317b52dd681c904502690c5621c8315179e2dd490a804300da026c90b9205037204b4900521788720c545e78b75242a010c036809b15de0ffc39d8585072615fc1ce858303c217f412891c7165a0554579850b07e23a3c22d921717392bce27f8af2a42f087c10d8bb11756116c0dc8bb2a42b010c036809b18ce2bbc5ee828f215a09425e7c31515de2f3c5ee921395de07842fe91c724232e7c904c21917692f3e18a845f08c24824908871b0e262f3c8a08c00a423) (ReplayFast.packedGroup 6 0x7dc0a48d7e822300fc08d806b009e024c0df810f8ab22264001818b2032187c18885231f65038603580050ab2227c820918102e61ef40df404f812601ac0f1811b007e06d40d581b302a6055405480bf03e2013c00280091b0215bc44f815d208244141eb904b1bba03843c3862f1bed013e04981b5036601ac0f181530152013a084cd691ac211246b340e1813e0fa41da877e809f15bc01b88990b3a013c02e80e108b608ac71e40e19cce2ed422784fd1c99013e1138223009e3a6c5e5844f09fa3a1a01bc0e1020e089c01b41079cce394c2228e5881c303841138223009e110c74540e180ba116c2218e5480bb013c1158e3a809f3a441118e5a808710ec84580b8806f088c74d402f8c86464c33c402d8c5618bc5914003805e00b45fc800323ee09440218bc705fa300438f8715006d010e38e8725006f300c30a8bfa805f00bc001825107260e748e9402f805a000c8fb825105fa00bc3118fcf000647dc0178619006d00be016800323ee00bc0898bfa805f00bc01680031806094417e8713180100de0168bfa805f000c8fb8615005a2ec45cd821b17f500b60018251051e013c1c9839d005e00b423b84ff0a0214c418381b90136027403380d1024500b600191f7005a1884084402d805a00dc5e9802d23da00de01780030bfa160c021402d805e000c2fe8583005a11dc01b804387e2010a01bc02f000600b423c8bb500ba17f41fe873b0e722f2c10b8499173d00b6017805d006e000c8fb8251051e013c29881070b0a15fc016815501c100b61c9857f073a160c18384ff021e185431d85330cde00b45e6871d1811043e5e58bb5180e085c5cf86230e3a3062083c003005e01742fe804f0b0a15fc2c183f1009a142c0dc80e19f8e026a02ec003080a11b490a402f800600bc02e80e12426000c8fb8bed0c322ebc10c8b9881c3017401781070006094402e81e10bfa471c313823080bb000c128805d05fa00bc59c8b4515de043c59f405d805e000c2fe81e100ba2ce457784a680bb00bc001811124262ebc1178bc2805f107439d800307fa1ce42fe8499000647dc017805d1666482c35b8b3f0c262d0a02ec02f022e1afc35b805d000603848fb4117822e00bc355803705a22edc5ef849117261aac39a8737177e32c42d1877e805f00dc00191f705a20bd417c811709922edc5da8b9320ca184c5a98bb9005e448466a8139104a2db440181a109ca2ecc24883008993000c8fb82f505f21324070c61301c1132608b8059006e000c8fb860105a208645cf8ba1174641941178b5108462e5401788250272200c5b59015034212445ce830188ea14c217cc41d1fba2cfa17ad1590c4e000c1188250822f00dc08b810b176e41945a94037800647dc2fe85850afe078401b82f906022cfc59984a70982187c17a44a796662cfc8e382f48603000c147864f073e0e4c13c84a70602000c8fb85850afe130c35280670c7d129e001828f0c9e0e7c1c9827923820c06001828f08da319c068853085f3000c08991f68213186c8e0405d977208645d14037806e01ec327800323ee01749098fdd09060422089caef1fb9017601b807b0c9e189c02e8109800617f42c285830a6212bc891811300850176313803700f6000c8fb842b0905010e026850a806f000c8fb87350e6e00dc23a80430c3e01742b0877f0212306a118c07b073e0e6489182332249017600180430bfa0ff439c81e10d1d010e001803708d2470201bc07b0c9e000c8fb82510bfa0a3c168839f0b0a0e4c1cc839d03c214c425791d509fe0344183803715de471c30e86d30086449201bc0372381010e08b86bd138900de1c9800309fe09441ce85850c9e14c48ea8307051e12bc068803700f647dc168839f07321cdc309861f0c3604544e089c7224a1bc41198c18806f0b442b780030822155c298400383c2000c11891c70bb601745778043006e0b4417c8bdd176a00cc2498fbd022e1af46e242f983c2000c11891c70bf64104577804300f608cc5dd912306523f42118c04300062bbc90882211855038610c8b9e80bb01740018aef008607845da8bb7044217dc8e38b9280bb000c57783ff008632fc39c81e1046608646098b9f17be038431286608007010c001805d020e2fb202ec04300062f5c0198037197e0b440f085f105f22fbc2f284931f7a20643fd805d049a08c45f883010d561f22118c6af213901760018bd7006e0be45f78493008600cc16885e51f7a20542f883f50e761ce40f087d30bce005c2ec861904622e645f9821d05fa2f0a021c037197e000c0f080430be22bbc5eb805d05f22fbc24991c106031cec39c86130bb225e43668bf685f3000c5778cbf17be1b3c5fb405d8006010c5778baf006e32fc35586bd17be2fba021c04300b903ee2c2857f1f8d01760018bed175e01747e591c080bb086c5cc404383c2010c02e80fb168217dc8e3915885eb086c59840fb81f60ffc65f873903c20c0417a871f0e3230746148bdf01c2188433042f587fe1cec2c2857f03c2302460585f70e262cb460640fb85a247ea02ec04307fe00dc65f82d10e760e7c39c83990b0607846098bdd167e41942fb8b5b238e17645da8495173e187460a829905022b94238821717964504283404387fe0b4439d87390b06078407d82f50086305430e85d90bf647ec28340438086)) (q (ReplayFast.packedGroup 6 0x37c2cc84c3052a3d1c149811900060ffc1fe8baf16f62eb401a8b928527000c5cd8f971761037e08880df0d0a248449984df0b260ff420084ad016212ac32787ad052623f444082bf0fbe32ec1c2837d04c50a4e20083fd09561eb432788fd057e1b0a088c11101bd07fe20083fd09d5044620083fd09d622fa083c6a51241037e2e585d10d52041c1ff801f002e10041fe82d90222166426180ed03fe037c2b380950901037e00f80170ade0bcc4bc88dd09a20a4c25f809701be06e490342f38ba2170c33c82f311a6238426786291dd90bce00f801701320a4e32d84d109ba25e20ffc5c30b96158431941f1800609d2088c1f1022224842e585d10d5207fc17a829300720bca187c09302490bce49083ff07fa15bc19186ac85270b643bf41ff82220b6449085d10b961aa408383ff0efe3b5c77a860303fe3bfc17982931c52086c73241ff87fe3b5c13e85cb08021754384870b0a221674295830f083e130c6b6882b052a018c3ea81ff1c510bce60285fb0a7e170c20085d50e261c6c77e8e990dda13dc179858f1e7e1edc2d4411185b2248418081110efe12fe1ff83fd1d7e3b5c21f8ef486031364266897885b3041c16c85d10b860f0466d8ee50cfa140c3a842d98b96174435483010b32248425f87350052175401283c11dca437412086130f0e0f4c65c831f0742428416c461399ba184a0fbc1f712591ede42c889d23551eb620083fd01ae12b23c9c40307fa3c52309c613121507c62e585c30c69041e08381f085eb0bd446e84d512f11e3e1d983e885eb134c17a4721874e27d2356c8e903aa242a352c8e903a622fa32dc3ff07fa196c7b2843f0d131134640465b87fe0ff4753810f1d9d18fe41a885c8c27075c45f45fd8ed643fa2fdc58b0b1225f22f4c8130a9e330205fc3ff0802168405f45e58a9e150c47a45dd8ef23d246f4866d23ce0f040128ee521823dac04f83d105a6140c0b2891102120dda2dcc5c30baa37443764523819a048a27dc3c11bd219ac27d451783d60ad46c844fb8cda4302275c0cf0959139606790cc89931dbc0f944a787821bb224cc0cf039d10f62e185d51ba23b9437644278782073a1f8c36909d50e5606690cc8647024c24043119b42362c10c8c4c860f0e9c6a143018e6a3d1a17ec2cf06d20f4419942f992da134c4ba42f589be234a171c62b219d0b7e67785a882130ffc1fe810885a310041fe8f228463074448541f783ee25e432c894483ef194c32a893e83e305942b741ed87a63f220a4c3ff029207b421e8455089e3b3a0b2c16503e205240f641f182ca113c22a843d0872172c2e183ff0c723b3a0f6c3ff07fa07b4755845b1d4d07b622484431d6d059621c85cb0b860ffc0b281ed0c723b620f6c3ff02ca0ff475484511d99059621c85cb0b8618e40b241a1876206a20b2c3fd02ca3ad421f8ee682cb111421d8ec0829310e409dc5cb23bd04ae2cf8586822f00f40f641078b86172c1ff83fd020d044e2cc9024822310e42e585c30c65043e22c912e8213024c23f41078c6a11f206fc5ab1e8d037645f84d5122d02fe34c84c081431cdc2cd8f4680bf00fc872405d8646416202dc5bd0b8e19f2027c06b0a5d00ee02a805a80730ecc4e44037875a19542c58742801b0034049856e801b013c0498185023600fc07a803b006e00e40d881b90ab2045c44c80a1017e01746b4800d1a450176113805c80730614035803f00be418c0d7810f007202fe72882271d9d00e608480390892089c083403980c60fdc0ee8d231cb633cc7738039025610f428a81651d6e1efc3e0903f1f121e3c3e68eed05c602843448ef11dde13ec84c405f822206fa01bc03b012600fc02f9039035e2334087803680bf00ec0278093030a046c01f80f501ba017c0dc8559022e226405080bf01be00346a782231ab1037e68b82231a3d003603183f703ba00e40958793001a40c4437813b05be037c67640bf9caa088c745405f81ba00ec0278093030a046c0df9063021e017c76c80bf089e40fc755405f888633d46938d6f1e02017c09585190c1a059481e8426817f14e403581e3007e3b7c76c8d631caa3b8435e82570a2e28fc55180bf1afe1b4c278909881bb00ec0278093088a114422d80dd022606fc831810f044e394a087c10f2081044e2ac84ff113203861138e4881bb00ec027809300d6078c08d803f01c2044c0dc8559022e030420d889908a2111406e411780d6078c01584f116ea42641ca839b05aa0a7410241138a1e106c0608f550a15038622d84450b7a444c07081bf20c6043c76d87131db9043e8c0889881c311140dc85591132089c1158e3881bb3abc3908e828077013c049806b03c6046c01f803b01c2052408b81130bf6043c287403b8076013c049803f0012037481c81af0223233474740dd8126052403581e3007e044c2fd850f0372156444c80dd087e3a143908eba81bb3a243908ed28077013c049818500d6078c08d803f01ea04440048d2319e6052475b803b034206c40dc81131ad23a442de85fb0256444c1048ef1061e09f417080dd0f6d068675b8bfb1dce143c21e85fb1d9e18941884111809e024c08d80e10222045c0a4c53101a20a3a08bc03f012640e40358003009e046c28785fb0622187c312818a8223013c03581e3007e044c2fe85fb0a1e06e4088411383ea) (q (ReplayFast.packedGroup 6 0x40ba051c03f0135003600b8003044e00242498ac504b62d3c11982b704362cbc4df8b7900d600fc006809a80e3000c1184061802e002c001873b073e1ce41c9806103c618645ed85d90c7641ac81985db0bde1b3413a80a31f3e077c2b78071087a0ffc0018b7f044a2cda21ec0170b0a12ac39c873b03c617642ed8bdb087a2ff46008c030db62ffc001800903ba0fd4320860710c621ac4338b57044a40d459d443d88a6113c21e8c091f622d0221ec071000616142bf849307fe2cbc12b8ddd023226ba1ffc5830a5e14320efc00317622dec5dc8bb7175a2eec5de81dd007a190424983f50c0e0ffa051c00b0c761b348e640618016028c7ed86170b0610f490684670c2e000c1cf8393212641ac819863904ea176c0ef84a717162de45c48b8f16e62dfc5c682810c16190403083f50b75129e2c284ab073a0e6419e8737041e2e6c5d38ba1172e095c2498ad30de62af20efc00317262ec45db8b7b17722ef45d68bbb03be182c3208493007a0fd41ffc6db1f361e5218bcb9317622edc0218bac845b000c5c98b7b04262cca051c00b0c76018e36691c08017130460d800b045a000c5c88583177e083c5d4861921b5002e2608c1b094e0ffc0018b910afe160c2f788410016028c30c8ba904262d247c881b920ed002e00b84a717ee130460d83ff0bde2104616860d045a2dc40018b910e761ce42bf8583182214cc28984f700c625bc41385d9205218645d4821300ca2d2402287af16ee0c5c00544f79822129c5fb84431809018e69b84251752018c4368b7689d711342b744c1894e2fdc60284bf888a15ba253c0031722129c60d8227177d129e11685830c2e40cc28685830146142a21fd04521b510f684990330a0d0ffe5ea800307fe2e42201c5bd0e1108b60018b91045a2f541ffc223177d08b600b800317221cec39c83ff169208b41098c1b1752078c30c85d90bde2f9c602840188a615ba1ffc5850afe3edc29743fd8e6e033c75084890b420fc627e8f7e86471cd439b878084c307ac13040cb802e03040654301802e031c65642f9802e17dc42f42d1802640aa00bcdd1002e170c2ea8f1b094e0b42089c7811ee9005e0898921002e1ab214ac2b3079e333a146c3691dd107fe2c98d8283f333a48a68e7c83ef0f4c31e40179bbe005a083c0cd04e5005e00b810683eb0b7c67e40179a5a005a0b2c76f0e9d04ee8878213045a38b2083c113020d03ce43e80bf817e088c113820f1c3502fe05f8211229500d62c580259026150c660401f81da0a6a00bc01f0f26044c49086a51baa005a00fc0170ade10040ff83b302ca044c49080350b96007c01281cb0d2e1a9407981b71fd100a61d985de802f044c4908029002e07d409d829483eb0c0417c40178052172c2e186390ba2170c00b82950cf9005e00b8029006a0ffc1fe8ed11dee3ae4776843f052a410c72e401783f200a401a864f03ee0a340fa80170c5a249a146c7790da107de0fc829503ed07e6014813a802f0a5401a8eef002e396a0fac93d12da195c4ba401783ee193c2e180170d62251412b800921f207e205dc6570de900a6012802907664372026c28d00b900a619180170b8607d4004803507fe00a400f8025031603b47b180bb206a0132191c113124200d41ff84010982446c0c585a1064603b4480893312360fc42ee915b23550fc648b84d3124d0c8e00b802501b23d8a14ac0350ba2170c36b86d30ef21a02118cb89044e304a0f8c39f03e10526222845f18fd044e01a811281430024026cc5523b100d601a804d124232bc050890a82133d6c6e740a1809a248405089330212013449082951e8e052439e80350d0a17442e183c9046222fc69681ff0b6623f4340891723561b3432c889b0b72304c60e8f290e261d5a084c10911d10a5602685991241052602689211f5e00d449683c10eee32dc0e54109809a334c49040dd9af6364410c8c46817f380c10a8e3e809b0a5402680dd02921a1419180bf11e204220a4c2d1029e10f2084c59307fa100c46988cb0b120f243ad81d5116622dc41b85a90a7e059478a88ce81bb377c352804d809a0424356404d852a13ac2fd8109017e0c8c2c980350d0a0ffc014801f07fa100c0268149116620dc2d480dd0a7e12fc29a847d02f21b34179404d806a0a5427580bf0646164c2e183d300721b34365804d0bf60ffc1fe87b70b520fc406e44eb821200d42ee86ac82130a540848f1d0bf5042601a869d017e0c8c2c98685029222cc41b85a901ba14fc0844149a3b61d6a06ec5a9029215ba05fc0dd0646164c14a80350d0a1a7448083cf0eb622b444e80bf0d5a177469691aa817f1a141918593006a13ac34e8901079e1d6c457879901ba13342b7801f0052005c01280bb0b4e02fc2e583ff0baa0ff404981090abe1204384891b0c4e1b34378872d1d02085c71a44eb852a245a25fc53f0212179206ec29501b90fc629f847c864700d405f893285eb0ebc1f842f387a23dc216ccda51bee086c6c742d187fa100c0a7850c8223321c0888c90852b10041fe84ab006a19bc32782d1017e24cc4968295115a22742c58743075a23f214ac593006a1a143ad83cf0d3a2402088c43f194900d60888034809b0ef406681c704ee01343c742939e92140c77241118e6e1f6206fc2ad0d8900d649385cb0ba21aa41ff84010222) (ReplayFast.packedGroup 6 0x8e3bb80228c3b241c45d81d712390a661ed829881f746b483580fa8aff0dbc2bf46138ac616ba2c1c4cf0add15fe0f381e121cd12a62a586f70e550a6634d829884ab1db47a4422d845a187446082bd11b508b64648967057e24e2030c06107aa24bc2eb806107aa0f442e6870b045a0f4c12a86f303c638540fe88fe845b08b4030425783c607846d28fe11c8d08b61e8890483f31b246cf41df8d0a07e4141828119c901862be8735125215f403085c50bae1cd437681df07260fbc39b82570dca25642be80610b8a175c39a86ed03be0e4c1f78737045a1dfc12b86e50afe162c1d6800b0b0a160c0f084a90c26198c5c444a9a35e12a47d546138dca002c2c286130cc7196486889508c27078c5db820f174112a60f181e50c9e46bc365874309520a6444d850712923ca42ab911712a5095e39a85d303c22e345dd8257183a096c1138c168aff17142eb87350dda07844ab864d03d62e32116c57d001615fc34141df83c201842e285d70afa1cd43768613171a2eec0f1820f174901862be839307d2198c1b4857d00c21cdc49740618bae1cdc2e6870b0b8a18d40f181e103be01845d4820f1721018639a85d30b8a078c0f281e10d9a018414c822d17162de45c782810de6252a116c1e3041e2e9c5d086f304ae24da0efc5cd0b8a18e439a85d303c607845bd822d177e41d4239806103bd198e2be80fb83c607840088bb516f608545c9401183c6078407d8011170d19060f081e301e617342e28634881f174c2e281e303c203cc030840e86230c443208e13042631b216cc1e303c20b62330c0930c71197e62f82131c05197670482151cb5196e0f281e707620e82326c9570dca2602325c8df0dca2312320c225041e316a319c8a3114e1f8c4089177070a0f8a316c5d30b8a3c841de86792359187615d82c712850cd60f181e70669008e00a8023198619ac06c4613926a1b944a3460b87a215f61d98f50873f19741cf87670afa3da41c8864c873f0e347b4429d87ae090414e83bd07420b5416b82f90186034c01543998d361da20f8c003073e07c413986cb0731181e2ce8429203517ee1d191e28beb0a8c7e145e58d4e3fca01dc03b0ec9177638086fb005d1766214853485f3090417c45d58482129417cc2971e9e0be413940ef8482030c0778a928ba3166c3ba83d50ec9172e2cf87628b87166c3b2803b0ecd09be3728359221909a6134826f0741022e048808b005516ee80c90268b7311142708fd7136d14be0528047002d14ae375915f21f100ee30d8f690c8600ea27ec2410c7a0e3413a44f78c8618740174017802e192a260c01718ad12be00b91a2828b005c0a244a7802e1a7a233c01722c510f600b868e87ff005c89c43f3802e21da1cec017217d0e6600b8cd0866f005c3304323802e1a420a9c01702a50c5e00b865e8487005c7bb422b802e35fa111c0170cc5087e00b824280e3005c67c403b802e0fca017c0170bb100ae00b802a801b00cc220803a80170034017821f001600bc313800d2245002e005800d044600bc2b78627045601c4022806b07260e641f487110ac6026a115c39d073218948e48fa283b7076c19b8204844700bc006800304462e141158bc8844700bc006800304461c945be4223805e003411182271755088e392802e843f000c10f822316f9087e001822b043e2de218ad14f0a6d088e11582151729018e0318223156e194c55c42238cb2195457e406395fe2aec32b8b06805f0034017806300062eac5bd82291665018e0018063166a088c5974063800608941178b7c805f00bc005800d07320e4c1f483230e6a1cdc3c180631b021c5a12dc5eb00c1086e54e83ad1479077e18b8bae826b186488940618d9e19ea017c00d00062e1c5e58223176900362b78061001a2ed40068061005e2ec422d8bb2805f2ec40178451175a483427f8fd280e347fc5e7402f976a2ec42228bae801b018400587390afe0e6439a8583001a01c4022802f0bea15bc09a806b009e026c0dc85af0a161bb47ab8710826b000c2c2857f0b0600440048b8708b611145c281df216d00461138010805f01c42c2857f1f6e00340388045005e16141cc839d0b061ebc297809b013204d40dc821b095e032c08d8f8f04ab23fc15088f88437160c86941dfa41a13fc5c78713171901c6030800303be089c03841df970e08cc59740fb8436000c1138b78805f000c1cf839304e640fc0f8400d80c2000c07d8b87001a00bc038c225167d00be1cf8393000609cc5c380710023083c5cf400d80c203ec5ee8bfb00062e1c006800b0b0a1cd439b856f08a6113c59f8c07037200bc07191cd0022046c5ad84ad04aa125451e40e38d9622a2017c39f07321ec414e8f8f0d9600bc07140fb8006077c81740e380060e7c2c283930e6a12b47fe402f81f60e7c2bf8399073a160c01f802f01c62f8c14b86251132418c40e9069062a14da071c017007e0e742c1811b014a038c04b402f8e6a1cdc01788a881f701b407d41dfa0f2077a118c45f0add077e001822716fd01c600b803f073a160c0f1804f00d633dc3d781351afd00be39d857f0e6a1cdc354802f0c3a406c06880671ffd00360308003001a2dfc1138bdc801b0184038858509560034001839f072609d40308b8717f6095c2498a3c801b16142558003073e0e4c13a800d08a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e406e8015056a11cc23d85390f81008e0f181e101e608542e685c50bae18d43668011053245b41eb870a8023078c0f080f3042a17342e286350d9e001c0f28011002a0d8c1ae836711d6008c477401180220d241268060802b001c00a801d01ba025407a81e303c203cc2e685c50c7211e421c82150c6a1b343678d911c8238ec72180b91c6d008e7928060800f05541b1800703c6078418880f30b9a171433080dc800f05543ec81e303c20c440798015003a175c0ef80230afe45fc0f380dd1b22380c3da868b013211ec1088e37087238f4308860f102a3eec0038d4d0356143a0f3c36302a9077e79b8f1d02aa1f640f181e1062203cc2eb88c522fe0d543258e4482ab078c0f0831101e608542e985c5058205540f38061059246b406881df0d9e19e20f3c3e502aa078418881e721cd055616081e303c20c4407982150ba617342e2838d072615f430e83b7077624e412d86390126103c0aa87b08c3b0e341c9857d07cb253c16081e303c20c4407985cd0b8a18e4049835d01b90b060f181e1062203cc2eb861d1192008c4b483e5077a0ee449c82c10c590f96188801503ce0f943de81e303c20c44079861d1192008c4b483e512720b042eb862d929e45fc0f587bf1b410f960f181e1062203cc1f291ac8c3b078c0f0831101e6085403083b10c5a1b3c8d643e5842a17342e2907a82ab05542b285ae86931f641a4894c86233cdc188434985420042188c0fb06920c4207dc2150b9a01841d880fb07c90c46188890687cb08541f2857c8623053c18845afa1a21604284431183c2078c30e8d0d014217342e286390bae3b9437683110aca408c3ea857b0b4e16bc326461d8ff606e41ef821506e618746a287888c3b06bc0d983df067e085438487370ee20a641ec861d125223fc1d387631f863cec75087668e130f7c10a85cd03c6175c0f3878303960e3419e855d0e111fee0d98ee48fb30ad400847d583c6078470547cd844a31721a7c219189d08561a78061049a004410a434f842a0d2600882b5120d095e1a4825712b508460f181e11b2a381c1088e3884af0d3c477421583c6078489f8257042a385c6d285cd0b8a0074013863920ea10e423d84731c9e39b472b860f00ca184440a8fbb000e109482e8d550a223a040d790a68f8325ac47786eb12c11efe372894e859307940f082c900c11ef60a691688f6f07ac17647b192d219644ae428b847e0a2a3d6c0cf20ad1e4e1ae901c8ecf1d9c4944221875a373c32c8c22827704ec8878d8f044237da3b3c9131b9e23e21a4c34906c223b23b1c3bd1ea1198e34c90fa8aff15fc30e8cd30cc515fe1d7857e8d1f228445387f5102237821c1c359074e3cf47da83831701197e1ac830681bb078c0f080dd0d1e197a375c6f11b8e152c510407980f21baa05cc49301721abc6e2474f8b7a106a39fc59905ed1c6e27782f68dfb196459246f98b161b947e088128b5b0d7c37288790d3d12ce1e0875082ff166c31c86350ac21dc42d6400f8026003c0bf425184a212ca2eac3d704820a5c1008735077e17548c7822a8bab0efc39a83d704823e4c2ea446787ae119a316c1df0c5909a6001826888a3164c6df410f88a2043a2f1c44f0bc51bd61a286f88dd7000c422439f8ed60e7a1ccc3db07310a361e8828c8da317b480946c98be2461a362c00316f50c761a3831c863f0f5c18f428987960a22233d16d08cd1ab61ed913089830ee426046a58796337a34fc3a90e7d1a4615e91188d030d4c4c8466d8bd62b22177c00305dd0ffe1ec83fe8cd70f447b546418b3e00ee1da83d50075059627685570bb100ee3b7803b02c9182e3b5866a8b87090459345bb8eda170a008c8f90022077e30581de8023004447c8641077a005401385bb03ca078413980cd1ef2198e80788ba8b7723fc4e483d303e216ea320c62d11f1182e1df866285b30344881401191f2004416c82a90556232216cc1e503c2041a0efc1e503ce190434b4011876246b416c81df0d9e078c0f281e703c2004434883a083bf07840f283b1235a09cc16c866d0cde182c1f783d1120a078c0f081fd042a363c364822503be046c62e460b8d3e09f40f1860b0556237c47188d1118e163434086fd03be1b2410a46818efa235c67e88ad113a374440988c48c17182c1e883ef0d9e004216cc3b10d020b6435282ad11b51a96159892283bf077c67f827f1c651a7e0f281e70e6e0f541d046978e6a467232dc3db0741041e1de810685b3174c2e281e503c209cc83e91ac842b078c16c865b1c2e085473a465b841e089c7164641871a1a0432d85d30b8a190466d91b10cfa44f478d837a8d1f078c0f080dd041e089462946818b9a17140f181e10d0218d4347869187ca03ca347c7350af91a061da873503ca079c1d08923183e0f5449783d507a2174c2e686a90b8a078c2eb81e10e1618d434086f31c0238d410a8f108d03252c3438d8c8cb722ec011c65b004603d430e467b8de643aa331c66d23590a660f181e50531196e011891d076a074c78d88e48b770f4c32d42c185820adc49c4597885216ea011c0231e3a0f7c807455b8ab63eba011c3c11e36008c3bd900e845b0bfc1ba40239e92008c6ec8b1e80470f0407a8f61004608b41e08f1b11de17342eb82930b2e34fc4b0870912d6152c3788e6a845b03d41168f79201d) (ReplayFast.packedGroup 6 0xe06343865309ae0acc44486c307020df479944ef89de2a0465784ef0a12142e58f887300161664244830d1f5d142627785990d0613bc4d18f6301622a8c54b85990ca6135c2c68509163e011c1d9800b0a1637441868a63090e21d4409450b951a2a8c3148551134601fc54b8dd11fee298c05c83ab1e8a040c04e8c308a13268c40b8f6301622a9c5518a9714a616348ca416982d213c405c405f80be03647fd908489fb153c27bc35f0df113be55089a305f3074c4f242699e9e09cc17c82d704d112c63798a72894f1b9432f4323812a0c8a251cf5b19f905fe30a817e81af19dc7a5848901ae43bc28284b0893f1df401c449b874e0ac4444446587b21c141f6443d995222b21cfc68d073d0fce382839887db16841f641cf839e0fca1ffc4ed0c0e122428481e71f550fee30a83f987f218d206ac0c501aa00421fcc5ed0bd612ca1e1c4330a69073e1e1892b1e3a073c2a788e687ef02c478f43b78eb21d6c3778685076d073e1f981cf07870f0c1fb84a711cd0fde1fb8ea107fd0fde0a788e687870f0c24f43f589da0fda1e1c1d3117a37542c583f507f23d8c05880cd0785073e21e81cf07e6126c4958f610162164c39983f507f2239c0e988bd1baa24542c483fb0ef22494269846487f73d840588ee507ea0fec1fc8f491bd214143278be50945126e21e83f309362422260c8011ebe1276247802a89370754473443d9e3a24aa217d08109121ce400590d1005e155c208842e839f073c1f943e5884e457c25943bb8e0a126c7f8415b82b614ac21341cf839e0eec49583e5087a0844498443d921207541e0843c893712d429e43f78aae142a1f2c1cf12310eee48c893107e60eec2cf8737117a0fdc276858707ca24948408699091e3d7c01583ff8b1634b40e480b109dd0f96484873707ca420448a43f7917a375448a83ff21da2494329849b1a5a23ea1ddc3f3077624246ef81d311cd0fb63b287690d321e221f2c4d307c90eee1fb81d7123d0e1e6e782a307d9073e1c384c109ee3c74495814f1bbe073c45e859109fa0fd41fc81d712be13542d4879110b224ec41983bd1cf212720e7cddf029e24ac27e83f711b225dc1fb8963039e0eec32c8f7912810eee1fa83f90776432a0e7c3f7016202cc0e783bd128113de260838707ee3c7479884f709fa25ec2c4898289fb0fdc2c5858d12ed128e2bc8831094505be0b5816f035513de49580b1019a13be1fa83f9078723ec1e1891489830e1c7a18387094f377c1f988bd03ae24221c3c8e707e60e1c24fc1d512110e1e2c883f507f2127c6ea89150b123d8c058838712620ffc232c4650b51127e0e988bc88cb18fc24e44638b4200ea22cc02b03910ffe1fb891f09a643b449243f387ee247a1c3c4a7070e0fca1fbc3ff12120fdc40b893087ef360443983f508c613044b88ddf1ba223cc22c895506be13bc4bf86e507ea0fdc041862f08ca127c39744ef9ec61dec5278293207e3b0a260c463098221cc6ef8dd109de15bc2a383fb07ee1bc428d884311ce240c445835f189113be7b1887307ea24ac3bd8a4f052640fc2578ec2881f0a4c20744c19b02165448c440f8b32103a257c5470add129e39983fb07ee0fe42ca86f1105d127e403889289370fd41fc858d0936373a231c3ff1211103e3bd85b087ff334c220840f07fe23dc1e48d8108c623ca1ffc40f12623604220855107fd121675080cf1eb9103e242840f12291216242853f1f5d1216253873d088212143148f21093d129e77c892a893f23ec4958dd112061a7c1ac88aa890b2084492440f881e3eba231c54707e511662a3855111e5103e207845912610c1e37282a3078e0c1a207c821081e249222cc5550a7e0ffe1ff8918812f01b404b444d8c9e1b8c259444190e615ba1f2c3f507f20f92207c87307ea0fe448784cf081e0f94495440f881e22f41638873121e0f0426783f507ee18a42208463100e18a444388930d8e193c25986e306c61cba220c551087b3c6c473440f878221cc48784cf07ea34b40e688fb0162195c15e849f0d8e20b444343e5874e16341f243ff87920fca1bfc37f0d010fce1fd83f70de2371c2ca884687cb194c24d89f48787373c32c83bb914620d425141e1878207821dbc4292152446a1cec0c501aa01b40084349812606f219bc3af1fbd0cd62d09108864709041c782d504ea3d3c0248010862f0c5c76484411dc50c5e22c844d1d650c46015850c860310442b2814f1e2a16bc85784f109de00bc062808b0c621212164c3bd019a3d3a160c34d06a60d1c502429d80e6224214cd0810fa1096e1d291e884af162c5b08cfc84870f048de422b98de087470b400f801e1eba111c0110186073210ac11b224d001e00385d48077001c01d4211800e19020f3c0070a5d022e003808a83cb001c27b41e3800e17720f0c0070b75077e003829c8357001c18040cb800e032a00bc007002d05e600384c082ab001c2574145800e05120a9c007094d03ee003843c81bb001c1ff40b9800e0fca04cc00707390256003833680e3001c1914061800e054a017c007062d00ae0038242804f001c1154023800e088a00ec00700e10056003802e802300ac003c011000e03ec6e8837a8023008c0f181e101e6189c00382150b9a171400e80270c6a18e400886cf0d9a0a6419a916d09fa0f0c1e9825702f2)) (q (ReplayFast.packedGroup 6 0x2642db46e183c61b0e53f84d315091aee32990ca87cb00ac1f246a387821a7e7b090dd0c8302a434441558d2a055400e86cb096516de246873503161304218864087bb0a8c4fd42858f0e37a47a485f30b6d083632b83dc83c708340ea91a513c627640f189eb063227b414285931b9e0e1c3c8889b0e3a45e218cc9eb0b4611944ee834d070e0a1669689d683c727647728cdb13ae078c4f685930e6a0f1c18c88b5102217d41ac815b13b5078e4ec828513ba336c4eb82a3047e0e947b080b113c6078c1a6876b0bea27a4405865722e917d61d285f48d37275c4ed869386b20e1e1d38386828b039c0a2468d8246049c075809a8a4f0eb41538888841b168c10691a50a4e11947b689df14fe2a1c2a787910d1734b451c4527841a469439a8f611dca02f41428f6d0a4e293453f8a890b120f3c2b9c5a910ae3ca418c45278a7e13b4015817707850c663ad868509810a1666d8f6107821cd42ce83d90e0a3fc420681ab086605dc82d420d841a2a242d191a50ae6277c58a8a6d149a2a1c1e583530a9e1cc429387890d3237441ba8a5d0c623a4c5e286e5059a0eac44d8ceb032e1ff40c382850631149e53f8a870a4e2a143298d2d0cfe435475145278d3206047758f5f1d32149c1ba818b01ce05e22b9c20d234a277c7b08cdb149a29fc54480b1017a28e42a7858903c61dac5428657054e1a2c2d48573094220e441987e7110237bc36183a90d0a29747af81788d17216442e88330f36128436186c7090e1a1488d8a7c83c7336c6f48f490be6078c2dbc48d0cf9078e0c086fb03c50f7615386c2841b4694106858914fd08363a985a3041a1e0c38885cd142207d429f854d142a13b481383dd07823d84772815b091a16dc1d08d2d081508362ce85cd140228440fa853f0a9a28540b284ed041a07f471445cd94da0b5e2a781f58b2607d204bc097007e17320f2d00703c908ae12082d6842f085c7238e1f043231f210bc22b045e085a29dc65d0011083629d820c891b1cec24645cb8852167487b90190b9508ce11982191c59199636b86d5031617ac21484310c7117660b685d88cbb477432e432387a214aa177c3b10cca09d216bc20105ae0e820efc1ed0402077a16bc2d704060c8a139c2ef04e51a2639a880082571cdc09546818b3e3fc233bc48308fe17bc3e446759fee034a332c39707dd17562ea90d0867716f419d46499ff2081c77686b51ded081e35886bb1ddd081629d8da71a6a08141038dda8b9719243544217842e317213cc2790bee09ca2c2c5852236002a0f1c39f03c6005434985ca8bb3157c2ec46618fd21d1232fc59f1e2d196e2d1909a87e7167c1f9464d896a08e2325c7370482196a320c01d07c918fe1de81ca8c5b01a424143bb82ee167c1dd42c1858218b2318ca5d10262a1a160c2c10c6105d60bb8175002118c61b28359140518b61608a1106be2bc230ec54f1309183e0698f1e8bd317a47b743f59f0e40441fa45e99a7208ea2eec2cf0679175633a86650029174e38386ff1fc90c5e7b2810f0d123a9a088c31702211736020842687ef062429e43b78b12162c0ad8a9c82db05c40b640d38186034a144c557076d09de379828883e30f547ac40f1910602e40f6405d83e23de479089a104ee469465c83d304820ef402e89a709a603c41fb82239ba2266202ec1f11ef23c844d0858904ee469465c8241077a17346f88dd123a226ac4d489990baa174c266856f08521a748e0805d03ed07c613b8f79234a32e419f8cdd07a6090479083bd03a6278c0f885d713d603c639a8ee51f1a1a5c09890a10446220c07881ec8baf16242d1873d0efe1cdc1d082cb1ba22c7c4ed813710c107c679081d313c6162465c833f19ba0f4c12083bd1be227ac6e88ff721762c7c4ed81f1026e1b941d082cb19d5174e4cc825713351736120859f07b61a6c1cc8ff10e023ea20b6c16d002109de6e885d30b9a265c79089a104ee26642eb85dd09a6269a2eecf21134216242ee8ce123a226ac4d3898503fe153c16f45dd9e4226841fbc5891352269c2ea88130ca615cc451883507ee12822ebc5d304ee06844d591d11be2266479089a10b12175c266856f079e26a42ab88131eb60eda2ebc5d304ee06848e88df10b9a266479089a10b1217564d485e9130904fe0b6813f037d174e6e881d304ee3c842d185cd13b2278c26a85d313d637c46708ff513da0acc34381ff230622c22e9cf2103a6278c2c489db077a168c40988a3106a13b47fb90bb1e3e088c05885d313da1cdc0d0859f1fea161c24385088ba7162440988a5106e226c79484d50b260f3c12b85a90eb2277429f84330dde05dc29c45cd9bbe09da045c55f0022022c7894277877a3c6c8d2424584e609dc2f58244881f1f346c742f98b76377c27785bb081e1de44d182f91eea2a82207c4ef0b76268c2e6840f05f20a422e6c77b05f22a8214fc29f211212ca2ddc4ef13462a040e885ba885710ac35145c586ca0d6450545bb9e3a2792069c0d300210cb619686e10e1d15e62e08daa89df15e427785631f5e15e62bc8aa11502075c4d145b1a02e21a22d7c0d51ec515fe37783ec8afb1dcc78b44b189622a9a2bccddf09dd14be3298655159913be55289e513460744277452b8e723e4a28dc3c9154d073e0e787948a1b374453144ef89de2792284c6532255) (ReplayFast.packedGroup 6 0x9041398106894703b487b440d87663d8c7fb81aa8647133416f4273819a09ca18cc3d30f1e0ba66e88376853f0ecc7b18ff703560804074869d05350a2e076869d1621086e32b81e385723622071c0ed0d3a43da06fc59f0af902ae076869d0cc902662698790807700ec06d81e301320844876803b14a22a6c54e8d2d147a086c32a803711461f8c6cb403b83c6026401d821100ba0bcc05589d713d608fc1d6865921da0504153803711461f8c56382628157074c4ca861d13520eb432c90ed01be269a01dc09903c600ec055821114b102ae8768a5709a613b46e88d2d1ec604ac5248a330162121c071403b8132167c0f1803b015616240f1809921da27ac4f486531ba234b47b189db13ae02c4372823f054e4552144c6c70add038e3728dea815702640f184631ba2078c04c80ab0eca43b45578a691a5a0f9452283a901bf2b1c26983a10fca37ba055c1e3013202ac6e890ed0b12038c26986530a9e34b406f8dcf04db2294106cac70741037e51b80df1469038e53b8a6701bf0d4c16686e51bea33aa055c68107660f5439b8d2d081a13b47b1812b053e06aa04cc09901be02ac52840df81322a7a055c0990156036e4d081d313c502ee73986e51e822282055c09901562a6c0ff88ad116222743f680bb19b628f414580db01be0c642ea40bb95362a7401b8d2d147902ae04c81e301561de46f88ee51ed63d2404f8a3d026e0f44371833f05a629c453082cd07520ba42e587f08157078c04c83cf0b2646e454e83b31ba23d8c7fb8a6103563d7c409868504d9026604c8a5b01320bcc071809914ae02ac66d8a330cae3d8405884d30b26162433d85a910b220cc25084870d1102ae04c80e314ae134c2c98a591a5a28cc33d8790813302644f685930132038c055805d13ae02ec0a0c5a31fea269a055c0ab1ec202f4772873501c6162410684a30281083629f854d0ade00ac075859682833b9439a83228133038c0a081d31356078c14480e31562336c52386571ec202c4269870f0742221c106868501310e862c48837105a37ca144cab1156634b45238745047e0a9c45187e3158e21a20a0c59303a6038c0a0805d134e02ec4ca41418512164c2c48cdb0742134c0ff8687116222cc3cd8837041a05042d443a185123b9439a80e30b120e84251c4cd0ade02642ab88010972165a1d0c71b06470f3c2c985728513074c07180ab00ba269c4d48289132902ae2c985890156134c0ff8687116222cc3cd8837041a0c862d482cb9a5a0502055c0e3155e0f3c2c9873303c60ecc2d1877f0e3634b433f8a430e7608fc32c83ad0f22226c6128c27099a3ca40cb856f19fa1d6c1658a770d0a0f4405583a081bf07fc458879b0d0e037a05dc4d301750a2626986870a4d038e0f1828901c63b9409b87791e921b8c6f88a3314b63dc404f83d1067e0b4c5258a4907520b341748d2b0fe1038e14480e305e727640e9899681c7078c1448a5914b634b45198dcf11363ca467e8a4b07a2038c7b8428983c60a243bc82f309f619047b042f382aa0a2614489ed05120bcc3a5832285e70c8417981e286430a243a581e30642038c4f68323864627aa205cdd1141d0c8e4eb86ff13b90c86144874b13d6275c71789848157167421480ab21ed038e42983b31e1e13b47b18ff7163e123420581ab064605dc7af84330a6a038c36680fb0a0614042ff42898512074c3a583211356266c25191a886430a243a5858903c60c845598a7b06a60fde6e88b1f14d604dc69d43218b120c8453c876519fa1bcc1a981f5115e13343cc856f219e189c21483b31ec63fdc2ab81650c5a06aa190c3cf0b260fdc12bca3704ae374451a428983a61d2c0f18321135618748e889a9132a46a41e7828886430ecc4298f0f09820c84523874514d608fc32c83ad11460a840f5919e898329a43b28a45054207ac6cc8009099a155c2b74321879e164c1d983d107d2214c2c4832107ef373c44d8f290eb61a142c284c1163d0c862ce8593067e28d40a086e510261be444d88a10dde3ca43cc875b0e5e1a1431785850ade10a488d90f70156160419083f685131e4444d84cd1e520a223a5cd2d00b90b7e2c982df0ea90a26144856e820f0ecc066810719e247d2125cf7107a21d2a055c0ab1e32092a0e7c829039d1d962a789ea8ec707d451b47459566373c523473b955e373c521471b8a9e27a2387c54f13d91c262a6854f13c11b86329865713f90f9632986571489007639a8801091e12342188433003a0f9233dc54f13b119d626984d51325078e0f186e103aa278a2eaca9b09b22a2a292c4890ba90ffe2ab83fe8a131634284400f835e003a0f1c49103c5079629281e4840f1af410343bb877a19d214fc58107750126024829e85170a9c145433787a20cda319c7390e350856033821484e732e412083d3076209ca2e5c3cb0cf516de1d2863289530d4c25445a5878e294218cc5570b2d078e0f184cd0ade1b840ea81e30b4a16dc8d289d913d60c641e389ed0b961a143ad88ad113a39cc34dcdd113b5172e87b8f5f01ce05e4696869a8b6f078c26986e103aa16dc4f44597a1ee172c30d85968e0f0f1c1e48a5a8dc329fc0f186e1099a15ba370c1e30b4e1b844ef8a8709da155c6e8902714ba1bbc27b46ff8946373a370c6e10b6f46940aac3c1091a055404cc3c11ebe))) (q (q (ReplayFast.packedGroup 6 0x16242d4885d0f36086c519425789a60ecc51f885314c63c3c8f241f58b4604841d98a4304ae214c5338f0f03e9095e55185451486295c15083cf0de2371c1b388ad115e1f7c44e87990e761cac39a8f610dc602c4259864f04d6098419b8a6684230b5c53941c78de20b8a0a2c3a90de2371c41f835f219e0e1435a826282430f4466d826c81c71bc427b403b800e00ec5408b171512151400380e301da1a74291812502460a6c0c58a39017a01ac44c817908e229741bd901f06be07ac6d640e38a8a162407188ad1166227441b85a9099a15bc0908a391b9e2a1c7b08ee5017a03240154121877a033466d8523038e04840a286308077001c01d829f063107d60f580ed02b70014092403b82b616240fa870d003600ec53d81610dee0d4c6bb877907ee2aca01dc03b0ef2027c169824a807700ec53c86f51ba229a201dc03b115a22746e78d2d04ad00ee4d6803a83eb15142c883d11ed608440fa8ab28423214c2a285911a5a3d8c05881f5148a2964534823f222e0ea40f582a1087907d669688530b1205f42d4879110b222742c7417d881a1334064856e82b72a9c2a7815b14e612c467e8353115e1e6439586e302fa2a943bc8f4882fb153c27b850c82b72a9c52983cf23ae0f44429878f1ed6298c19f8aa51ce60eac372889b1142228c79487990fc61d6c39786850c4e1b4c3278d2d147e08fc150817c824303ac044812081c7445c52640c981d6165a01dd1171495001e00389e303aa00ec0038a7e80f33b947b080bd0af9012606480ed0d3a062c3dc8079053500ee00389e3000e036c01d83d30f1e0cfc0fa80071536041c51e8049153e118c54e803711421e643159101219d012601d80070b4607d40838a3d07a63dc454d87530efe3b9409b804901c6175407685cd024901267b087350076001c0fa8107147a2a6c1e9878f07660edc206815b14c20124074888302ee0c7c1cd89d107f60cf2071c5930a9e16a4071885910ba214c3f9879b14c22a5422681e283eb00ec003857301b505f60f5825e81c70b5c53840df86be0ea43db400781be469406f8211000e038c14289e913be00ec2d1817d1ec2336c05889d70cae0af425286a709460e844f088870d8d05f64f489df13d61e241d38cd90d0a1a844448427057a275a071c03b000e167c10880df13be197c1f983990ed6277437d870113d60f141a683a70592275c038cdcf114e204476540078422037c4ef8589007627b42c983c900e215cc4f484d319b6275c32b82bd19761a14251803b0b461c2400381f480e3277c4f683c90b2627ac03889d71b9e226c4538f29102247142b989e909a6096c38e879080e3277c2c98589049a01c44f484d30d76229441b832080e31624071824d059601c40fa40df842200ec14b80df04e601744c289d702fa45f44f5417d93d2195c15f80b309a60f4c01b83ad110a3d14452823d076605f41d087250bad0a5e01d821113da164c14b805d130a275c1d9858113d2132c34f89ea83eb07d44ee44cb842201744eb8657130a0afc26a8593016616243c88037075a1bf44428f450a7e226c796838508aa3ca4342875913c21bbc214902721b2132a2c0c58122f627aa2c0c4d50166162432c87911b9e228c34e883509421c24243911a852f16042ff803b052e056a2ffc2110b0217fc33f89eb13d2134c32985a30efe3bea2ffc03b0b464662071c4cd01c627822e6c0890819172e15c81eb1b39165e04481248afb00ac2e580e91e9212cc36585fe850b00ec26684d30b2e288a136c77f1ee10846142805d007617342cf81d3234a26542be8211139a18744d391a909a609b2316ca430cb22aba2e6c5cd050a050402e81d3132a134c8e8861d0f221a8c4d445cd850a017401d81d3234a45ec8e8861d132a26a41d98791099a267c34e90d921ed163e5228813146914b61eb8fde850b075414244a58b2e1c22213c3bd019a3d3c33c8279877a09040668278850b109c1398a6d0b1200ec2d1854f06a60a1454284d30b9a2a246c2909b0f2e1a9c2518a391ec21bbc2b78657016218a41d088930e590a1601d8273084e0a1453683530a9e162425285cd0b522a242c7839921fa37443778a870df22972252c03b099a038c53e428594da162442b88591e5220cc44e8cfd1512167c1428a8509a618b45438f6119b602c451c86570942121c076852c850b167c1cc865f0df61c043b582c9050a2a1a213c1d5084e09cc01d85a30a9e12942c08006894b16242d18581150a1e2426987c31eda16a2038c3d7077a09040668f4f04f214ac04a807121e9109e0ea84a485cb0b9421344a590b209cc25286ab113a00ec2d1862d000e2a1a316cdcf0d151296139803b0ae62a12142cdcf147109a60ac814701ca03a4008422b87ae0ef412080cd04d21292003c0ed2216001c1424003800608aa164c095059117fe1eb829b1efa080401545cb80561ba437380e9040201c414d45978d4e128a2c0c03b0ae703b434e81250246128c7af80a289830d6c80e432383c61d8a0adc3d30f1e056c1bb427384e60a5c18c803a852f00ec1e98f71020e214c260821107663c3c206820102ee03a414d82970d0a0e6c19e86ef07f60594384832309a614ea191c58915620c8c54844c1898200ea293c79b03c513062d1910b0efd09ce01d83d30f1e03b434e90f7024a0a6c0278b1e820f) (ReplayFast.packedGroup 6 0xe94098426d8fde0cf2135c3c11b69098624e830c8437024c874417f8de2289c88b410995322a0c554817f079204241618aab074e1634329821a84bb03ac00842598d0e092e1258d3084ab0f24752417f82fe2a0a116c565038505fe084817f045a2aa43298aaa845b2ab45548d8505862aac52a83a70b1a0f1c10dc3631a8105fe0bf8aa883eb021c008417f821215b433f8789058639ea084cf1d0047279c0118109195e278c4f48dc313d6194c6e8898509ae276c67191968213008c0848caf13cd044e3bd85b2821334b44f189e70046370c2cc86830ade19fc4f483e5099e18a451d40238046277a024c1091b8d008e01189e70092278c6838faf104227ac29f858d13da36046e885bb0de209bc4ed404993c6279c0118113198627ac2c683a702fe27b41e481f513b209046c089e51b8e22b444e87431026193c4ed825900923c920fac17f13da0f2466189eb074e36044f28dc7116a20441b182a907c5044e011811313cd060632c81811b9d044e0898faf13b21a74076829b024a062c312847100d6360421b41819e4e228a089c1f51f5e14fc6e8858d1042044c10d89f104de36040c0421b90aa0e1a0fac8210226341c4fe840b05460e941ac8f350435044e68389ff14620d8c1c3402393ce044c4ef89e31a5a098401189ed130a0b1c6e889db07460d6479a8d810b75008e4c282c710e615bc3148023226e27aa011c3bd0396008c3b6825513ba08b487841a189ae07d2098c26b1bdd044e4f189e913be097439e89e702621d4c08941318b1a1cf4370826d026227fc4f78faf0f2e14fc377826f034104c62cc858d0d760af4098426d84da27a44ef8687074e126c8a184cf0b2a15bc2ad89e484db09b44f4873d0dc209cc4f98a1f0b3604c46e742738e7a1b842cc858d0d7604c609888a284bb09744f14261a01a264a12ec9e913ce277c12e89d706c6195c15e83a50792098412d426d84da0f7450d426d85620a9c4f9426ba08e17d2130cf35101e27943cd855b051109764f68ef913d5095e363844082631e6c36386830add03c600d8d5481a732e412083d30d2e3d847c68ee502620bc407880d281ef1634329838101ee32d2125c8b10fda22bc3ff827683031bc44fb417f8ee21a640c086d50dae19a40bf42238356073210dcd81145508467c081ab03ff03a4353842c83eb0a542b58cb4834337444f8417ba17600ac687801082431bdc37c40219ba202e401081d501b6298453f846321da2a7454d8d2d1ec628f405880dd8caa00dc80b81f48173008454f80210172075453f40b98042001c05c8a97004205ea05cc12101ba02e40108a9b01b63d8466d80b1147a1bc415c83670c561bac867838506fa22343ef825d10a607ac53040b9804202e2090c02103aa048453f417d9eb600da090c02101ba001c06d8a97024205ee53886f51ba22982090ca9d1536168c0908a3d006e226c79481ff14a21dfc01c41458ef2092a06ec021153e03746e8800700422a5c0ea802114fe298437a8f6b07a229c206ec0dd00422a7a06ecdd1004202e4530802101b9038e2a280e281bb15140718a9c8173001c54b40a78542454a01dc2b5148500860ea81d31ba2051405380b91ec202c40038a810a8a28e452e8021150a1b0c32b83a10ff21f9410840219dca001c540854500421dac7a48de90be6037401d83750a063a7205cc007028a029c0108dd11502297454385450b4613dc37786f707da0f6453640a79ba200842318007004205ec2c8854521da02e4053817d034108362b781df819210320d0c5450b2216242d4879110ba2abc3cd821a814f16245228a35014e290a0bdca3f21da2a8c32b84d308c62a946e788a50a9e08320a2c1451a5a26720a2c021000e37440d08ce11a5a268c2c88545017316240a089991352029e2698cc1232d00ee1af8a5c804307540e9803b133a00ec01081d31355008601d81d30446001c17c85450172001c17c80211ec20ecc86e80a701621cd42a289a7132a134c32b83a11166224c3f289ad13360cdc0a2899880433d8401080191dca001c17c87791e92140c3bc854502f619ac6b88161133502e639a800705f237c47c68ee50766164c2c489a709a616a442b8f29135a07fc4cd899707a209040ef8f810171088e003822305f108ae42989988447074c4d4822303a6151437a899b07a21e3c0e3c33f0de21be201dc03b038e2a242c4800723ae08ac55884d3154e15142d4885710b2210c419889d04ae041c53d8a470e8a058432b8f610162128437b857684af475c2c4822b1562134c55385450b52216444e87df10ae1ff452d8a7b079634b43a28a471ec2195c11f82a701620dfc131422b8b46048455891d709a6162455385450b5221743cd821b148d078e293885c838f00ec00381c703c6164c2c48a8509a62a042a285a914da44a442b41e3838e00ec00385930b122a142698a810a8a16a442b885d1e521e6c0ff8a4d01da08ac51c865703c508461d482b906b607ac0fa825f01620e2417241e381da08ac0f18a3883eb0ae413041c78076071c2c98589000e07d426982110a8a16a442b885d1e521e6c0ff89ad1496041c51b865706450846003858903ea134c10841f594ee2a8c37a8dd114cd071e01d80070b4604841d985930b1207d426982570a8a16a442b885b1e521e640ff826b1fd20cfc0e3426b89a6)) (q (ReplayFast.packedGroup 6 0x443204cc14f039202c478d8391071a3c741008589006e37442d180990592150c1ac81690afe09ba0b4ca590bea202c3ef816905c902662c88a690302150c16780991e56299a100c02f152e3c740178dd1040216948dc8a61153a0fac52842019e3a00bc6e88200859300dc1ed8f1b07223cac78e865b006d08060a791b914c22a742a1812104de0f2c53886ef1e3607240a1816f0356080416442f78dde092e1ec83ec806f075c01b85bb005e0f1478e83cb079201244d44037805e374401b814f1e3a3c6c0e491b9071a0e4405882f707862a5c0c0824a87870f0c0c08f2b0e0e012452d43c394c22a7c378854304dd0bde5598aa514d217ec1518f2b14b1092e7958a5282d307ac5344037a3ae00bc2d18f1d0f0a19fc0b4803711363ca41258ab108a22a8a125c24b0a7e15941e1424b8caa3c142d38efa806f00dc1cc416987ba2a72072c59f01ca1cdc2ac823b1ede3e2c20c90110916092a040c2b706ba0202072c3c10c1500be7a1802f078e28e2017cdd101ca00bc7a18a5d133a3c74543858b085e0c04540856f0b22136c012402f83ae3d0c6e880e5091226641d2814b23220d54798842f0b760bdc2bd802f02d2423217bc2f71e6a0f12072c3f3150a3c7454380e507ee2932072c3f3150a3c745438f43133a137c2c58dd114ba059454080e500490fde79c833287e73d0c0eb89a71ba2266478e89a9006e228c3f18f310162378a0b5c5650381050e0b581428633156418c43038a820c0a1f8c2a30bf509561d1825487d70a8c253434189aa0092090c543024109561a0825482430d1c09043dd955e0f7432b8efa87bb2abc2698a9c879729fc0eb89a0878f075c4ca415182a202440e143c59512075c4d543c3860615ba1dbc4f105ed078e32b84d303c616a21ccc73b153505361b5814c8717012c69c431f8dee2772123c0070a860c7a072c59123ae04c42dd40af848e039424580c1015d0e0688a812485ff459c17f916e86ff111c76c4233a25a08cc8d08e7485b319d416c898e86fb11ec31d433d9f2e38a2131c48904c50bde39b85a105ed07d604681f4866f275c0e98994866708fc15385b1006d0c8e4f581d313510c864d581d313d90c2e058916084e7157c18540fb84e61eb439c85850cce03ea18fc02113c90c762728f37234909ce1dc8272863313b42ce8429012611fc20a85d9091e039c261430b8852024c303847f01d6039c18542f38b3a37e2167c2f3149106ee1d088b2829b0b3c1dc814d14de05bc0dd430b88260042181c58b006e136466042f39e6e292418189d905e637540104303a34a139401089d885e3122486840f381e61f3c62842eb8e82235425442e78a862c3a0b2d08100160ffc0b242df8a861bc416f402f8d2a122431980fb005e105c25542e5874a0a8c8a942e38a8616ea16cc4df09aa2892128c0d10cde094416c42d7819e048a169c6e50e56222c4468843113a1472129c2cd0752202c12987f305cd097e1d48c2104bd0b2e1d98f0e84a71cc4404880b032e2274129427784ee364431387cf0f8a314212ec77f03e5047e6be825d023d097e8b5825e85930e3c18542c7992a324c2248c88852b29040f58a6483b7076c19942678c36005212cc25905860aa4575425995c60ab458c424f8ce61ba4259417782ee140c1e1424b82da099a084ccdb021106ee18181ba8213374408441558d3a007a0a1c2d502860baa084cf1d021205140aa423787521fcc127838a82ab29040aa8375227609ac11b8a8282ab0424335815500f204220aac15515862bec57182a1143209ac1bd83ea82ab04242fe8155155908de28b8a6482ab042452a8a4114ca0a8c2fd81551541042655481091481047630a906a8213042411b829514be03b408e82c7061e18ea08ed01f0f9e047211bc109052a08dc1b783b5216a0fa211bc2950212092c1b68463059229540848463052a092c1b682a7046e2bdc12c8b04846f04241258463054e0cfc16581fd046e1a94556423783d61fac3eb862b046d0b2e084829504960db453a424b852a04241da8acb0bbe092c164cab515b20ab4165424b84962b7416481eb1b520b4a125c2a705c61a1c16b824b15ed0b8e58282d786ba07ac169c62b04ed0b2e55a8259157d08b6049822c85932b741a38ae0852b374414a428d86d20b3c89a86351fc618541464295821237545208109052a0ed47f48377052a09ac076918907f20b1e4e88a64852b0a545208a6514aa2a6455683a9054e08fc32b868703d6097c3ef88810d810afe18e8758852f03ac2064295899204260848a828513152c0bf42858aca1c0a13bce3f0fa63642139c2110931098e07380eb0022032c20c84ac826316840768130810b10e404242118b3a033c24483f082130f048d88109153104c6353909e82132aa4520813107be1e1c15e8657074a124408482731bd23d242f9867d0c86061489d8b0d07c6203c3cd86c710123ca45568a75151e09546988aa109462952098c3df0922042415e8657074a0614139913b0e6a0f0487183e31016203c3ef879b0d8e2a3c7728f61016204c41318a55047a0f6c108427394822aa432b827307be1e1c248810906ca0af439a83c11bd23d247728f610dc617cc09b80b10cfa04c46e9864714aa14b453242739552290432b83df092204247b08365016204c452a86a71f1a0f047fb84668263) (ReplayFast.packedGroup 6 0x1a6c06d8025000e095439e84ef0b160d044c2405d84be00940a0805d0172074c7908f630132265202ec25f0282374439e802513b209cc02e8f2104aa036c04a80f722860eac4c54095804a27b2017c20d234a0124790802f023e0594540402f949a03bc0128f6d00422a1451c817d1b05008604a8021028a05fc0e980f51ec23b941e080b1041a00bc8f3917b0ef237c40038f491bd2436417c85030c9e091c67d80db13b2445c08281ba828b00840a2817f841a074c4f54145828a008404a8ddf03a605fc1738dd113b609ac07a814109be47920bfc0d301ea017417c8f2101ea074c137814101b62764343858905bd0516010802f841a03d48d24021812a094401082d9028a008639980791dca080c6f891e722f61de46e8802f04d600840038f491312262c4c382f90dc6140c30283cf075208fc0bf8ded181e445c16e880484a30254128829305b3097c6ef8322852709440a2c9bd05b20512128c20300f2094414989a284a301e46ef83031e4237440a08f6101621bc43158999130a26541af8251219e0ea415c86eb111a0e14654430380422612101c079041a469204ac09501de074c0128ddf13d903be0128a88812b0094077809500f203be01289aa812b097c58d4003877a03bc34e824107ae14ac31e82030006025413a42f386be0a22167c42f05f10a4e0b2800681bb200417c40259ba20a4c16c80dd004a07544ed402581ba009452e429381ba009452e81d7133108b610889e4841b3de40174145841a287206ec0dd00f2009478e91a4800f001c02e802e81bb051406e84fd0dde00840c280250b4646948d8838d07d9051606e80250419037601280dd028a3c8402491a4828b3de406ec02f13d603740248131004a162c017814513ad037601791a5004b009406e81310091037606e802500ba0ec43cb86a703ee08b432540dd81ba0b3c017869a81bb00948be90ed0526061401081d302823d8c4d48f210162037419b42e7805e275a149c02521da0a4c017814113d636bc19b429384820ec439b85e50f2e1a9c0fb89b90d59009623180250042375414942e5891218cc215852485270a4c01282cf9ba2074c4cc42938526009479080208527009416781d321da0a4c010854f06be39cc37288a10f321cbc3148995132e267c1858332859f26a40e98024852706140a040258526097c02e84ef0b22377c6e890ed13d63c842c5826f004a276a149c02f21da2764139c02f13d6275c4f48ac70665097e6ea804884ab16442c98a2c84a307ac4ca4237a03e206c0e441c782da37fc00841598d3a055407691ce823f071c08f804903aa37542728a5c823f071c16d80490a2207540678dd51d4246c47908391147205640a3825103d6047c1318004841b075454341c7838e012416c84e513b5078e06782d700ce049a0e3c0491d4204dc16c807913d63c8405d89d6828b27644ef8359060d01e6781804980920b6401089e905b2008469689d7000e27942c889e30b12091c0f14049809243b416c8145009245ec01089eb000e27944f68dd104be276c12381c68093051416c80210092277c6e8820d13b627ac123835922021be2024c14505b2001c01089df13c627944f68d2d0792275c0248dd113b634b44eb89df13da0f2439989e51dca01e409b89dd20160dd4386831f135a0b3412a8bd1046e22b20a2c14521da051416c80210d363744696820d13be278c4eb89d90d2627aa106c02105b217f43b5824706ea402c1498e9c828b008416c82cf028a09cc10642e380d204920a2c2cf05b2008434d8dd1000e278c4f291d70b12051401289ea809301244f542cf9a5a0b6401080070d36277c4eb89e513b20fc44f64273899a278a030c1bf0382021c030401384e6004c16742d9805e087e10f91a6859f13cc2ec408183d60202146c3af051908b6907822c85931b941c1426f85b2008a128c25111710536856814c84bf0ecc7f4424b81d60bca05cc185017100860c28020845b0e6c196420187461a3a0c0c591060505a62ac81c2805f377c0174037806e3fa2090c35d236502660588333132d017e40d87cf038500de1c880ed138500be01b8a39006e00bc04c8a7f1e3a2a1c02f85a7029e072405886fd080a3dbc171405f805e00dc04c8a7f1e3a2a1c6e788a10f32229432c8dd10b4605a42b7814f1e3607242b2838d01620e8426984d5136a26ec372805f0f063c1478385cf0be61bb202fc5a10d320fb402f86ef0e4d02660178099024105a66e788a50cb213340b44121845a060401b8dd1040204842b782e7236d08b601b802f14fd0806049814f0392159411681bd02de0dca0c0c0371e3a2a1a090c591150100de01b83c7006e048451f8f1d03020c642b74181806e374451a8a451ce6229441b802f147a16242d184cd0a9a16a413785930dde291c66583ec824300dc0178a3d0b12374451a85a30a863c74522812104de28dc37786f10496291a01bc181006e37440eb899906b23c744d491a90cb21b9445087f5232207ac12f41699e720e8201bc037005e05a20c0c037005e02620b4c3cb0133053c2ac8f6f0392012c05e85e902da0d2201bc02f029e080478e80370b763c6c0e4838d072202c46e88aa514c646ec1ac8dcf030216dc52982bd1e562a8a01bcf1d040216240a780371ba2075c0e480b1013226a44cc81810dca150c1ac89972202)))) (q (q (q (ReplayFast.packedGroup 6 0x22843fa826d05d900de429829f14ce18ac429829f07a6007c8f581071baa018c33f8a67146a0ae47d7907306fa39ba00fc29f003e214c0848080803f00e4074875d006e0ca400f403781d21d7401b41af86ba0d9c10140e981d204240d7803484cb1aac33f8a6904ca2912171ce6f0d5e39c2136ca6703d6290a074c87306960db40768123024a028c07482e304d90b76196913f041e0d3a0d7c1af00721df42e8873d02d210346c0826904da1e9c09242658642172a0d7c0390e7a06bc35587970efd06be1a5873d067e214c1a88a67020e375437283ab05ba06bc15d8a9b1f6a163445186610fc63d8c1c4826486a30d2c1a8840d04db0d2c1b68853110603a41364351864e05521a5c3d70f1d0d261eb8d0a84db0f5c136434181ea022a19bc19b031e3402199cc3b030e310a196c40f1c2d0c5e1aa820282c30b1c2228c9a80a7014c3e38160858f0784100845b08863232100c45f08ba0dfa0f0c2c7192611842258ece82c3111c12e414988ea18ea087c161062e043c0a441cd8bf21d420b0c31702c2114c21d8c8c82c3320c2238eaa807708b40c2851107be00ec53b801b02c20d2c37b8dd114ce0dd46ae90d70e1a3be455790130dca356a01dc9a71a5a0d940e68a4315620e9401d8f34839b0d9469683d903c208048d881cd0162290c55781b715360cb46e7420186ca0f640f08d2d1486080409b8ea103920e640db80b1065b00ec2db42018772299c1ec81e1155e1b9469683fd073200ec10042c386be0cb2158c2c3057206ea153c2a703760ac413742a7854e0af40b841bf837a04240df432d8b2a1bc42a582d2864706cc851432187ca28f432a8a9c836f18b454d416182c229da090c1210cd60dda090c779036e00bc7b0812105f106de3bc81091ee22c7c68483d1036e0dda18fcd19033631a217dc2fb046d0c7628488c3232d0c1e183821106b2080c18584e500450c2e1858307063a0d646e88202863b374402f430b860e08446e8808a860f0d941af8dd103e50c0e1db82630cc5091e0848788840f0d4412341fd82e207f4123417f840e192435b86bf1e1105f60be865302fd0c0630c90df02490bde31a87c922650446088856e80c315640304007800e0e9c6a042e788a63e9a105c4550416212c12a4007800e432212cc00704b1042600381088047001c01142df800e16e2016c00700590b760038b0085b3001c8834291800e0a42167c0070ce10aee003856c855f001c89d4295800e4522149c00713cd09ce00389f884df001c55a425f800e2bb212ec00709c50956003855284a7001c2744251800e2bda123c007161108ee0038aa08473001c53a422d800e2aa2108c007143108360038b128407001c50641f3800e2bea0ebc007160507560038a1283a7001c51741bf800e26c20dec00715ad06ee0038ac2835f001c56a4181800e13820bfc00715cd05f60038aea82e3001c571416f800e2ca20b6c00715b102f6798814f0286158c05e816f03ea06f20b4cb1f0f01052e2f88634828b01b421b4141800e2ab209fc4b704710396049863a804f009c09340d5800e334c084408b80be00bc2ae82f880bf00bc17c8f1d00be022c06a81af037206cc11d84ed1e363cc47b78fad071e17e4808841b1bfa0e7429c40d5811600bc17c8091829e08ec79885591ede0e2c0a581bd039203140b6408b9e3a00bc17c855f029e13b41fa902680bf00bc17c814100be053c2768f310ab23eb42f4813f037e05c406a405f805e0be42af8f7900be036c04580f71b71022e78e802f05f21c443c487830b3e050404584ed0ab20392045c02f05f2157c048813f011608ec7988f6f01523e820a0c02f05f2053c0b441218c8213ea072cfad01ca17a207bc0070529036e003836306ba2bea040c00704b900be6e8802e80bb159c2da402f99a602e46ef805d0dca00bc06d80f701c6170c077800701020c0454740f781c6025402e8f7901de0d6407b811f800e2a6207bc2bb0cb202cc2db8dce81df001c52040e3800e269206dc05d000e1cf43c491708103151c04081210fb62252017ccd3005e02ee6e880b9800e2992024c34712c900be6698007009202e452a89a5005e2ab2024ccd3000e02e41ef804907561cf486480bb14aa269415786e506b2129c7e185710b1a203454c87991e420c045208a8f04a6151c53a82f70e5502ee00383df0e7a1e2414889b313a60ac434884a71362163456789ca8173334c6ef8094804b001c0124099800e2c2a04ac007150501e60038a5480bb001c78e8aaa80933c746698035800e2aaa017c2af0bf500960f58abe804307cc003c021009246c41c98ea1004a083400381d5045900960108049041a001c0ea83df004a047c4f489ed063a01e479083c913b627ac34889d68043083400381d503ae2612003c20d004200bc12f800703a637444cc8007004a02e458f81371e42097c19b8e730dca22843fa80de800f37444ed8007163e04dc79080bb05cd00be017820d234a01248d8838d07223cac10691a500923c8451c8ea123620e4c067803504222a0201ac021150a08348d28049030245842b7402f805e00841068025006a02e402e825f1ba20b3c012832103a6038c4cc4035800e017412f82cf000e3c8404c82e713b2025424482a50b2608fc7b180b10d36162c01a84db0ade4344327887e8133097c4c2400784be) (ReplayFast.packedGroup 6 0x1640858d93020206d428885151a5e23346bc8d0d043a17bc30a8d91001206b485c832b1f2a3414355870d1b4200c402e811501c6027c042830f024e1e84052806f00963e240088129209106b60008d99035a34bc28a81b48373045400441b580b206140008d9900a60bb20ccc0011b3209544248fbb063e180c3048d9b218a367a080c185000204046cc410b8002107403d840508fd04066d18513065e014e413884d04a9000608585610001013612482de8003042c0008d9508e2311400480531b361b1468682351b220134666810104410136820832902ba0f5c0048199009a092411686d70da60f9c3a483ed0f0500060fc8d930012014c20e80a704a200140008cb3042a046c0dc81b51b222c7c185400180a6366c24a829103320924000429180a6366c1a188151f76180c0858d7900ca0c6a128c557021507e60fc810b08ee311423480530dbe1404011819b1a0907e62b2810b80a6419c6cd405386c236540298c4508f6042c0048fd91b2601142b18555000a019c04d410b80a6311423d83611b2a1b140048fd91b261f440fc8333021507e60298c4508f60d846ca80091fb2364c8558d7909fe36842808d050fa207e46c8830905c2080c0d885591a5e001418982512162050c131830a83f3014c622847b06c236540fc8d931fb200220fcc18500a6311423d85690d8a0a62085d0810ad1014e00480531966042c1b08d95057e11d46c9849503f20a4431a860120aa3f5c12e429186c2365415f80531966042c23a8d93092a00cc2ed832103cf0d7440c405386c2365415f82910ace07e423a8d93022a0df40c781a3033634bc6c88d0510da079c6bc8ccd0c22014c2498d9d0bd60bda1bec033057e016404280230f4612441aec80304b90a461b08d95057e11d46c9803300b201ec08a80e3024a0d7414880850f1a1e7a0fcc3611b2a0afc23a8d93022a07e2148c6090c22367c0cc8d7883f31aac148837d1b3a18240fc437d8d560afc1298fd720a90d8630b846f0d8a0d8438b908700da147c21f4361801211bc62284012126364a1aecc45024a049c0cd818f1a0a079c697428782121e246d24283947a3de401181d1050334b4071427f850e0a04141827f1a950a06662828119910a1e6a38d53050e331a1adcddf00450d56036818a86a3419c39642578cae095a1a7c11f01de0e1c03c428f886e029a09dcca508020afc7648ee3051e410409d434b845a1954077420786c6081a133c6dd04cd0d1e401818080bb1dc402e433380be06e47d7405f86660db40d9836b00bd0d16074884083670ccc04381b302860d060d581c8867f3954711820f1b950cde7108e4d041e3702199cdd11bbe0dca12ec43904b9095621c825484a710e4129432d8872101a193c43908110c8621c8fbc863f10e4212431b8872108a18bc439083d0bb621c8420830310e40c042e988ae15ba173c4d10add0b962a8856e85c713742b742cd8a9215ba163c44b0add0afe223856e856b110c2b742a588b615ba000c44500010a7e2d082e48103414c0404295866e0cca029c44700a50a4601982e684df0614260414b8c32052a136c187033a355a134c44f0add099615a82a904dd03f61328cf301fa3252132c1151865093e14880e2847b3c8408f40b78f0e1e0c35580b6809308f42b585750e82012444d407f80fe15ba11fc50b004506de19081b684430494071417f82fe192417186490d661ae473b4211814e12f436b413f827e10da0e6c3e11ce9065e03487f681bb011406e417b863e05ec3578c630336344a0bdcc6b0336346a090c1890249043e31d80a681bf021c7f340dda05a073420d400183020b7c41e800120d902de39e809e8107020c2b740b3832e0c5c10840a78902043c2b7408b81162faa00ec24f21760be406e84ed003a12342ce848f02ea14f42e9817a803f37440538079003e02dc07140a781de08fc05c83d101ee02cc1508035014e3754110811e814f0a841d483b301c62b1c05387dd0fc23ca43fa81210f660a4c3728cd701bd048611f8773110a050414a811f1b8e10bc11d40b3824202ca05bc0ef158e0ecc01480f71e1e0a4c15b807d1966311410a80b6847b0f3415f41fb8ac6008a0f9cdc30211065e1b0835b03e5003e0078b8282c7273c20d400f801e1894311861f2149056e0ad906e801f20744368163090615bc43683270872003c0ad4071875a01c20b0c3b1231a36cc2f5816082fb05f412f40498de60f343998347059a3ca43fe8049032e1d5c18d8079047a07ea059c3b522a1027e11680b3040200d404f802323ce3fb204fc22d040200d478583411e161de4090809e804b00941284201806a078608480e2816700d408480e31fd608b40598779006902ce01a822d0212038c4288df1076a27248f380ef017208e408f8079047e0a9405983a91bd23d2477282cd068a193c37181371bcd02b6056830c82c33f8c0fb410799a60f4c083839107d200dc174415b83c20b1c10081611915041e01b83d301da0e02074c5c1080502061248d9a8073334c0114037806e0f4c00f91eb01d21bbc6ea878f020e0cfc01c80810dca0c847da8faf114214fc44740818072041c00f83b310a63c3c6ea83d323d6099201cc01f163e04dc1e9878f067e375408383b310a63c3c24f803723d62a6c01c8adb03d609a46c0815a80730eac372858d0e82)) (q (ReplayFast.packedGroup 6 0x3b7c7ec8eec82bf41e48108ed082a73b1475684bf1d7104de17182e7153504a66ab8023031e09b463a8d1d00da1eaa08ece851d12413c63a40bd98ca32743588c9e80c712d4186403380fe00cc6314039866e3f6419f402b9ba234b451f8039052e00aa02bc189014d00ae696802b0d56015c01c81f3024a02f404482cb0c76419c00286ab0cfe0ae40f580631cdd02f6206803980722a0202bc0391e06375454384e5005634b408e403980561aac01c83df00ae3c0c3c08d7503b2121202bca9707be00ac35580391eea1e0406a802306ca34b451f802b0072146c12d880f0f360af412b402b9ba22a8c05e8185195e0dec01580bd154604a413e8caf15f234b4560835f00ad04a6529802b020e2a02015c02b154502f66698a29047e00ac50b4039817a3be455288171a5a00e475084e5026e047451f8655057a0b24531411d958236bc57c4039902e34b408e8039158104762868d2d0a5e334c0118a3f023a2a5a01cc50d0b3600e4341914505ca16b208ec2bd0e420d5c2db80b1039204dc16440bd90422a8a015cf75017a0b5c073802a817b1ddc6e88d2d02a604a405e85c5147e047455241298252054e52985990d060562094cdd102a604a45524153869a0d6457a41299a5a28fc08ec387152d046608e8119080241e463b411d9d0a31d482f8e90823331c41188e86822b020c8a28c94821b11a42808163086d040e081822c821709940b882a10375040e15d867f054e39ea080c67f057639ea07fc2e506a10216372828880af07ac1508276801f003c6e880b9045a03bc6e8826b00ad003e7bc80e3200a37a425982411ba2003a024c6f30dca0eac02440819ec601be07782db203e015a032ce4f1cae413c637405d847e0a4a015cea103c600aa02cc38d2165015e15c805280ab0a0c106405383d60002026c2ab00f100ce0818119185d00be01782f8806332147ec8c8e802b3af476a904f1931003e1df8747165500060008d99009a3114080800f009a31140008d99034a0052007c04d188a000402a80571a5e35e4018800f1b2100c60268c4500ae35e402c8d950c4a015469780011b321c8c38e8da11f3a368a00ac0011b3200c46d180531b3600540268c4504aa21247dd832f00663652018c04d188a01746ca8031004612440298d9b002a01942f790b900121aac176834710490196026800108fd01760298d9b00670134622846b1b2600cc00480150002366412a884f0f4a04540424053809a00046cc86270e4a1c646c88da3025200046cc871f1b42369400a81991b29013602680011b3201bc02e808108f2366c0008d990e3e14146d0404d80ba020423c8d9b0002366427380531a5e0174040846d1b2a11e46cd800900023664199800f004635e42488065009a1c7c6d28da10e32368c1958fee80a70174040846d1b2a11e46cd8603002a00240008d9900a60432040c0011b32017404084731b361c7c6d087191b461c946c880151b2609ec69780ff1a0a0ccc0368323081a1eea07fc18d041502066c98015001201740008d991b2a11f407f831710463d9c0408da10e2a178c6d18da5023a3672040cd950002017423e80ff002a00240408d9f062e209c42688251006364c2f6810b1b220ccc0a986ab0d5e3e646d28d9d0b92171c3a3867922fe124417f825d01ea13ba0a9c00900ba06041298495112e0854659410b802a01740008d99034e0952040cd950002017423e80ff1b2600540048d991b6636740408da10e461c542f18d911b4620548318fbb1af2019418f408180020174040847c81ff00046cc860d0c1218446d18d9f1af2418c6c887231b4202068628da480df067c682405d8002366402e8d95056a002202ec009000236643628269054a364c8438d9a802b144400080151b4a36646cd87191b461c7c6d081670a9612bc0858023082212446c985e1065a206440180090102060200ac0011b3212bc288806f00ba11cc23c8d950a2614546d18d2f0c2a03fc6c887231b42369436e81950bda059c00a875f1e3101be0008fae80bb060c0008d990a9612bc288805d00461044037861502a634bc07f8d91060e1c8c6d08da5032a1dcc85e415380ba00046cc854b0046124425784111b2631140198327103e1e9402a81b9010903fe7ca832b01fe141a037c0011b32152c01184af1b46057c37b86f10e3a1c5469781d503a636446d28da1064a17b4178829f02a60cd43a3857880bb060c62280011b32152c25780311b2a11ac6c98009006601746d1815f0e3a34bc6c88da5001e35e408a8057010a038c3d18109024a200c25e84bb04a61aac0e2405d8002060c622851100de01740e04183800236642888d9b0e321c7c3928da31b4236445048d0c82532194686410b800236646cd85110e3e1c946d08d9114120ccc686405d806236540008d9900ba364c23581019f72002202ec06f1a5e01540188d950c2e06140008d9905d200cc08080091b42045402e907082031b747c181950bda3e6400a836b073e1b42037c0311b2a04f403780311b2a36c46c98033001204f40c280011b32040408a80850f421e8c7b3880320e2094c6e68da0806300046cc8031058d0406097805100ae35e4198818280df00c46ca846b1b2600cc004861700f606140008d99038604547ca886d1b4235e4838805700bb207c3d28084806301ec0c280011b32) (ReplayFast.packedGroup 6 0x8b41178225043200a402986b10d7a002400385f10f92389a029c049000e000c0718e311c3a361c12381391a22066c1ad4029802e08641128007045a000c0718025024e028406886bd009a361a00bc0070006038c00b82dd048e3754014404d800e000c0f0916480530124003801705ba000431d822d0142014c1098e0f0d5e00a4708804d1c09014e02480070c7608b463486af005231ac630804d816a052433b4049800e000c0f0833b210500a6249811e802f001c31d800301c607842f880250f9218d419d8017024e438401482170efe07c41234029800e08b409c817b0aca008a00bc00303c2001c2f8863501c618ec012833b0f9200a401180170fa6179c15d81511cf60dbc1234029800e08b40c08029027202f40cf8c34802f093400385f10c6a000c0f080e3004a0cec1168ddf048e015400b86531cf500a60c081a5033604e468a4025824e0344870401f989608646c34007804a3744014801f0282001c355809f0472012405c4029803e001c00180e31baa008c00f8ddf000d007e0148013003d009601290ed012900b6001839501c500a604a80258006038c016821f005a000c07180250052015c145402980a600a4016804d059e05b40b7836300e1015e00180e302863c6c0a78341072234ca029c05300520502029c0030606038a012c02d00a63cc40a78f3700f20f7c80f810b06e6000403a911d0049014e00180e30286053c06f8340809b000c07186ab03c2027c0a681431a5a075c7988f1b029e06fc1a083910692063480f8052805b0f7c0148141060e005c00180e31a5a0c0c1a783db1e5603b40aa8391024a01ac0b8402987be000c07181e10ea60f2400b8783074e00a436b86d90d0a193c0168307009a226c4538f2910221d6c1f1859500ae08ea016c3df000607843a9878301c600a401683df000607843c180e300be024c83381cd1d3d00b636c86d7024a049c25e821102b6159481f40298052189c00b823b1b921bc4457879906c600b4394404d802e3efc016c6e5017500a61ef8753002e0e9c00181e10f06001c1e486ab00de2efc732802d00520c1c1f188091e52013403d8e570862424c31c80610bd639b432686d480f72efc7ec82bf1c9e0a64637404d8a22000c21482531cae20ec7dd83170c1218343ab40298006038c014817306d6086a016c3df0006001c071804d07be00b2037c3df0ea6000c0f080e30f06015e05582a900f100b600181e101b5001e05b800301c6015c1459111002601bc00382af002e00b47238e1706e207f407d834e80af004c00382af0006038c0f087850202057c72384e506e100b616c80f08027000c1404007800e015c00181e10f06038c10f8101040e057c0098e651c8e18ec01681b30275001e02b800303c21e0c071821f0516081c102806f1cca391c1b981b301f2001c12580ca800f081c00181e10f06005c04a811f05ba08cc2c690e1000e125c65e4057800607843c180e3043e02643868e8100ae01be00180e30516042a02bc0990006038c0f087830e1a3a0410f815e8027181c0738012809b0c64014401780060802007c0450331000e0378ddf00f6374402b806f076606a400b800f01ea02e40a0803506be1b940248239032a000c0268079010a0be4276807d1cc231b43d4810519cd01f67b183bb02ee2c7a02bc06f1bbe015c03dc05d00df03d40454057845a03d47f5800f006a015c0d180b907560b146d7862b01de3d1411e40579fd6003c01a80f500ae0be40c282d90472152c37b83531ba202e416983ab0dca15ac17540579ba203d47f5824f00ae1dbc01a80b9045a1e742438f6301620c7408f8f210101015e07a824f0f0e003c3bf401d847e003c07a84ef059a2c7c00b80f5013a18ec833800b1936140427c805701f9005e07a8017005e01f402e4017802e377c2ab807f02ca008a00bc01700de01ec07a807d003a008c7908273163e0f4407a81a30f1e0bec0c140178b3a024458f84891bbe005c80d8433086216bc7bd84ed22ba04ac29b87390e15005e27680911ec6031458f83b31ea6005c244859d0a6a0c542c340919bbe01f4011406f80de377c11f406f90e601fa00ec02f06da4242007cee50766003c3a6873d01ea0fbc1e88dd9049e1aac04f400f81ea1dec3bc80af001e374405c876f045a09f4037809109661b8c0a082f301ae047c26b86870566397c11d81410e6a401c246801d04ce08e43798e628103020405c40af9bbe193c3bd8779045a1dbc03780d702823d84069811f01620684802406f9ec21dec3bc822d1ba201bc05c40919ef23c84011408d86ce03fc3ac40878b0604dc4d340619cca09a47274029812200a46ef808b043e11940438783015601840578100810f02446ef81090666022c043817303b60e5c0308d7d01820232030c33302e60182046c0910052377c0458465043e04043c18109011a021c08d86651ee6069c05481c6834f05cc04883330672002c2ce84c509850426045808707360b540fa81ab1af904063c2815f020100a601481090115068e429808a8333012c093408b9ba2022a0cac01f047103fe457879901fd060e0c182b7000106360de82a304bd032e06581268307080c0f5827282330dec08c4181830238f40d28c5e8303068c0d38c6481b71e0c06d917282e33fdc11141678da605fc116415f856208b20a9c15302be))) (q (q (ReplayFast.packedGroup 6 0x13403880190072000c01b86cf009a002c0208027014d0106005804d0092000c36580190082046c03381c9015a1162020c123007e06141aa809a804f04940758189010213c40138fd48033000c3678039009a002c01a86cb030a00dc00c8041014e014444c84f91ba20624027806303220462031cc3f187a41e4620404f8536063c03f827f132d0106020887b1f4a0d5200cc185000e072431f80191faa3f14147403980720132001c04d000600e6280903f0391000e0318d2d00060134031803d014e01246de867f0cfa17dc77280d5004601ec01c80091ad20644748804f0cb900e603e8fd91ac6064401c8e8a80fb357c0c88e870073013c01c407b80f612fc83c80e11b7501ee004822700f339448108e4a80c7000c026863b014e010c04e40339daa3bcc8108ebc8007000c19d8749009a10d4024800b04c2072a001c04d0092002c001867f0e9201e433f81cb04864374031908480070134021807d000601ec31d804d0092002c0118f1f01860ef40e5808104e2018c0198781010a226429d408588661a040bc8375058204a2019c097006604544d3408180e604fa03ec04d001601e203dc04d001601ec03cc07d00f2049203ec0eb027d01ee03d8051028901ee0268007000600b4014863b009a012444c843700e607b40f284c70c8a19e42fb91c280f3001c0a2403d8d9e18ea012c717053a049200ec03d0049000600e800080eb0434000402b80560002038c1fb000101be0b1800080cb1cfc0004061820e000202fc1130001016e4ea800080af293c0004055902e0002029c821000101466c08000809b3ebc00040498b560002021c563000100f62cc8000806f1ddc00040358efa0002016c77b000100a63ba8000804b184c00040219a5a016a00fc37b01e5006e00d801f193241e4651401fa0be1004779401b9d8e32141188ebc802f12fc2758c9880271584000400d9eea0002003c5550001000e09b80871341000600980070006078407180010c9e1eb415d40018002001c116800303c2005c3bf800d0cfe39ec78686bf1df50036001800d01c603b40918003019e038a00bc00d0006038c000800703c21a9c098867f02cd003600680ef0002001c116800301c607846ea82bb0cfe005c73781df2289005e00382b904590036003822d0006038c0f082a7048e040c00180e3019e00040038e75045a07843d68f7f1cca40043598e7c8003001c00181e100021dfc07180170c3218ec006890d03fe41a2006c0170c32006c00180e3006e082400380c90c75000600b8619000e420c0a5801b05de001c00b86190c6a17bc2ed90830c76052c00181e1001a000473d8e4f057600f4248832103ce3992006c0170c32003400d800702963e64841801f045a0ab4010828d075e272448640218006038c1bb803700f1007e003822d060a06bc7238ea30d7a3a6200dc00d002e1864003800301c6006c00f80b3004218d41238e4704f2057a010c00d003e02cc00d80070006038c12c82471c8d007e00d800d002e1864003800301c60c1c31a82471c8e19b40af401b8042006c16d8007002e007c00181e1006a18640a58635210617bc01290c702bd0096003822d000239ec72786530caa045a010c0170c322e0c00391e1003e000c0f08035045a47c4104815d04b2375c02880211cae39fc6aa8e81029618d4841860d0db6146400085db1cf60c7c0ee8651039d006e1bd800d802e1864003800301c6006c31d800d006e3e64841821f000e000c071824703c2057c73d828505750036014801b002e1864006836d02ae05aa006c0070006038c1238017029600a400d81850c3205740ab863504b235542f7828718de395c7278229001a391c1948e808043005c30c800704b218dc2f780648037000c0718017026a0c0200bc01700421b24016801a8043006c003800301c607841de80cd1e42091200dc021002e00a43c580070006038c0f0863b009a11cc23c808908f6012400d8f7b00a6000401280550085014e01080170052012400d800301c6001c31d80891ef611ec026878b03c2057c02980558efe0f542cf911f0bda3cba029c007045a014c35e833c80a738c41078dfa8093005c003863b08f60134014878b0092014c003815f000637540714053800e000c0f082bb00a638ac1078de480a7008c003800303c20aec0c98d49041e34f2024c017000e18ec23d847908e6013401080290f16000c0f0800100861dfc02482bb004639a40c98d50809300941ea80070c76414488f85ed0e05010e7278e171cf639940218e56804b001c00180e3048e0c1c1bc8e468043005c3c580070006038c0f080210c76013423c8025048e057c73d91f305750096003822d0006038c01b82fd00f20ab407b80008043000c07180070042091c0f0877f002e18ec1468473011e11e423d9185004a1e9c28740258006038c2cf870502ea14cc0739018804300840124029800e000c07280e28043001c17a8020804b001c00180e3048e078401a804d02be0d2c73d401f800e000c12380e2802f001c116800301c6005c0148049004a049c05080d10d7a013462c820f003d0126003822d05720ab4024805318b2083c62585f10f92329c35b8c9680a70124003822d0006078415d805300ae0154329803480af090400383b102c207dc13a81ef0f91014e003800303c205f2014c017000e) (ReplayFast.packedGroup 5 0xdc0ac8d2d1c19003e0028013001a010c011800709fe140400787cb0836374400e803500a60dec13780e91d2a01043898016803b004c0068043001e1a34280800b007613d420d85871ba21f2c0028023003a04940c58f9100520dec137826d1a390076006801300410016009800d001600ec021800700a200cc27f84f50a02003c3e58587003a374401780050043046c25c8021002100be01a802306f609bc02240058086004c0068033024a3e44007809b00d6106c2e080070a6200742df818b140e00142de87cb005200f43b0802f017d00f63c086a900b20372014c5bf0b7a00a403086a8803b13d4009800b003a0482019c013001a000c003803300ae00d401e801120fe12f48da403d8026003401980350c76000c0a980571a5a06da019c0510026003402180650066046c04d806d007a472c31d403d813601b40118dd106f609bc01e4033802600340018007024a00cc01284bd0042018a019c0a71ba2010c011801306f609bc0194065818e0142031c6d3002101460098043009f049c830868c808f0dec137811c808b008c029800f0f96106c0748017008212fc3898e8c8083347c0cd818718ee40dc6ac403d807a3f6483c8e8a806700cc0038024807b3a1c25f8e82806700cc7ec840118e500ce63882bf1d0500c61bd87931c75007603680450039005e0188017006641e425f8eb0802f01340188501007a005c0c3819d008212fc7c88d648083011474b87af1ad500f669084bf1a4900e631f81c9212a036200bc031002e323c1188ed480630b947808ee10062328c8278ec7033600e201dc049001900c67708ef31fb23b1c1728f01006200e62808d28806300c40c38d7280630b947808ef31fb23e447634015802a00c420082bf1d6100de03c8e5a805f0dec2ee8378805713c403240278f260462010c127024a0294772850109f2140c0538073062100763a78074802300740c5812500da01242638123015200fc008812d028e009a00ecd2d003a0084021863b005e000c0bf802301ea003c0378b1f005600ec542402f800606dc0a94021803a002c00c8020804f01240b490f3039500860758340803b03ac82280e701d6049c02381470021006627881888007002c02680490006006400e902d005e008401e91c9014e01a401b848f002204bc01340378362161c2908133211d00be00c8003009a00e42948077005e00dc0134039803a000c02681e9003240b4087401d809a010c00e40378a524022013cee50c7e19fa00ec003009a001c1684019809a001c00c801d0d9e000c0138197014d009e00e800305a240b200cc04d000601dc01b91c91faa18fc0a3860e8007)) (q (ReplayFast.packedGroup 4 0x2600080030086001c009853f1346002402e89ed131a0d8c6e490671441002600080050086004c001809d000e0044004800f9ba20dec3c98c7b068a009a004c0110002000c00489a900b6140c01680050086004c001809d003232ac088813d052900260008009002200640038003134616540218013013a419c0468367079a266c00b8187001e140c6508c770dca0da44cc40198086004c001809d000e18ec1a280351955005e4d18595011a0f344cd82c3045500460098082801f010c0098003013a001c61b83451871002600189aa8003000c000800713461bc44d540018006001c17c86f10006001c17c8013000e010c4f681d10dee29ec54483d10766000401a83ee800b004c006800b09ea002400180490a020012004c00309ea140400680490026002c0e4863f0b0e012c8ab40059e9a106401c4003800600ec002901b0006004c005802b04c50016009800b0006010c004801904c5000e01d8043000e004c0068003000a009444c8009097a1b4c008805f21f234b400f4009824a048c03680a2800b00140098043001e005c31d8037014e418404d806b20ce38941078dd11a5a08dc00440178026010c027800d006a003c00280130086008c00b8dd1008e462c1bd826f006200fc4b98009041e386200bc00d006a003c0028013000e) (q (ReplayFast.packedGroup 2 0x9a000c0090086001c0098001000a000c04e906700160054006801b01fa1884040400d8c7600d4006400780260024008807f000200140218003013a001c0074011800e000c2dd80010086004c29f9067002237443c94015800a010c0098003013a001c0538345002900464f685950e5a222c7948db713bd) (ReplayFast.packedGroup 1 0x9a000402a8013000600240028043013a001a004c0010026014c31d40079ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30104 : (runProg 6 (evenMask 217) (s30104,get4 s30104 0) p30104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z4968,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6620 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z7566 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u20 Z160 20),Z3827,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1155,(R (R Z5262 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1867 u104 104),(R Z6840 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2785,(R (R Z7687 u64 64) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z360,(R (R Z4200 u15 15) u79 79),Z360,Z360⟩,⟨Z1353,Z5643,Z1353,Z1353⟩,⟨(R u106 Z2177 106),(R Z7187 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3042,Z7821,Z3042,Z3042⟩⟩,⟨⟨(R Z563 u79 79),Z4702,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1470 29),Z6368,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z7493 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z999 20),Z5015,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1787 u39 39),Z6683,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),Z7591,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u20 Z1202 20),(R (R Z5298 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1948,Z6871,Z1948,Z1948⟩,⟨Z2828,Z7725,Z2828,Z2828⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4236 u15 15) u79 79),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1389,Z5775,Z1389,Z1389⟩,⟨Z2219,Z7263,Z2219,Z2219⟩,(R u60 Z3067 60)⟩,⟨⟨Z580,(R (R Z4775 u15 15) u79 79),Z580,Z580⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6432,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7509 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z6773,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z7638 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z3990,Z277,Z277⟩,⟨(R u20 Z1218 20),Z5458,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7039,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2862 u64 64),Z7748,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z488,Z4351,Z488,Z488⟩,⟨Z1414,Z6012,Z1414,Z1414⟩,⟨Z2247,Z7317,Z2247,Z2247⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z616 u80 80),Z4862,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6496,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2508 113),Z7525,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1118,(R (R Z5238 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1838,(R Z6819 u88 88),Z1838,Z1838⟩,⟨Z2764,(R (R Z7664 u88 88) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u39 39),Z4044,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1323,Z5527,Z1323,Z1323⟩,⟨(R Z2051 u39 39),Z7093,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2934 113),Z7785,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,Z4530,Z522,Z522⟩,⟨(R u20 Z1430 20),Z6116,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u106 Z2279 106),(R Z7362 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3246⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4927 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),Z6560,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2525 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z985 u84 84),Z4982,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1734 u42 42),Z6636,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2587 49),(R (R Z7570 u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z174,Z3854,Z174,Z174⟩,⟨Z1170,(R (R Z5267 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6848 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2810 u39 39),(R Z7697 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z365,(R (R Z4211 u15 15) u79 79),Z365,Z365⟩,⟨Z1357,Z5658,Z1357,Z1357⟩,⟨(R (R u106 Z2184 106) u110 110),Z7206,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3046 u124 124),Z7833,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z567,Z4737,Z567,Z567⟩,⟨(R u29 Z1477 29),Z6384,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z7497,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1003 20),Z5043,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1796 103),Z6704,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2645 60),(R (R Z7611 u64 64) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1206 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1969,Z6876,Z1969,Z1969⟩,⟨Z2835,Z7734,Z2835,Z2835⟩⟩,⟨⟨Z406,(R (R Z4246 u15 15) u79 79),Z406,Z406⟩,⟨Z1395,Z5810,Z1395,Z1395⟩,⟨Z2224,Z7281,Z2224,Z2224⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z585,(R (R Z4782 u15 15) u79 79),Z585,Z585⟩,⟨(R u29 Z1505 29),(R Z6448 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),Z7513,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R Z6798 u104 104),Z1826,Z1826⟩,⟨(R u113 Z2719 113),(R Z7643 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4006,Z285,Z285⟩,⟨Z1225,Z5468,Z1225,Z1225⟩,⟨(R (R u103 Z2028 103) u104 104),Z7064,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2867,(R Z7758 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u106 Z495 106),Z4370,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u20 Z1418 20),(R Z6028 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2251,Z7327,Z2251,Z2251⟩,Z3199⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4870,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1557 29),Z6508,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z7532,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R (R Z5245 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1846,(R Z6824 u88 88),Z1846,Z1846⟩,⟨Z2773,(R Z7668 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z332,(R (R Z4056 u15 15) u79 79),Z332,Z332⟩,⟨Z1330,Z5555,Z1330,Z1330⟩,⟨(R Z2055 u39 39),(R (R Z7117 u64 64) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u106 Z2989 106),(R Z7801 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z537 u15 15),Z4546,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1440,(R Z6168 u64 64),Z1440,Z1440⟩,⟨(R Z2293 u124 124),(R Z7371 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3263⟩,⟨⟨Z883,(R (R Z4933 u15 15) u79 79),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6572 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7549,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),Z4991,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u106 Z1749 106),(R Z6652 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2591 49),(R Z7574 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z1190,(R (R Z5273 u15 15) u79 79),Z1190,Z1190⟩,⟨Z1924,(R Z6855 u64 64),Z1924,Z1924⟩,⟨Z2817,(R Z7706 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z369,(R (R Z4216 u15 15) u79 79),Z369,Z369⟩,⟨Z1363,Z5712,Z1363,Z1363⟩,⟨Z2189,Z7222,Z2189,Z2189⟩,⟨(R Z3050 u124 124),(R Z7842 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4745,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),(R Z6400 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z7501 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1007 20),Z5056,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1808 103),Z6741,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R Z7626 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1210,(R (R Z5309 u15 15) u79 79),Z1210,Z1210⟩,⟨(R Z1975 u110 110),Z6918,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2844,Z7739,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4251 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨Z2235,Z7309,Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z600,Z4808,Z600,Z600⟩,⟨(R u93 Z1528 93),(R (R Z6464 u88 88) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7517,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1098,(R (R Z5226 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1830,(R Z6806 u88 88),Z1830,Z1830⟩,⟨Z2736,(R (R Z7652 u88 88) u104 104),Z2736,Z2736⟩⟩,⟨⟨Z289,Z4014,Z289,Z289⟩,⟨(R u93 Z1286 93),Z5477,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z7085,Z2043,Z2043⟩,⟨(R Z2887 u104 104),(R Z7771 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z499,Z4434,Z499,Z499⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6052,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2262 60),(R Z7338 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u16 Z794 16),Z4889,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1580 93),Z6525,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z7537,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z5249 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1853,Z6829,Z1853,Z1853⟩,⟨Z2777,(R Z7674 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z345 103),Z4080,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1336,Z5587,Z1336,Z1336⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7126,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3005 60),(R Z7805 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z547,Z4567,Z547,Z547⟩,⟨(R Z1460 u84 84),(R Z6232 u64 64),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2301 45),(R Z7382 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3298⟩,⟨⟨(R Z930 u84 84),Z4953,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6588,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z7553,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z995 20),Z5007,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u106 Z1756 106),Z6668,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2605 113),(R Z7580 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1196 u88 88),(R (R Z5280 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,(R Z6861 u104 104),Z1943,Z1943⟩,⟨(R u103 Z2821 103),(R (R Z7711 u64 64) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4231 u15 15) u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1381,Z5743,Z1381,Z1381⟩,⟨Z2209,(R Z7233 u88 88),Z2209,Z2209⟩,(R u60 Z3060 60)⟩,⟨⟨Z575,(R (R Z4771 u15 15) u79 79),Z575,Z575⟩,⟨(R u93 Z1492 93),Z6416,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7505 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1013 20),(R (R Z5211 u15 15) u79 79),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1818,Z6762,Z1818,Z1818⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7634 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z270,(R (R Z3981 u15 15) u79 79),Z270,Z270⟩,⟨(R u20 Z1214 20),Z5439,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2019 103),(R Z6951 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2852,(R Z7743 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4326,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1410,Z5996,Z1410,Z1410⟩,⟨Z2239,Z7313,Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z611,Z4850,Z611,Z611⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6480 u88 88),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2495 49),(R Z7521 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,(R (R Z5233 u15 15) u79 79),Z1109,Z1109⟩,⟨Z1834,Z6813,Z1834,Z1834⟩,⟨Z2754,(R (R Z7660 u88 88) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z296,Z4031,Z296,Z296⟩,⟨Z1304,Z5502,Z1304,Z1304⟩,⟨Z2047,Z7089,Z2047,Z2047⟩,⟨(R (R Z2892 u88 88) u104 104),Z7776,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4466,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u60 Z1426 60),Z6076,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2272 106),Z7347,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 (R (R Z799 u14 14) u15 15) 16),(R (R Z4923 u15 15) u79 79),(R u16 (R (R Z799 u14 14) u15 15) 16),(R u16 (R (R Z799 u14 14) u15 15) 16)⟩,⟨(R u93 Z1592 93),(R Z6540 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z7541 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R (R Z5256 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z6834,Z1860,Z1860⟩,⟨Z2781,(R Z7680 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z356,(R (R Z4194 u15 15) u79 79),Z356,Z356⟩,⟨Z1346,Z5602,Z1346,Z1346⟩,⟨(R u106 Z2166 106),Z7156,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3018,(R Z7810 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z559 u79 79),Z4608,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6352,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),(R Z7489 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3305⟩,⟨⟨Z934,Z4961,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6604 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z7559,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z4979,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6624 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7567 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3829,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1158,(R (R Z5263 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1869 u104 104),Z6842,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2786,Z7688,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4203 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1354,Z5645,Z1354,Z1354⟩,⟨(R u106 Z2178 106),Z7202,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3043,Z7825,Z3043,Z3043⟩⟩,⟨⟨(R Z564 u79 79),Z4703,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1473 29),(R Z6372 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z7494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1000 20),Z5017,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1788 u39 39),Z6684,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z7599,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,(R (R Z5299 u15 15) u79 79),Z1203,Z1203⟩,⟨Z1949,Z6872,Z1949,Z1949⟩,⟨(R u103 Z2830 103),(R Z7726 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4238 u15 15) u79 79),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1391,Z5779,Z1391,Z1391⟩,⟨Z2220,(R Z7266 u104 104),Z2220,Z2220⟩,(R u60 Z3068 60)⟩,⟨⟨(R u16 Z582 16),(R (R Z4778 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),Z6436,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z7510 u88 88),Z2435,Z2435⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R Z5218 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R Z6778 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2708 113),(R Z7639 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3991,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u20 Z1219 20),Z5459,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7054,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2864 u64 64),(R Z7753 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u106 Z489 106),Z4354,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u20 Z1415 20),Z6016,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2248 60),Z7318,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z617 u80 80),Z4863,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,Z6500,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z7527,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,(R (R Z5241 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1839,(R (R Z6821 u88 88) u104 104),Z1839,Z1839⟩,⟨Z2769,(R (R Z7665 u88 88) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4046,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R Z2052 u39 39),(R Z7094 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2946,(R Z7786 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z533 u15 15),Z4535,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6120,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u106 Z2281 106),Z7364,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4928 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),Z6564,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2527 49),Z7546,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z986 u84 84),Z4985,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1735,Z6644,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z7571 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z3858,Z176,Z176⟩,⟨Z1172,(R (R Z5268 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z6849,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2812 u39 39),Z7699,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z366,(R (R Z4212 u15 15) u79 79),Z366,Z366⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7207 u104 104),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3047 u124 124),Z7835,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z568,Z4738,Z568,Z568⟩,⟨(R u29 Z1483 29),Z6388,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z7498,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),Z5045,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1797 103),(R Z6708 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7613,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1207 20),(R (R Z5305 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6883 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2840,Z7735,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4247 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z5856,Z1396,Z1396⟩,⟨Z2225,Z7285,Z2225,Z2225⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z593,(R (R Z4783 u15 15) u79 79),Z593,Z593⟩,⟨(R u29 Z1507 29),(R Z6452 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,(R Z7514 u104 104),Z2467,Z2467⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,(R (R Z5223 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1827,Z6801,Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R (R Z7644 u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4008,Z286,Z286⟩,⟨Z1254,Z5469,Z1254,Z1254⟩,⟨(R u103 Z2029 103),Z7082,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2868,Z7761,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),Z4374,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1419,Z6032,Z1419,Z1419⟩,⟨(R u60 Z2252 60),Z7328,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3206⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4871,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1564 29),Z6512,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z7533,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z5246 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1847,(R Z6825 u88 88),Z1847,Z1847⟩,⟨Z2774,(R Z7671 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u103 Z333 103),Z4070,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1331,Z5577,Z1331,Z1331⟩,⟨Z2056,Z7121,Z2056,Z2056⟩,⟨(R u106 Z2991 106),(R (R Z7802 u64 64) u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z541,Z4550,Z541,Z541⟩,⟨Z1442,Z6184,Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R Z7375 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3292⟩,⟨⟨(R u20 Z894 20),(R (R Z4935 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1654 u88 88),Z6576,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z7550,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z4997,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1751,Z6656,Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z7575 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z1192,(R (R Z5275 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1936,(R Z6856 u104 104),Z1936,Z1936⟩,⟨Z2818,(R Z7708 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4218 u15 15) u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1368,Z5720,Z1368,Z1368⟩,⟨Z2197,(R (R Z7230 u88 88) u104 104),Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z7844,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4747,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1488 93),(R Z6404 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z7502 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),(R (R Z5208 u15 15) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1809 103),Z6742,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2675 u124 124),(R Z7629 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨Z1211,(R (R Z5312 u15 15) u79 79),Z1211,Z1211⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6947 u88 88),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2846,(R Z7740 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4252 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5984 u88 88),Z1407,Z1407⟩,⟨Z2236,Z7310,Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z605,Z4821,Z605,Z605⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z6468 u88 88),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z7518,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R (R Z5229 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1831,Z6807,Z1831,Z1831⟩,⟨Z2748,(R Z7653 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z290 78),Z4016,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,Z7086,Z2044,Z2044⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7773 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z500 106),Z4446,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1423 60),(R Z6056 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2264 u42 42),(R Z7339 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3211⟩,⟨⟨(R u16 Z795 16),Z4894,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1581 93),Z6528,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z7538 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R (R Z5252 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z6830,Z1854,Z1854⟩,⟨Z2778,(R Z7676 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z347 u79 79),Z4099,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1337,Z5589,Z1337,Z1337⟩,⟨(R u109 Z2122 109),(R Z7146 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3006 60),(R Z7806 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z548,Z4572,Z548,Z548⟩,⟨(R (R Z1461 u84 84) u124 124),Z6240,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z7386,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3299⟩,⟨⟨(R Z931 u84 84),Z4955,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6592,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7554,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z996 20),Z5008,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1761,(R Z6672 u64 64),Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z7582,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3873,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1197 u88 88),(R (R Z5281 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,Z6863,Z1945,Z1945⟩,⟨Z2822,Z7712,Z2822,Z2822⟩⟩,⟨⟨Z380,(R (R Z4232 u15 15) u79 79),Z380,Z380⟩,⟨Z1382,Z5752,Z1382,Z1382⟩,⟨Z2210,(R Z7234 u88 88),Z2210,Z2210⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 Z576 16),(R (R Z4772 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),(R Z6420 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z7506 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1015 20),(R (R Z5212 u15 15) u79 79),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1819,(R Z6763 u64 64),Z1819,Z1819⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7635 u88 88) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z3982 u15 15) u79 79),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1215,Z5441,Z1215,Z1215⟩,⟨(R u103 Z2021 103),Z6953,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2853,(R Z7745 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z483 u42 42),Z4327,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1411,(R Z6000 u104 104),Z1411,Z1411⟩,⟨Z2240,Z7314,Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z612 u80 80),Z4855,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),(R Z6484 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z7522,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,(R (R Z5234 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1835,Z6815,Z1835,Z1835⟩,⟨Z2757,(R (R Z7661 u88 88) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,⟨Z1307,Z5504,Z1307,Z1307⟩,⟨Z2048,Z7090,Z2048,Z2048⟩,⟨(R u49 Z2895 49),Z7779,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4470,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u20 Z1427 20),Z6080,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2273,Z7350,Z2273,Z2273⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R (R Z4924 u15 15) u79 79),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1594 93),Z6544,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z7542 u104 104),Z2522,Z2522⟩,Z3515⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R Z1147 u88 88),(R (R Z5257 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z6837,Z1864,Z1864⟩,⟨Z2782,(R (R Z7681 u64 64) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z357,(R (R Z4195 u15 15) u79 79),Z357,Z357⟩,⟨Z1347,Z5603,Z1347,Z1347⟩,⟨(R u106 Z2170 106),(R Z7157 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3037,(R (R Z7811 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z560 u79 79),Z4615,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6356 u88 88),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z7490,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3306⟩,⟨⟨Z936,Z4962,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6608 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7560 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4980,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,(R (R Z6628 u64 64) u104 104),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z7568 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z1161,(R (R Z5264 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z1870 u104 104),Z6846,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2787,(R Z7689 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4206 u15 15) u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1355,Z5646,Z1355,Z1355⟩,⟨(R u106 Z2182 106),(R Z7203 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3044,(R Z7826 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z565,(R (R Z4734 u15 15) u79 79),Z565,Z565⟩,⟨(R u29 Z1474 29),Z6376,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z7495,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1001 20),Z5025,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1789,(R Z6685 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z7606 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1204,(R (R Z5301 u15 15) u79 79),Z1204,Z1204⟩,⟨Z1950,(R Z6873 u64 64),Z1950,Z1950⟩,⟨(R u103 Z2832 103),(R Z7729 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4239 u15 15) u79 79),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1392,Z5807,Z1392,Z1392⟩,⟨Z2222,(R Z7270 u104 104),Z2222,Z2222⟩,(R u60 Z3072 60)⟩,⟨⟨(R u16 Z583 16),(R (R Z4779 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),Z6440,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2444 16),(R (R Z7511 u64 64) u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R Z6794 u88 88),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z7640 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3998,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u20 Z1220 20),Z5464,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7055,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2865 u64 64),Z7754,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4356,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1416,Z6020,Z1416,Z1416⟩,⟨Z2249,(R Z7319 u64 64),Z2249,Z2249⟩,Z3183⟩,⟨⟨(R u78 Z714 78),Z4864,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1554 29),(R Z6501 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z7529,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1120,(R (R Z5242 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1842,(R Z6822 u88 88),Z1842,Z1842⟩,⟨Z2770,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z329,(R (R Z4054 u15 15) u79 79),Z329,Z329⟩,⟨Z1328,Z5542,Z1328,Z1328⟩,⟨(R Z2053 u39 39),(R Z7106 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z2959 60),Z7789,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z534 u15 15),Z4536,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u60 Z1432 60),(R Z6124 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2283 106),Z7368,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4931 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R Z6565 u64 64),Z1639,Z1639⟩,⟨(R u49 Z2528 49),Z7547,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,Z4986,Z988,Z988⟩,⟨(R Z1736 u42 42),Z6648,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2589 49),(R Z7572 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z178,Z3859,Z178,Z178⟩,⟨Z1186,(R (R Z5271 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6850,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2815,Z7702,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4213 u15 15) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1359,Z5701,Z1359,Z1359⟩,⟨(R (R u106 Z2187 106) u110 110),Z7208,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3048 u124 124),(R Z7836 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z569,Z4740,Z569,Z569⟩,⟨(R u93 Z1484 93),Z6392,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z7499,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨(R u20 Z1005 20),Z5046,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1798 103),(R Z6712 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u20 Z2647 20),(R Z7622 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1208 20),(R (R Z5306 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6887,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2841,Z7736,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4248 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,Z5864,Z1401,Z1401⟩,⟨Z2229,Z7307,Z2229,Z2229⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z594,Z4803,Z594,Z594⟩,⟨(R u29 Z1509 29),(R Z6456 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u104 104) u110 110),Z7515,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5224 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1828,Z6803,Z1828,Z1828⟩,⟨Z2731,(R Z7646 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z287 78),Z4009,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u29 Z1255 29),Z5475,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R Z7083 u88 88),Z2041,Z2041⟩,⟨Z2871,(R Z7769 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z497 78),Z4378,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1420 60),Z6036,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),(R Z7332 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4872,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1566 29),Z6516,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z7534,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z5247 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1848,(R Z6826 u88 88),Z1848,Z1848⟩,⟨Z2775,(R (R Z7672 u64 64) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z336 103),Z4074,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1333,Z5579,Z1333,Z1333⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7122,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2994 u124 124),(R Z7803 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z542,Z4556,Z542,Z542⟩,⟨Z1445,(R Z6188 u88 88),Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R (R Z7376 u64 64) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3293⟩,⟨⟨Z908,(R (R Z4936 u15 15) u79 79),Z908,Z908⟩,⟨(R Z1655 u80 80),Z6580,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7551 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z993 20),Z5002,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u106 Z1753 106),Z6660,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2603 113),(R Z7576 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3864,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1193,(R (R Z5276 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1937,(R Z6857 u104 104),Z1937,Z1937⟩,⟨(R u103 Z2819 103),(R Z7709 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4219 u15 15) u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1370,Z5723,Z1370,Z1370⟩,⟨Z2198,(R Z7231 u88 88),Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z7846,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,(R (R Z4769 u15 15) u79 79),Z573,Z573⟩,⟨(R u93 Z1489 93),Z6408,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R Z7503 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),(R (R Z5209 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1810 103),(R Z6752 u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7632 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3886,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u20 Z1212 20),Z5426,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2015 103),Z6949,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2847,(R Z7741 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z455 u77 77),Z4318,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨Z2237,Z7311,Z2237,Z2237⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z606,Z4827,Z606,Z606⟩,⟨(R u93 Z1530 93),(R Z6472 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z7519,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,(R (R Z5230 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1832,(R Z6810 u104 104),Z1832,Z1832⟩,⟨Z2749,(R Z7654 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z291 78),Z4025,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1292 93),Z5499,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R Z7087 u104 104),Z2045,Z2045⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7774 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z501 106),Z4447,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u20 Z1424 20),Z6064,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u106 Z2269 106),(R (R Z7342 u64 64) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z796 16),Z4899,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1583 93),(R Z6532 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),(R Z7539 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R (R Z5253 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,(R Z6831 u104 104),Z1858,Z1858⟩,⟨Z2779,(R (R Z7677 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1344,Z5592,Z1344,Z1344⟩,⟨(R u106 Z2164 106),Z7152,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3007 60),(R (R Z7807 u64 64) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z554,Z4576,Z554,Z554⟩,⟨(R Z1462 u124 124),Z6272,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2305 45),Z7390,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3300⟩,⟨⟨(R Z932 u84 84),Z4957,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6596,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z7555,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z997 20),Z5010,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1765,Z6680,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z7583,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3874,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1198 u88 88),(R (R Z5283 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,Z6864,Z1946,Z1946⟩,⟨(R u103 Z2823 103),(R Z7717 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4234 u15 15) u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,Z5757,Z1383,Z1383⟩,⟨Z2212,(R Z7240 u104 104),Z2212,Z2212⟩,(R u60 Z3062 60)⟩,⟨⟨(R u16 Z577 16),(R (R Z4773 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1495 93),Z6424,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7507 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5213 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1820,Z6769,Z1820,Z1820⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7636 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z3983 u15 15) u79 79),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1216,Z5445,Z1216,Z1216⟩,⟨(R u103 Z2022 103),(R (R Z6981 u64 64) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2856,(R Z7746 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4332,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1412,Z6004,Z1412,Z1412⟩,⟨Z2241,Z7315,Z2241,Z2241⟩,Z3158⟩,⟨⟨(R Z613 u80 80),Z4857,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6488 u88 88),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2506 113),(R Z7523 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1116,(R (R Z5236 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1836,(R Z6817 u64 64),Z1836,Z1836⟩,⟨Z2762,(R (R Z7662 u88 88) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z321 u15 15),Z4036,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1309,Z5516,Z1309,Z1309⟩,⟨Z2049,Z7091,Z2049,Z2049⟩,⟨(R u113 Z2921 113),Z7780,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4518,Z512,Z512⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6092,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2275,Z7351,Z2275,Z2275⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4925 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u79 79),Z6548,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2523 49),(R Z7543 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3825,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1148,(R (R Z5258 u15 15) u79 79),Z1148,Z1148⟩,⟨(R Z1865 u104 104),(R Z6838 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2783,(R (R Z7684 u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4196 u15 15) u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1348,Z5621,Z1348,Z1348⟩,⟨(R u106 Z2171 106),Z7165,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3038,(R (R Z7816 u64 64) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z561 u79 79),Z4616,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1468 29),Z6360,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z7491,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3310⟩,⟨⟨(R u20 Z941 20),Z4964,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6612 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z7564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z984 u84 84),Z4981,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1733 u42 42),Z6632,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2586 49),(R Z7569 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,Z3831,Z172,Z172⟩,⟨Z1167,(R (R Z5266 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1871,(R Z6847 u64 64),Z1871,Z1871⟩,⟨Z2796,Z7691,Z2796,Z2796⟩⟩,⟨⟨Z363,(R (R Z4210 u15 15) u79 79),Z363,Z363⟩,⟨Z1356,Z5648,Z1356,Z1356⟩,⟨(R (R u106 Z2183 106) u110 110),Z7204,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3045,(R Z7831 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z566 16),Z4736,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1475 29),Z6380,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7496,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1002 20),Z5042,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1791 u39 39),(R Z6688 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R Z7608 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1205,(R (R Z5302 u15 15) u79 79),Z1205,Z1205⟩,⟨Z1957,Z6874,Z1957,Z1957⟩,⟨(R u103 Z2833 103),(R Z7733 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4240 u15 15) u79 79),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5809,Z1394,Z1394⟩,⟨Z2223,Z7272,Z2223,Z2223⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u16 Z584 16),(R (R Z4780 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1504 29),Z6444,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2453 16),Z7512,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4002,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1221,Z5467,Z1221,Z1221⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7056 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2866 u64 64),Z7757,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4362,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u60 Z1417 60),Z6024,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),(R Z7320 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3195⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4867,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),(R Z6504 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z7531 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1121,(R (R Z5243 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1843,(R Z6823 u88 88),Z1843,Z1843⟩,⟨Z2772,(R Z7667 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4055 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1329,Z5554,Z1329,Z1329⟩,⟨(R Z2054 u39 39),(R Z7115 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u106 Z2978 106),(R Z7797 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z536,Z4538,Z536,Z536⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6148,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2286,(R Z7370 u104 104),Z2286,Z2286⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4932 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,(R Z6568 u64 64),Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z7548,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),Z4989,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1737 u42 42),(R Z6649 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2590 49),(R Z7573 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z180,Z3860,Z180,Z180⟩,⟨Z1187,(R (R Z5272 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6854,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2816 103),(R Z7705 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4215 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1360,Z5711,Z1360,Z1360⟩,⟨(R (R u106 Z2188 106) u110 110),Z7209,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3049 u124 124),(R Z7839 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4742,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z6396,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R Z7500 u64 64),Z2382,Z2382⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),Z5050,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1799,(R Z6740 u104 104),Z1799,Z1799⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7625,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3883,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1209,(R (R Z5308 u15 15) u79 79),Z1209,Z1209⟩,⟨(R (R Z1974 u104 104) u110 110),Z6903,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2843,Z7738,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4250 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5976,Z1404,Z1404⟩,⟨Z2232,(R Z7308 u88 88),Z2232,Z2232⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z599,Z4804,Z599,Z599⟩,⟨(R u93 Z1527 93),(R Z6460 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z7516,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,(R (R Z5225 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1829,(R Z6805 u64 64),Z1829,Z1829⟩,⟨Z2734,(R (R Z7651 u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z288 78),Z4012,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u93 Z1281 93),Z5476,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z7084,Z2042,Z2042⟩,⟨Z2877,(R Z7770 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4426,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u20 Z1421 20),Z6048,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u60 Z2261 60),(R Z7337 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3208 u110 110)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4874,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1568 29),Z6524,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z7536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R (R Z5248 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1852,(R (R Z6828 u64 64) u88 88),Z1852,Z1852⟩,⟨Z2776,(R Z7673 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z342 103),Z4078,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1335,Z5580,Z1335,Z1335⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7125,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2999,(R Z7804 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z546,Z4566,Z546,Z546⟩,⟨Z1451,Z6212,Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z7377,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3294⟩,⟨⟨Z927,Z4952,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),Z6584,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z7552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z994 20),Z5006,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u106 Z1755 106),Z6664,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2604 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R Z1195 u88 88),(R (R Z5279 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,(R Z6858 u104 104),Z1940,Z1940⟩,⟨Z2820,(R Z7710 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z372,(R (R Z4220 u15 15) u79 79),Z372,Z372⟩,⟨Z1380,Z5742,Z1380,Z1380⟩,⟨Z2199,(R Z7232 u88 88),Z2199,Z2199⟩,⟨(R u60 Z3056 60),(R Z7848 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,(R (R Z4770 u15 15) u79 79),Z574,Z574⟩,⟨(R u93 Z1490 93),Z6412,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R (R Z7504 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1011 20),(R (R Z5210 u15 15) u79 79),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1815,Z6758,Z1815,Z1815⟩,⟨(R Z2677 u84 84),(R Z7633 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z269 u14 14),Z3976,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1213 20),Z5434,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2016 103),Z6950,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2850,(R Z7742 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨Z2238,(R Z7312 u104 104),Z2238,Z2238⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z607,Z4829,Z607,Z607⟩,⟨(R u93 Z1531 93),(R Z6476 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z7520,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R (R Z5231 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1833,Z6812,Z1833,Z1833⟩,⟨Z2750,(R (R Z7659 u64 64) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z293 78),Z4030,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1293 93),Z5501,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,Z7088,Z2046,Z2046⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7775 u64 64) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z502 78),Z4450,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1425,(R Z6072 u104 104),Z1425,Z1425⟩,⟨(R u106 Z2270 106),(R Z7345 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R Z4922 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1590 93),Z6536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R Z7540 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R (R Z5254 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,Z6833,Z1859,Z1859⟩,⟨Z2780,(R Z7678 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z355 16),Z4119,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1345,Z5593,Z1345,Z1345⟩,⟨(R u106 Z2165 106),Z7155,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3009 60),(R Z7808 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z558,Z4603,Z558,Z558⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6292 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),(R Z7397 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3304⟩,⟨⟨(R Z933 u84 84),Z4960,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7556 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z998 20),Z5011,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1786 u39 39),Z6681,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7587 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3875,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1199 u88 88),(R (R Z5284 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,Z6865,Z1947,Z1947⟩,⟨(R u103 Z2827 103),(R Z7722 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4235 u15 15) u79 79),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1388,Z5774,Z1388,Z1388⟩,⟨Z2217,Z7242,Z2217,Z2217⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z578 16),(R (R Z4774 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1497 93),Z6428,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R Z7508 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R Z5216 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z6771 u104 104),Z1821,Z1821⟩,⟨Z2681,(R Z7637 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z276,(R (R Z3984 u15 15) u79 79),Z276,Z276⟩,⟨Z1217,Z5449,Z1217,Z1217⟩,⟨(R u103 Z2023 103),Z7029,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2859,(R (R Z7747 u64 64) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z486 78),Z4336,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨Z2242,Z7316,Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z614 u80 80),Z4859,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z7524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1117,(R (R Z5237 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1837,(R Z6818 u88 88),Z1837,Z1837⟩,⟨Z2763,(R (R Z7663 u88 88) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4042,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1321,Z5521,Z1321,Z1321⟩,⟨Z2050,Z7092,Z2050,Z2050⟩,⟨(R u113 Z2933 113),Z7782,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z516,Z4519,Z516,Z516⟩,⟨(R u60 Z1429 60),Z6096,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2277,Z7356,Z2277,Z2277⟩,Z3243⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4926 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z6552,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z7544 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨Z1154,(R (R Z5259 u15 15) u79 79),Z1154,Z1154⟩,⟨(R Z1866 u104 104),Z6839,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2784,(R (R Z7686 u64 64) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z359,(R (R Z4198 u15 15) u79 79),Z359,Z359⟩,⟨Z1349,Z5623,Z1349,Z1349⟩,⟨(R u106 Z2176 106),(R Z7169 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3041,(R (R Z7817 u64 64) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z562,Z4687,Z562,Z562⟩,⟨(R u29 Z1469 29),Z6364,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z7492,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3311 u124 124)⟩,⟨⟨Z962,Z4965,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6616 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,(R Z7565 u64 64),Z2574,Z2574⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30104 ok30104)
