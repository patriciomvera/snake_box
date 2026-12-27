import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s14658 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 972867689868099620) (lf 90119) (lf 90119)) (lf 12282405043) (lf 16443580645) (lf 783712100156669968)) (node (node (lf 95118293049483) (lf 140754334302278) (lf 95118293049483) (lf 95118293049483)) (lf 1548443) (lf 9224480056519836713138) (lf 85767544733724)) (node (node (lf 972878684850667668) (lf 8707655914397899292686) (lf 972878684850667668) (lf 972878684850667668)) (lf 125357547602052) (lf 3211535) (lf 17046683744)) (node (lf 7046897701) (lf 6510288921) (lf 3473789) (lf 747682759421771784))) (node (node (node (lf 7158066364012550996100) (lf 972868789379727398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134702591025317) (lf 16577798375) (lf 94562832187408)) (node (node (lf 26939175854089) (lf 6493893499862860808200) (lf 26939175854089) (lf 26939175854089)) (lf 4094074909) (lf 140204310323415) (lf 11677564974)) (node (node (lf 4362313745) (lf 8707691955289546227748) (lf 4362313745) (lf 4362313745)) (lf 57730333745161) (lf 3424567) (lf 94566322110508)) (node (lf 59926672416781) (lf 1810643) (lf 10939432976) (lf 1071941932593037320))) (node (node (node (lf 1543577607) (lf 1130531061630828592) (lf 1543577607) (lf 1543577607)) (lf 135801968418983) (lf 13429720636300764741676) (lf 139646433230864)) (node (node (lf 99516339658901) (lf 8707655911099364409352) (lf 99516339658901) (lf 99516339658901)) (lf 12953575607) (lf 1693417238545760312) (lf 12214403126)) (node (node (lf 88255274414894044026257412) (lf 1153022670817132582) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1071978770662473870) (lf 3391829) (lf 98964368785460)) (node (lf 1433647) (lf 6510321693) (lf 13087801408) (lf 1098963530625744908))) (node (node (node (lf 83572078723204) (lf 972885282054144068) (lf 83572078723204) (lf 83572078723204)) (lf 532537) (lf 16040927409) (lf 963853888912949272)) (node (node (lf 963870385950048390) (lf 1153056753664835592) (lf 963870385950048390) (lf 963870385950048390)) (lf 1153027620231151792) (lf 9445881521099197104318) (lf 786504)) (node (node (lf 1035927981061849222) (lf 9076897059339120836656) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8191327264458147414166) (lf 3162479) (lf 6443139144)) (node (lf 1450033) (lf 1892581) (lf 107213927055404) (lf 1071941933398343700)))) (node (node (node (node (lf 1106053) (lf 1071946881670430756) (lf 1106053) (lf 1106053)) (lf 16308953267) (lf 15906676933) (lf 11677319184)) (node (node (lf 94567463469188) (lf 1130538760896692312) (lf 94567463469188) (lf 94567463469188)) (lf 1564827) (lf 7852433461) (lf 100067101294636)) (node (node (lf 221203) (lf 6125057704176870785044) (lf 221203) (lf 221203)) (lf 15503909063) (lf 3277079) (lf 783720898263105580)) (node (lf 7046832137) (lf 1777816) (lf 3383707) (lf 828747552714588168))) (node (node (node (lf 9463472261) (lf 1062940781927301158) (lf 9463472261) (lf 9463472261)) (lf 9002857885867424759972) (lf 16040911047) (lf 864786790262095888)) (node (node (lf 3288473613) (lf 6789140484234552836104) (lf 3288473613) (lf 3288473613)) (lf 12953559221) (lf 1144050111280234678) (lf 11677958190)) (node (node (lf 6509764625) (lf 1153049058962374692) (lf 6509764625) (lf 6509764625)) (lf 59928551661581) (lf 3408193) (lf 1144008871808598060)) (node (lf 90673421238059478307651596) (lf 1827027) (lf 10939990040) (lf 140754333794312))) (node (node (node (lf 9597689991) (lf 1107982275759226928) (lf 9597689991) (lf 9597689991)) (lf 9076653868811560468630) (lf 1957999) (lf 98966247473176)) (node (node (lf 702645114753925252) (lf 9002839845076273135624) (lf 702645114753925252) (lf 702645114753925252)) (lf 17114325175) (lf 2056435) (lf 12214599734)) (node (node (lf 1026919682631049378) (lf 1153049059096592422) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 64327135043605) (lf 3375457) (lf 100062001168438)) (node (lf 61026049810471) (lf 8389369933) (lf 1597536) (lf 1044920335231418382))) (node (node (node (lf 1006739467) (lf 1062957274601717828) (lf 1006739467) (lf 1006739467)) (lf 106115288719513) (lf 1941737) (lf 100066027552796)) (node (node (lf 48929945346069) (lf 9002749775282748817420) (lf 48929945346069) (lf 48929945346069)) (lf 581699) (lf 3187075) (lf 14362001484)) (node (node (lf 2617548809) (lf 8560262128882793775160) (lf 2617548809) (lf 2617548809)) (lf 9076798001593970114710) (lf 3252619) (lf 8322187340)) (node (lf 3288719377) (lf 1990887) (lf 95668451147822) (lf 882790749182656534)))) (node (node (node (node (lf 1597573) (lf 1130538757407031332) (lf 1597573) (lf 1597573)) (lf 31339638464533) (lf 15369543845) (lf 589840)) (node (node (lf 9961448974183116652550) (lf 1130534363923857512) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 2056371) (lf 16443654324) (lf 11543412780)) (node (node (lf 1286173) (lf 8560036937906308562980) (lf 1286173) (lf 1286173)) (lf 57729259987013) (lf 3211559) (lf 810742497369554988)) (node (lf 11745468587) (lf 778323) (lf 89620666875920) (lf 891797947497889800))) (node (node (node (lf 10000375941) (lf 1130538757541249062) (lf 10000375941) (lf 10000375941)) (lf 9002857885867424645268) (lf 15503777959) (lf 864791188308672528)) (node (node (lf 1220629) (lf 6494001586253917896712) (lf 1220629) (lf 1220629)) (lf 12685058205) (lf 7986913385) (lf 12080185396)) (node (node (lf 303139) (lf 7969786164642314584102) (lf 303139) (lf 303139)) (lf 12249124504285601153036) (lf 3293509) (lf 819754094670823476)) (node (lf 103915728511141) (lf 1728667) (lf 783715955829489692) (lf 747682759690207244))) (node (node (node (lf 10134610055) (lf 1130512370469748792) (lf 10134610055) (lf 10134610055)) (lf 4362543159) (lf 17114718383) (lf 10201169944)) (node (node (lf 84023517546404981246148614) (lf 8560172030501967134728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11806208975238779568176) (lf 14020088513050675216444) (lf 12885590080)) (node (node (lf 1368103) (lf 9002839867066505691184) (lf 1368103) (lf 1368103)) (lf 48934106488855) (lf 3514795) (lf 105558754000960)) (node (lf 96218744414351) (lf 8523620447) (lf 17047249022) (lf 1130534357884059662))) (node (node (node (lf 7453250302387237781643) (lf 1130538759554515012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 499763) (lf 2105577) (lf 10469670940)) (node (node (lf 101715094462601) (lf 8707655913298387664908) (lf 101715094462601) (lf 101715094462601)) (lf 1613893) (lf 3449251) (lf 14362001492)) (node (node (lf 7046832167) (lf 7969885260326791331908) (lf 7046832167) (lf 7046832167)) (lf 6510288983) (lf 3449251) (lf 139646433460320)) (node (lf 35737416605713) (lf 1925283) (lf 98966986260532) (lf 747687708499165220)))) (node (node (node (node (lf 1597575) (lf 828753601303609382) (lf 1597575) (lf 1597575)) (lf 93091568025198314593222676) (lf 7986864231) (lf 786448)) (node (node (lf 95667109314694) (lf 1099008061853302892) (lf 95667109314694) (lf 95667109314694)) (lf 9224227824150015983770) (lf 8523800663) (lf 139649520484396)) (node (node (lf 990895282651873428) (lf 8560081973902582349860) (lf 990895282651873428) (lf 990895282651873428)) (lf 57729259986953) (lf 3391797) (lf 94563100852268)) (node (lf 1417261) (lf 679963) (lf 95668450738192) (lf 1044920334828765192))) (node (node (node (lf 13221666949) (lf 1130511270421233712) (lf 13221666949) (lf 13221666949)) (lf 93696104730989123407855654) (lf 16040960235) (lf 6443040784)) (node (node (lf 83417800140907063963435012) (lf 9002758780282980319240) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8523358271) (lf 7852597337) (lf 12080382004)) (node (node (lf 1400995) (lf 1153018272770555942) (lf 1400995) (lf 1400995)) (lf 1958087) (lf 3342663) (lf 98962489540660)) (node (lf 6936768500368374268044) (lf 1810525) (lf 11678277678) (lf 1044920335097200652))) (node (node (node (lf 13355901063) (lf 1062950677531951160) (lf 13355901063) (lf 13355901063)) (lf 4362543157) (lf 17248936173) (lf 10201563160)) (node (node (lf 118209782145171) (lf 9002983960264349253640) (lf 118209782145171) (lf 118209782145171)) (lf 141300197695665) (lf 14093884496544902398014) (lf 139650862661696)) (node (node (lf 127005875364007) (lf 8560262124484747264048) (lf 127005875364007) (lf 127005875364007)) (lf 122610110881991) (lf 3342691) (lf 105561438453824)) (node (lf 8781442908838841073806) (lf 2089183) (lf 819749701120606252) (lf 891797948303196180))) (node (node (node (lf 42334217707533) (lf 1130522267014070342) (lf 42334217707533) (lf 42334217707533)) (lf 417835) (lf 7986913395) (lf 139648446742556)) (node (node (lf 119309428007061) (lf 9076897039547911536652) (lf 119309428007061) (lf 119309428007061)) (lf 97926681115943859833552900) (lf 3178761) (lf 14362083414)) (node (node (lf 3825606693) (lf 8560262136579375169606) (lf 3825606693) (lf 3825606693)) (lf 53332287332377) (lf 3375485) (lf 698139315229851656)) (node (lf 12953460911) (lf 7047258181) (lf 13087244372) (lf 828752501791981604))))) (node (node (node (node (node (lf 286731) (lf 1044925283906158628) (lf 286731) (lf 286731)) (lf 12148170899) (lf 15638241477) (lf 810733698323546128)) (node (node (lf 95118293049477) (lf 1044953871208480856) (lf 95118293049477) (lf 95118293049477)) (lf 2056381) (lf 2007157) (lf 85770229153820)) (node (node (lf 972878684850667656) (lf 1153022669206519822) (lf 972878684850667656) (lf 972878684850667656)) (lf 1630279) (lf 3244303) (lf 17046683772)) (node (lf 7046733833) (lf 5973286937) (lf 3506557) (lf 1130494775062216712))) (node (node (node (lf 1089541) (lf 1130522264866586662) (lf 1089541) (lf 1089541)) (lf 134702591025301) (lf 15638257863) (lf 94563100622864)) (node (node (lf 3288473615) (lf 8559928836122088685576) (lf 3288473615) (lf 3288473615)) (lf 8389107765) (lf 140204310192311) (lf 11677630510)) (node (node (lf 6509797393) (lf 9002839860469435924516) (lf 6509797393) (lf 6509797393)) (lf 1925323) (lf 3359035) (lf 94564443127852)) (node (lf 59926403915789) (lf 1810635) (lf 10939531280) (lf 1130534357481406472))) (node (node (node (lf 2617319431) (lf 1062946279485440048) (lf 2617319431) (lf 2617319431)) (lf 135802505322663) (lf 15906726061) (lf 85772107743256)) (node (node (lf 99516071190661) (lf 9002803816279254106120) (lf 99516071190661) (lf 99516071190661)) (lf 12953575599) (lf 1024123) (lf 12214435894)) (node (node (lf 125906229502117) (lf 1153029267886997542) (lf 125906229502117) (lf 125906229502117)) (lf 5839167571) (lf 3424597) (lf 864791189114060854)) (node (lf 26941189316623) (lf 6241820749) (lf 1335372) (lf 140747891376140))) (node (node (node (lf 9195012228) (lf 1130522266879852612) (lf 9195012228) (lf 9195012228)) (lf 466969) (lf 2105583) (lf 83568521478168)) (node (node (lf 1253401) (lf 8707502790911056789516) (lf 1253401) (lf 1253401)) (lf 1153027620231119024) (lf 9408965512754617893054) (lf 1015880)) (node (node (lf 8486322024707295297670) (lf 1153056756349190192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9076798002144061571222) (lf 3211631) (lf 8322285640)) (node (lf 3288719405) (lf 1990885) (lf 94568939749420) (lf 1107970730417373204)))) (node (node (node (node (lf 1138821) (lf 1130534359360454692) (lf 1138821) (lf 1138821)) (lf 16308920467) (lf 15906676901) (lf 12080021520)) (node (node (lf 94568470126730) (lf 1062977065811017832) (lf 94568470126730) (lf 94568470126730)) (lf 2056383) (lf 68727329169461) (lf 105564659515436)) (node (node (lf 1286299) (lf 6494001601647080685604) (lf 1286299) (lf 1286299)) (lf 14430036103) (lf 3490077) (lf 783720899605282860)) (node (lf 7046897673) (lf 778333) (lf 3408255) (lf 1130504670667014152))) (node (node (node (lf 10000343173) (lf 1130533259983028262) (lf 10000343173) (lf 10000343173)) (lf 9002857885867424759956) (lf 16040911015) (lf 95663149137936)) (node (node (lf 3288473609) (lf 7969732104954111623176) (lf 3288473609) (lf 3288473609)) (lf 12953559213) (lf 1112522164304265398) (lf 139649654702126)) (node (node (lf 6510092313) (lf 9076897052742051069988) (lf 6510092313) (lf 6510092313)) (lf 12249124504285601153092) (lf 3522881) (lf 7084369475098456277038)) (node (lf 90673421238057828838834188) (lf 2056415) (lf 13087473688) (lf 698136016963354636))) (node (node (node (lf 10134560903) (lf 882806692436803640) (lf 10134560903) (lf 10134560903)) (lf 1515577) (lf 1648378493627318318) (lf 100065759117336)) (node (node (lf 810733705035423890) (lf 1153022668803866632) (lf 810733705035423890) (lf 810733705035423890)) (lf 17114325167) (lf 2056427) (lf 12214829110)) (node (node (lf 1026915284114751620) (lf 7969822198936891752496) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 102762974726248130400632900) (lf 3408225) (lf 963870382258569270)) (node (lf 61026049777679) (lf 8389369885) (lf 1335420) (lf 1130531059349127182))) (node (node (node (lf 9597722763) (lf 1071964473856475204) (lf 9597722763) (lf 9597722763)) (lf 106115288703129) (lf 15906709681) (lf 105563585773596)) (node (node (lf 1677893641) (lf 6494001588452941152268) (lf 1677893641) (lf 1677893641)) (lf 1614019) (lf 3195139) (lf 786508)) (node (node (lf 7046750245) (lf 9003056044246666379320) (lf 7046750245) (lf 7046750245)) (lf 1777753) (lf 3375481) (lf 139646433230924)) (node (lf 35737416622097) (lf 1892547) (lf 864790095440904244) (lf 1044920335768289302)))) (node (node (node (node (lf 1138823) (lf 140754334023716) (lf 1138823) (lf 1138823)) (lf 64324987297813) (lf 1892455) (lf 622608)) (node (node (lf 1215997189231337478) (lf 1130537662458789992) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1400987) (lf 134706416615604) (lf 117659287601196)) (node (node (lf 1946329101) (lf 9002758795676143108132) (lf 1946329101) (lf 1946329101)) (lf 40136939708425) (lf 3227943) (lf 7084369473998944649260)) (node (lf 11611234443) (lf 778315) (lf 1335312) (lf 1130512367248523272))) (node (node (node (lf 11074117765) (lf 140754334040102) (lf 11074117765) (lf 11074117765)) (lf 1499191) (lf 860233) (lf 963870381587218448)) (node (node (lf 29139004497941) (lf 6789149491433807593480) (lf 29139004497941) (lf 29139004497941)) (lf 12684992669) (lf 7986913337) (lf 12080218164)) (node (node (lf 319523) (lf 8560081975002093977638) (lf 319523) (lf 319523)) (lf 100344827939107644646129676) (lf 3342661) (lf 864790090139303988)) (node (lf 97318390243469) (lf 2056395) (lf 864780749122306076) (lf 792718755963994124))) (node (node (node (lf 11208351879) (lf 972878684984377400) (lf 11208351879) (lf 11208351879)) (lf 4362543159) (lf 1958063) (lf 10201235480)) (node (node (lf 118207768879251) (lf 7969885227341442498568) (lf 118207768879251) (lf 118207768879251)) (lf 106115691389105) (lf 14020088513050138345532) (lf 117660629778496)) (node (node (lf 3691372583) (lf 7969876242132420296752) (lf 3691372583) (lf 3691372583)) (lf 65426915254295) (lf 3162467) (lf 105559559307328)) (node (lf 131403384938639) (lf 8523604055) (lf 783720904101576748) (lf 792718756500865044))) (node (node (node (lf 1155085) (lf 140750642962500) (lf 1155085) (lf 1155085)) (lf 499739) (lf 1908913) (lf 117658213859356)) (node (node (lf 119309428007063) (lf 9002803818478277361676) (lf 119309428007063) (lf 119309428007063)) (lf 46734412161093) (lf 3514795) (lf 786516)) (node (node (lf 3825524745) (lf 8560181070686570725444) (lf 3825524745) (lf 3825524745)) (lf 53332287348761) (lf 3539321) (lf 698134917183275016)) (node (lf 4362477585) (lf 1990851) (lf 107214464319540) (lf 1130494776941264932)))) (node (node (node (node (lf 1204363) (lf 882796796832153638) (lf 1204363) (lf 1204363)) (lf 101716973740197) (lf 7449927751) (lf 1015824)) (node (node (lf 9346855575561) (lf 1130537662727225452) (lf 9346855575561) (lf 9346855575561)) (lf 4362575917) (lf 8523800631) (lf 100067235512366)) (node (node (lf 990895282651873420) (lf 9002803831672416895012) (lf 990895282651873420) (lf 990895282651873420)) (lf 57730333745221) (lf 3424565) (lf 94564443029548)) (node (lf 59926403964965) (lf 614427) (lf 98966985670672) (lf 1130531058946473992))) (node (node (node (lf 13221798021) (lf 891809493645049904) (lf 13221798021) (lf 13221798021)) (lf 93696104730989123407855638) (lf 9224444023324234301610) (lf 8322121744)) (node (node (lf 86321931657363) (lf 6789194527430081380360) (lf 86321931657363) (lf 86321931657363)) (lf 4228309039) (lf 1693418338862825528) (lf 12080611380)) (node (node (lf 1466531) (lf 8560118003799113007142) (lf 1466531) (lf 1466531)) (lf 1630351) (lf 3391821) (lf 98961684267060)) (node (lf 8707709976289488486564) (lf 6510321749) (lf 12215148598) (lf 1130531059214909452))) (node (node (node (lf 13356032135) (lf 1071957876786708536) (lf 13356032135) (lf 13356032135)) (lf 4362543157) (lf 1958125) (lf 139648178307096)) (node (node (lf 819738705199775878) (lf 9003056017858387312648) (lf 819738705199775878) (lf 819738705199775878)) (lf 869299194305118384) (lf 141304358953199) (lf 622664)) (node (node (lf 819750800901554310) (lf 9002983982254581809200) (lf 819750800901554310) (lf 819750800901554310)) (lf 135804250415303) (lf 3178861) (lf 963875879816708160)) (node (lf 8781505959783715651726) (lf 1585320401457348696) (lf 864785697394393132) (lf 1044920335634071572))) (node (node (node (lf 42334217805837) (lf 1044943975603830854) (lf 42334217805837) (lf 42334217805837)) (lf 94905178124558540946620442) (lf 16577896691) (lf 774704902646890524)) (node (node (lf 119309428007049) (lf 6494001589552452780046) (lf 119309428007049) (lf 119309428007049)) (lf 13222035588) (lf 3211529) (lf 14362312790)) (node (node (lf 3288637449) (lf 1153055659521900632) (lf 3288637449) (lf 3288637449)) (lf 5973385289) (lf 3391869) (lf 698140414741495816)) (node (lf 12953460909) (lf 7315693637) (lf 10200743952) (lf 882795697320525860))))) (node (node (node (node (node (lf 286739) (lf 1130531060825522212) (lf 286739) (lf 286739)) (lf 16308936883) (lf 15638241445) (lf 864776894657298448)) (node (node (lf 774704907278172292) (lf 1130531064315183192) (lf 774704907278172292) (lf 774704907278172292)) (lf 1564851) (lf 8389566549) (lf 95669054717996)) (node (node (lf 972878684850651272) (lf 9076897040647423164430) (lf 972878684850651272) (lf 972878684850651272)) (lf 12027736542807803314182) (lf 3260687) (lf 6641611587432091074604)) (node (lf 3825606665) (lf 1777878) (lf 3539325) (lf 792718755695558664))) (node (node (node (lf 872488965) (lf 1044926383417786406) (lf 872488965) (lf 872488965)) (lf 134702322458773) (lf 15638257831) (lf 963864884028997648)) (node (node (lf 1140957193) (lf 6125057697579801018376) (lf 1140957193) (lf 1140957193)) (lf 8389107757) (lf 1144050111280365782) (lf 117659421818926)) (node (node (lf 6510092317) (lf 8560262117887677497380) (lf 6510092317) (lf 6510092317)) (lf 1663115) (lf 3350935) (lf 963864884700430380)) (node (lf 90671650296583557193433100) (lf 2056413) (lf 10939760656) (lf 1130537656016338952))) (node (node (node (lf 4764803079) (lf 1098975076504469552) (lf 4764803079) (lf 4764803079)) (lf 7010591510958326464662) (lf 15906676909) (lf 94568200896536)) (node (node (lf 99516339626117) (lf 7969822176946659196936) (lf 99516339626117) (lf 99516339626117)) (lf 17114341567) (lf 1040507) (lf 12214501430)) (node (node (lf 125906229436549) (lf 8560262118987189125158) (lf 125906229436549) (lf 125906229436549)) (lf 14430134419) (lf 3359067) (lf 864791190456238134)) (node (lf 61026184060967) (lf 8389369941) (lf 1597524) (lf 747682759824424974))) (node (node (node (lf 10201669766) (lf 1044942876092203076) (lf 10201669766) (lf 10201669766)) (lf 106115288719541) (lf 1958065) (lf 9371909843336049639448)) (node (node (lf 1677910037) (lf 6125057699778824273932) (lf 1677910037) (lf 1677910037)) (lf 1153027620096901296) (lf 17249067201) (lf 17046683720)) (node (node (lf 3288653861) (lf 9002893914660080746552) (lf 3288653861) (lf 3288653861)) (lf 9076770979996205891734) (lf 3285391) (lf 139646433230920)) (node (lf 26941189365777) (lf 1876163) (lf 819750800632234030) (lf 738675561106538518)))) (node (node (node (node (lf 1204357) (lf 1130537657895387172) (lf 1204357) (lf 1204357)) (lf 8929043885775664726162) (lf 16443547845) (lf 12214255632)) (node (node (lf 94568470126724) (lf 1130533264412213352) (lf 94568470126724) (lf 94568470126724)) (lf 1466539) (lf 16443654372) (lf 11543314476)) (node (node (lf 1269907) (lf 6789149506826970382372) (lf 1269907) (lf 1269907)) (lf 1035945575395639430) (lf 3211553) (lf 810742496027377708)) (node (lf 1400875) (lf 761931) (lf 3441023) (lf 882790748243132424))) (node (node (node (lf 11074084997) (lf 1071947981182058534) (lf 11074084997) (lf 11074084997)) (lf 9002839869819446395028) (lf 16577781959) (lf 95663954444304)) (node (node (lf 1543675923) (lf 8560027915313891016712) (lf 1543675923) (lf 1543675923)) (lf 12953559197) (lf 1144050110474928310) (lf 100067638165556)) (node (node (lf 6510092305) (lf 1153055656032239652) (lf 6510092305) (lf 6510092305)) (lf 12249052438445024641036) (lf 3195205) (lf 864786792409727022)) (node (lf 97318390292645) (lf 1826971) (lf 10940022812) (lf 698139315498287116))) (node (node (node (lf 11208302727) (lf 1130511270958104632) (lf 11208302727) (lf 11208302727)) (lf 3825655861) (lf 16040943791) (lf 105563317338136)) (node (node (lf 810733705035423876) (lf 7305793433487435923464) (lf 810733705035423876) (lf 810733705035423876)) (lf 1581121) (lf 14020088513050675347548) (lf 12885491776)) (node (node (lf 1026919682161262724) (lf 8560118009296671146032) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 102762974726248130400632852) (lf 3440993) (lf 100063880413238)) (node (lf 97318524477583) (lf 1810588) (lf 1597564) (lf 1062934733740933134))) (node (node (node (lf 11476770955) (lf 1130537660042870852) (lf 11476770955) (lf 11476770955)) (lf 105565532897460) (lf 2105581) (lf 10469572636)) (node (node (lf 101715094462613) (lf 8707610877302113878028) (lf 101715094462613) (lf 101715094462613)) (lf 1630403) (lf 3219847) (lf 1015884)) (node (node (lf 3825606695) (lf 9003074058645175894072) (lf 3825606695) (lf 3825606695)) (lf 53332287348821) (lf 3408249) (lf 8322285652)) (node (lf 4362477613) (lf 1892515) (lf 98966985932852) (lf 1130531059885998102)))) (node (node (node (node (lf 1204359) (lf 792724804284579878) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337380) (lf 7047274567) (lf 688144)) (node (node (lf 11745222795) (lf 1130538761970434152) (lf 11745222795) (lf 11745222795)) (lf 2056363) (lf 16443539636) (lf 11543511084)) (node (node (lf 85837127663780156267462668) (lf 1153012775078117412) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 57730333745223) (lf 3326247) (lf 819749696624312364)) (node (lf 11745452171) (lf 778267) (lf 1597456) (lf 972862740790706184))) (node (node (node (lf 13221601413) (lf 828759098861748272) (lf 13221601413) (lf 13221601413)) (lf 31339772698647) (lf 15638249700) (lf 100062001020944)) (node (node (lf 46732801155093) (lf 7969741112153366380552) (lf 46732801155093) (lf 46732801155093)) (lf 4362592311) (lf 7986815065) (lf 12080283700)) (node (node (lf 1351843) (lf 9002803832771928522790) (lf 1351843) (lf 1351843)) (lf 12249124504285601103884) (lf 3162439) (lf 864790090944610356)) (node (lf 130304007577765) (lf 1663131) (lf 11544059948) (lf 828747552983023628))) (node (node (node (lf 13355835527) (lf 1044936279022436408) (lf 13355835527) (lf 13355835527)) (lf 466999) (lf 17114718383) (lf 117657945423896)) (node (node (lf 118207768879239) (lf 8560181037701221892104) (lf 118207768879239) (lf 118207768879239)) (lf 141300197744825) (lf 114852565098911132447113276) (lf 12885688384)) (node (node (lf 88859811120685952352403462) (lf 7969885249331675054128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 65426780905495) (lf 3195235) (lf 105559559340096)) (node (lf 7010555477762724118670) (lf 1827031) (lf 878297596391964716) (lf 828747553519894548))) (node (node (node (lf 24740957921293) (lf 140754334285892) (lf 24740957921293) (lf 24740957921293)) (lf 516147) (lf 2105521) (lf 10469769244)) (node (node (lf 101715094446217) (lf 1153018271025725452) (lf 101715094446217) (lf 101715094446217)) (lf 46734412128261) (lf 3547567) (lf 1015892)) (node (node (lf 7046897703) (lf 8560262135479863541828) (lf 7046897703) (lf 7046897703)) (lf 53332287332425) (lf 3187075) (lf 698136016694919176)) (node (lf 106114751783085) (lf 1990819) (lf 105564056027200) (lf 792723704772952100)))) (node (node (node (node (lf 1335435) (lf 1130511269750145062) (lf 1335435) (lf 1335435)) (lf 103916265447589) (lf 7986798663) (lf 17046683664)) (node (node (lf 1140973581) (lf 8707493781512778776584) (lf 1140973581) (lf 1140973581)) (lf 8389140541) (lf 7986667575) (lf 105564793733166)) (node (node (lf 1946361873) (lf 1153018272636338212) (lf 1946361873) (lf 1946361873)) (lf 48933166948361) (lf 3522869) (lf 94563637755948)) (node (lf 26941055082509) (lf 104576584825608356753915930) (lf 100066497314832) (lf 1062934733338279944))) (node (node (node (lf 7231862348606289805445) (lf 972874286937866288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101717107859607) (lf 1941613) (lf 6443139088)) (node (node (lf 99516071190675) (lf 7969786148149640167432) (lf 99516071190675) (lf 99516071190675)) (lf 8523341879) (lf 1693418338862694456) (lf 139650057355316)) (node (node (lf 1351717) (lf 8707691956389057855526) (lf 1351717) (lf 1351717)) (lf 1826959) (lf 3457357) (lf 1144013269854945332)) (node (lf 8707709976289488486540) (lf 6510321741) (lf 13087719478) (lf 1062934733606715404))) (node (node (node (lf 79791760533807327459983364) (lf 891820488761327684) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 466997) (lf 17248936169) (lf 9371765728147973521432)) (node (node (lf 963870386017198226) (lf 9076897037348888281096) (lf 963870386017198226) (lf 963870386017198226)) (lf 9445602264933595545776) (lf 141304358953151) (lf 688200)) (node (node (lf 1035927981531652258) (lf 9003056039848619868208) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 119311441649815) (lf 3309933) (lf 105561438552128)) (node (lf 8781505959783715618958) (lf 843811) (lf 94563100622883) (lf 1130531059751780372))) (node (node (node (lf 81000833945388945089052676) (lf 1130531063107223622) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1564861) (lf 16577880275) (lf 774704902915325980)) (node (node (lf 828746454143238280) (lf 8560036925811680657422) (lf 828746454143238280) (lf 828746454143238280)) (lf 125357547602052) (lf 3326217) (lf 139652339056726)) (node (node (lf 7046832165) (lf 1153055660595642472) (lf 7046832165) (lf 7046832165)) (lf 5973385241) (lf 3416479) (lf 1130485978969063432)) (node (lf 1466419) (lf 7852564549) (lf 10469212176) (lf 891802896575283236))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1062939682415673380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12282388627) (lf 16443613413) (lf 11543085072)) (node (node (lf 85771370446980) (lf 1062968269717995608) (lf 85771370446980) (lf 85771370446980)) (lf 1564843) (lf 8389566517) (lf 98967589650476)) (node (node (lf 237595) (lf 1153056754067488782) (lf 237595) (lf 237595)) (lf 98531217821732469624815622) (lf 3195157) (lf 7084333445201925619756)) (node (lf 7046897713) (lf 14564376728) (lf 3359103) (lf 1130500272620437512))) (node (node (node (lf 4630618117) (lf 1130531060959739942) (lf 4630618117) (lf 4630618117)) (lf 6936804533563976614036) (lf 16577847527) (lf 94564442800144)) (node (node (lf 26939175837705) (lf 6493992579054663139336) (lf 26939175837705) (lf 26939175837705)) (lf 8389107741) (lf 1144050111280365750) (lf 11677728814)) (node (node (lf 4362280977) (lf 9003056033251550101540) (lf 4362280977) (lf 4362280977)) (lf 59928551710789) (lf 3375425) (lf 94566322274348)) (node (lf 90673421238059478307651620) (lf 1810587) (lf 139648916504592) (lf 1130538755527983112))) (node (node (node (lf 1543626759) (lf 1130537658700693552) (lf 1543626759) (lf 1543626759)) (lf 9076653869361651925142) (lf 130307833233580) (lf 95667712540696)) (node (node (lf 6641530511650192507012) (lf 8560117987306438590472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292335) (lf 2089211) (lf 117659958689846)) (node (node (lf 810742502000967812) (lf 9003056034351061729318) (lf 810742502000967812) (lf 810742502000967812)) (lf 48933972254741) (lf 3318163) (lf 864791192335286326)) (node (lf 61026184060943) (lf 6241820701) (lf 1335392) (lf 792718756098211854))) (node (node (node (lf 10201669764) (lf 1130531062973005892) (lf 10201669764) (lf 10201669764)) (lf 101717107974297) (lf 17248919785) (lf 94568469331996)) (node (node (lf 13745439023113) (lf 6493992581253686394892) (lf 13745439023113) (lf 13745439023113)) (lf 565315) (lf 17249059008) (lf 688204)) (node (node (lf 3825524773) (lf 9002902921859335503928) (lf 3825524773) (lf 3825524773)) (lf 9076798002144061472918) (lf 3482023) (lf 6443139148)) (node (lf 4362477615) (lf 1876131) (lf 864786796906020910) (lf 792718756635082774)))) (node (node (node (node (lf 1335429) (lf 1107975678689460260) (lf 1335429) (lf 1335429)) (lf 1482805) (lf 16443547813) (lf 12885426192)) (node (node (lf 1171471) (lf 1071984265065775208) (lf 1171471) (lf 1171471)) (lf 1466523) (lf 134706416615604) (lf 11543347244)) (node (node (lf 1269899) (lf 7969741127546529169444) (lf 1269899) (lf 1269899)) (lf 48933166964805) (lf 3326245) (lf 810742496564248620)) (node (lf 3154485291) (lf 761883) (lf 3506559) (lf 1130511267736879112))) (node (node (node (lf 13221568645) (lf 1130537658029604902) (lf 13221568645) (lf 13221568645)) (lf 9002857884217955877012) (lf 16577781927) (lf 98962489376784)) (node (node (lf 7748434236364146507923) (lf 9002749773083725561864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058221) (lf 9372058511608756486326) (lf 105565196386356)) (node (node (lf 1297071878934036496) (lf 6789194543922755797030) (lf 1297071878934036496) (lf 1297071878934036496)) (lf 12249124496039062568972) (lf 3227973) (lf 819754093328646196)) (node (lf 95119232770189) (lf 1728715) (lf 13087506460) (lf 738675560435449868))) (node (node (node (lf 13355786375) (lf 891813891691561016) (lf 13355786375) (lf 13355786375)) (lf 3825655861) (lf 2089199) (lf 10201137176)) (node (node (lf 1237015) (lf 7969876220142187741192) (lf 1237015) (lf 1237015)) (lf 4362543153) (lf 14020088513050675347516) (lf 12885524544)) (node (node (lf 8412526040113556504708) (lf 8707691961886615994416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1761367) (lf 3490145) (lf 1144014369366736950)) (node (lf 131403519221927) (lf 6510338135) (lf 17046986878) (lf 1071941932995690510))) (node (node (node (lf 11476787339) (lf 1107993270875504708) (lf 11476787339) (lf 11476787339)) (lf 105565532881048) (lf 1941681) (lf 10469605404)) (node (node (lf 119307280507029) (lf 6789194529629104635916) (lf 119307280507029) (lf 119307280507029)) (lf 1663171) (lf 3350935) (lf 17046683724)) (node (node (lf 3288653833) (lf 1153055657374416952) (lf 3288653833) (lf 3288653833)) (lf 5973401685) (lf 3424633) (lf 1144031961552781398)) (node (lf 3288702993) (lf 1990891) (lf 107214463991860) (lf 1062934734277804054)))) (node (node (node (node (lf 1335431) (lf 1130500274633703462) (lf 1335431) (lf 1335431)) (lf 93091568025198314593337364) (lf 7047274535) (lf 14362001424)) (node (node (lf 11745222791) (lf 1071986464089030764) (lf 11745222791) (lf 11745222791)) (lf 2056347) (lf 2023543) (lf 11543740460)) (node (node (lf 846763051944411276) (lf 6789194542823244169252) (lf 846763051944411276) (lf 846763051944411276)) (lf 48933166964745) (lf 3457325) (lf 864785692898099244)) (node (lf 15772016811) (lf 680011) (lf 94568939094032) (lf 1130522262853320712))) (node (node (node (lf 11074183301) (lf 882802294390292528) (lf 11074183301) (lf 11074183301)) (lf 65424633159703) (lf 7449976939) (lf 105559559241744)) (node (node (lf 46732801187861) (lf 8560036922513145774088) (lf 46732801187861) (lf 46732801187861)) (lf 4362592303) (lf 7986815033) (lf 117659824472116)) (node (node (lf 1368227) (lf 9076590809066900946982) (lf 1368227) (lf 1368227)) (lf 1663175) (lf 3227975) (lf 864790092823658548)) (node (lf 130303739076749) (lf 9224371956932425629850) (lf 13087637548) (lf 882790748511567884))) (node (node (node (lf 11208417415) (lf 1130531062167699512) (lf 11208417415) (lf 11208417415)) (lf 3825655833) (lf 16040960233) (lf 10201333784)) (node (node (lf 118209782161559) (lf 8560262102494514708488) (lf 118209782161559) (lf 118209782161559)) (lf 141300197728441) (lf 14093884496544902529086) (lf 12885917760)) (node (node (lf 100617059360903) (lf 9002902917461288992816) (lf 100617059360903) (lf 100617059360903)) (lf 119311441748167) (lf 3228003) (lf 105559559405632)) (node (lf 8781505959783715651750) (lf 17114587351) (lf 810742501865848876) (lf 882790749048438804))) (node (node (node (lf 42333143965709) (lf 972886381565771846) (lf 42333143965709) (lf 42333143965709)) (lf 516139) (lf 1990771) (lf 10469998620)) (node (node (lf 119307280490633) (lf 8781713105571002810380) (lf 119307280490633) (lf 119307280490633)) (lf 97926681079912863791333380) (lf 3383707) (lf 17046683732)) (node (node (lf 7046750217) (lf 1153055658179723332) (lf 7046750217) (lf 7046750217)) (lf 6510288981) (lf 3219847) (lf 1130481580922486792)) (node (lf 11879702701) (lf 8929278100447367282850) (lf 10939760724) (lf 1130500274499485732)))) (node (node (node (node (lf 1335443) (lf 1130512369261789222) (lf 1335443) (lf 1335443)) (lf 101716973625493) (lf 16040927463) (lf 864785690750451728)) (node (node (lf 1140973577) (lf 6124958618387998687240) (lf 1140973577) (lf 1140973577)) (lf 4094074925) (lf 69826975031351) (lf 11677532206)) (node (node (lf 6509797401) (lf 8560118002699601379364) (lf 6509797401) (lf 6509797401)) (lf 57729259970569) (lf 3359031) (lf 963864884029259820)) (node (lf 59926672416805) (lf 1827037) (lf 105564055535632) (lf 1130533257969762312))) (node (node (node (lf 1105927) (lf 1044931880975925296) (lf 1105927) (lf 1105927)) (lf 135802102669479) (lf 68726792233005) (lf 8322285584)) (node (node (lf 86321931657349) (lf 8560081958509419560968) (lf 86321931657349) (lf 86321931657349)) (lf 8523341871) (lf 1693418338057388088) (lf 105565330604086)) (node (node (lf 3557138469) (lf 9076626837863919976486) (lf 3557138469) (lf 3557138469)) (lf 1958031) (lf 3490125) (lf 98962489638964)) (node (lf 8707709974640019669132) (lf 8389402717) (lf 12886237248) (lf 1071941932861472780))) (node (node (node (lf 83572078723204) (lf 1130512371275055172) (lf 83572078723204) (lf 83572078723204)) (lf 3825639449) (lf 1958121) (lf 864774697781821464)) (node (node (lf 963870386017198214) (lf 1153055654153191432) (lf 963870386017198214) (lf 963870386017198214)) (lf 1153027620231151800) (lf 9445881521099733975230) (lf 14362001480)) (node (node (lf 1035923583015338118) (lf 1153049059767681072) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9076798002144061571270) (lf 3342701) (lf 1144019866924875840)) (node (lf 8781505959233624260750) (lf 106994141370981130044981282) (lf 94568939356204) (lf 1062934734143586324))) (node (node (node (lf 81000834017446539126980612) (lf 1062958374113345606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1548467) (lf 16577880243) (lf 7895981168451274506268)) (node (node (lf 972861642219094152) (lf 8560081961807954444302) (lf 972861642219094152) (lf 972861642219094152)) (lf 125357547602052) (lf 3244301) (lf 1015904)) (node (lf 3825508361) (lf 6510288969) (lf 3441021) (lf 738675560167014408)) (node (lf 3691421747) (lf 15906709733) (lf 774704900767711248) (lf 1130512369127571492))))))
set_option maxRecDepth 524288 in
private def p14658 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b6c36e83c305560a8c268857f0b0613c429f86e1142607ec50ac2db058a1b941e883da94270aac12582690d8212f424d86e5142307ec2bb4a0f93ea1342506c98709a1277e1e284bd13be13424ffc2a313fd282e215815c9413114c0eb4a0782d224ca502c49909b1280e2bc854e940306e4205814c93ff085c28d857f09a127f6060822a93cb0aac0fa89e493f7122425e49f980a600824fbc30b01aa0d924fac58313e714fc1ed49f193d2278a26fc9e3090a162c2bd84de93df0f142a749ed8b1615ec2a749eb878a12142684981890a26024f4c4bd13cf13c42c649e585860b8224fc49f09b1278e15e849b09b1278605b811493bf13c42bf45258a4a160a4eec57f09e21302198c5810a7a0cc2285c2c104ca142a4edc037028d27662028148876f0b0413482de83a7014c0e943598066052a1abc35906ae0eda4ebc1af05310bfe20182fe93ab10144e9c21f029927461008246939f108c21a49cd884a10d24e5c43102bd011e281804689f313e402e49c9873e0d8a4e3c2af1319271606980ae938710140a549c18096018a208c411029926fe15582db050e06f24dec411029526ee01782fa934b00b40a34567839a02620e9c1d30acd267613482da81270804113407f885e057a023c0470125009e1fd8069004e068403f89a505ed0d461a8861692ff0b2414c4421884210d248bc2ad02311ffe01480628ae315c448f890d02e2245a0e7c04d039d155e02785568eb3100c18046618ffa1ffc1db458986e20e04330457d88520c322b8c57102ea061c4854571923205b448841cf839e159e215815e8ab310c4186455788460c322a8c2a50eb11356265897e860f0ba4183438d89860e320a0c4c309a904c60988140822b041c08a42f985ce0be20aac13302a9135e26284d689b3131426c454f89862672268c4c309a114fe2a8854e8a4b154429f44fd8a4a13f229ec5670a79146e2b8851a8a7715f429d439d8b120e7228fc5890a3d0f7e2ac83de8a8b155c1ef439d8a8a0e720a7c135029d13ae17584ea93270b0c4c942e3898e0b8a4d5c0571355143e02c850e83a3014c0e840af821a02ba240c4c90901138626384e082bf04dc0af415d826e057208bc10b022d053609a814c829304d40a4414b826a052a0adc13702b50bee17582fa8877132c21d430d85da0c32106c13b0419051e09a814693030a9c4c049b987b215a22a9c0570aa5134e16484d282c7016c0b142fd85d60bf24dbc04d026e07340af49ad80d202424c4c2c71311268e02681608a2b149428a407d822601f21d7c3af06d1150609b823f085e05720b0c13702c114762be8540880f101c28e40df826e08f406f4161885e05822b4c455135914b60d083fb065215a2291c4030a590bfe175803505fd09ee2c4852304f515de16284e505c1113609b80de832f0fdc0cb844d03b515a621b844087d70fac1f680208487106c22542418482090c14c45558aee15541ef44fb89f601720b0c23f02c114b6175856889f713ec29644938802124a2b4c03905fd154e21289aa883b04dc0b043a981f601921b3c0090032154a1b2c36507520d9a206c40d0c850c1e20e8355060d159620084348a0715a42814509801a002406d42318aca1422116c23104fe08b206fc05b1345037606f801501b9125609a8033028d124624a83e309211d6626183c900f20e3421f81a90cbb160428bc5670a2d16a624384890eb1053e208814e824f16a409385be895b01ac04c44a980d602221f4c4a907d212b219ac2c30669033606689b68a4315c429044db893a126432e4427884e136c25349b78cae047433a464d936e26e4096864c9373195c4dbc129024e1b5208dc10b023526d603580869367043c0858086832704e40c9802093630b0c16d430585d20c122bac201053114d609b842b07ed13ee2bb84fa89f314d42ba84f88a8715c42a1464385d600bc17f447d87ee132423e83b68adf15fc25e84f189e215ba276c1531265137e1df808c85ef0b9c17b44cf8986133a266c80302ca2092046c4c3099901be0c8806f0131022e045800b0119134e26383d70946137a1c6c2a5087e134a19ac19103ea076a197c32f071a0cd2172c3bb06ea0f6a171c2c509c1033609481230c85032e065800d0199019e172827d05c50196033800900c913ae01c82fa800f001c27684ea935f161c2a4499383ea264a4d6c2cb09c526ae09b89aa8a1f0bb428749ab847a05824d4c137084a057a0e8c06f03a202623e8c2090531138e26384e286030bac18047cf85d604d401d80208a0f15dc28345618aea15822a3c7d10f9e0eda17ec41100760bf2298c5470a61143e1ae830c89df13bc2874071821e01c24d3c33b0672076a0b1c1370862058a4d2c52f09ff15a427f499f8216267a28ec47b091913d627a851c934710c40b049a18af6152a4cfc2ad0235267624382a309a1266e28d85710afd26660c881d6932f0f8425349958b0e15e24c9c2ab05b5262e150898a932309ac285498f827204ec14c498d832206f24c0c4c3130113de27b851f0475262e26183cb090e13424c3c98705a114662be8518931308040c882af0531261e2bd8528930b0ac44c1c0c1023126061e584d08aa7103417f452b89ea14aa274c4e90aa60f7a2bdc57d0af5161e2c485868a170aa416d44f389e6142a08cc10b023125fe21d8293076d) (q (ReplayFast.packedGroup 6 0xbe420d802703120cfc3e440278312009c432803b014f05ec4014027814e0c4c013441b8672062443d43ef890a1c821d3c10b0cfa02dc38e435586921c7217cc45f0261090e1f78196804f0ca4013423f851e0ec40b082f88263071c007801105020a4c0de83b5075a0a241d3828f076213542ef81d7026205ec0c4818506a608fc404888f0486216a1a9c28f07621ebc3dc87b504871014212816106a508fe1d383b5038e0eb41d884d505260a242ef81d7026205ec0c48185047e076c011800f00220a040de80a704860d54194870886ab06843114243848621941fd852d06520c4c2ae853105ed090e20d82e9034210dc21282430ff2212c20283fb0a5a0ca41fb855b0bba11dc2744243884a0a3c1d8855302c2090c202835387ee0be6465848084870eb418183b106d21fec3f2880f06520d5438f423f801e004414783b10076200c12187f882630a4c14485df03ae0e9c1d683b5076213540e3800f00220a3c098823f05e214240be81790f321e24121c425080605841fb8565090108fe098877305020a4c0de81c70bbe1e8421b81c10f1a14b42ad856104861f0a098c1c7005a151c0178281052606f414485df03ae1e8408583ad076204c428487b702fa05e4432884b1346154c1d4886f0fd221841b183530cfe1c7c03b862482630a4c14485df038e00b42a383a7076a00ac21b81d70382008c14081bd075a0ec409887af0a5a156c2b0844b0836269c330413185020a3c0be817902620ca43dc87ad084a15943e0822f0692084c387413187f610dc085867d0882156c2ae855f0ac214c4277844b05f204c42098419016e10743ea823f0fc51e8608587bf0f420684017802b10d61f8419487c48f870a4c14489a70f211426284803b005e1dfa284c78d005a1fea11ec23d0a111c2619d885c8bbf177c38487c30efe21cc0c4815f084a200a3e1c7090bbe21cc0bd817d02be10943cc45ff822617fa384c5df0e121ebc0be81650f7226a43d84709838e0a0414981bd0bbe151c01787090f861fea384c02f02fa0594384832910ca26a440d490382161f16089867c8bbf043c08687cf038e00b41408293037a177c3b9816f0f62057c21281890f71177e0d085df0f870ca4384c70903d2188a2efc78d02de206c0af842503122192123c35b048d071e1408293037a17843e18281052606f40868289021e177c2a381c703ae04dc2db80208bab05ec3ce41c78a8e17543e283b5021a0eb408781c7026e0084416c2ed06811f1608780988a8f151c48187bc8a8f06740d08806838f151c0e381c31059151e1da83ad074e0ec43e281c50a8d177e1408293037a210c2ef87b28f870a0414981bd0f86210c3d989410bbf1fd40d1810d021e177c194883705d600841f3830092830a0414981bd0bc11f0e1408293037a1f0c2f0845f09991786086810f029604d41f280208bbf043408785df0bc20082439c87302ca05ec3c048738fe205bc3bf44cd899a05f40b887f08f870434087813700420f943e188730296201a439c17d08be222a3e1c941033e178443987c302fa1ee23e1c19f0bc221cc22e87c290e70ca4175846310e525061f282eb128206842f0832902961fea4a0c14b0f5d1756086810f0baa174c0104903833e1eba335c12d0cd5232e1108148832b06540ed43af87aa0ebc1a046e58c1e19ae091866a84df09bc123433187920cc450e422d818208b20eec3d506160d020ecc1dd050e076234fc2b10d3d0e361de89f50719112622884488dc713644f3825b13f5112616584e082a311240a882c303ad0576217815c8dc30efc2a746df831e07942a846dd81761b6e1a280ae8d8327d44f542df855209ac16f46b180a6056a192c3d705c5086614f813f04ba0862038c32500e11a7e06081168d1b102c0a5466d897a279c26c464f80ae056a1e1c6c10786098c32743c38dc21b041e1868d0dc60a9450b86cd0d3e0efc125806709ca1b941e8825d0d620aa450989910b160a142bd84d1142a120c4fe866c8d831b742bf851b0af2161c1e18a170d9a1b8c4e086e11196139437283d10d1a193c4cd86c10d3f07840fc86110d3e063c2a886da8d83278c36082c1054a0b6c4c8827f0d6204fc243821504ea136424b8499048e035c36f46dd87861a3437182a50db9232e1e1868d142e1b3437189c10c9e1b844cd806703f2184434f81230cda0ab41db86c102a625040ad804d00a6232c04f890293370efc152826b04d21ac436081ff027e121c2a7899b0429289e13c8214944b07fc127821494470eec1bb83da94430b0c0fc82e0943f0ddc1a64a1d887e0f240a04a1b87920e3236ec9eb0db915ce1b78485097913d627a857287870f0c50bc611025a1b82221c44508860fda502c3d31409285650a86e2933b0b044ce4a1593021b721e1c6e1078619b4091861087870f0c36649ff93ea27fa509c50b13c61b024f9c9f30b1d27fe151848b09a10f0e1e1864f1383184409486e087871b8c50a8a170d621b6c36e83c30546122c268857f09e2270437083771425270636d86dd0786285450b86b109160aac4e080b103f60b6c16086c103fe093c4ff49c1942a0aac4e04a17855609ac06089c1820a045c08080291381285636d86dd07860aac50b81fb0dc209ac1b582db0a16285416286c10a921b942c38a1987a2278a50bc6dd0d621b8c24586b106d6) (ReplayFast.packedGroup 6 0xea43ef880710b2089c089809d0422180a0e6c10f01320734414817702d61e74016880685d70c04000815f1116043c1758099039a20a40bb80630f390bae017886906021ef40af888b05260434140810f07860c4418f887f0f3a0bb419c8021029206fc3e6813710520a4c0858289112e077c0e585990b6201d42e9402f82be222c087810d0f9e201c175802f004204dc0b58828805f043c08687cf100e057c445802f03061e72180c15f11160c1c434830100521e7418f83c28603057c445830110fe0bb4086810f05f20084414813502d6201a180c15f11160c041e14307806a26ca180c3190f3a00a44d941c785260a04085810f010e022c01981ba82bf0c040af87ff0f39057e180815f105205bc0b48843100e00cc0d985e082bf0a4c144842502be071c23989a6838f0c0417f8869038e21fa181c31306090c06239800085f30434087813700b6008217bc0330216043c0d9808485e305bc42142cf880a273a0a4c10d021e0522111c82902ee222a0a2c10b0446042c0a24243907e0c6441d423f804e013c03280fb007908f602d89ca844717f40928618833b067440a8189104906760b78177107d00de0118009006e1dd4029822305020a4c11e81bd033a1e1211ec4690447008c01b877500a61e043c281710f3106764e18872806f008c01b87910f0a016c3c081c30512023c14981d5044500de11e819d0f2a1dcc3c280c705260a0408582890bfa078c0f381130c0e183c3bc81b9006e0b6a11ec19d0f2a023c3b98785018e0a4c140810b0512088c0ed85fd0836044c3bf8779006e0b6c3c482cf0c1d088e0638608833b023c3b98785018e008c004829302160a240ce80570f0207540e1860110e605c40b681130f321e244ea8778833b0dac18183ad07621dec1b08350818f008c06387b3014a02743c280490f8d031e05580a901461dcc02487aa80470004063802700450516372863680bf0f0c01ec05f007a0c4418d887680bf2174432831510c100f611e887a804f10243214023804e008c11f80c7007a00b40ce802700460f0c2668145044500f601380c700460434087802107ca017c2ca81f3007a1702111c17d04460c443fe403d807a0a041448991133a053420e84cc847f04d409b84cc847b0c3c441419d818e018c06380270f72008c1498281005a00ac0dc88030fb60674054810b0bfd088e432817d0ff5065e086810f05d600bc0104149826a00b401040cb88420d8a063c0230196009c3cc80c705260524144833b03b605bc4e58824818f032c013819710f500de086810b006e087c07c80c683a7061442a41978196009c3cc819710ca071e18983c2832f008c086810f0f9e029a0a4c45b0001032e000845b0046062406581310045032e1e1802305260434144810f0f9e032c3c683110f220cec0ed817113961e02098c17d0efd032e0c4802280fb10e429a40238046009c41f8001096a212425c81308047009c41f87b3107a01f40a4883b00461e1401780cb106d008e011818303160c640bb80450fea20d440a803702c21f4c424819701c603cc3f380a509f20c1a0cbc0450046029411e87e7060e039c27c4149804e20fc0a481970f09052603e8027107e00b43fa816b0291065e0bb8149902a0516218815f05260a244d34131880e2112075c0450086010441d881501be1f9a059c18b030620d44e987f480fb009c41f8001016620dc087810d00fa0084176883b01970c441e1407d804e01f441f40b388120c0203ec135026e1fd40b58814807b043408783ea804f11a4000c1c7004e000441b803b005e1fd43c2818302d220fc40a803988062732000c0270f66210c0e38281052606f41fd83290072068c3fa80370fa600b43c28023021600f403e82f70a5e14cc27f84fd0292103c42283490e761a0403a80b3000101f618f89d9107d00f60168785028a00f418f8313107e273c41d403d806e1f4c016878500460bdc297853309fe13f401e80a500030174000807c807b00dc3e9802d01d61e1201cc0270f66210c19481c705020a4c0de8039005a00dc3c2803d019620d40c58173107e20542128564819700f43e98221074e1c3201ec7d306aa211201cc2f1004e1ecc4218329038e008c1408293037a00e43c2803d0262032c111871d07de2112098c7850fea05fc41a40cb86520fec06580e301f203b441e87e7063a010405284fb05ed032e08580ca8073042c33e802b02261f4a013c1c705020a4c0de80270f7a00e443481310f3a00b42a3819710fe00b408581d30c4219ec03b871883a7201c1878887075205e442c4197804e071c098879d005a201c1d683b102ca05e40be882910b2222c06f89a30aae0ea41b14131804e0a0414981bd038e003c00881310312222a098c17b100e10141da8293051205bc0c2882910b210940af823f07ee10ec0e98196807300ec01785d5100d009e0138281052606f40e381310486068401c83290d1d00e61408293037a071c098802705f2090c0d0810b0f1a00e41a98778883705f422f879885f3090c0d0810b005e00ac17c87d706a702a42ff42f980560684194890306520ce438c87d90622117c3ed42438ee600b43d7817d08be1ee2013c02702620be40c487b9083e1ee40e3800f00220a0414981bd051205bc0bd81850f621ebc1a9815f080a090a17cc16f03a61ec2013c131038e))) (q (ReplayFast.packedGroup 6 0x8321e3c2a1078e278221cc15b021e015c07e442b820e19d220dc41b1405109612e873488471b54090867485bf030434f82df06b30a141ac441d93de1c8a20dc2a30393161c0e4839513c51056216847c882312243b64409890a1cfa203c1ff042907260ff84c509360722121c2c90485100e21183f687ff06ec01982f9880a053211dc5791315085e4ca8a0481d307fc2c5858d0a3214842788217047603a425e425183220be422a8998807700ec208424d849a1cc412c8744849b0934128873485ff0ffc17f874e87ff126c24e876e87f7126c4f441a9853606a21f7c013001202221f5c2b101820d6434f432f887e0bcc19785251435066e0cd84ce87bb10bc25543b5827204dc0eb40db868a036a1d8c65d099d089e1138397029504c6264813086b30e5c1ac8226875b15ec4f54397844e103c115432d8a76147419683970695050615281a90cba05021d3c08f0ea90aee02880da83930aec2c3851f039209ea1a9c2c506a5033e16284e505bd023e152808f0cba033a0c0c18112650d9e15f870086ab22cc4528181116d0d4e2728210869b0e4428e834c86a312b400489b4860f0c1c48c8a07117d0c1e18381770306242a1a4c1b3044d098e13082630cbd0d1e24d84bc864707cc0f4872c860f229c0b588b0860b06140c4816f12750c0e06080fc8603110c0bd83f685ff12643a542f988aa26e4217814485ef080412242f1810e06e2177c2af018a020c08b42eb8af2161c02e42e9873e0e8c1a0406f80de12b40de42e382a6095449742cf857e281203fc04d00fd031e22280c6856b0f5416484a3047d0a3e02b83ae851305740b1815b00ae0d9213cc29d09a1090e25184e2847f113c2714235872a13620e4c1c909ad08be4dc8145085e075a108c44f042108a6024805101fd088e09d816084270124031421187b213820e4c279039208e20e9c48506fa277a0e7c13d044d073625680090951070e2468228837f123411541b7881e12320dac2b70d4d067612986c8832f0bbc416417b864610ea0b0c203004105160eb814503b500c608c80310235057e15a86c8829f014c0b0414580a61072018c031011104c61028298821b0abc086410f809a056a086c1bb01d7086c14c40cf887e01e40d440cb85620462063c2af03ee050c0c881ba81670eec50f40ad87a2137a053c37f0b11017615e805c8143013c3ff408f854a2872035c05b0ab101a601d814e80bb0f4c24f404589ca0b8a01ec1d703b601ac4fc4037853a27aa013c3770ea100960128027031205dc47d402791fe05bc47e4025913e22840b888a2800f0434087813500660082000c001007a11a4012819d004e017c011805b08d20094013805f004606740298006804f009c41f81830fe9009e0c480a6800f00941da83ad000e0d02012c469004e00dc3c2879900be04c2003c43908d20a3c1d8819d0856023c4d5805d031205ec43d87c90fd6200c17480450142102c02f80230f720064004802500d214d40a6821f04421f6c24080ad0a82070404885010a06001c29b83dd06060bf4432405d88d2023c12187e7107620fc0758183082a1fd4182840b00be14e401180c70f6613f4004802500ba02cc07387d2811f023c0c581891069023e0e9883e80bf00cc067403d88de0002017c4330785009e1da83ad019600bc02681cf004e10c40af8340804f032c013802f009a0f0c235803d039e0ed41d689b7083a0d040268289051e06d42ac403d826e01340cb803d05da11342ac82f90056019406b8100805f0514065802f004e017c235808e82bf043c2b341458196009c0af846b078621540268137032e212c144828f028a0c6c226855910a606d61ae824682bf032c017802700be11ac42a414984a21832065c0cb009e01241da83ad08b60d020a2c855109e0c4442540cf881606dc0a540cb8ffe008a047c80302ce209202fc05f030205d43f8405f8ff205ac40c4027875a0ec403280fb01e2033c013813702c2065c1b184690ab2017a01cc10b0cd60512013c06501e203ec1d683b102be009c1ff80cb0aad009e067815f05da052403280fb01ea0a4c144808f004e00e43ff833b07860ce418d81df111e20943ed87b90f92072c1a3809d0c55023e0478800807300e440d415f88d2019407d83c3004e00f2067c3c30092013c11f83ad076a115c1a0402f805a00ba047c88302d6208201cc7fb02d62192017c1b50d1900060008009005e21a41e180390f9a0154024887f0f3a0c643ac888a807300e441483c3005e21a4000800905260a04144828f011e033c3f7804b00b21e7443f831911160bfc29183670fbe22640af8807037e08bc1098473108607540e185470e09057e17f8293050226f423981bc819f057c3ce81cd019e00e4414802f10d2042c144828f060e01943de85fd02261f7c07a8859048a08d430641cd805e21a4183809d0f79057e01c815f08e6088a0afc03905e220a201cc3c3005e21a4000805b009a21fc3ce83190072222a017c3c3005e1e7418f8313111621fc16780010032002417c882902d2201a017c00100120ed41498281075a0124026804f105221fc188830f1116221c01789c302be06f4230834082bf0bdc1d4884302da2162017c829100e0ea40b3885880030a04085828f02be222c18087bd000200bc43482eb039a1f341e1831f06361e74443802b005a) (q (ReplayFast.packedGroup 6 0x8a421186188437086c188831510c5086e43c831b10bd06de44a84b3036e224a101c87d10ce0c4c3cd41c7855a045a0cbc44d047a276c163833504dd002600487fe830b15bc13c408d86ee12141e484c306860f3c51185490a9614742bd834b09a202341398327073905be155899c82370a4c000843d050206f201ec3b50079041615c86e282070a9426840ef8d7e017436c40bd817a05ba061c3d1079e1bf2005c47508c6002a018c3d10c39002e00583890061002e02a811b00aa139c15482db051601bc28584710062002c236838501860f340e380db0872057407783ae81872614060845705d100c60618031020a07ec037850b08e20614081864f01b506160618031020a07ec238806f0a16036c0c28289014d0416061820308b5030e061810504d608a208dc26b09cd041608f80c3818600c417782fb00aa139c1358471093e006c1e140c380620154273826b08e2042c13282d5089a086c24f830080af0f541b04031801600c408d81050206030c05e80c108ea118c238808b044a0aa44ce899103a2015c14383d501aa01c40cb802080af040c1ab805701b50896018811b0407041406082288013004c0048084832b10c41fb418b8df60db437a411b893e11d423881850063118c02a803105b2139a018c00b00aa080c23882e909ce0aa416a826b04ca047c08d803107de062c0ca815a8407015423884e704d60994226818b893e0d7a0c2c18512b222f40c5894a80370734467820311ad003600d800d0111053e09a825080df0aa44d84051855e06cc112811680170de400581fb08da11c419d8051093e053a028c2af04d6264c4df806f06a20144181414f8a160e2415d8993029d0aee28582af05aa053c0c882bb0376042c10d414f8d62053a10dc2af0436087c0658117074a275a15dc2af012a06444e381bb0066021a0e6c1cd12ea0c4c4bc4251827206ea101c31111a5073618c831f12e1062624a81f30781061e21e800082df0d14101400b8016015423a847109ce09ac4c8850b05861ac406dc30504a1032606b82f6801711d4005401588e6181a005c33b08e20cf406d80550712139c154850b05b60a1416181cd0016005415d86b1044e032408d83a106c2029c0b78250830b06240c2818711ad0626462818912d1036e06d82d908b5036e1bc845f08e20cec06d435f82de120206dc38904ca036c24f814f82de11ea06dc3d500a6053c1af80db06c905be254816f03122512254c8b502e2235a23dc47b0785120645e895902ee24c222fc37904ca092c02a8471067611a40538389078611ec22f861d07a20f6c2a4854d0b0e13c42198a19097e1264319445f825207bc3224035806a0bea08fc0cd0bf6047c2fe445586e20ddc378437980aa139a062c5fb06f2185201ac2b1018a00d408b4305860a11540b881871165115618288b702da231a223c0770ccd0fc61f383f1088d080e10189c48783181c0f6849481330efc1de863a8017002c004809886af041408180bd01c10cde1df83c107761a0a0e3c33706ae0c2c0e38022872f013c1aac02d00c5015602a84e50451087603c80750cdd03ae10e80ea860f131c100897e82ff05fc1cb830702d6060c1aa439782fe062c0ba8354860f22a40bb890c82ff0c1c1cb816702fe0d521cbc93b02d2231a183c91f122205cc456430186020c1c0b5818311690c1e4558177121d0c0649288d702d22512128c251125e24cc0c588b084a3094445f8175117509460bb8173129908a6335860f024a17f20bdc3bf04f105861cb822880ab11d402a40a18562042c4c78161053101561ec844f00aa0ac4272845b0d3e260c06083a3068205ec050845682f7113c1ec80550562139422d898307460f0c22f834104a2058c238846d07421a7c03981970142009422a82ef05f612a4013837f089e0c1c09a821b028608840d7817b060212041fb8309070a25644a9831f117912a6096837f0c1a182421984ec88ab13942548455045210cc45f8933013e054c31444a988d204b41cb86130c0e186c30a81410c11115e08280fd06ba0e12128c44d03b108a622b870703de18a20e8c135038704ec0e1405588ea074422f8251056213940e8845b13060e8434f80c102160f6426384ad04520144024805500a611b4238838501fa0da426e810d035e0dfc183449f87020ddc32942518596094223ec3770de90c06158810b089e13742168131060111de21984c086ff11dc0f9837e88ef18240f3860e86ff07a434e41c387ea0f9c0e14141831e121421f814083a30744165847683a311d40e8837f078508be1bb861483a3117c23b809509ca11c424f83890d3e02240148033045e074423e8306893f139423b809508e20cec1e1845b0d3e0224014847b08fb11f424ac68b03de183a23ec12d03da181a23dc959117a0c644aa447789ca073434f845a88e7286c30d446b8dbe1a2a013c37f004d08be227800b001208bc04c4469877e0ef41dd876888c30dc4369445f89ca0b2422783d909c6117c22dc64d08b617ea22fc2010562030413381be88b704ac307439783ce07b434241bf845611ec1cb81be866310fc152833088af07a40f1861e88ab1cac3a386310e861b7c389444585721c02220c49513b6045a208c40f091d102620484110e81102624384088577005415d443b810602fc08b40158036005404c420d88fe) (ReplayFast.packedGroup 6 0x71424d85e4820b04dc0b288311056126c0cf85d8802f04dc00b8104813b008c032c137026a018442087f702d6205a030c137026a05c40b98804802f003c00b80608047008c15682a90b6a01940ed83e707ea123c0078135003a021404e4023827204ec0118298813b02740d181a112350276474819f11e50196000898f0552019404e82d70455024609b8135012108ae2cb859b07ce0fd409a848f027e08ac496409d8b3609740338137026a039c2338921127a05944a740658002263c156800f003a021411683f100ca23c404e8901001e084a116c001131e0ab4007801d010a0fc405180a911c60cfc09b80a911da04e40eb88f7038a17a409185b08047003c00b801d021602140114187827204ec155814f030e0a62115c5a5090e166a111c2ab001e04e409a801d03f60bc20d4c5810b0a145c29581a904ee0b42110c1210b59086e007801d0111076e10d81db0be1086e243821a843f175c24385e283ab042c0ea421b891217da0edc4850bd9075616082ad131d01f60ed807d03a9085e02688cc807b000c14a81470372116401e42118402099c115420393de02564d08a2280e30644040809500e1078e243825b03090046008822281430044050403d802200f203ec01100f9077e0088442832700440c94021802200820e0c217006d060637682a50d1d05ce0be817282f316e40f185b482e305c4001817d0fe505ce0b288268267012425641058006205c3fb81690f0d040e18c83c2800f0044003802281bf126408240118b92004406f40458582040a008c0110b9201142e885bd143226bc0ef4011826600440b7c1fb02dd052e4f98a18820709944e84011802204ca073c57101ce05e40be81651275039e0b981670301011e50c803f935e288a008c1c100220f940a585c901ce00fc0e580470b9a0efc2db81030b0614fc0efc5d10b8a07361e88a22839709ac11641c1808a17220dbc54f06e227d20cbc2c3032b07e416d4175855a26720a3c295028d05ce497816b129905b6134899282ab0e7c1b44091923a24a40b88914808f02440234133826617220a3c0030375037e06f85c081cf172407385ae82870ab416d41338b5604a42ca40e782461652022c04501bf04b42ca40dd80aa0842022c3d9089e01142e040d18a9e0e044fa40cd890a0292064c25502a624fa052c29d1419027e151898713dd024624280908137054c4a14091890e17ba035c9f309b1019603280a5015623c2032c8c10152227202fc26b00dd016e1558a1080b3073418b8321063a25ca026c30f062a2342023c5f9091217ca021c31b11a901061fd89e2807f0f941f9848c8077099c0644005855a2882001c3c3000a00ec17e800308e20942001c003007611c4440403b8076001400182028077001400182fd04de1e4c188878e805b033408f86188033116c3268618800b000c0168355000a0be401d801910fa086c032804d103e03ec0ba88508033001401d802d05f20d54026804100ca00fc00c8866807f0c441878841110a03ec01f40418006001401d802d05f20534205814706aa012402681b300860c4444687cb0f760ca4020404390ce207410d83a902ea2132002c00500c9006640e8171107100161aa80490756006400184cb0766132409a8005008621f4202804707ed010e1aa8003009a207c0ba885101f6010a002c355009a001418a831100b6092c0ba82830522208c40e80f700b1016e1418291008603ec07b884d00b31034115404380060bf410d400586aa0124001800508ca0eac1d98340800b0d5402483ab009a000c1d980050086011e20f834080870a2c14a81d5108200fc135837e807f209c0b68856800b0a2c14a8355009201340ea80190996132409a83f7080a050c420899102c1000e0018397007d000e021800500060bf4433404380060c8417e84c9098e218c021829310e1010e25b84b1109a0884436403f80060bf43c74003826a132426582ed007e0fdc214841307560e941d98297082a0654001831f07f20b9c1cb87830f4e1e8c19d87770396010c099846f0f3e10dc22585630aaa11e43d2817504421e2a021c1710f0d00fe001831b063e103c20583f905ce0cec021803f00b2016c027877d0f061e5c3cf87a50eee105c19c87a3086e072c02382bb0f4d011e0998479046e0f7c28a815480870f84186840f072e1e5c3d2835b09621e9a020c09d0c25000e0028003072e1e6a002c135080a0a02001c31d05ce22140b9822111260ff402180030fda0aec44a844d104e08dc14a828b06720cec44881df0f96072c34d400385760a2c1488233049201ac19d8339069e1f2c04f8891026a0654205888d086e0aec44a84190f9608f40e087ed0442224c23c8003008e1512001c7cb047a07043f680410522000c00280910a0a08c406880e301ce1f7410f819680870aec44a8221112611e41fe82e700b2143c1ae80df0afa104c19d882711221f2c09980430396037411981550a22144c2aa8503086e223402f87bb013626b206ec0f301b905ce42b81b70a1e10c40b98826836f215c264828b0522091c12281b70992131c2168272848f1134123806a832b132c26482ed03290b6626484c7085e129215dc4c9098e0a4e216835b09490886264822108210a0626584c905da100a139c35b095d09be18c831f10bd080e17e820284a321d418987a8844b)))) (q (q (ReplayFast.packedGroup 6 0x2643054041802e116c094865302521964328814700ae192200bc121056600d40fb80170586279402f816d0269005e00b8035013600c43078615012a00de01b861a802f00d404d80751326017c0b6824b08d2005c37a86cb008e1c0a00bc01700aa1bba00bc0410d6a005c362404187a20ddc242804103461ab203ac12d006a026c36c80750dad026e0fb819107ae0b2c2288569048612840a24075825a1b441bb83bb02160f440d183db0d5e15244c28587074a28644c486be80a7034c0074035806a01d4029809b01a307ec02d850b0062187430d85fb093e02d630a860d090a095c020409b80ea014c3058613077a186c2fd80990a9e0e442bf8543016a185204cc61b01a217ea029c035056602fc04c805280eb00d409480750136194c094814783f6016c285865b008e192a04dc2ef056602664c280c104d602f434f83a1073e020400780d501fa013c1b481bf050a07ec4c84075825200d4029865902521944324865300af0ef42a785830a7e04a451183d106a6196a029c03500b600d423480530e061bd41bb83d107b615242c38a190d9607ec0ba405380a61bbc35981470dcd014e234805300ab1af437b83770912153c0d1857f0722150c0354053806a014c35a801703f605d4362405387a200d40a38a2303f615240ba858714321ab201ac45b006a02640908053130a02f434f83a1073e020400780d50c1e185430d8377090a09e42c1853f00aa0c2c1b48497094605240c240558062288a029c03500a602643058609056e186c1bf807480a7183c01ac12d08b6048402b86d9029e02f434f8081001e116c4c2812d0d9e1a7436883a3056a113c02a86bf03ba014c366803505e6026a0a7c12d0dae04b435786cf025a1b444f785830a7e15fc2a1848b077a0ddc511839100d70d2c17983c280af04b436783bd0da21a7415f80570d5e051c36b405787aa0f440908985017a1a7c1d08081001e0354185836900d6015a0a3c3d1040504ee1bd84890981020e041800e816b122405a80b28187064426382cb08a20a644cc8021010f090423f83dc810b1bec37c8617024619cc0a3813b059a030c1618087055a07e40ca81751322092c0428455024a1ada0a3c13b059a185c09180c30ce61394002413b8df21b4c096861682430acc21d40c38da61be430b81230ce6185c061812080d7125c1b5806a808f0f4402340c3810e0efc22a805b01861bf41ed85490b0e07ec50c81750d8d04de2728448826b0644231846d028a06ec1f0814c80bf07d402f40dd85960372093c1ad03620a62042c0850df9048635286e90dbe1a4a082c0c1020102fe05f8083038d024626487d0810f1be430b81290ca9021624d86c680eb121c0a3401d80020072032c9eb132a2862019c30b00ad00861ec823e803b064413f82070376049c019800e802f0efc4f68a18800300040ef400f80420006000800f00ca021a007c1c5026e04d40eb80e68003000410d81c5026e04d40b880e707ea003c249801703b6254200bc2610001003e0078001055e0412007c00f0002086c0e28137026a05c407383f509260782007c13502e2070a000c1c5026e04d40b880e707ea000400b859f0bea003c15982b10bb605cc03a400f800205c4007813b003a07440e28137026a05c407380170b3e17d400e85db02e60fd403ac5eb092604fc0ea891a803b071409b813502e2039c03a814e802f071409b813502e2039c04880170556119c0a7400182e200741118171003a04842fa8171003a066400081c5026e04d407383f50bd6124c0ea825d02ce248a03ac467012100760e2800f003a005c2ed80850b3e16cc0f7807502f104160cf810482e305c4032c091038a005c15580650122071416a8186843707b400041e183b6246c0b3c1c5026e24d40b389508123071404881d787da0f9c21a41d5890e17aa082c221020907460608226838b05c40fc85b90b9605c40fd85b50b261b7c2e141a3877e27fa066c261019906861578306833f086c34f414784b6029209cc2070db5049e0fb898c824b0efc243856f0a9d03ae058811481d30eb42a5404d862e0132056c283028d018612780e8807b000c075401f8cd6108a000c0010b6a04dc09c81e1003e09f415582b31412018200fc00f003e07840b885b9007a2792043c1270b2500f6161803d033d01862d885e7024a17a2000c5b50002079c0f4859e8003078409a81390556053c0dc843d00020684007801d010e01840f485a50b4e16742d180ad0b4101860f081d505820b842338060834304e409d84c7058a0a620b2c2cb0531024609b809102ca24e40b5895e82cb05940be8948830f061c00b4105820a16420cfc2c303ea061a0bcc137026a239c475816711dd05ce0f981ef0bb505c62df8593025a171a078c0f101f60d8a032c14f08ce0192090c2af03a104160908592813b0f14242836f0309005e00b82c50b9e0fd400b82c505820fb4253809d058605e424d8137126e054c2dc409d802e0b042dd4023924625440cf896c802f0f9c1fa80230506005c247809d05c2076c09a880d108e067c44d846702fa224a04ec135002e0f9c1fa8023091e087c4068847026e0594417401780460a0c16d809d04d609940118017098e173a00bc3f5098e0fb42538137026a005c082883302ca204a082c137027204d422e846703ae041440587f31022) (q (ReplayFast.packedGroup 6 0x1a6205ac25d08ed01060138491002a038405a86b508d21bd40a484870afe146c05c80410d8902e635a82ad0171038605a80e081d307e40ba40b9827e09741348441124502d61e1802709220dd400a80b5055a03a424480b909ca15dc4bd838508ca0c9205cc489017202c40e3807301d60e4c1e8870306621bba075c37507760f6c0d1854b01d61bb2074c6bb054a27ac2c1853f05ca0f441a986bc816f0c2c0d640b5878602d409180150cee0d4c07440b5804e18442fe80b50c15016602c86c4816b02dc05c4015802a02d434540eb85e60cb205ac0150dae1b3c1e18a1b0b0214f42c1853f087e02d436840dd92ee01a449640b989120974219813b0431010614f813f144900d615a84e6802b00d40208027025a182c12d861b002a10fc243857f0a36062409f816a816b0ef417982e507260caa020c0270dda1acc37380410afe146c245829b03da04fc12c821504ea027a010c2c90041010650d817b00821aca059c371049e046a03fc36d0345009e01383bb077a01fc02e866280ff009c1dc8985066d0116367812d0c2500d60968606804f00d4107802700160d3c1e7845500fd009e06e8035008a0f4403f8027045d01fe1ed854b0af600dc09686d70d1602e436840458db204b430e4035806a0744107803b0552127c026803f039e09940d582a507a20114094865300ca192a022c0b50bf500d601a820f00fe002c1a78044806b033c059820f00fe00d400580eb0bfa1874167858b0af6260407040eb81d60a940918679059e162c2bd89eb01c103ae33381230c0d02ce06781d708fa1c0c0a580b30d95038630a81230ce102e615286c0808b02cc0228385020902ce135816680ff09ac026407b82ca0874347405994321bda026c2a9032d011634f800d07de0382021c935118605dc4ae403f83f215da00dc01b024a016402680428077002c01a805d00620f3c32d8653057e00fc502403186a6116a005c085028204f401880cf04d60ef41548035002e002c0eb804509860afc01d810702460a9c3038015031e01ec07585828017005c01880cf077a00d40b0807f0386052c005868880ff00d401880cf002e058415f84c50d3e01cc060811104d6038c1de82a9059a063c0c08a1b0dbe10fc03f857f0b021854097839b073204242a1853d090a143419980b30a0e0bd405c41818062033c00b8161077a11f40a5800b0d950586381861d0dbe1a62075c4f301d601fe50d82a5087e0582022c6790246187201dc5fd0cce1b7c33b400b85520b0406b83b70076011403f800a827b050401a80c5002e09ac15486130d1e048c0f2818f0cde030434f86ed03021b9c03989eb0b02145c06781a50dde04f403280930d8503a633c86670ce20f4415280e905c9075e30d81230ced074632281290c0d073e32c81290c3506ae30e81290cb505862bc858104f6145c0fe81cf0355050604281d1006a04b40ea8469044a031430980170562030408b807302c218540a0860683ab04b430d41d18d9e00d436b801708d6183a0e1c3770d21009e0968026806b1aa401a81c2838b005c0468084806b182435086a306ee023435281c5006a0e343424127930a0e94060810b04d60aa4160820102ea049c04941c587a20d4c35541c38d3a04b4304419f82a6067a0e0c257068d069e129809d893a02720cdc1ff053e14a40cd8519080d05ae14f8a2702d5066e26185270a5209ec2bd819a82d70ec40d3416982d222bc4938177122505a60b4816b030622e20b4c94702d2236a0dec695027e1ae20d8c40912dd06b61ea805306d106a62b684c0827713d409d419f927205744b1419986f61d4a030c06109b1065613884f6830b099c0b3417184da25ba0b3c20107d5055e15c81c0824b006c02c82168133042c159809882371274092405d80ba05c2061c1f70185017609580c5023601743698373079e061202ec35300b9046e08d80c50dae1b4404686d28237016c02ec12b0252183c02e81290c390176062808502520dcc1e8861b02ce0ef4094837307a20f6c2a4858700ba18342a5857b0a92161c0ab82cf0236182209bc05d059e1a6a062c1710063116c06281790062196c1e880170c8a196424f838c8063031401883d7026e116a0c3c2c70ae9001e0018006830b1b5c1c6868a82f30f5c09b411b84ca046a0b9c9dd0a9d031622d8353018a05c630981290ca103160628647025218220b6c14b0d95031601880170cb2191436f85fa806304a400b80c50062186c0b3c38d0c0d059603c8446820b09ac082411b83ea01ba01ec99303220b0c0fa811b055600f2086c29b035102b6056810c82970f440a540078322001a0abc60b0dc2186a00ec2c104d20b72003c157003a001c14c401d8412056400e403d807a06e2057c28d015e064a0b1c3d7048504e61f1899681b3036409c414f8e7a126c39741498a9e1bd20a3c3ff037905160b186b11416056c0ae828e81a30d2408b4099898e06440b2409588ea11c406d40838b521cdc242873280eb0e844e440378c2a00dc30740578102014e06a805280ab0204041404781aa0d8402780fe8083122c3734017806a005c112802d0bfa0aac02d81fb0c3a186c4ce860d1432162c2bd89810c2900d600b8225005a048c02d8679055607ec4ce81230cd228642c7853f07a2288c33840178082005c30983bd006a116c04d80d10062) (ReplayFast.packedGroup 6 0x600380bf00220214000801300760bec0fd81750272053401280330036019a012c011010a018c01280bb01a603fa019c0070022021401d81fb02ea000409c8013051202fc17d80390037108406a830b00660e8448b80f5003500e605f81fb02ea04e40a682b302860a1c01e80e6804b0acc0c980550371004e0058001000e02fc02d81fb02ea1244204815d0272053421080e701f605a2000c007017e004404282b3000200e405d801300aa064c4cf807501da07ec50089be8027000400889f7010900060058013000e00ec2488409002202140fd8175017e0acc0ad806300ae092c07c80f30232045c1d083b9010212b402a80af035a037c10583090002051c02e80430146009202ec00b0c5e18b431f8641083618d202bc013000e02fc03181fb02ea056c159814300ce0a1c01e80da8027001c008808503f602fc009404b81aa03dc02781190742055201ec467028d004e0098175028a02dc1d0891701f203dc04a80668077016c003403982420acc08c811700ae01d2018c95b01562362013c489090e1bd2003c00b0062139c0138007049a102424881708063009c008809b0109009e01c802700161cd43ae80310afe13c4204800b0eae1cd43a9837b016900e6005862f001618b431b82b70c7e18f412d81e7013d009e00581b50d721a9c01e86fe8023009c0018011056209ac0cb40038006009c00a818500c9000e01382b100220d3c08581910006005401d82ef03ee030c01c83e909ce258c05180ab120e084c470403f83e20172013c045001600441a78027055a01fc01f8197081212441f480390496020c0468441009604fc495408d804e0044161807f055a0014043c0bf0171020e005834f00721dc43b680830e99012e00582a30e2a1c8c394848b078a012a041c36f07a627c203fc02701d2004202ec2a305a202941c7819a804f00542438051004e005402e806b04b601c403ec00b0dd501c60f8843f00f2043450d406b80161a5202ec00b00a2009c00a806b088a096c03883c900ba1daa038c1f3014901ae008834f0105017600583d301a21bca025c2eb09a1004600580110d4d00ee005863700ba18f2008c03b009601ac0228011001609ac060834f07d200e421c80c90d9101ae00a806580b20194013404b801600ec025817503f6061435c404b801600ec00a80450562030410082670422024c379800b090600ec02280c1056200441b383c5037e012c13c85790b0e2814380405180161862025c00b09ce1d7c31b804b09320c8c028896280b3002c379401180160044379403780161d5a008c03b0022011400a8065019e009a008c011006d012e00587170c6e07940c78485074d00de01d81850089004601d834f002a01640328027058a02fc02280c104d6264434f8439010e06cc04082050022072c01b848d009610040bf406580161b240ce809c80bb002c0d3863480b30acc085804501821a7c0d08267035e024a022c00b0d71010612781c88077002c01d8015036a1a9c30c803d83d6096c04f86f28077009c005820f002a00ec20486a70c321a540f2818f011e1baa01dc00b069e016c0fd8409092205d41f4803912c2186405180a90156241447c813311b900e600582fe806f0e1408040318016153c4f783c90ecd009e00586d4802f002c3ae40158dfe002e0058027025604b42fd400b804e04b400a80170c2e002c30e861502ae186a013c031006e009a018c031002a0aac0fd899d004e048c01c82a70016187430680650c2900de088811e8063009c0888228804f00dc08f8037007200ec020805d0062021402281f9001619242858387014e136c1f48889004e0ab40cb81f90586042c0c882ef007a031c09880ad010201f404b80a0807700e401b805d00760116005803101d602141df81b68083116c01bc039008200dc338800b0cf200541558017010a0efc1b681fb133a052c3344037802a01041558039008a065c02f80210496005400b8455010a0f3c1df800b07b615242a5854d0b0e15ec278803713de02340a78572808b010401c8015002e02141e783bf0016011437786e706da01fc1ed86b30a92049c02c4045802a005c1df800b008a1bdc0fd845502ea052c36240598b0e04da022c1c50029010601c8041002a005c04282b3079e0efc00586cf0da20db41a1807f07b61abc2a4854b0182161c28e80ef0422120c03540418cd6181201cc0390c36075c0948659002a005c36b81fb02ea11a40c5816c8073002c381403780160162001c10b0182099c0498003030d001e159810b00e2114c0fb8191058e02440708159000e00040dd402183ea05d2005c4c706a6008401382af00160b2c0c88039002e010414c400b80420d4c0058469079e0dc402283db0a9615ec01b812d0dae0234368408382160acc0208098804300841a986af025a182a03fc3cf00fd00c60628017002900861a98031002e041c042820f0546020c0968455077e078c059849700421832041c017010a0f3c1df84610106283a020c2cb08a2038402089b8820f07541a986d68063005401840eb879e0f4433240e183ee266206fc0530dba003a01dc03b0c9103461b780de80830b64020403b841e00ea005c20f00150176071805c817307dc09a408785660342020c28d010d006e00d83c2802b0104348801506a6010401386870d2e27bc2c1853f039a))) (q (q (ReplayFast.packedGroup 5 0xac434f80c1002609ac1ac404184d60ac416f4013806e03040658003002a01f4035801300e100de00f826b00d601f401b803d8dbe005200cc021003100de015806f006100b615e8060803b0af412b849b038219b42b6838b0699003e03580010059002e02b83c700b1000600080570002003c022800b05560a840fd805b133a00cc00a8043007608ea007c05100be00c40f4816f006e010a000c0bf003a0aac000801101821a7c4c2812704d6021404083a3017a014c007810501fa012c02481bf040a109c0ee401d80a20aac0fd801d00b62884019803103d2010c24d819e8077126c15e84c5049e07fc2c3851f008209ec26b8239006200ac0c68150806f09ac02681fb00ee10e4171402580f201f200bc04700a9000e001801f00cd000e1dc839f0742005c01b803d010e00840418003018201cc02e80bd002612140128055008e0dac01d82f308660cb40d44025810e020c0398024807f099c01f40878c9a019a041c69f004101961e280cc809f0df412b849b057a12140e081d3032a15aa015c1f9006100a60158029038d004e1308012807f080402740138106092c01f801304aa01941008225009f004406082b107d61a7c4c2808501b206fc1d0839f01ae01541b4804f01f9020e071808280ef0144060805700b2005405883c5054e26042c184f3022a01dc03e400b801610aa041c00b04c501fe005815e80eb002c32b406980161c2a033c00b0c6d0196005874480c7002c392405d80161d6a02bc00b0ce9010e00586c8807f002c32f403d80161d5201dc00b0ea500e60058710806b002c3944007930a001a019c00b0e0100c600586a6804f002c388841d0e4d008e01386b5090a1aea010c00b08121244018802100022764011403180220214010800109ce11740b189d904da00c2010c00b004200d407d824b000212442048033007625f44bd8039007a1c6c39c86390ec61d843b281f10572027a01ec31b137625da01dc0330042004404284d304d900d6005803300021244204897d11be0f0c18f818301b900ce0088085004200d41364023803624b2010c02300260082011c02300022694018c00b00261244204801b1245008e0058011010a00042488409006a093401988c912d60c7c4b2846d08ea01a4011803b064200c4313403b801600440428001006a09342048491006623244b5831f12ca00ec27580fc8077002c204849101ae0d7412689670066232418c896a8073002c0cc87568067002c3a9871b0e7218e43b1874902be00fa012c00b0e2e1d5c3a9875d065e1d52010c00b092206c200dc00b0379004e005826108490006003800113ca008415982c3010d) (ReplayFast.packedGroup 4 0x65c2388017000e25744ab810311850066028801b0032089200dc01f0007014400d803f002600440008015000601fc032805880370144158864d00ea016400a80290a16010c2bb8033090a013c072801a80530144004864c804f010424381728043126c24382a30059007603581e5031e00542a8807c80370df400e40178676113419c81d88023004400081ef00d5004600f81f3000700840018984801b0144004c02b00fa07ec01e806a800f014400380130019001e0048017000d0036004826c800f000c00382248013010c125800104d600240f781e90072005403482a3090e00342bf851b09e2101c0be84bb0936127401a817900c500360008026801309ac00089a50036003400880090002269403d88e6802309ac00089a50036003402180f503f200ac087815312120024472811300ad0036135800101ea042c15681c70052245c008849100460e841cf83a5010a0034044891b01e2083403682d30531006e13580010035005e07a80fb008e0b340288083007600444c2808507420e7c00980bd002d011e166822480830e0c1e1400f801e007a01dc2cd004100de02280430066139c000806b053e00dc2bc801513d6016201bc2bd0936161c11a803a805b00b41c5839509a200ec2bc4013806e004c1358041008e11d40a14047806e)) (q (ReplayFast.packedGroup 2 0x1d4001801900120ab42bb804500660054010800700850016000800d000a00740184007801a05d403a8045002a01f41e4802f000d002e00c80510036005c0ba8057000200540358045079600942a7858309e6002a00dc00d0031005e2858018800f097c013400580a200040098175004612441568011000a) (ReplayFast.packedGroup 1 0xa200641a9800300ae003c012811d00ea006400080110012004c045800b006e23d2001c019000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14658 : (runProg 6 (evenMask 217) (s14658,get4 s14658 0) p14658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h103 h104 h106 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s14658 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6374,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u93 Z1281 93),(R u113 Z2550 113),(R Z4754 u72 72)⟩,⟨⟨Z281,(R Z6600 u64 64),Z281,Z281⟩,(R u93 Z1487 93),Z2942,(R (R Z5158 u102 102) u106 106)⟩,⟨⟨(R Z614 u80 80),Z7113,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1763 u102 102) u106 106),Z3384,(R (R (R Z5306 u15 15) u79 79) u112 112)⟩,⟨(R u20 Z1004 20),(R u60 Z2261 60),Z3877,Z5978⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6422,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1348,(R u113 Z2603 113),(R (R Z4803 u72 72) u100 100)⟩,⟨⟨Z359,Z6736,Z359,Z359⟩,(R u29 Z1506 29),Z3042,(R (R (R Z5226 u15 15) u79 79) u102 102)⟩,⟨⟨(R u16 Z791 16),Z7517,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1838,Z3575,(R (R Z5479 u102 102) u126 126)⟩,⟨Z1111,(R u109 Z2314 109),(R (R Z4022 u72 72) u106 106),Z6014⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6472,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1401,(R Z2757 u56 56),(R (R Z4897 u72 72) u112 112)⟩,⟨⟨Z497,Z6824,Z497,Z497⟩,(R u93 Z1580 93),(R (R u60 Z3078 60) u64 64),(R (R (R Z5248 u15 15) u79 79) u100 100)⟩,⟨⟨Z908,(R Z7587 u64 64),Z908,Z908⟩,(R u103 Z2029 103),Z3708,(R (R Z5645 u112 112) u126 126)⟩,⟨Z1148,(R u45 Z2333 45),(R (R Z4212 u15 15) u79 79),Z6090⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z6542,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R u60 (R u20 Z1431 20) 60),(R u120 Z2873 120),(R Z5015 u100 100)⟩,⟨⟨(R Z564 u79 79),(R Z6883 u64 64),(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1656 u80 80),Z3261,(R (R (R (R Z5272 u15 15) u79 79) u100 100) u112 112)⟩,⟨⟨(R Z986 u84 84),Z7685,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2237,Z3818,(R (R (R Z5769 u100 100) u106 106) u112 112)⟩,⟨Z1201,(R u113 Z2506 113),(R Z4336 u102 102),Z6218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6386,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1293 93),(R u113 Z2554 113),(R (R (R Z4770 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6648,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u93 Z1491 93),(R u60 Z2962 60),(R (R Z5210 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z7202,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u103 Z1808 103),Z3427,(R Z5422 u102 102)⟩,⟨(R u20 Z1008 20),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3881,Z5986⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6430,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1355,(R u113 Z2613 113),(R Z4815 u72 72)⟩,⟨⟨(R u16 Z367 16),Z6795,(R u16 Z367 16),(R u16 Z367 16)⟩,(R u93 Z1527 93),(R Z3048 u124 124),(R (R (R Z5233 u15 15) u79 79) u126 126)⟩,⟨⟨(R u16 Z795 16),(R Z7556 u64 64),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1943,Z3615,(R Z5502 u112 112)⟩,⟨Z1119,(R u109 Z2318 109),(R (R Z4054 u15 15) u79 79),(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6486,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1412,Z2787,(R (R Z4924 u15 15) u79 79)⟩,⟨⟨(R Z507 u106 106),Z6836,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u93 Z1592 93),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5253 u15 15) u79 79) u112 112)⟩,⟨⟨(R Z931 u84 84),(R Z7622 u64 64),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2156,Z3758,(R (R Z5667 u100 100) u112 112)⟩,⟨Z1161,(R u45 Z2337 45),(R (R (R Z4236 u15 15) u79 79) u112 112),Z6146⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6550,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1445,(R u120 (R u104 Z2878 104) 120),(R (R Z5061 u15 15) u79 79)⟩,⟨⟨Z569,Z6956,Z569,Z569⟩,(R u49 (R u1 Z1675 1) 49),Z3318,(R (R (R Z5279 u15 15) u79 79) u102 102)⟩,⟨⟨(R u20 Z992 20),Z7712,(R u20 Z992 20),(R u20 Z992 20)⟩,Z2241,Z3854,(R (R (R Z5800 u102 102) u106 106) u126 126)⟩,⟨(R u20 Z1207 20),(R u113 Z2512 113),(R Z4402 u112 112),Z6254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6396,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1321,(R u113 Z2558 113),(R (R (R (R Z4774 u15 15) u72 72) u79 79) u100 100)⟩,⟨⟨(R Z323 u39 39),Z6660,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1495 93),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z5215 u15 15) u79 79) u106 106)⟩,⟨⟨Z671,Z7495,Z671,Z671⟩,Z1821,Z3500,(R Z5438 u112 112)⟩,⟨(R u93 Z1070 93),(R u45 Z2302 45),(R Z3978 u72 72),Z5994⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6444,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1359,(R u113 Z2617 113),(R Z4838 u72 72)⟩,⟨⟨Z459,Z6806,Z459,Z459⟩,(R u93 Z1532 93),(R u60 Z3054 60),(R (R (R Z5237 u15 15) u79 79) u100 100)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1948 u40 40),Z3639,(R Z5593 u112 112)⟩,⟨Z1132,(R u109 Z2324 109),Z4134,Z6050⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6500,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u20 Z1418 20),(R u120 Z2822 120),(R (R (R Z4928 u15 15) u79 79) u102 102)⟩,⟨⟨Z536,Z6842,Z536,Z536⟩,(R Z1628 u64 64),(R Z3181 u64 64),(R (R (R Z5261 u15 15) u79 79) u106 106)⟩,⟨⟨Z936,Z7640,Z936,Z936⟩,Z2198,Z3763,(R (R Z5710 u100 100) u106 106)⟩,⟨Z1186,(R u45 Z2385 45),(R (R Z4252 u15 15) u79 79),Z6156⟩⟩,⟨⟨⟨Z244,Z6564,Z244,Z244⟩,(R u29 Z1469 29),(R u120 (R u104 Z2883 104) 120),(R (R (R Z5066 u15 15) u79 79) u106 106)⟩,⟨⟨Z599,Z6977,Z599,Z599⟩,Z1712,Z3333,(R (R (R Z5292 u15 15) u79 79) u106 106)⟩,⟨⟨(R u20 Z996 20),Z7734,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u60 Z2248 60),Z3861,(R (R Z5868 u112 112) u126 126)⟩,⟨Z1215,(R u113 Z2517 113),(R Z4462 u126 126),Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6406,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1333,(R u49 Z2586 49),(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6678,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R u93 Z1499 93),(R u60 Z3005 60),(R (R Z5221 u15 15) u79 79)⟩,⟨⟨(R Z720 u80 80),Z7506,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1828,Z3564,(R (R Z5464 u100 100) u102 102)⟩,⟨Z1095,(R u45 Z2308 45),(R Z3994 u72 72),Z6006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6456,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1382,(R u113 Z2708 113),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨Z480,Z6815,Z480,Z480⟩,(R u29 Z1557 29),(R u60 Z3066 60),(R (R (R Z5242 u15 15) u79 79) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7577 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u104 (R u103 Z2009 103) 104),Z3651,(R (R Z5612 u100 100) u112 112)⟩,⟨Z1142,Z2329,(R (R Z4198 u15 15) u79 79),Z6078⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6514,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z1424 20),(R u120 Z2868 120),(R (R (R Z4935 u15 15) u79 79) u126 126)⟩,⟨⟨Z554,Z6866,Z554,Z554⟩,Z1650,(R Z3234 u64 64),(R (R Z5267 u15 15) u79 79)⟩,⟨⟨Z980,Z7667,Z980,Z980⟩,Z2220,Z3774,(R (R Z5736 u106 106) u126 126)⟩,⟨Z1197,(R u109 (R u103 Z2422 103) 109),Z4322,Z6198⟩⟩,⟨⟨⟨Z263,Z6576,Z263,Z263⟩,(R u29 Z1477 29),(R u49 Z2895 49),(R (R Z5072 u15 15) u79 79)⟩,⟨⟨Z607,Z7034,Z607,Z607⟩,Z1737,Z3351,(R (R (R Z5298 u15 15) u79 79) u112 112)⟩,⟨⟨(R u20 Z1000 20),Z7776,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z2255,Z3873,Z5962⟩,⟨(R u120 Z1236 120),(R u49 Z2525 49),(R (R Z4668 u106 106) u126 126),Z6358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6378,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u93 Z1286 93),(R u113 Z2551 113),(R Z4755 u72 72)⟩,⟨⟨Z290,Z6630,Z290,Z290⟩,(R u93 Z1488 93),Z2946,(R (R Z5176 u106 106) u126 126)⟩,⟨⟨(R Z616 u80 80),(R Z7127 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1765,Z3385,(R (R (R Z5312 u15 15) u79 79) u126 126)⟩,⟨(R u20 Z1005 20),(R u60 Z2262 60),Z3878,Z5980⟩⟩,⟨⟨⟨Z35,Z6424,Z35,Z35⟩,Z1349,(R u113 Z2604 113),(R (R Z4804 u72 72) u102 102)⟩,⟨⟨(R u16 Z361 16),Z6742,(R u16 Z361 16),(R u16 Z361 16)⟩,(R u29 Z1507 29),Z3044,(R (R (R Z5228 u15 15) u79 79) u106 106)⟩,⟨⟨(R u16 Z792 16),Z7519,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u109 (R u103 Z1911 103) 109),Z3589,(R (R Z5489 u106 106) u112 112)⟩,⟨Z1114,(R u109 Z2315 109),(R (R Z4030 u72 72) u112 112),Z6016⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6474,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1404,(R u120 Z2764 120),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨Z499,Z6826,Z499,Z499⟩,(R u93 Z1581 93),(R u45 (R u29 Z3115 29) 45),(R (R (R Z5249 u15 15) u79 79) u102 102)⟩,⟨⟨Z927,(R Z7596 u64 64),Z927,Z927⟩,(R u45 Z2084 45),Z3710,(R Z5654 u102 102)⟩,⟨Z1154,(R u45 Z2334 45),(R (R (R Z4218 u15 15) u79 79) u102 102),(R Z6098 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z6544,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,(R u60 (R u20 Z1433 20) 60),(R u120 (R u104 Z2874 104) 120),(R (R Z5022 u102 102) u106 106)⟩,⟨⟨Z565,Z6896,Z565,Z565⟩,(R Z1657 u80 80),Z3263,(R (R (R (R Z5275 u15 15) u79 79) u100 100) u126 126)⟩,⟨⟨Z988,(R Z7687 u64 64),Z988,Z988⟩,Z2238,Z3820,(R (R (R Z5781 u100 100) u112 112) u126 126)⟩,⟨(R u20 Z1202 20),(R u113 Z2508 113),(R Z4362 u126 126),Z6226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6388,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1299 93),(R u113 Z2555 113),(R (R (R Z4771 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6654,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u93 Z1492 93),Z2965,(R (R Z5211 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7489,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u103 Z1809 103),Z3456,(R Z5426 u112 112)⟩,⟨(R u20 Z1009 20),(R u45 Z2297 45),Z3882,Z5988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6432,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1356,(R u113 Z2614 113),(R (R Z4819 u72 72) u106 106)⟩,⟨⟨(R u16 Z370 16),Z6799,(R u16 Z370 16),(R u16 Z370 16)⟩,(R u93 Z1528 93),(R Z3049 u124 124),(R (R Z5234 u15 15) u79 79)⟩,⟨⟨(R u16 Z796 16),Z7564,(R u16 Z796 16),(R u16 Z796 16)⟩,(R Z1945 u40 40),Z3619,Z5521⟩,⟨Z1120,(R u109 Z2320 109),(R (R Z4056 u15 15) u79 79),Z6030⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6494,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1413,(R (R Z2810 u39 39) u56 56),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R Z508 u106 106),(R Z6838 u64 64),(R Z508 u106 106),(R Z508 u106 106)⟩,(R u93 Z1594 93),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5256 u15 15) u79 79) u126 126)⟩,⟨⟨(R Z932 u84 84),Z7636,(R Z932 u84 84),(R Z932 u84 84)⟩,Z2157,Z3759,(R Z5693 u112 112)⟩,⟨Z1167,(R u45 Z2339 45),(R (R (R Z4246 u15 15) u79 79) u126 126),Z6148⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6554,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1451,(R u120 Z2879 120),(R (R Z5062 u15 15) u79 79)⟩,⟨⟨(R u16 Z576 16),Z6959,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u113 (R u65 Z1695 65) 113),Z3319,(R (R (R (R Z5280 u15 15) u79 79) u102 102) u112 112)⟩,⟨⟨(R u20 Z993 20),Z7720,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2242,Z3858,(R (R Z5810 u102 102) u112 112)⟩,⟨Z1209,(R u113 Z2513 113),Z4426,Z6270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6400 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1327,Z2575,(R (R (R (R Z4775 u15 15) u72 72) u79 79) u102 102)⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z6664,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,(R u93 Z1496 93),(R (R Z2996 u106 106) u124 124),(R (R Z5216 u15 15) u79 79)⟩,⟨⟨(R u16 Z682 16),Z7498,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1822,Z3501,Z5443⟩,⟨(R u93 Z1076 93),(R u45 Z2303 45),(R (R (R Z3982 u15 15) u72 72) u79 79),Z5996⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6448 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1360,(R u60 (R u20 Z2648 20) 60),(R Z4843 u72 72)⟩,⟨⟨Z471,Z6807,Z471,Z471⟩,(R u93 Z1534 93),(R u60 Z3056 60),(R (R (R Z5238 u15 15) u79 79) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1949,Z3641,(R Z5601 u106 106)⟩,⟨Z1133,(R u109 Z2325 109),Z4146,Z6054⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6506,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u60 Z1420 60),(R u120 (R u103 Z2823 103) 120),(R (R (R Z4930 u15 15) u79 79) u106 106)⟩,⟨⟨Z542,Z6849,Z542,Z542⟩,Z1637,(R Z3182 u64 64),(R (R Z5262 u15 15) u79 79)⟩,⟨⟨(R u20 Z941 20),Z7645,(R u20 Z941 20),(R u20 Z941 20)⟩,Z2199,Z3765,(R (R Z5712 u100 100) u112 112)⟩,⟨Z1193,(R u45 Z2394 45),Z4314,Z6186⟩⟩,⟨⟨⟨Z247,(R Z6566 u64 64),Z247,Z247⟩,(R u29 Z1471 29),(R u120 (R u104 Z2885 104) 120),(R (R Z5067 u15 15) u79 79)⟩,⟨⟨Z601,Z6979,Z601,Z601⟩,Z1723,Z3337,(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112)⟩,⟨⟨(R u20 Z997 20),Z7735,(R u20 Z997 20),(R u20 Z997 20)⟩,Z2249,Z3864,Z5954⟩,⟨(R u20 Z1218 20),(R u113 Z2518 113),(R Z4464 u126 126),Z6352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6410,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1335,(R u49 Z2587 49),(R (R (R (R Z4782 u15 15) u72 72) u79 79) u126 126)⟩,⟨⟨Z354,Z6680,Z354,Z354⟩,(R u29 Z1502 29),(R u60 Z3006 60),(R (R Z5223 u15 15) u79 79)⟩,⟨⟨(R Z721 u80 80),Z7509,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1832,Z3566,(R (R Z5468 u100 100) u112 112)⟩,⟨Z1102,(R u45 Z2310 45),(R Z3998 u72 72),Z6008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6458,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1383,Z2731,(R (R (R Z4874 u72 72) u102 102) u126 126)⟩,⟨⟨Z486,Z6818,Z486,Z486⟩,(R u29 Z1564 29),(R (R u60 Z3074 60) u64 64),(R (R (R Z5245 u15 15) u79 79) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7582,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u104 (R u103 Z2010 103) 104),Z3672,(R (R Z5618 u102 102) u106 106)⟩,⟨Z1143,(R u45 Z2330 45),(R (R Z4206 u15 15) u79 79),Z6080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6518,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u60 Z1426 60),(R u120 (R u104 Z2869 104) 120),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨(R Z559 u79 79),Z6871,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1653 u80 80),Z3242,(R (R (R (R Z5268 u15 15) u79 79) u100 100) u102 102)⟩,⟨⟨(R Z983 u84 84),Z7670,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2223,Z3810,(R Z5738 u112 112)⟩,⟨Z1198,(R (R Z2456 u40 40) u64 64),Z4326,Z6210⟩⟩,⟨⟨⟨Z267,Z6578,Z267,Z267⟩,(R u29 Z1483 29),(R u113 Z2921 113),(R Z5092 u100 100)⟩,⟨⟨Z611,Z7095,Z611,Z611⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3352,(R (R (R Z5301 u15 15) u79 79) u126 126)⟩,⟨⟨(R u20 Z1001 20),(R Z7831 u64 64),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u60 Z2256 60),Z3874,Z5966⟩,⟨(R u120 Z1242 120),(R u49 Z2528 49),(R (R (R Z4734 u15 15) u72 72) u79 79),Z6362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6380,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u93 Z1287 93),(R u113 Z2552 113),(R Z4757 u72 72)⟩,⟨⟨(R Z294 u72 72),Z6632,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 Z1489 93),(R u60 Z2958 60),(R (R Z5208 u15 15) u79 79)⟩,⟨⟨(R Z617 u80 80),Z7170,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1788 u39 39),Z3386,Z5418⟩,⟨(R u20 Z1006 20),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3879,Z5982⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6426,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1353,(R u113 Z2605 113),(R Z4807 u72 72)⟩,⟨⟨(R u16 Z364 16),Z6793,(R u16 Z364 16),(R u16 Z364 16)⟩,(R u29 Z1509 29),(R Z3046 u124 124),(R (R Z5229 u15 15) u79 79)⟩,⟨⟨(R u16 Z793 16),Z7546,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u109 (R u103 Z1912 103) 109),Z3613,(R Z5494 u112 112)⟩,⟨Z1116,(R u109 Z2316 109),(R (R Z4042 u72 72) u126 126),Z6020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6482,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1407,(R u120 Z2773 120),(R (R Z4922 u15 15) u79 79)⟩,⟨⟨Z502,Z6832,Z502,Z502⟩,(R u93 Z1583 93),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5251 u15 15) u79 79) u106 106)⟩,⟨⟨Z929,Z7612,Z929,Z929⟩,(R u109 Z2122 109),Z3733,(R Z5658 u112 112)⟩,⟨Z1155,(R u45 Z2335 45),(R (R (R Z4228 u15 15) u79 79) u106 106),Z6118⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z6546,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,Z1440,(R u120 (R u104 Z2876 104) 120),Z5046⟩,⟨⟨(R u16 Z566 16),Z6946,(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1658 u80 80),(R u120 Z3299 120),(R (R (R Z5276 u15 15) u79 79) u100 100)⟩,⟨⟨(R u20 Z990 20),Z7694,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2239,Z3823,(R (R Z5782 u100 100) u112 112)⟩,⟨Z1204,(R u113 Z2509 113),Z4374,Z6238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6392,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1304,(R u113 Z2556 113),(R (R (R Z4772 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z6656,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u93 Z1493 93),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z5212 u15 15) u79 79) u100 100)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z7490,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1815 u100 100),Z3470,(R Z5434 u102 102)⟩,⟨Z1042,(R u45 Z2299 45),Z3883,Z5990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6434,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1357,(R u113 Z2615 113),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R u1 Z408 1),Z6800,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1529 93),(R Z3050 u124 124),(R (R Z5235 u15 15) u79 79)⟩,⟨⟨(R u16 Z797 16),(R Z7565 u64 64),(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z1946 u40 40),Z3633,(R Z5537 u112 112)⟩,⟨Z1122,(R u109 Z2321 109),(R (R Z4122 u15 15) u79 79),Z6034⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6496,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z1415 20),(R u120 Z2817 120),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R Z511 u106 106),Z6839,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1606,(R Z3179 u64 64),(R (R (R Z5258 u15 15) u79 79) u100 100)⟩,⟨⟨(R Z933 u84 84),Z7637,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2159,Z3760,(R (R Z5700 u112 112) u126 126)⟩,⟨Z1180,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R Z4248 u15 15) u79 79) u126 126),Z6150⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6560,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1461 u84 84) u124 124),(R u120 (R u104 Z2880 104) 120),(R (R (R Z5063 u15 15) u79 79) u100 100)⟩,⟨⟨Z594,Z6966,Z594,Z594⟩,(R u113 (R u65 Z1701 65) 113),Z3320,(R (R (R (R Z5283 u15 15) u79 79) u102 102) u126 126)⟩,⟨⟨(R u20 Z994 20),Z7724,(R u20 Z994 20),(R u20 Z994 20)⟩,Z2243,Z3859,(R (R (R Z5845 u106 106) u112 112) u126 126)⟩,⟨(R u20 Z1212 20),(R u113 Z2514 113),(R Z4442 u106 106),Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6402,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1329,(R u49 Z2578 49),(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106)⟩,⟨⟨(R u103 Z342 103),Z6668,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1497 93),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z5217 u15 15) u79 79) u112 112)⟩,⟨⟨Z696,(R Z7500 u64 64),Z696,Z696⟩,Z1826,Z3506,(R Z5449 u112 112)⟩,⟨(R u93 Z1082 93),(R u45 Z2305 45),(R (R (R Z3984 u15 15) u72 72) u79 79),Z6002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6450,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1368,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z475,Z6811,Z475,Z475⟩,(R u29 Z1554 29),(R u60 Z3060 60),(R (R (R Z5240 u15 15) u79 79) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7575,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1950 u40 40),Z3642,(R Z5603 u112 112)⟩,⟨Z1134,(R u109 Z2326 109),(R (R Z4194 u15 15) u79 79),Z6058⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6510,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u60 (R u20 Z1422 20) 60),(R u103 Z2833 103),(R (R Z4931 u15 15) u79 79)⟩,⟨⟨Z547,Z6850,Z547,Z547⟩,Z1639,Z3183,(R (R (R Z5263 u15 15) u79 79) u112 112)⟩,⟨⟨Z962,Z7653,Z962,Z962⟩,Z2209,Z3767,(R (R Z5720 u102 102) u112 112)⟩,⟨Z1195,(R u109 (R u103 Z2419 103) 109),Z4316,Z6190⟩⟩,⟨⟨⟨Z261,(R Z6568 u64 64),Z261,Z261⟩,(R u29 Z1473 29),(R u120 (R u104 Z2886 104) 120),(R (R (R Z5068 u15 15) u79 79) u112 112)⟩,⟨⟨Z605,(R Z6981 u64 64),Z605,Z605⟩,Z1730,Z3339,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126)⟩,⟨⟨(R u20 Z998 20),Z7748,(R u20 Z998 20),(R u20 Z998 20)⟩,Z2253,Z3866,Z5958⟩,⟨Z1229,(R u113 Z2519 113),(R Z4546 u126 126),Z6354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6412,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1344,(R u49 Z2589 49),(R (R (R Z4783 u15 15) u72 72) u79 79)⟩,⟨⟨(R u16 Z355 16),Z6726,(R u16 Z355 16),(R u16 Z355 16)⟩,(R u29 Z1504 29),(R u60 Z3009 60),(R (R Z5224 u15 15) u79 79)⟩,⟨⟨(R u16 Z788 16),(R Z7511 u64 64),(R u16 Z788 16),(R u16 Z788 16)⟩,Z1833,Z3570,(R (R Z5474 u102 102) u106 106)⟩,⟨Z1107,(R u45 Z2312 45),(R Z4002 u72 72),Z6010⟩⟩,⟨⟨⟨Z87,Z6466,Z87,Z87⟩,Z1394,Z2734,(R (R (R Z4884 u72 72) u106 106) u112 112)⟩,⟨⟨Z488,Z6822,Z488,Z488⟩,(R u29 Z1566 29),(R (R u60 Z3075 60) u64 64),(R (R Z5246 u15 15) u79 79)⟩,⟨⟨Z883,Z7583,Z883,Z883⟩,(R u104 (R u103 Z2012 103) 104),Z3675,(R Z5624 u102 102)⟩,⟨Z1145,(R u45 Z2331 45),(R (R Z4208 u15 15) u79 79),Z6082⟩⟩,⟨⟨⟨Z163,Z6534,Z163,Z163⟩,(R u60 (R u20 Z1428 20) 60),(R u120 Z2871 120),Z5001⟩,⟨⟨(R Z561 u79 79),Z6881,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1654,Z3244,(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106)⟩,⟨⟨(R Z984 u84 84),Z7675,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2224,Z3816,(R (R Z5745 u112 112) u126 126)⟩,⟨Z1199,(R u49 Z2498 49),(R Z4333 u102 102),Z6212⟩⟩,⟨⟨⟨Z269,Z6580,Z269,Z269⟩,(R u93 Z1484 93),(R u113 Z2933 113),(R Z5093 u102 102)⟩,⟨⟨(R Z612 u80 80),Z7101,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1761 u100 100) u102 102),Z3359,(R (R Z5302 u15 15) u79 79)⟩,⟨⟨(R u20 Z1002 20),(R Z7841 u64 64),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u60 Z2258 60),Z3875,Z5968⟩,⟨Z1254,(R u49 Z2530 49),(R (R (R Z4751 u15 15) u72 72) u79 79),Z6366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6382,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1292 93),(R u113 Z2553 113),(R (R (R Z4769 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6634,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u93 Z1490 93),(R u60 Z2959 60),(R (R Z5209 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7172 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1789,Z3413,Z5420⟩,⟨(R u20 Z1007 20),(R (R (R Z2291 u106 106) u112 112) u124 124),Z3880,Z5984⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6428,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1354,(R u113 Z2612 113),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z365,Z6794,Z365,Z365⟩,(R u29 Z1510 29),(R Z3047 u124 124),(R (R (R Z5230 u15 15) u79 79) u112 112)⟩,⟨⟨(R u16 Z794 16),Z7554,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1930,Z3614,(R (R Z5501 u112 112) u126 126)⟩,⟨Z1117,(R u109 Z2317 109),(R Z4046 u72 72),Z6024⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6484,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1409,(R (R Z2785 u102 102) u126 126),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z506,Z6833,Z506,Z506⟩,(R u93 Z1590 93),(R u109 (R u93 Z3147 93) 109),(R (R Z5252 u15 15) u79 79)⟩,⟨⟨(R Z930 u84 84),Z7620,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2151,Z3756,(R Z5661 u126 126)⟩,⟨Z1158,(R u45 Z2336 45),(R (R (R Z4234 u15 15) u79 79) u112 112),Z6122⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z6548,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,Z1442,(R u120 Z2877 120),(R (R Z5058 u15 15) u79 79)⟩,⟨⟨Z567,Z6947,Z567,Z567⟩,(R u49 (R u1 Z1669 1) 49),(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R (R Z5278 u15 15) u79 79) u102 102) u106 106)⟩,⟨⟨(R u20 Z991 20),Z7702,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2240,Z3830,(R (R (R Z5797 u102 102) u106 106) u112 112)⟩,⟨(R u20 Z1206 20),(R u113 Z2510 113),Z4378,Z6246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6394,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1307,(R u113 Z2557 113),(R (R (R Z4773 u15 15) u72 72) u79 79)⟩,⟨⟨Z300,Z6658,Z300,Z300⟩,(R u93 Z1494 93),(R (R Z2994 u124 124) u126 126),(R (R (R Z5213 u15 15) u79 79) u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7494,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1820,Z3496,(R Z5436 u106 106)⟩,⟨(R u29 Z1044 29),(R u45 Z2301 45),Z3885,Z5992⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6440,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1358,(R u113 Z2616 113),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z455,Z6803,Z455,Z455⟩,(R u93 Z1531 93),Z3051,(R (R Z5236 u15 15) u79 79)⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z7567,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,(R Z1947 u40 40),Z3635,(R Z5589 u102 102)⟩,⟨Z1127,(R u109 Z2322 109),(R (R Z4124 u15 15) u79 79),Z6046⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6498,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u60 Z1417 60),(R u120 (R u103 Z2821 103) 120),(R (R (R Z4927 u15 15) u79 79) u100 100)⟩,⟨⟨Z512,Z6841,Z512,Z512⟩,(R u16 Z1623 16),(R Z3180 u64 64),(R (R (R Z5259 u15 15) u79 79) u102 102)⟩,⟨⟨Z934,Z7638,Z934,Z934⟩,Z2189,Z3762,(R Z5701 u112 112)⟩,⟨Z1181,(R u45 Z2383 45),(R (R Z4250 u15 15) u79 79),Z6154⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6562,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1465 u84 84) u124 124),(R u120 (R u104 Z2882 104) 120),(R (R (R Z5064 u15 15) u79 79) u102 102)⟩,⟨⟨Z595,Z6971,Z595,Z595⟩,(R u113 (R u65 Z1704 65) 113),Z3328,(R (R (R Z5284 u15 15) u79 79) u102 102)⟩,⟨⟨(R u20 Z995 20),(R Z7731 u64 64),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u60 Z2245 60),Z3860,(R Z5856 u112 112)⟩,⟨(R u20 Z1213 20),(R u113 Z2515 113),(R Z4444 u106 106),Z6274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6404,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1330,(R u49 Z2579 49),(R (R (R Z4778 u15 15) u72 72) u79 79)⟩,⟨⟨(R u103 Z345 103),Z6674,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1498 93),Z2999,(R (R (R Z5220 u15 15) u79 79) u126 126)⟩,⟨⟨(R Z718 u80 80),Z7501,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1827,Z3531,(R Z5459 u112 112)⟩,⟨(R u93 Z1083 93),(R u45 Z2306 45),(R Z3990 u72 72),Z6004⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6454,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1380,(R u49 Z2682 49),(R (R Z4854 u72 72) u112 112)⟩,⟨⟨Z478,Z6812,Z478,Z478⟩,(R u29 Z1555 29),(R u60 Z3061 60),(R (R Z5241 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7576,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u104 (R u103 Z2004 103) 104),Z3645,(R Z5606 u126 126)⟩,⟨Z1140,(R u109 Z2328 109),(R (R Z4196 u15 15) u79 79),Z6062⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6512,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u60 Z1423 60),(R u120 Z2867 120),(R (R (R Z4932 u15 15) u79 79) u112 112)⟩,⟨⟨Z548,Z6863,Z548,Z548⟩,Z1645,(R Z3233 u64 64),(R (R (R Z5266 u15 15) u79 79) u126 126)⟩,⟨⟨Z979,Z7657,Z979,Z979⟩,Z2217,Z3769,(R (R Z5733 u106 106) u112 112)⟩,⟨Z1196,(R u109 Z2420 109),Z4318,Z6194⟩⟩,⟨⟨⟨Z262,Z6574,Z262,Z262⟩,(R u29 Z1474 29),Z2893,(R (R (R Z5071 u15 15) u79 79) u126 126)⟩,⟨⟨Z606,Z7027,Z606,Z606⟩,Z1735,Z3341,(R (R (R Z5297 u15 15) u79 79) u106 106)⟩,⟨⟨(R u20 Z999 20),(R Z7767 u64 64),(R u20 Z999 20),(R u20 Z999 20)⟩,(R u60 Z2254 60),Z3868,Z5960⟩,⟨(R u120 Z1231 120),(R u113 Z2521 113),(R (R Z4666 u106 106) u126 126),Z6356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6416,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1347,(R u113 Z2602 113),(R Z4802 u72 72)⟩,⟨⟨(R u16 Z358 16),Z6735,(R u16 Z358 16),(R u16 Z358 16)⟩,(R u29 Z1505 29),Z3018,(R (R (R Z5225 u15 15) u79 79) u100 100)⟩,⟨⟨(R u16 Z790 16),Z7516,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1834,Z3572,(R Z5475 u102 102)⟩,⟨Z1108,(R u109 Z2313 109),(R Z4006 u72 72),Z6012⟩⟩,⟨⟨⟨Z88,Z6470,Z88,Z88⟩,Z1395,Z2754,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩,⟨⟨Z496,Z6823,Z496,Z496⟩,(R u29 Z1568 29),(R (R u60 Z3077 60) u64 64),(R (R Z5247 u15 15) u79 79)⟩,⟨⟨(R u20 Z894 20),Z7586,(R u20 Z894 20),(R u20 Z894 20)⟩,(R u104 (R u103 Z2013 103) 104),Z3677,(R (R Z5633 u106 106) u112 112)⟩,⟨Z1146,(R u45 Z2332 45),(R (R Z4210 u15 15) u79 79),Z6086⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z6536,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u60 Z1429 60),(R u120 (R u104 Z2872 104) 120),(R Z5007 u112 112)⟩,⟨⟨(R Z563 u79 79),(R Z6882 u64 64),(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1655 u80 80),Z3260,(R (R (R Z5271 u15 15) u79 79) u100 100)⟩,⟨⟨(R Z985 u84 84),(R Z7677 u64 64),(R Z985 u84 84),(R Z985 u84 84)⟩,Z2236,Z3817,(R Z5746 u112 112)⟩,⟨Z1200,(R u49 Z2505 49),(R Z4334 u102 102),Z6214⟩⟩,⟨⟨⟨Z270,Z6582,Z270,Z270⟩,(R u93 Z1485 93),(R u113 Z2934 113),Z5096⟩,⟨⟨(R Z613 u80 80),Z7112,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1762 u100 100) u106 106),Z3375,(R (R (R (R Z5305 u15 15) u79 79) u112 112) u126 126)⟩,⟨(R u20 Z1003 20),(R u60 Z2259 60),Z3876,Z5974⟩,⟨(R u29 Z1255 29),(R u113 Z2549 113),(R Z4753 u72 72),Z6368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14658 ok14658)
