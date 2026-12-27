import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s24833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 8265006131814288850990) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 1098955282677235724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127393965)) (node (node (lf 13490004103) (lf 15033172035) (lf 13490004103) (lf 13490004103)) (node (lf 792728653582860428) (lf 112163071557696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197523471) (lf 891802890870751264) (lf 61028197523471) (lf 61028197523471)) (lf 114852565098911132447113276)) (node (node (lf 401417) (lf 783718704742776862) (lf 401417) (lf 401417)) (node (lf 64324987297813) (lf 1071941932593037320) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 7305739412282139934768) (lf 1728667) (lf 1728667)) (lf 3506477)) (node (node (lf 1286173) (lf 954862088324022324) (lf 1286173) (lf 1286173)) (node (lf 516123) (lf 1062957274601717828) (lf 516123) (lf 516123)) (lf 7047258149) (lf 3285391))) (node (node (node (lf 1335443) (lf 864791188510081078) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 138550143057966) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 140747018076174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662515)) (node (node (lf 1946263557) (lf 864783497901375516) (lf 1946263557) (lf 1946263557)) (node (lf 97318524510375) (lf 1135017065582280776) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 1062950674377408544) (lf 1744981) (lf 1744981)) (lf 17249050849)) (node (node (lf 10182981059645083369476) (lf 7527055295275178770462) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098979476296204436) (lf 882790748645785614) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980386013) (lf 1153055657374416952) (lf 16980386013) (lf 16980386013)) (lf 3522875)) (node (node (lf 86441664369572064459407374) (lf 1376334) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 9002650693891923230728) (lf 4094074909) (lf 4094074909)) (lf 1892455) (lf 3539325))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 12080234548) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1153049057485979662) (lf 15638012103) (lf 15638012103)) (lf 139104664461525)) (node (node (lf 918828892453707908) (lf 95667980976156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 123158993305676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134471) (lf 140753058463776) (lf 14430134471) (lf 14430134471)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 8265006123018195828766) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 108859906113568) (lf 135801968418967) (lf 135801968418967)) (lf 15101321375) (lf 3227975)) (node (node (lf 303139) (lf 7822239236948668891180) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7305649318299359805448) (lf 12819292335) (lf 12819292335)) (lf 16040911015) (lf 783715955963707422))) (node (node (node (lf 4764917767) (lf 1335374) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 8265060179407863906358) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315497029) (lf 891795194289324054) (lf 7315497029) (lf 7315497029)) (lf 16577781943)) (node (node (lf 3288457229) (lf 109961632350236) (lf 3288457229) (lf 3288457229)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 123159665344712) (lf 1153018272636338212) (lf 123159665344712) (lf 123159665344712)) (lf 3359007)) (node (node (lf 7896026205551422750854) (lf 116558836432926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 1044926383417786406) (lf 101717107974313) (lf 101717107974313)) (lf 1990885) (lf 3408225)) (node (node (lf 99517145063557) (lf 7896161321232462676012) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624272048) (lf 9003056017858387312648) (lf 106115624272048) (lf 106115624272048)) (lf 15906726059) (lf 1134993975838007326)))) (node (node (node (node (lf 1106053) (lf 918833290969448500) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 109962840309806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 9002839847275296391180) (lf 117111747289221) (lf 117111747289221)) (lf 1135037413930401964)) (node (node (lf 13490266249) (lf 16912769148) (lf 13490266249) (lf 13490266249)) (node (lf 1062946280693858444) (lf 12885540928) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 647241) (lf 140748494503968) (lf 647241) (lf 647241)) (lf 140754468897004)) (node (node (lf 3422724115) (lf 11275583518) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 698136016963354636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321749) (lf 1153029268558086192) (lf 6510321749) (lf 6510321749)) (lf 3375413)) (node (node (lf 85837127663781805736280076) (lf 864791195288076342) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564851) (lf 1044943975603830854) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 3375481))) (node (node (node (lf 1409359877) (lf 1008906383028650038) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 9297978767246163886132) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 7231862345302922264590) (lf 57729259987013) (lf 57729259987013)) (lf 1108019665060905138)) (node (node (lf 42334217805837) (lf 7084324429206577840156) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 123158724870216) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 891820483057057824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304157438144)) (node (node (lf 99516339626131) (lf 95668115193886) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 1071941932995690510) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803997) (lf 9076689904751377694788) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 999903581552459918) (lf 1008923975550238806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107741) (lf 738665108095631368) (lf 8389107741) (lf 8389107741)) (lf 7047274535) (lf 92369916755996))) (node (node (node (lf 11074183301) (lf 109964249645128) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 9298113875234985246772) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 1153056754067488782) (lf 13490495625) (lf 13490495625)) (lf 1135041812513980596)) (node (node (lf 5301985295) (lf 9297969746852769595420) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 1008923970718318670) (lf 3288719405) (lf 3288719405)) (node (lf 16577650887) (lf 1108016358136594464) (lf 16577650887) (lf 16577650887)) (lf 3457297)) (node (node (lf 10256632915856606773254) (lf 109961766567966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 135247849324571) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3391829)) (node (node (lf 1351843) (lf 7822284272944942678060) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 7231952413996934955016) (lf 1564847) (lf 1564847)) (lf 9076870068535266164902) (lf 864777994370547742))) (node (node (node (lf 11208302727) (lf 963886879429279828) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 8265096208204882935862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 6789140491931134230550) (lf 130305886871749) (lf 130305886871749)) (lf 7986913337)) (node (node (lf 122889) (lf 954848888547295260) (lf 122889) (lf 122889)) (node (lf 16308936883) (lf 698139315229851656) (lf 16308936883) (lf 16308936883)) (node (lf 761883) (lf 8560172045895129923620) (lf 761883) (lf 761883)) (lf 3195173)) (node (node (lf 1237129) (lf 9298167906335885885470) (lf 1237129) (lf 1237129)) (node (lf 12416639145) (lf 828759098861748272) (lf 12416639145) (lf 12416639145)) (lf 1990887) (lf 3539297)) (node (node (lf 125906229436549) (lf 8265105209906579554348) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441873584) (lf 639588115048153100) (lf 140750441873584) (lf 140750441873584)) (lf 1941613) (lf 109962437656643)))) (node (node (node (node (lf 1597573) (lf 963869287243235380) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 963865983540903982) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 6051198666989325418510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1648378493627318350)) (node (node (lf 9597722763) (lf 7084261378811794538524) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 9298113881832055013440) (lf 61026184060943) (lf 61026184060943)) (node (lf 794697) (lf 882802288551657504) (lf 794697) (lf 794697)) (lf 17249001711)) (node (node (lf 14161207443) (lf 774706002561171486) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1062934733606715404) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820749) (lf 1153051258790969392) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 120956816408724) (lf 1008911880922333248) (lf 120956816408724) (lf 120956816408724)) (node (lf 1466523) (lf 1071986464089030764) (lf 1466523) (lf 1466523)) (lf 15638241477) (lf 3187075))) (node (node (node (lf 2483134469) (lf 954868685058244672) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289417) (lf 105565196386356) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 9002749776382260445198) (lf 57729259986953) (lf 57729259986953)) (lf 68727329415221)) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 13690847308) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 1107993268392067104) (lf 16443416725) (lf 16443416725)) (lf 3219847)) (node (node (lf 12147990677) (lf 7896017198347805163550) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 792718756635082774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 9076843028238220197958) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 53328528793629) (lf 16912810108) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 891787497707929608) (lf 4362592287) (lf 4362592287)) (lf 7986798631) (lf 878307490923020316))) (node (node (node (lf 1105927) (lf 954875282128011340) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 138550545711156) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 1107966880112705556) (lf 1663051) (lf 1663051)) (lf 1135041811574325428)) (node (node (lf 783713206178758790) (lf 7527136358968959959068) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 16912449614) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 140753998102560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 14429642899) (lf 9298077834343338311710) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 17181138976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140752589668572) (lf 3408215)) (node (node (lf 1351717) (lf 8265042159511796252716) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 8560172030501967134728) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 128108541542600) (lf 954852741804097566))) (node (node (node (lf 13355835527) (lf 14228414548) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7305703369191469744150) (lf 130305886822541) (lf 130305886822541)) (lf 206716105818168)) (node (node (lf 2214699017) (lf 8265096193911231774748) (lf 2214699017) (lf 2214699017)) (node (lf 1482805) (lf 738675560167014408) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 9076861023945032040484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162407)) (node (node (lf 1515657) (lf 1008900885806055468) (lf 1515657) (lf 1515657)) (node (lf 12953526441) (lf 1044931880975925296) (lf 12953526441) (lf 12953526441)) (lf 1925283) (lf 3211625)) (node (node (lf 1368103) (lf 9298167914032467279916) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7231790286609372577804) (lf 680003) (lf 680003)) (lf 13429788191944845393964) (lf 819749701120606252)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 116559910174766) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217821732469624815622) (lf 828740400520101902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407344877742)) (node (node (lf 13624270987) (lf 86871887822876) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 9298167925027583557696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 1107982273275625504) (lf 14295916691) (lf 14295916691)) (lf 140753999085758)) (node (node (lf 29139004465171) (lf 94568603549726) (lf 29139004465171) (lf 29139004465171)) (node (lf 828761849185206420) (lf 738675560569667598) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241755165) (lf 7305793459875714990136) (lf 6241755165) (lf 6241755165)) (lf 3178809)) (node (node (lf 86440483642843358226989070) (lf 13423149128) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575917) (lf 7305541231908302716936) (lf 4362575917) (lf 4362575917)) (lf 15906676901) (lf 3416479))) (node (node (node (lf 4630814725) (lf 1008911876090232867) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 9298059832039456702516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7047028745) (lf 9002803819577788989454) (lf 7047028745) (lf 7047028745)) (lf 7852433461)) (node (node (lf 774704907278172292) (lf 783712102304301084) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 116561923440716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 1098987168514752544) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 14295670933) (lf 8264961087021922041886) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 96765278027808) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054863) (lf 9076870070726705397868) (lf 6376054863) (lf 6376054863)) (lf 3293509)) (node (node (lf 4362346525) (lf 7822230229749414133804) (lf 4362346525) (lf 4362346525)) (node (lf 12953575607) (lf 1107960283042938888) (lf 12953575607) (lf 12953575607)) (lf 15638257863) (lf 1008895937198424092))) (node (node (node (lf 1543626759) (lf 117653516173379) (lf 1543626759) (lf 1543626759)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1153018271562596372) (lf 13758980235) (lf 13758980235)) (lf 13798700558169410289718)) (node (node (lf 95668115988614) (lf 8265006121918684200988) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318457409704) (lf 9298167936022699835476) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761481) (lf 7231916400593078714404) (lf 1761481) (lf 1761481)) (lf 3440925)) (node (node (lf 12282159239) (lf 10603839518) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 1062939682415673380) (lf 4362543159) (lf 4362543159)) (lf 843843) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 954857684640317484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238511067168) (lf 8560181037701221892104) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 128108407095464) (lf 1008893184392585246))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464460) (lf 747687700647411744) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2072701)) (node (node (lf 270349) (lf 117658213859356) (lf 270349) (lf 270349)) (node (lf 64324987412501) (lf 882790748243132424) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 9002803832771928522790) (lf 1810587) (lf 1810587)) (lf 3326247)) (node (node (lf 1286299) (lf 1008901985317683246) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 1107982275759226928) (lf 499739) (lf 499739)) (lf 1876069) (lf 3244397)) (node (node (lf 10847144912192639614982) (lf 7379517380278345973806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 828739301008474124) (lf 1728707) (lf 1728707)) (lf 130307900154029) (lf 864786796906020910))))) (node (node (node (node (node (lf 286725) (lf 819754099167117364) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 1107962482066194444) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413930598604)) (node (node (lf 11342520453) (lf 15033983072) (lf 11342520453) (lf 11342520453)) (node (lf 1062946280693907620) (lf 9298077853035035983936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302231113) (lf 1044925280483049504) (lf 5302231113) (lf 5302231113)) (lf 141304224719085)) (node (node (lf 401441) (lf 819747501761806366) (lf 401441) (lf 401441)) (node (lf 93089501971846011145191444) (lf 1098963530357309448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1663131) (lf 8781478938181588418608) (lf 1663131) (lf 1663131)) (lf 3359023)) (node (node (lf 18143888187405) (lf 1008905283852566580) (lf 18143888187405) (lf 18143888187405)) (node (lf 1007679) (lf 1071964473856475204) (lf 1007679) (lf 1007679)) (lf 7315693637) (lf 3482023))) (node (node (node (lf 1597587) (lf 954863187500105782) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 7896026217641687826484) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575395639430) (lf 6125057700878335901710) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880275)) (node (node (lf 3020136461) (lf 1008898685977493532) (lf 3020136461) (lf 3020136461)) (node (lf 97318524510351) (lf 116561655005256) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327672045589) (lf 1098979471933243424) (lf 64327672045589) (lf 64327672045589)) (lf 17249050817)) (node (node (lf 10537312403) (lf 783713201815928862) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 891797947900542990) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1153056756886061112) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 855771350710796430) (lf 1008922876038611028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 1152999579059339272) (lf 8389107765) (lf 8389107765)) (lf 7449944167) (lf 3383707))) (node (node (node (lf 10000375941) (lf 12885450816) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 7896161325630509187124) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 9003074035555431710734) (lf 13490512009) (lf 13490512009)) (lf 139104664461493)) (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298167931624653324364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 1099008059235991584) (lf 16577650899) (lf 16577650899)) (lf 3293449)) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 127553751547936) (lf 135802505322663) (lf 135802505322663)) (lf 1827031) (lf 3260743)) (node (node (lf 319523) (lf 8264961094718503436332) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7231916385199915925512) (lf 12819292319) (lf 12819292319)) (lf 16577781959) (lf 810737553727979550))) (node (node (node (lf 4765048839) (lf 639043) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 112162400469046) (lf 59927477723173) (lf 59927477723173)) (node (lf 5167947789) (lf 1044917583901622294) (lf 5167947789) (lf 5167947789)) (lf 16577650871)) (node (node (lf 122893) (lf 7822338307344378200092) (lf 122893) (lf 122893)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 7231952429390097743908) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 10134659209) (lf 9298113863140357341214) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 1062940781927301158) (lf 12416639157) (lf 12416639157)) (lf 1876163) (lf 3440993)) (node (node (lf 125906229469349) (lf 8265096202707324796972) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231119024) (lf 9076842994153359736840) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040943819) (lf 94569275613228)))) (node (node (node (node (lf 1138821) (lf 98961281540148) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 7822338317239982850094) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 9003074034455920082956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298226494919463764140)) (node (node (lf 900812293645844612) (lf 16912449603) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 1135012667535769664) (lf 1433647) (lf 1433647)) (node (lf 794703) (lf 1107976775717404704) (lf 794703) (lf 794703)) (lf 140754468896988)) (node (node (lf 10134659219) (lf 6715389548831227346974) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 85221546655756) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321741) (lf 9002902917461288992816) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 121506572181645) (lf 1008906383364194358) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 1062958374113345606) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 3424633))) (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 864790089736650804) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 7305649321597894688782) (lf 40136939708425) (lf 40136939708425)) (lf 2007157)) (node (node (lf 95118293049483) (lf 774704903049543708) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221927) (lf 138551887888456) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804037) (lf 1044942872669356064) (lf 14832804037) (lf 14832804037)) (lf 3162371)) (node (node (lf 117108525670547) (lf 9297942726354516951070) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 1098956382659313678) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353229) (lf 1153030369411907652) (lf 16980353229) (lf 16980353229)) (lf 3473729)) (node (node (lf 8191210140077751713934) (lf 14362673238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 792708304429383688) (lf 1564735) (lf 1564735)) (lf 7449927751) (lf 810737553593761820))) (node (node (node (lf 13221666949) (lf 13422362691) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 738671705165398036) (lf 128106595131529) (lf 128106595131529)) (lf 1135041812513849524)) (node (node (lf 43433863667727) (lf 7084369465202851627036) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362477615) (lf 14362001486) (lf 4362477615) (lf 4362477615)) (node (lf 14430036119) (lf 140753461166112) (lf 14430036119) (lf 14430036119)) (lf 3277077)) (node (node (lf 10256777044238822162438) (lf 7822338308443889827870) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 135250333057056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457348640) (lf 3424597)) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 7305739390291907379208) (lf 1564831) (lf 1564831)) (lf 1908841) (lf 878307491057238046))) (node (node (node (lf 13355786375) (lf 963886874261880899) (lf 13355786375) (lf 13355786375)) (node (lf 90673421184014633310388236) (lf 116560447045686) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 7231862349700968775702) (lf 112713566560397) (lf 112713566560397)) (lf 7986815033)) (node (node (lf 3288604687) (lf 1008892084881047580) (lf 3288604687) (lf 3288604687)) (node (lf 12282388627) (lf 698140414741495816) (lf 12282388627) (lf 12282388627)) (node (lf 778323) (lf 8560181053094384680996) (lf 778323) (lf 778323)) (lf 3260709)) (node (node (lf 1515671) (lf 138549069316126) (lf 1515671) (lf 1515671)) (node (lf 106115288703145) (lf 828759096714264624) (lf 106115288703145) (lf 106115288703145)) (lf 1892547) (lf 3162467)) (node (node (lf 8412490009117514285188) (lf 117659287601196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 6051171644292049518604) (lf 565315) (lf 565315)) (lf 68726792233005) (lf 112161461657676)))) (node (node (node (node (lf 1138823) (lf 963869282075697204) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 1008901980485697582) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 6051207674188580175886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13503516619794991923246)) (node (node (lf 11476770955) (lf 711654508266242076) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 8265105220901695832128) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 891809487940616224) (lf 5839167571) (lf 5839167571)) (lf 17249001695)) (node (node (lf 14161436819) (lf 7822194193255813709854) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 698139315632504846) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 9076897059339120836656) (lf 8389369941) (lf 8389369941)) (lf 3424567)) (node (node (lf 120956816408716) (lf 12886278208) (lf 120956816408716) (lf 120956816408716)) (node (lf 1400987) (lf 630578716770140168) (lf 1400987) (lf 1400987)) (lf 15638241445) (lf 3219847))) (node (node (node (lf 4630618117) (lf 954868679756505152) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 9298023803242437673012) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028805) (lf 1153011674090078222) (lf 7047028805) (lf 7047028805)) (lf 8389566549)) (node (node (lf 112710479093893) (lf 9297933718055750565916) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 1135019264605536332) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 140750642249760) (lf 134704470204565) (lf 134704470204565)) (lf 3260675)) (node (node (lf 14295474325) (lf 8264952079822667284510) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 90170355646496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338135) (lf 1153049061244076102) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 4362346527) (lf 8264925065921484406828) (lf 4362346527) (lf 4362346527)) (node (lf 4228309039) (lf 1044909887320227848) (lf 4228309039) (lf 4228309039)) (lf 6912794663) (lf 89620667285532))) (node (node (node (lf 1543577607) (lf 1008918473160097859) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 7379562420672666271798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 7231862348601457147924) (lf 5302231115) (lf 5302231115)) (lf 2023543)) (node (node (lf 86871016292486) (lf 864776895597117468) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783081) (lf 8265105231896812109908) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255893) (lf 7231871364596804927524) (lf 15101255893) (lf 15101255893)) (lf 3326231)) (node (node (lf 10671546503) (lf 954849988058923038) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 17180876832) (lf 1515577) (lf 1515577)) (lf 843877) (lf 3424599)) (node (node (lf 10773348927599370608674) (lf 109962706092076) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 9002893888271801679880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 128108541542568) (lf 954849988058832926))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 9298167919530025418806) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 9002803823975835500566) (lf 130306960629901) (lf 130306960629901)) (lf 206716105719864)) (node (node (lf 3288440841) (lf 116558702215196) (lf 3288440841) (lf 3288440841)) (node (lf 31339638579237) (lf 747682759421771784) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 1153055656032239652) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 101165137297544) (lf 11544100908) (lf 101165137297544) (lf 101165137297544)) (node (lf 864792845495992488) (lf 1062946279485440048) (lf 864792845495992488) (lf 864792845495992488)) (lf 1990851) (lf 3309929)) (node (node (lf 56628540137479) (lf 138550008840236) (lf 56628540137479) (lf 56628540137479)) (node (lf 1614019) (lf 738667307118886924) (lf 1614019) (lf 1614019)) (lf 13429788191944442740780) (lf 864785697394393132)))) (node (node (node (node (lf 1204363) (lf 12080144436) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 117659421818926) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575462789314) (lf 891790796242812942) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1990771)) (node (node (lf 7453250302387237781643) (lf 9297870667660967264284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 138551351017536) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 140749299908640) (lf 16309215443) (lf 16309215443)) (lf 140753998954686)) (node (node (lf 29139004465157) (lf 9297933719155262193694) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296319140) (lf 747682759824424974) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369885) (lf 8560181064089500958776) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 86441664234464075638292494) (lf 1008918477992099916) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362575901) (lf 9002641686692668473352) (lf 4362575901) (lf 4362575901)) (lf 16443547845) (lf 3441021))) (node (node (node (lf 9463472261) (lf 1008911880586788928) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 8265060178308352278580) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512069) (lf 1153018271159943182) (lf 13490512069) (lf 13490512069)) (lf 68727329169461)) (node (node (lf 918820095354028164) (lf 7822203199355556839452) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 9298113888429124780108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672326) (lf 1107994367903711264) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3514795)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 101165472088096) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054815) (lf 9076897092324469669996) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 6509830173) (lf 8264952087519248678956) (lf 6509830173) (lf 6509830173)) (node (lf 12953575599) (lf 140746615422984) (lf 12953575599) (lf 12953575599)) (lf 15638257831) (lf 1008913529384468508))) (node (node (node (lf 2617368583) (lf 123156241842254) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 9298023804341949300790) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 9076861015148939018260) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880279)) (node (node (lf 783713206178758790) (lf 105563585773596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995961004) (lf 138552693194836) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843413) (lf 7305703376888051138596) (lf 1843413) (lf 1843413)) (lf 3473693)) (node (node (lf 14429642887) (lf 1134993975838097438) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 1071946881670430756) (lf 4362543157) (lf 4362543157)) (lf 106994141370981130044981282) (lf 3440987)) (node (node (lf 99517413531813) (lf 1008900880974069804) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208974138999439392) (lf 9002902895471056437256) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 7449976939) (lf 1008913529518686238))) (node (node (node (lf 1122313) (lf 1135024764781297750) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 918839882334961728) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097415308) (lf 792723697592205344) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 14020088513050675347516)) (node (node (lf 401421) (lf 123155772080156) (lf 401421) (lf 401421)) (node (lf 31339638464533) (lf 891797947497889800) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 1153018272770555942) (lf 1827019) (lf 1827019)) (lf 3375405)) (node (node (lf 1302683) (lf 11678318638) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 1098979474550980664) (lf 1007677) (lf 1007677)) (lf 7315726437) (lf 3342701)) (node (node (lf 100617059377319) (lf 7822239238048180518958) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943860034904130) (lf 882782497342226444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 139104127590605) (lf 95668451000366))))) (node (node (node (node (node (lf 548871) (lf 864790095440904244) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 9298023799943902789678) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 140746883858444) (lf 125907840344261) (lf 125907840344261)) (lf 1135037413930598572)) (node (node (lf 13490004101) (lf 1135030262339436640) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693907596) (lf 954868679756595264) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510207053) (lf 1098968476816801824) (lf 6510207053) (lf 6510207053)) (lf 141304224719069)) (node (node (lf 10035244966473235529736) (lf 864783498035593246) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 93091568025198314593337380) (lf 1107970729612066824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999920077649821850) (lf 1153022671488221232) (lf 999920077649821850) (lf 999920077649821850)) (lf 3408175)) (node (node (lf 85835946946058649289785356) (lf 12080971828) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 417835) (lf 140750642249755) (lf 417835) (lf 417835)) (lf 7315693605) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 954863182198366262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 8264961099116549947444) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 6493992582353198022670) (lf 1646665) (lf 1646665)) (lf 16577880243)) (node (node (lf 5167620109) (lf 11275567132) (lf 5167620109) (lf 5167620109)) (node (lf 131403519221931) (lf 9298113886230101524552) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135043605) (lf 1107986671322202144) (lf 64327135043605) (lf 64327135043605)) (lf 17248821441)) (node (node (lf 12147925139) (lf 7895990176750040891422) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 1044920335231418382) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 8560181070686570725444) (lf 14832804045) (lf 14832804045)) (lf 3375425)) (node (node (lf 999886538786652302) (lf 14228455508) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 666607513789169672) (lf 4094009373) (lf 4094009373)) (lf 7986815079) (lf 734173611149213724))) (node (node (node (lf 11074117765) (lf 1135012670153392192) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 8265096207105371308084) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 9076861011850404134926) (lf 128106595147913) (lf 128106595147913)) (lf 139104664330421)) (node (node (lf 3154370575) (lf 8264952078723155656732) (lf 3154370575) (lf 3154370575)) (node (lf 1450033) (lf 138552156323916) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1108015258624950304) (lf 14430134423) (lf 14430134423)) (lf 3326217)) (node (node (lf 47832446984211) (lf 9298023791147809767454) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968320663) (lf 129752774836256) (lf 135801968320663) (lf 135801968320663)) (lf 14967038111) (lf 3293511)) (node (node (lf 352291) (lf 100067101294636) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 7305703361494888349704) (lf 1564855) (lf 1564855)) (lf 16577781927) (lf 810734798842003486))) (node (node (node (lf 9597689991) (lf 1597518) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1008906378532208694) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 1107967979624333334) (lf 7315496973) (lf 7315496973)) (lf 1112522164304265398)) (node (node (lf 2214715401) (lf 8265060165114212745244) (lf 2214715401) (lf 2214715401)) (node (lf 12282405043) (lf 698134917183275016) (lf 12282405043) (lf 12282405043)) (node (lf 761939) (lf 7305739405685070168100) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 12416376981) (lf 117658348077086) (lf 12416376981) (lf 12416376981)) (node (lf 106115288719529) (lf 1071947981182058534) (lf 106115288719529) (lf 106115288719529)) (lf 1876131) (lf 3490145)) (node (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 1153049057083326472) (lf 140750441922744) (lf 140750441922744)) (lf 16040943787) (lf 95668787241006)))) (node (node (node (node (lf 1204357) (lf 954862087988478004) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 8265060175009817395246) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 9076861010750892507148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1135037413527748780)) (node (node (lf 1006739467) (lf 6346391615862070296604) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 8265096213702441074752) (lf 26941189316623) (lf 26941189316623)) (node (lf 630857) (lf 140748628738080) (lf 630857) (lf 630857)) (lf 140754468831452)) (node (node (lf 12013707411) (lf 7084324430306089467934) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 792718755963994124) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 9003074054247129382960) (lf 8389402717) (lf 8389402717)) (lf 3424565)) (node (node (lf 86321998758028) (lf 1135007172930797622) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564827) (lf 1071965573368102982) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 3449251))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222793) (lf 7822284277342989189172) (lf 101716705222793) (lf 101716705222793)) (node (lf 7047028807) (lf 8560027918612425900046) (lf 7047028807) (lf 7047028807)) (lf 7852679221)) (node (node (lf 112710479093899) (lf 7822194192156302082076) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403519221903) (lf 954875276826361932) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416773) (lf 1062957271447273504) (lf 16443416773) (lf 16443416773)) (lf 3187075)) (node (node (lf 117110136283283) (lf 7084360459103108497438) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 792718756500865044) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 9076861041537218084932) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 2214846493) (lf 15033761888) (lf 2214846493) (lf 2214846493)) (node (lf 4362592311) (lf 828737101985218568) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 819744752848519196))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 792714901499150356) (lf 15638012041) (lf 15638012041)) (lf 1103514964915290292)) (node (node (lf 96217938911371) (lf 8264961085922410414108) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 15033172046) (lf 4362477613) (lf 4362477613)) (node (lf 16577650839) (lf 1108019656671526944) (lf 16577650839) (lf 16577650839)) (lf 3293461)) (node (node (lf 10671546515) (lf 8265060166213724373022) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 135248185573408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17248821471) (lf 3539285)) (node (node (lf 1400995) (lf 105564659515436) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 8560117987306438590472) (lf 1581121) (lf 1581121)) (lf 1621353597059760200) (lf 89620801503262))) (node (node (node (lf 10134610055) (lf 1008922875703066708) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 9298113876334496874550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 7305649325995941199894) (lf 130305886871693) (lf 130305886871693)) (lf 7852597305)) (node (node (lf 270351) (lf 10469621788) (lf 270351) (lf 270351)) (node (lf 16308953267) (lf 85221278220296) (lf 16308953267) (lf 16308953267)) (node (lf 1007711) (lf 9002902910864219226148) (lf 1007711) (lf 1007711)) (lf 3309861)) (node (node (lf 1220745) (lf 819749701456150572) (lf 1220745) (lf 1220745)) (node (lf 12953526453) (lf 882802294390292528) (lf 12953526453) (lf 12953526453)) (lf 1892515) (lf 3195235)) (node (node (lf 8412526037914533249156) (lf 9298122878036193493036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 6493893502061884063756) (lf 581699) (lf 581699)) (lf 13429788191944845590604) (lf 123158389915744)))) (node (node (node (node (lf 1204359) (lf 1008905283517022260) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 11677581358) (lf 101716705222823) (lf 101716705222823)) (node (lf 47834058006599) (lf 738668406630514702) (lf 47834058006599) (lf 47834058006599)) (lf 16040943791)) (node (node (lf 13624254603) (lf 7822131141761518780444) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 117660629778496) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 1062946276330831904) (lf 14430150867) (lf 14430150867)) (lf 16577847487)) (node (node (lf 7748434236364146507923) (lf 7895981169550786134046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 85221680873486) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 1153055656837546032) (lf 6241820701) (lf 6241820701)) (lf 3506487)) (node (node (lf 990878240020267148) (lf 1135012670488936512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104465551409306) (lf 6493884492663606050824) (lf 104465551409306) (lf 104465551409306)) (lf 16443613413) (lf 3375485))) (node (node (node (lf 2483200005) (lf 963875884313002048) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 7822320306140008218676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899512329) (lf 1153012773601722382) (lf 4899512329) (lf 4899512329)) (lf 8389566517)) (node (node (lf 112711552835717) (lf 6715398554930970476572) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458746023) (lf 7896161338824648720460) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002017000365523092) (lf 1044943972181000224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 12147925125) (lf 98966650126366) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 96760244731931) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338127) (lf 9076861042636729712710) (lf 6510338127) (lf 6510338127)) (lf 3195205)) (node (node (lf 6509830175) (lf 95669054717996) (lf 6509830175) (lf 6509830175)) (node (lf 4228309023) (lf 1062924286098145288) (lf 4228309023) (lf 4228309023)) (lf 16040927463) (lf 954852741669879836))) (node (node (node (lf 2617319431) (lf 1008918479804039244) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 864791189248278582) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 7305649324896429572116) (lf 5302214667) (lf 5302214667)) (lf 7986798647)) (node (node (lf 95667109314694) (lf 7822284264148849655836) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761493) (lf 7305658340891777351716) (lf 1761493) (lf 1761493)) (lf 3375389)) (node (node (lf 12282224791) (lf 963857187447881758) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 792723704772952100) (lf 35737953558581) (lf 35737953558581)) (lf 876645) (lf 3490135)) (node (node (lf 10773348923200854310916) (lf 8265060173910305767468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568160) (lf 9076680864566774104072) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1049465172316979368) (lf 963857187447791646))) (node (node (node (lf 13355901063) (lf 1135023665269669972) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577771) (lf 138550679928886) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464516) (lf 1153018271696814102) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1024123)) (node (node (lf 106505) (lf 9298113862040845713436) (lf 106505) (lf 106505)) (node (lf 31339638579221) (lf 792718755695558664) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 6789194543922755797030) (lf 1810643) (lf 1810643)) (lf 3260711)) (node (node (lf 237595) (lf 95668786544686) (lf 237595) (lf 237595)) (node (lf 516157) (lf 1071953478740197424) (lf 516157) (lf 516157)) (lf 1990819) (lf 3178861)) (node (node (lf 10846928735012479320070) (lf 8264952088618760306734) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 747674506507845644) (lf 1630403) (lf 1630403)) (lf 139104127639757) (lf 11544059948)))) (node (node (node (node (lf 1335435) (lf 1135006073083625524) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 123156980039726) (lf 128105521160359) (lf 128105521160359)) (node (lf 963880284776317062) (lf 1098956382188863502) (lf 963880284776317062) (lf 963880284776317062)) (lf 16577896691)) (node (node (lf 1155085) (lf 774711505353801756) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 954873077803106376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 882806686598234144) (lf 14430134419) (lf 14430134419)) (lf 140753462083774)) (node (node (lf 46732801187861) (lf 6715398556030482104350) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 792718756098211854) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305045) (lf 9003074058645175894072) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 86441664369572614550798358) (lf 13691584588) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389140541) (lf 639585916024897544) (lf 8389140541) (lf 8389140541)) (lf 16443547813) (lf 3473789))) (node (node (node (lf 10000343173) (lf 1008911876090257472) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 112162266251316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 1153022669206519822) (lf 128106595147973) (lf 128106595147973)) (lf 139104664576213)) (node (node (lf 918828891447050372) (lf 7895990175650529263644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 8265105227498765598796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12617996332616565440534) (lf 140750776483872) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3547567)) (node (node (lf 117108525670533) (lf 864777995108745246) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 101163324604448) (lf 135802102669463) (lf 135802102669463)) (node (lf 6375989279) (lf 1153055660864077932) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 53330676293661) (lf 98967589650476) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 6493992579054663139336) (lf 12953575583) (lf 12953575583)) (lf 16577847527) (lf 10940022812))) (node (node (node (lf 4764852231) (lf 123151745400899) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350181) (lf 900819986267308086) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 738672804677025814) (lf 1679437) (lf 1679437)) (lf 16577880247)) (node (node (lf 1006739465) (lf 9298023790048298139676) (lf 1006739465) (lf 1006739465)) (node (lf 105564995961000) (lf 123159664394326) (lf 105564995961000) (lf 105564995961000)) (node (lf 1745097) (lf 8560081973902582349860) (lf 1745097) (lf 1745097)) (lf 3490077)) (node (node (lf 14429905047) (lf 7896161313535881281566) (lf 14429905047) (lf 14429905047)) (node (lf 1405158271937331252) (lf 792724804284579878) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 1892581) (lf 3318163)) (node (node (lf 95119098552453) (lf 11543363628) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 9076689871766028861448) (lf 141300197744817) (lf 141300197744817)) (lf 16040960235) (lf 10940039198))) (node (node (node (lf 1188989884648439812) (lf 15033172003) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304007577741) (lf 7822338327135587500096) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 828752495148040224) (lf 7449731143) (lf 7449731143)) (lf 14020088513050675216444)) (node (node (lf 3288604681) (lf 9298167905236374257692) (lf 3288604681) (lf 3288604681)) (node (lf 64325255864357) (lf 1044920334828765192) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 9076861025044543668262) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 1269907) (lf 819754099502661684) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 891820488761327684) (lf 516147) (lf 516147)) (lf 7852597349) (lf 3162479)) (node (node (lf 127005338443943) (lf 8264961095818015064110) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 891789696731185164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590573) (lf 1008901984982138926))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864790088998453300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 900815588220796974) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 1153018271025725452) (lf 112713432342661) (lf 112713432342661)) (lf 1067481769849749676)) (node (node (lf 110512261111941) (lf 1135030259721961539) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 1008911876090347584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 647245) (lf 1107975676205760544) (lf 647245) (lf 647245)) (lf 141304224653533)) (node (node (lf 1543675923) (lf 1008898686111711262) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 140747891343368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 9002893910262034235440) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 85837127663781805736280084) (lf 1135006073419169844) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558540946620442) (lf 140750642700356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852564549) (lf 3342711))) (node (node (node (lf 1089541) (lf 963870381587324982) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 100067638165556) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528773) (lf 6789140487533087719438) (lf 4899528773) (lf 4899528773)) (lf 16309182643)) (node (node (lf 5167751181) (lf 6715389547731715719196) (lf 5167751181) (lf 5167751181)) (node (lf 105015240155303) (lf 117661166649416) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308438262509879364) (lf 140749836845088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224555201)) (node (node (lf 14295408787) (lf 8264925058224903012382) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 1062934733740933134) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353237) (lf 9002902928456405270596) (lf 16980353237) (lf 16980353237)) (lf 3408193)) (node (node (lf 999903581552459926) (lf 1135023665605214292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 675614713043927048) (lf 8389107757) (lf 8389107757)) (lf 7047274567) (lf 878288799225069596))) (node (node (node (lf 13221601413) (lf 109962102161480) (lf 13221601413) (lf 13221601413)) (node (lf 7181017131) (lf 116560312827956) (lf 7181017131) (lf 7181017131)) (node (lf 15638012101) (lf 1153055654555844622) (lf 15638012101) (lf 15638012101)) (lf 1135041812513980628)) (node (node (lf 5301854223) (lf 98966515908636) (lf 5301854223) (lf 5301854223)) (node (lf 35737416622125) (lf 14227767374) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038151) (lf 140753326932000) (lf 14967038151) (lf 14967038151)) (lf 3457291)) (node (node (lf 47832447049751) (lf 900806792127774750) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 134150821412896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826975) (lf 3342663)) (node (node (lf 417827) (lf 9297978762848117375020) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 1153018270757289992) (lf 12819226783) (lf 12819226783)) (lf 15503777959) (lf 864780749256523806))) (node (node (node (lf 10134560903) (lf 138546787237955) (lf 10134560903) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 12214452278) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 6125057705276382412822) (lf 59928551661581) (lf 59928551661581)) (lf 7986913385)) (node (node (lf 3288457225) (lf 112160655638556) (lf 3288457225) (lf 3288457225)) (node (lf 12148170899) (lf 698136016694919176) (lf 12148170899) (lf 12148170899)) (node (lf 1007709) (lf 8560118002699601379364) (lf 1007709) (lf 1007709)) (lf 3178789)) (node (node (lf 1237141) (lf 123155906297886) (lf 1237141) (lf 1237141)) (node (lf 12953526455) (lf 828759092217905179) (lf 12953526455) (lf 12953526455)) (lf 1925351) (lf 3514795)) (node (node (lf 125906229502117) (lf 9298113870836938735660) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922736) (lf 9076861008551869251592) (lf 140750441922736) (lf 140750441922736)) (lf 1071986469458493610) (lf 109962438402120)))) (node (node (node (node (lf 1335429) (lf 954862082686738484) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 112161863598126) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 1153055654421626892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999)) (node (node (lf 80396297311661228071944203) (lf 6420178592157042720796) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060967) (lf 116561118134336) (lf 61026184060967) (lf 61026184060967)) (node (lf 794701) (lf 828759092217905184) (lf 794701) (lf 794701)) (lf 139104597410012)) (node (node (lf 12013723795) (lf 7527046288075924013086) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 792710508485935116) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 9076861030542101807152) (lf 6510321693) (lf 6510321693)) (lf 3522869)) (node (node (lf 990878240020267148) (lf 954868685393788992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 140750776918086) (lf 1466539) (lf 1466539)) (lf 16443580645) (lf 3539321))) (node (node (node (lf 1409392645) (lf 900825489529700416) (lf 1409392645) (lf 1409392645)) (node (lf 128105521225897) (lf 8265006135112823734324) (lf 128105521225897) (lf 128105521225897)) (node (lf 4899528713) (lf 8781388847497343172622) (lf 4899528713) (lf 4899528713)) (lf 68727329415253)) (node (node (lf 112711552835723) (lf 8264916049926136627228) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 1008918473160114252) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 1098986069003108384) (lf 14295802005) (lf 14295802005)) (lf 3195139)) (node (node (lf 10537312389) (lf 810734799580200990) (lf 10537312389) (lf 10537312389)) (node (lf 65424633159703) (lf 882790749048438804) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353181) (lf 9003056051943247773766) (lf 16980353181) (lf 16980353181)) (lf 3522881)) (node (node (lf 35736342749213) (lf 1135030262674980960) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 882780298318970888) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 864780749122306076))) (node (node (node (lf 7231862348606289805445) (lf 112155421147203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 9298167918430513791028) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 1098959680723746836) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298262528114529304756)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526761) (lf 1135030259721961550) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116066455) (lf 140753863868448) (lf 135804116066455) (lf 135804116066455)) (lf 3162391)) (node (node (lf 12282159251) (lf 112160789856286) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 17180131355) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17248821469) (lf 3359063)) (node (node (lf 1466531) (lf 9298023798844391161900) (lf 1466531) (lf 1466531)) (node (lf 35737953509409) (lf 7305793433487435923464) (lf 35737953509409) (lf 35737953509409)) (lf 128108474212521) (lf 86866653634590))) (node (node (node (lf 11208351879) (lf 1008922871206674499) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 117659958689846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 8560027923010472411158) (lf 121509793800333) (lf 121509793800333)) (lf 1693418338862825528)) (node (node (lf 401423) (lf 1134992876326469660) (lf 401423) (lf 401423)) (node (lf 8929043885775664726162) (lf 74775045341192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007699) (lf 9003056033251550101540) (lf 1007699) (lf 1007699)) (lf 3326245)) (node (node (lf 1515669) (lf 864785697729937452) (lf 1515669) (lf 1515669)) (node (lf 12416622761) (lf 891809493645049904) (lf 12416622761) (lf 12416622761)) (lf 1990891) (lf 3178857)) (node (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 666609712812425228) (lf 614467) (lf 614467)) (lf 13429788191944845590572) (lf 1376419)))) (node (node (node (node (lf 1335431) (lf 1008905279020490804) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 8265096203806836424750) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217785703672605851654) (lf 792711602964267022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023)) (node (node (lf 11476787339) (lf 8264852999531353325596) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 123158187999296) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 1098975073886666784) (lf 16309199059) (lf 16309199059)) (lf 140753999085790)) (node (node (lf 1220629) (lf 8264916051025648255006) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 78073580224526) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 1153056756349190192) (lf 8389369933) (lf 8389369933)) (lf 3522871)) (node (node (lf 18144022421519) (lf 109962437705800) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575925) (lf 6789032397843495747592) (lf 4362575925) (lf 4362575925)) (lf 15906676933) (lf 3391869))) (node (node (node (lf 4630683653) (lf 963875879145463872) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 109963242962996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 8707655914397899292686) (lf 57729259970569) (lf 57729259970569)) (lf 7852564533)) (node (node (lf 112711552966797) (lf 7084333436405832597532) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 8265096220299510841420) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1062958370958917664) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 14295408773) (lf 7379517371482252951582) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 96767425511456) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510338079) (lf 9076861061328427384936) (lf 6510338079) (lf 6510338079)) (lf 3227973)) (node (node (lf 53330676293663) (lf 810742496161595436) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 1098953083653980168) (lf 4228243487) (lf 4228243487)) (lf 16577798375) (lf 963859940924637212))) (node (node (node (lf 4764803079) (lf 13691543628) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 8265006136212335362102) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 8560027921910960783380) (lf 15772262603) (lf 15772262603)) (lf 7986667575)) (node (node (lf 95668115988618) (lf 7896071240443822080028) (lf 95668115988618) (lf 95668115988618)) (node (lf 864788446912544936) (lf 123159530176596) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1843415) (lf 6789194542823244169252) (lf 1843415) (lf 1843415)) (lf 3391773)) (node (node (lf 14429708439) (lf 1008893184392675358) (lf 14429708439) (lf 14429708439)) (node (lf 3825655861) (lf 882795697320525860) (lf 3825655861) (lf 3825655861)) (lf 827427) (lf 3359067)) (node (node (lf 10773348927598900822020) (lf 112161729380396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779502624) (lf 1153029265873731592) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 128108541313192) (lf 1008895937332641822))) (node (node (node (lf 13356032135) (lf 1008923975214694486) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 9076861016248450646038) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1007731)) (node (node (lf 3288604685) (lf 8265105201110486532124) (lf 3288604685) (lf 3288604685)) (node (lf 29140480991253) (lf 828747552714588168) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 7305703377987562766374) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 253979) (lf 954858789789138990) (lf 253979) (lf 253979)) (node (lf 499755) (lf 1098975076504469552) (lf 499755) (lf 499755)) (lf 8929278100447367282850) (lf 3195245)) (node (node (lf 10847144907794593103878) (lf 98967723868206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 792710503452639244) (lf 1663171) (lf 1663171)) (lf 139104127639725) (lf 810743601377476654)))) (node (node (node (node (lf 1597579) (lf 864791194952532022) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 9298167915131978907694) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035937878814244998) (lf 1107963581577822222) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662547)) (node (node (lf 1946263563) (lf 819747501627588636) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122137102) (lf 13422411848) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 891813885987192864) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135255903944894)) (node (node (lf 10182836931262867980292) (lf 7084333437505344225310) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 828747553117241358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 9076861034940148318264) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 86441664369572614550798350) (lf 123156577386574) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 6051171642093026263048) (lf 4094074925) (lf 4094074925)) (lf 15369543845) (lf 3506557))) (node (node (node (lf 11074084997) (lf 1008913531800387648) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 1008905279020580916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 110514274869385) (lf 1153029266276384782) (lf 110514274869385) (lf 110514274869385)) (lf 139104664576181)) (node (node (lf 918828892453707914) (lf 8264925057125391384604) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 117661435084876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104422856248672278) (lf 1108013059601661984) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761)) (node (node (lf 117110136348821) (lf 7822284265248361283614) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 108862053597216) (lf 135801968418983) (lf 135801968418983)) (lf 1843423) (lf 3211591)) (node (node (lf 6510092321) (lf 9297969755648862617644) (lf 6510092321) (lf 6510092321)) (node (lf 1581247) (lf 7231862342004387381256) (lf 1581247) (lf 1581247)) (lf 16040911047) (lf 10469531676))) (node (node (node (lf 2617434119) (lf 123158389325902) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 109963377180726) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 792716001010778134) (lf 59928551710733) (lf 59928551710733)) (lf 16577781975)) (node (node (lf 2214715405) (lf 8265042150715703230492) (lf 2214715405) (lf 2214715405)) (node (lf 105564995944616) (lf 9298167937122211463254) (lf 105564995944616) (lf 105564995944616)) (node (lf 1843401) (lf 9076590807967389319204) (lf 1843401) (lf 1843401)) (lf 3522845)) (node (node (lf 118209782210711) (lf 8265096195010743402526) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 882796796832153638) (lf 106115288719541) (lf 106115288719541)) (lf 1925349) (lf 3375457)) (node (node (lf 125905692598437) (lf 1135001672419491884) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695665) (lf 1153030365385375752) (lf 141300197695665) (lf 141300197695665)) (lf 15906726091) (lf 10603749406))) (node (node (node (lf 11342520455) (lf 15033720928) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 8265060184905422045248) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 882795691481792544) (lf 5302181903) (lf 5302181903)) (lf 14020088513050138345532)) (node (node (lf 270345) (lf 138548935098396) (lf 270345) (lf 270345)) (node (lf 64325255864341) (lf 1062934733338279944) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 7231952435987167510576) (lf 1728715) (lf 1728715)) (lf 3457325)) (node (node (lf 1269899) (lf 864790095776448564) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 1044942876092203076) (lf 516139) (lf 516139)) (lf 7047258181) (lf 3244399)) (node (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 1062926485121400844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307497500845) (lf 1008913530592428078))))))
set_option maxRecDepth 524288 in
private def p24833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c622385d6864f070c02a85b1064d3b0e1e483949d8310f42e84ebf87d600b41ff4ebd8bba186275dc2550c0d3aa61f98ea89d73163475bc5bb043a174a75ace8f0c053ace30e86830c8d3ac636b86e29c8709441ca47359c861cd2757c5b907ea110420f4ea980963aa2756c1c30b6607e2755c3cb0a8e1a6a754c44708213a9e14681f69d4b1d1474c81f69d471dbc2e64ea18796151c0d34e9f801200642cd84ad082109ce13983949d3b36ec39f46f583860c940a486f503f13a6e33285bd1c113a663ae86f69d2f09f423880bc9d2b1cf43b74e93851e07da748c6051d1f15bc3234e8d80ee374a745c59b095a38da6a9c3f31aa516be2d784b908313a2603e86c38eba1b0a1a7c5c300d610821a6c34d07120d3a743c03b1ccd3a162c785d48e33070438c4e838c8e0ba43064e818996108273fc1c303ee391e723807c88370fd420d47818386041c19281f902961bd637a86d18f021b4273ec071083d36e603b8db89cf716442e849bf873a0e5c1cc89be9cf313cc1e2869a8ca32e945db83011751192e1d885371c19183632885610c951826306855f0c1139de33a8517014e383c2f5826d0f3b1e7437fc7830dfd39d631a8639152139ce04880b89ce30f041a34e6f814e2392736c13f063939ae04880d49cd302440684e67812202f2715c3871c561e52732c0d5049602441434e6385aa0efc1f34e6185aa0f9a390c3870e621c82389c78d0e25397e04880ba9cbb05fc0bc80ba9cb702440694bed81da03e40818bec9cb3073412580249caf1a443144327864e07e272ac3bb07c1394e14586189ca3005c2bb4e4f8b66105e1f684169c9b0fb403184189c970b941ca4e49839617042bb4e4781b21afa262c111098a127a722c21b0b8201a410346e98dd2390e3c986c09c8317340fb8e3f81b21dba71ec0fb180101e606b80789c77005400d80d29c73129c3cd874b8f1a1d2a71bc3f3089201042084e35888e1742719c8fb035a259a718c5b50ba538be2458aca9c5b001c37387910d5538ae3d1871a9c530e6c1ea4e278cae1e2e3cd86710d731ae43c543fd87d60ff25f8c03100722fc239ec7910e7907560e081d48d631cd43588e258ee2173233dc6750cf5388e33a83a30cf538862da85d09c3f0fac2bf843307f9187e30f85048e330bec2c0803503ad1bc637887910e31387607d80ef17d1386e322868a9c33055c2a281aa8183151c1e5869c817f02fc00580c09c2f0f0c6ab4e0d9c1a152a70ac5430cc61a6a709c177076e032c0cf4deb875e37aa708c6410c7a15da707c3a70bd619fa706c3d71c171d943b3872c834f05ec0d34e098a7e1a94703c3bf0d39381625f8e039b621b92700c52b0d1937fe345868d0c3a16542bb4dfd809610326fdc01b002a151406946af800e1ac4357442380ea108a6fcc2d107c1108e1fa84cf0b86108a6fbc3c90d3d37d62c8840a8d9b16040ea46b5878a1a6208fc6ed023e1ad43664df38992108210cc1cb0b7608641034df1868a37826f7c2ed072937b617283489bd70e741eb4de987e6072402680248efb1e443be4de7965214126f2c59f009a103a39cc75d0e71378e3c986e89bc3187433246ef8b72376a35bc6b70ddd026e0bf809a85430a9c15083949bbf02640694ddd87ea10726edc3f5083d374e1fa8dd29bb3369458e4dd783ba0092370c5370a7a276a09ec13d0dc13756154823a8417082c2e085c50d3d374e2e3841e9ba317141044dcf8396082a0c9c523032504f63d1875e825704f40958024826f049c09b80249b9b092415f41918a5206426e5c3f5084537261b882d507c1371e1fa85c7084536be0bc8dae9b8b072c2e3820a9b872b043528a809b8305e40c94dbf95821a8456246cb8f021b2a3bcc7850ef136f630e86468e1f2b8c30089ee8d7b1af43874dbb8f261cd26dcc5c7041136de3af874f8f461d3a6dac6d70ec11bf63cc86fc9b671e5c3b047558ece1d526d8c6b90ea536a60bc8da89b5f14b40c94dad8e721d743764d438a5a350a6d5c70d0f1a1b626d4c52f0325369e39a87930ee136960bd817f01a5368e31a83a30cf936862ee86049b3f0b4c6c74d9d84920aea6cdc5b70ba1176612485ff03be0a0a2ebc5d70aba17626ccc2811b2f0e540e882e10609365635d879e9b2702742f48d889b231e5c6c0c3a11b01363e1b883e09b1b0db41f04d8b839a073c1ca4d8984920a126c3c2cd13a5361622c85049b0718043474d598cea35626c0c6750a3618d433e4d7f875a356a6becd6307a935ee39386d78f321b5a6bccd6307a535de0ed82808353033c0d44d758e4e1c2e3cc870a9ae70fdc1fc85049ae3124c2544d6f892612fa6b6c0b503ca0a1a6b5c30b1acd35a61728d6784920e526b2c1750a36061a6b1c7970e4d358609883da9abf06cc4a44d5d875e0eb44fc4d5b85c60cca6acc51b0cf9355e0bd8155034d35562c785d09aa7166c208476b8dce03663c886f081af035c00980d88e5f1af439746ad8d5a1dac2ad47078f061c1a381c7a30e05354608580249a9f05ec0d44d4d83c208ea3cbc7990f2d352e03280d29a931c946a3c7a30dc135161b583e09a8705e405b81928dbb0ebc1cd8175058e0f5c051872d03121aee35d86dc832305e409981909a8315bc2b3817b034e055c0aa866487b705e40c843d987b60dd41ec4d3f82ea143c1cd81bd030d) (q (ReplayFast.packedGroup 6 0x33be77f841699db1cf46144ce3879631a62a38d4e9863147c23a4c298ede3bda2bec5cd1dee15f46148e8b186104b6096811498bb00cc7534c278b0e0ffa5f5cc69184d24be62e8c151e3a05a44978beb0076338c034808b042e3092671cc151826308c6128c2b02e2309c6348eed185931a62d980611da619b406c8c310ede3a2c77b8c2898bb3c744978beb02d200ec62e80690116085c07680ef18f531760b88c6908fe31740768c7d182231e2634c0ed1901319e6348c67064a3c6463385a900b607e437b871f1d5a31b40cb8c8098230c9474c492f925e3c7478b80ed18fe109c640492f97d600ec4978ced1df630ac2c8841109b605b40b88e8b1822309c618832105fe33bc6178ce299df16447104ced80d61e8c6774ce9843e01a4045492f82da3c745f5803b02e23a2c190892f0b22104426d80ed1902312c63e8c8508fe0bfc671c491147d31760768c5c925f3a2c0b48f1d02e20c847878f1b1d4a065c791892f085a33b2669c52d0329314e669805b18a633a463f8ce3020e065c37a4f238a8e0692790c21700d2383a78fc541034912ce2598d529e3b01ac6ee4cef985a05c47458c270cda30c2497cceb19de315c23f82ff125d026e22c809a9e3731bc2168c6c9e3331bc0cb8c8299db19b46764c6798ce065c63c4c6998d2065c63e4f179856109c6144beb97d630540718bf29e2b1dc477b4da79b4e3bda71fce3f1ded3c4e2d384169deb016c77a4f118b5207da787cce7085a339277dcc2d085a30aa74cce191d32393a76ec58d0ba13a9e2318e1e8df31be470c4ea5990610b46404e7f9d5a16cc14686f89cef15046a74beb81da03e45f54c2f88fe11f46174e418a3e154237cc7470df207da707c2ab1b47170410340078d96001a6bfc5c708413096076810318491e8e2dc84208f33143c2a541119ae604423c8c2151df51bd62d486f48f1b015473f464b836e192a3c1c5a91c811d9e2bd85cc8ecb16ac752475d874e39da105c1cb04151b760dc86dc8eb70154753455780be155a2d7c0630b5d1d660318edc8d9b070436647578cea383a0c3c175030d06660bb8198833f05dc0cf46818cea1a020e9c1c103a507660e081d883af07040eb418982ea06220c2c17503090fee1f583fa88030fac200474586aa35fa0d0c177034106760bb819c833705dc0cd41f5838607d220cc3ed083107de0e181f683530f1c0d445d9859e1762398c6751b4519f633a867c8cff19d433f47178e621c5a36fc7310dbd1c8e3b387648d8b1c8c362471f8eba1d12047c783011d1b263c186c88e1b1e3438646c78f321b1a359c7990d651c763d1871c8e231e8c38846ab8f221aaa278c75b09e11c763ab84f08d8f1d6427843878e3e0e1a359c71d070d023e363808e800f1acc00346ab8d56001a748c6830b2a3a42770c56f0c093ab62d9806308fe105a0c7c179031d39f602e8ee09c9f018c75644c587ea39f21fcc3f9098938660318e4e97e300d45f84e1382f638626fec53d1c2537e61f98dfc9beb0eec6fc445b87e637d20c9c179032504560be811484a7073412942078396081a1fbc3f708b506360bc818c832b05e40ca41ef839207ba0f6c1c903d907ae0e481ea840b072c102440d87e61032209c3f3082510861fa842085df073c177449f87f2127a0d2c17b034906ae0bd81aa834705ec0d14d5987523562207c3f3081d102e1f9840a9ba301cc6e844cf8b86133a10cc06f043138561e28e149b8b01dc6e24de587e637926c1c52b1b053c361c7838b06913c2e0a680249e13085c045441d80ce0fd422184cb08393c1e03481cb042e0aa41034f05887e376a781c01b01713c06221806b1d9316fc6ed4dd3888601ac6e9434f88860fd4264834e9c8b17743014d698b2e3b2215ac3c11ad1082610d8069039639142e082b1056a082237cc7230df10cd622c84788413082419a83949c83070c1478e408edb38fc2e646d38eda1b4a3a9c4f10ea612fa6e8c1cb068a374277fce950b993bee0e58efb04111d263cc87489b7308546dc4efd9af60f42088c61f0a0a044424f4efb840e0cd41504ef989aa18321ffc3eb07fd07e60e181f89da7070c2d48ed29def15fc2e64ea583863b8414a8ea49d6716547594db9839636e2749c1c31d251d4e3a9878d0eb536e619d8db89deb16a47534ef38afe3bc62d185cc9d0300a403e47358e6a01f23c9c0751d01133e1fa8075099e10823c0c05f0f011e162dc841f87ea01ac20f46138bb6184a3bbc7930eed1dfe3c2877e9ddf006c06d4eed8462175a754c5911d513bae29f85509dd3087c2eb4ea9895e3aa2773c5bb0ba11c6e3d1871b070d38d62c88e349be716e46f94ee5854a0e52753c1c31d4d17be2ed85ee9dc718642b786649dc316ac24084169dbf15bc30c4edd864a3ab276dc3f50b72111420f441187e610420c7c529031d3b662af86189daf11342eb4ed5889a022a2eac5bb043e112c2ea46cf8f221b3a2abc5570aa63b4e19281f89d930fcc0238ec89da318941ca4e818b720fd42208e8084330aa410c4ecf8ad615b40124ecd851603522d7c3ed065e16bc7568e999d321d12765c3f50b1a011c21e8ec988e2103a760c46f08d614126f9c5911d810d0e1fa85b7088237ca19fc33f06860e523c3c5b90ba51db639187868ab71e4c3b6855a9d8f16dc2e94ec5839608222eac5910ba9) (ReplayFast.packedGroup 6 0x7441404f01863e3bfe1c782829df70efc35283e69de3144c319867c9ddf18cc6ac4ee9877e0f9276fc74b094d3b561dd83e68d5f136c55c44558d4a0dc41f4441987ee1412196c1fb0571097603a8ddc84af0ee41b383e48063162c0184145808605040bc818b0a09023e03e81c107da1b0435f8de301b21cf40ea8e4f082e106412e8257065a0cac0a283870d5e11540474d5180da3542764c5b303ed3ab6725864c9d3b04341774c2580de3092749c06d1dde0582729c5a900aa3c4471281f89c7f1c1414e4e2585c60ecc383c29d0e0e0e1a6f8c5810b99374e29f869a9b9f01c47644c27894a309a609c06f1825371e72981f69b4f15a476f446f808e11bc2074d3b808a07aa69cce9d1c31131e2cf84c6988b01246224d378c420bba69ac59f009a065a696c207056a3b120f6c0490b3a0c5c0f64d1f808e1032687c581006133f61dc8d8c99e317941294cef805a01f2674c56f0abe1932672c5811de13316265843b1afd131e02684108983131c26085048e8f1b2c0eb46c58e8e1b1403e4c778b4611f467744b38b160ff40ea845d04aa399a025c04b0965316e2d68e92988b08a42c98c0d862207b23c8c2fd0f212f9e2c583fc8f2316240eb45e788ae179a378c2e506951b2e365812086730a2c37c403d807a2f9c07f8cc4840b1e442ae81ed03d60c2c13882a1072a0ce410245a184e20e52043c42d0b9900f601e808686bb164426d8e3680c3109c73f403d80c2311401e80ef1a1d0186030844d0b4200f46878065181a00ec0458ce902da33141158cfd02d2316c1e78cf118ee0bec1928ce70de20d72606c03d1a1e03ec60646b18d620ff2030cd370cda34ec7458d2d007a343c2d084331dee24bc3b78c0d1a3e110c69a806119fa11ec62286d180ca02446144061886624bc6068ef70ede1cf4672841700c21b4268fc66d1a763a2c69685a1086624bc606803b1a3e33c469c8cfd00d2368e108808a9a7319b469d8e8b1a5a16842198ef70ede036467386d09a3f16843368d3b1d1634b42198ef70ee2378c38c816d18b516862d08d370b46169c69c8f011a69168622685a11dd233f22d0c44d0b661682018c03104be0752675c03705f6075a673c05f064a07e2672c5a700d211f423f8d39188a30b4609821119e1335e2ce81ec9857054408a4217845600fc034821694bb164c0f549378b8e3c123a1c73b0d6e075a375c5a9185913de61586cc842f16ec2c981979d8a081c0f682b503d505262cf81ec807b13dc0a48c0d007a1bac6224149926e33f410b80690076022c224819702921b460b48c76829300f4622893719fa3c8469c8a5d1a6a39f43a186d102da316c0838148832f34b449b8cfd042e01a401e8c451e4234e452e8d351cfa1c7c3b985ab06463b142dd8ef71a6d052602e81970291297649b8dd319f927e613c81ea832f065c662493789ee00f46228937088634d423f817102d2347c6088c76926f13dc0f8803d188a05c468f8169198a31dc1a68197064a24dc0d183c714ba03244fc4c2f8b0230ae6f18e248dd7037c66245a18f0a34d227bc42509ee16842eb8d368b4310cc6968e8b1a7605c43368d1e89ef08c41168d371a3e10cc66b8d2c8307378c1ab81d6823f01ac76d408782e2347a01ec065007a08c410b822d1a6e33f468f85a1023e34b40438c2f023e34b401e823109ee34da043c11f1a5a00f421280871855047e01e822d1a3e08c466b8d36807b019401e8d2d00821124045403d99ca009c01f803d007633c462d8c0d0b1605c40b48d1f198a31dc17d8183020e047c0eb46cb8d961baa672c065011610946154cdf8082112c0454c2b80ca13dc69b82311da913de2d08c2b09ed16862d085a91e0e33f2615cc2b042e08b41118cfd19e216a466f8d2d086630b266fcd1f19af3a2c3368d3a985700ec032808b185611246964c2b99ae33c4032803b011610946158c2d19fa16847834cd780ca00ec0458425012209e405e81eb0aba10147838d2d185633f2629c13118a530be2148d3502d205b46ee8c7718b612dc3c04c2d807216042e687711b76378c1fe81d508ba09547434c2b8b5230ac27b809101163bdc3b78c29088634d2615c03b09ef24bc606447b8b5238fa23bc47709ee11ea147c5b300c60a3c23e86f8985316cc03180d91d9a07da612c2b70b82373a609c2b71b4524be6d38c5c8deb169c3b8876f1b761cf470f8487082d15f637a8069185215f46e38c2a8afb30a437a892f011201a4212844d02d230b460a8c130b4e30940308e0f185e105c39e876f0af933562e28df099070d9c1f045e18bc231aa63cc6ff070d31be2a586c70ec131b6172831898cf09442bb4c2998ce017423f892f01da11342128c830b4e105c224873d185231fa335ccd70cd6337a635c09304a5319e49780ed0886320262bc3bd07cd308e2da8ebc97d7163471846f58dea308c4978425089a110c6168beb1855314e29683da97d705a40b88beb18251bd6497844d125e05a462986f498ab118470f4c5398a603b463c4c5380ba10942d98ead0e861cf4368876f089205b40b88c531dee31bc78c8c5719ce041c192814898a7314c63546f5925e33540b4892f084a016c221816d02e233ac6368c5518ce339408386f499ab110c66a4ed3878a0e52753c27d05b13a9602f8ed29d3316fc6e54e7f80b639fa71fce3f1de9))) (q (q (ReplayFast.packedGroup 6 0x1f8c00883390b1a17746ec8e4896532ca400487e3001e004419c83110b1a3acc0048fc501ce2c6a594cb7f00121f8c007801106720c442c68eaf16523ace2ee85b50aee37667598dd88df316cc37c4eb38bba003c008812189f20482594c1f100123f140738b23051e2ca2757c0090fc6011c21a842f16f9397627e838d1d661a726ecc603016a18125bfcb7f062133ae2c58cea96ff002475746cf8dce1b3c0a543118622037c19c84251ad204045bf4b4383920114012431186222dc407e8b4296af039c5904b13965a039c5894311862200240808b2f81d23762188c31101be2cbc19c817902fe040405c8fd51b5a3f5a597ce5d01bd0c467b583f501be01ec19c8027005a00ac014876b062210ec6b4431196ae2cbc2cc8b6304fe07bc188823c9ed7037c0808f6b16dd3f5e22e84711c3e2db27eac33904aa09fc3668b549ed7015c19c817902fe3dac013802d017611c45b64f6b867205e40bf8f6b017602e422e847104aa09fc5b68e1f16aa1cec35b86cc9ed7011c5b685a70dea3bda5c8c0091b49048609084fd071a0e4428086290d061a6a5c0c57f07f91d6e2d9875a96b72c6473e8b5a96ff2dc421b8b6c96c701145b14b098cc60d42078c0e501e22c225b9cda505852d8e2cc827f03d51ec63d881af036e1eea3d8c7b1036220fa3d3cb630f9606e43d34b63835a06cc3d84b5996fe2e225a2c5bd0c312c9e13d8f6a8e8f162418087468dd31ba438c4b11872605e40bf80bb017e01141414aff895a193219cc339164e03b45a2476b82fa05fc0e5807700490ce67eb8b591faa2c4428184f902fe05ec7ee8b731fb2095419c80711fbe03445c0847505160ab415480390b1639745c88b63007616b457f80550ed6075219ccda500de2d8c7ee8b7302f60ce45c5c2ad01ad0ce65c585b300c636940328aff085e05ec5c8847d0672035a7efcfd51622011c1f98fdd16e63f640be817f02f601c40688025059e1fba7eecfd71faa2c441c982c51fb70a0c7ecc50302f213e40bf80bf0172011c23a4fd79faa2c44281817d09f205fc0228fd71faa2c447ec8b271fb603bc5b94fdb808a05e40bf8fda9fb33f54588804502f205fc7ec8b731fb709e405c4fd980ca040457f4fd79bd211d472e4fd59faa03d457f4fd581c62c9c0bf817b1a953f4e26f84d70835376e7678dda81b701c406d4fd18a360ea433f4fcd9a920f5272bcb25085a2c8a586c51b0cfd2b9637f872a82431a446ff40eb8032005c2ee8577001213e41c885010c0a07bc7d58e56800f001c09040df9f9a1f8c0758b0d01e2037c57a8065163903ae07e80f701d62b940328b089f9b1f8c59b8b0b01c203cc58a806515d900c601c858b1f9a00c27e7cda516293f366d683fc985f30bc6874fc9885a10cc5be47e39b4a1f8c7e480ef16112dfe2138b7e9f8b0e4c1c68fc49f970dbc11a4fc981f61f8a7e3c5b70d3d3f1615d80da8ed71dac0fb431780920c5a72bce570d153f0e6af8b429f8305ec7de442995f610a457c4fbf887210cc57c4ebb88ba3aea19dc33b047d3ef66af8aec9f772c1c34186049f731a4458347e38fc62c327dac5670c0d1f8e59b8da51f691ea63f180a30f513ede3eb81af10753b3e0be817f1d9d3ed606f8b1c9f6705ec6af8b369f6314dc1bb40db82fe05ec06d4faf87620f5270dc5271c3534d62e380771a693e6e0df8f9a815302a40c447138e261ca22f1c5e30a093eb60e681cb05713df66d480431f210c5e18b8f7c9f5718fc32185769f530f0c2a2815f034d3e9e2b4855d0c993e9628781bb1f393e8e1e1815503453e862a28157034d3e7e28781bb1f3a36d42a54377833e09be09e854a84d709bc1bb826a9f3b0e9405181889f3706ec0da88909f3306ec3d74f97884e10d45e54f9583fe0d327c9c52f0d193e4629783da9f1f04c41904f7d8b3a07ba160c52f1ac10af61b481ff0469063e160838b057904ce099818e9abf3df46af8a789f1b124c38e4f8b83f60d327bac6631ee93c360fd8f0d05753c9e1ad8f269f130f2434e4f878a4635827c2c5210a7e1a842a84f838c6a18e45524f81877e1a947bb4f7d9efa25227bfc24305921d727becf7d035a3de44704f7d836a2aa26cfc3bb1b3d3cde35285210d163cdc7bdc6a704ad3de629183db077e1a940b783e49eef0db41f24f5f9ebe1e6a7bac15d06953dce1df8f718d460f927b7c6a30d153db6098818c9ed716640f54f25822e3c92311c623093d3da63c58d589dd71a947754f678b3a16643474f6585a60f9a340c5eb0a2e1a023abc5170ead3d8e2ca864d1ec315bc3034f5f8e9612a27aec2011ce1320e1dc8c829eb71e847774f5985aa3d5e1b283e09eab076c17383189ea70efc1f04f5184820cfa7a7c1db06313d362cb84109e971c4432b87448e9b35e433e46bd8d7a1d327a4c63b1e693d1e6b1867e9e8b148c0c983db008602ac09180249e6b0e8c79a4f43876a14ec0a3865703420ccc7a0c7130dc93cfe1e482b89873035c61c4f3d8932045279dc6df0e993ce6397878e9e6f135c70483bf0a7e1a6c2de8de09e6b0c1c386879b0cf93cce1df86a307ce3cc66d4852f04fa1a32797c13106393cb60ed8f291e571a0c1414f2983b60c6a76ac2d11da93c9e31c86709e4b18ac18e4f1b82720c7278cc06f004928d6319863514693c5e28987309e1f150470b4f07813a) (ReplayFast.packedGroup 6 0xa1c12482dc965b07441354b27814e09b2592c1db047d1bd61248282841f109c37a4205841e0812580cafd160107de21681f68ecf16a43b34b23885a31da043c5a7010d24be219892e88f710cc23d42138b12084a590cfc916b12c7e1e28f74857b01fc15e4b1d808e3a5a57dc2cf15f502a61d280a88f630ea43d84b1980722f9a589c0631d911a0601b8c268c270e9c34044cd899a33522d5c0751989161e1de8e76852312042d582910c2506a60bd81a8861f16642c3410d861e04323b5c3f50ed52c1e297868a960b01dc6bf4b018a8e03047558e170b7a199257ec3bd1f412bee1e4861703fa3672054c51901512be628c83d51af602a2095c3db1b8202440954af783fe019411c4af58752146c36b8797030e3c946ac4af38272191418e4af183f639c2575c399059a0f42574c5151f391d9628c876495cf0b940aa836312ea3c8c15b87998d520302046c5330f3100be702819c800f02340178006865b0f04196497582aa0f0c1a34947871e076c141484985760afc0488f18908f3bfc18d47cb873a3bc23d8c51b03111db63008e008ecb02940c445af94120b2c53c45a580d23c22111c03f04462c9a2c3c04504fe07ba086c10d1a6d15f602a8f108a03112c3c244d18072162c1ff442982fa05fc5a1421d8b2a3ad2078c0f11616037458a42138602075a0fbc06318ed03ae3b681f681b70dc411a40678b161ec2030c58b0072084a008c01100c201ac22180671bb5009e0458171046d004603083f500220ce40bc80df01d61094220843b15fa2be42bf80db0ed6009c021804515d22bc41098b030b2a08743b88ef30b9a2c042d285dd1c921874582421d9b76378c70f8b2908ba095405f40db88762be42208afd15ea109457985a908f63bdc573876f00e2036410e85bf01b6372c14584cb03ee017c575421d80e23f12075c0eb0022037c19c8d6900c216bc7df8afc81d700447e0406180220ce40bd806101d6087406f8d6908523ef210ec0eb00c20ce40bd8067043a1f8c6b48fc91abe2cfc268847f1f9d13460be817f108e2124012421d81d6018403284d1043a03bc591421d80c203ac032817b0a0210b410e450180c203ac07784d1871a01a41c98065057205ec5b78b1d085a11fc50380c5128d08766af8b1481d703ac5c4801115fa2dc4030833909a2019410e80ef1cad13460bd87e31ad22d647e1406181d610943b2844900ce01845b88b89043a36940778b24843b01a40328b611cfe2c92033c00900761f8a030c061067205e40bf858701bd018606f842506720e4c0bc84fd071a14040bf80b90176095422e85f9043a1f2c028806900ca019c03082b9168a13442be85810f622df45af8e7f16411f2e0bc817f0176117405c82550f9615fc3d88da516311f2e6d28b2e8df3018c37c47b180722c7a10ecb5516da00e410e476581d60ce406f844f0b2e011c23884dd0825084e61383010e8503ae0088975089a111c57c8afb15ea109419c858d04262bcc3b285dd0b6a03ac2e9822915e200e40a286e70e662ca475d8be6828b16cc03180d91b8d03ae2da83390bba0044226844715f22bd406f84250b1a05f40bc838d02fe05ec57b8b07028a072413f804501d6009457683e1079e1f2c26f87b0960f037c2c685d3046a09fc7dd4213802225d4226844715f2037c21283390b1a084c75b8b07028a3ee426e8e5c828b2bdc57880390b16140c0be84fd0722140418d8b030f221bb439c83ff184e12840a28ae8960f0ce42c68eb7089a00442238af90672037c1098af1084a163457b8b13160e1a0c58d873b0d6e2ca4675825515d212c47484b1b8072162c5f383ff08ba128475a4b1395ee2c143348b0292eb0ce42c68ee70672163471080df162600240bc817f12ea095405c497586722c4c00480110b1a25d40288b2d1ad20194030c061067205e40bf80b904fe2c6a030c50309fa13e42808b6517062e340308de696372c645978b290dce036462d80ef16352cbe0778b20963303bc58c4b2d80220ce406f8d690ec92ca601c858b03a92c4e00883390b1a25d43f18d69162600ec3b24b1386721634589497587260e3415d8af516ba25d43f1803b16273b3c2e8497596de2dd40328b1d09020a5403f89748ecb2bec5808af915e6109c14745af8b723b722c3c27f01710c460378e5a8427084c5b140118202004200cc0191ca104862ee8120802300443b2421d867205e40bf80bb0172117412a827f16aa162c58f4011802208745b7842f0622161c2db85af1d9d161e06f8311088e2db4016821d16de10bc1c9838d02f62c4c59780e9163a01bc2c382bb01ad161e00b80190672163427c85dd0d2215dc6ff861d0c0618145bb845d04aa09fc2c38b55163f0ff46d681d4962708745b7842f165e16be5bc80e9163a01bc0368b5d0b5e2cc23b2c21d16de10bc7d9421d8eca0c4419c80df1d9610d45b6401180121f8c023821d16da10d410e801116de1d96188817b166e11046af401180121f8c021821d165a01145aa804716da009c007801106720c442c680571d122da475c8eb316ba2dd47e287651639087600487e3008a011c013831107260e345bf8b290b7637647578b91057e081c10e8f6b00ae2c7c5898b5700fa3a2435f873d16b52c4e00487e300862c4a58fc0e7163d3a266758e890dd93dae0738b229bb30c4459485bb0012)) (q (ReplayFast.packedGroup 6 0x35c60b4fe98642251c31585e90cf53f9e6a4819c9fcb241c66089a89fc7225c66088f69fc3141c2718517032a067c05b894c9fbf066454b4fdd876e067a7eccc5314fd3f5e15a86a916a105f60be82e71acd3f5628d83a91f7e061a5f3c0cf17cd3f3e0f2813506413f263548eaa9f8b08dc034823e9f87031c5434cc1818a0edc5b0420792ea055466082069f830f140bd897502aa0e54791824b00de03527dfcd951ab13ef637f86da9d8b0f5c1ac87251a8e3b127ddc0d7198a30627dccfb31ed9348e466876514c1340e45f876514191c161ce82e90c3a0e5418e8241022e04e414e87050dae1e5c6914cf59cd200247334b678c5619f2149cd0316ce33d4149871a9f67353c0488c7680e701cc1034f758a8e385a7b5cd4f012e31da792c64706393c4638186d4825304a409d8024955f2e0c4754475929a2abc29e84749d8b24e4532853d12723b140cf4ec986b2262a757c38f05752d666bd83d68807149420146959a920f5a23ac94d1d5e2aba202cd49033d066623a8a4d080a1aa40cc839d018238145ac869d078a1a52702c3af0762249a0ccc6a903321a52691cd651d911a5653885d386b2329a0ccc1990b7a1a5435482e50cba174a688c395049a2d122e9cb51171228746f587270dae1e5c3e58ad70ba627bc3ab8b3f18a623ea2e9caf5072a23ec126813f1de6079c18c41998c1e1aa45a88b89073a3aac2e98e5107ae1c946a387031ca22e2450e8a7112ce0d6406281991a460cbc14f45d39d560b941e283490b82174c66280d705b630ea660c06f1e45082e105806f18d1322650e896714e22b740628e0496b32e241eb87251a8e03042988b5897130b2c50e4743984a082c03981aa8ba70b941e284fd872a093430c440588ea293427e8b7f080a1aa42e987430b9e2e223a1ccc10aba0f2434c8f890a8615843328579084a16542ce859b0e860b7c0fd8f248e8734443a185eb13dd174e3548f890a62030444183c90d3213f45bf839d084a3dd42db85d319123c42646c359127132261e486990b6e0a2c32e81fb1ed60aec6658c8d044a08c42d68c89177600ac3c64f758d5213f47ba8cc1994e333c3368cc09eeb3e2429880c111060f2434c8b7f073a3dd43308f109eeb0f2434c861d1f12150c5a886651c963dae1c7839318cd34261c7831a97cf033401247ed8aca158c1c7824f063a0c6c024812500491016526847509fa1fb43548d0917ce101435484dd15ae18cc6674405880a15e422e8b7f084a16742c7874305be0aac792c08904752f9e30a861709fa3bcc32e8a7106b22f9a684c6a909fa2dfc1e4839d1d561a6c2988d091e213c664ed80c7122d34261728d09069118a617486289e233aec1eb87251a8e2d62684c2ab1935338618d831d009207aa3a1cce11a122c6401c87429de7220c43f85768fdb13f43abcb7f15821d5c4f744fd8fda3c2435484fc96b32b345ac896689fb0f247c484fd11063bcc2fc85ff1e213bce7c48883079213f41248b5b1de63c466968afb13593c265668eff890e2b02779c55d0ac20f247c4869909fa150c15a866496230b9c01247ed8d522c4412a87ed03ce101422e84251912019c65947ed8c2a185c77982cf07922d443f68d2c9de70f2477985e90022220c6964ef38dea326a588cb11059e26b2696cd671b160ba42bb4b118c2a185c12483c9162217a430180110b2a079c2c683210502010c7c78e5f01760ae40098d2d011208fa588c2491b120a0c58881c903ce359c17488830aed11d623a8a4c86570a5c19581989dbb2d8c18f4b6d8cc22db2767c2cd12e13b2e1e486610cba319a744c3db1d123702764c7cb11e1319e6c58c6707293b1653280c712713aee1d883ad12713ae616582cd136529760228a5c9d6f01147394eb581ae331461d4e51875e3942759c7270f2e1f2a757c3b116b13a5e0378ec49d13010c05e4e5d9b820f6c0218e669caf35ec1ec4e1d9c3a2fdc0718c169ca30eb44fe4e4981ea2fda6e6c3c91b99387e17483949c0b051c0cc4de791e21d9455b4ddb8ac215743324dd996620c7a6e3c0d7198a30826d6c979133e37f44834d7f872a362c12685769ad7035c60b8cc5998a284c063892699ab266c3b288a2998b0314064895698ef069c6a7806d01a9316e1658c9a984f35241e84b9180ca3992185c30b0b41104e023841296f30b2c4bc4475952e0d4c1ce8b790bd211d45bf83d90e4e1e5c33f851b0a262e4223ac5e9073a0d4c23a83d90e4e1e5c33f85170a362b046a188fa88eb0e741a982c5059626b450e8361079229c461383ad013a0f5439386d70f2e1ec433f851708e9309e12480111ad60a0223acac1016e23ea201c40308e92de61a98b7917cf2dfc1ec87270f2e1b5c1ce89ef167e3bc45c8c8fb171b064456b4b8985be326a129c09704a52e0e063853d033d2dfe16689ee96f30e741a986f507b21c9c3cb8b7896fb2d4415a4b799de2137456b46f5858a0b2c4d68a1d03b61bd25bbc54707961a7a5bac13f03292dc630b857696df0b2c6f54b6d8cba15da095c52902552c9e2f58b2696d309342f34b658e5e0f525b0c53b033d2d7e05b828496bb030c6a74b5b8c2a179a5acc0c7033d1d5e1ce87570eba1e841bf872f07ad27e602289f896af051c29d819c96ab13fc23a4b4383c608fa59fc51b1f392cc61c782868c5f18bc2ad4b2f8512) (ReplayFast.packedGroup 6 0x3f045744299878205ec0aa8975072a0abc791424d85ca26b412482cf1e59081e0848d23049a0b6c1038b8919350936084824d1a4509d65ac8764849b081c3b6836305ca2bcc5c483c5163e0a643dd87b911e223dc47284930a222d441ca824d0d0a2e4444b8b4f19362d4c371853b04e609d43638c0508be331a342c36305ca05544ba80c11d563c8c2e28c131f563ca214cc36305ca2c7c1038af317120a6434245e59d621d9214cc39b078a0d8c172817b02aa25d40608eab0a8e362c1ca8f2303e2171430785e50482304c57381db1e52141c18c8fab022e1ffc0c383af1e220a62103c8fb040e0d8c1728af3143a27bc7fc8ad6840f0d8c1728b1f15e6081c47d86859c0a2e241cd83d70e4a1c9c6a386d70d0a076c18c8117030e145450b895f19822b4a342cfe512f1081e1e2836305ca05ec0aa89750a8e362c1ca834b0b8a09341038f290d0a36fe6b98faa9a472e24084836305ca11d447e8a1f0d520f1458f839b075e2b7c5a883d70e4a0e546a3870304823fda573cd731bfd04265738108861b028c5fb41099ffe04246538fff061932560f0831898f70784190430d8d522dfc1ec830d0e4d31361e4861705762cb62e28b76862b045c09c83148deb0f242a38d730aee2f9c30b82c2862b061c0c285150146278a186c6fd0dae2dfc4f788fb11be028c2e9864502720c52084c109165a0c344d686f511063ffc57d85f70bfa0f2459d8d2c861b3ffc47d8109061a2cb43b68b67873629c456083ad1dfa1d92596c47502124004186c2490d520c3416289ad0dea2bec79685f70bfa0ba4779430d861a23ea365c5f70bfa15da186c6a904920c346478ec915f635dc7968947039e0ba430085f70d0617f42bb8fcf003e02ea186c39b07921aa41248475059e3b241ec87270dae1d9459d8d6704aa2b043878d830c8a0c347fe41d9813a0622084c10908ea0b6c0ec8ae7171239443658b2d16ce2332596c39b16b2386c682835913862ba453448df93de2ba456b46cb96ce29ca0eccae703b1174e29585271fe5076616d8b8911be1aa45c48e5107360f5c39386d70dfa0764681852b0ba507667288b8907360f5c39386d70e4a05d435486cb06b2270c5748f9d048629a427381d88d970b6c64745d39366028c5748185142e045c32283158d1e0c842f48b2c83b31c6c1708af2821311d42e9835302122b8c3b688fb171239441cd83d10e4e1b5c3b28ac08213174c1b782dd17121aa447d835307b21c9c36b87251ca211d41cd87651b7e2ce40ba825505e2360c3008313062a0a0c1448c9518f63134120809d0b0a00d438d818903b2042428a86ca957b195c55e45d39ff6348c2e988cc9a473fec5c48e5108ea0e6c800876d1a46329a800c5d314e5348e1ac8b591a453ffe1ac8a709ff723ec7288b8907360f5c39386d70d523fec0ed8fff07362e241eb87270dae1d9423a8dbe9fff360c30086451ffe3ff6143809d1ffa06227ffc38f0632045c0c38ffd8a2a2b5a7fdcb891d920b746474ff98a2a1b727fbccc112d205544ba8f2303e2030c14b4ff5826a0c627f9c39b1bce1d9457489d488eb11d4573c36f13591d5e1e585471f711c160b581a688eb1c1423a875691d70ec45c147058cf23fcc23a8b7f0e0a2b9c1ce83b107ae1c943938d470dae2e0c4754ff388ea2dfc1ce8a71075a0f5c39386d719a53fc65c189da9fdb1b5c1668fee9fd3099c7f1c1d106413f061d88b589e5f073c58848df919a0d6464744758e0a092433c83c902fa237c0bc81311b162d7423a82c5135a1bd444181db1aee3e3c05885951092185430144758cf2237c0988705079205e46b382b5073a11d47f18ebb07ae1c9c3cb8f2f1f813f8e1e481791b1605f42a38f6d1a9e02c44418be688eb237c3828179056a0e7433c8fe308ea3aec1eb44758cf21c1446f813116ba3f8c17881990e4a351c23a848d15513f8e1e485470f320ab46a748df8e0a09241ce88df058a26b437a88fb1aee17a428d809d0cfe3f5e6ca87b091bf19e438288df07623f5c573cae712cd3f5e1d68a7091bf1c1433c8fd7073a0f5c393870511be23ec7f0c7970dae146c6c9c7b11b2619fa7e0c6a91fe53cbe0ed8fe891bf19e438282cf0d52237a785c5071ac13b161268394865705dc6a3870306561c6a759c1531e15384e1ce8eb307ad2746032808a91bf3b2465347058e0a237c1728b1f078a2e241ce8f751c0a0f5c39287271a8e1bf43cb89d102f204c47978395063218ac12081d10cfa141c2718195013a259c133819f018a26ca4e8c7270dae3fb44e848df8e0a237c3abcc530ead237e382867905e2066446f4cd393de2cfc47d48df9ca22e241ce83d70e4e1b5c46f848911d52d9e1ac8d048e0b1c147e08cc517123f041728b1f1c0a0e741eb87250e4e351c3cb8af5172204c47978fe116cd2e467f188be96bb02dc6694743912e031445f4705971239443828cc501ae0e7433c86a91d8a30f2382c54707962d7450e8b890cf20bc40cc8ff10796151c3a1860f1f7205ec72886790d523aac5a285bd0abe17742e887051c263fd40ed8b9104753fd633c86a905ba3fce7648d049fe319e43cc4fef8e4e0f5a382c7050cc93fb639287271a8e1b5c7f64fc185ca3f027f6cfed1fc6330459f89e89fdb245c59f889693a326cc59f88be91d7276c59f88ea91bf237c59f89d09fd7)))) (q (q (ReplayFast.packedGroup 6 0x3f827fac9671b862b325abc3b516ad3fa631a8fbe9b270ea428d86d50f2a364a17cc2f9013a17a438d824105093b961e38ee501823aac15686251e463f960a682ee9fbf1b5c0c34149809a05227a0c1470a760ccc7a0819c9b5700341774d2d87a235d41824cfd80ca035266bcdab060d334e0228cd696eb0114021831896e303a45d54b5196a204245a9c36d1ee509a61cc826894ef18545b84387870e1a3a188c2bf06220aea380c013001202f22d2c1e11fe909b632285270d1d066601d85a4821309b40848b5319c606645bf8799055a1a4a0ccc36d03310f7e05f870107bd066657182f114ee2dd40cc8aa995522b325baca9714ef09b408483c707c20b4c4d6410995c62d44084835f04da33f416982e516a61a244b38b1f15ba14ec7f28b530d1222bc5ba8af51cde0c64371803f02e6050c0cd80c713b51a2609886891ed90426084836d19a6042617881091fbe250453b81091a5a2364629848d14fd34b652b8b531a5a272a669ca7112ce09b41e483e105a6334c6298fac99a72d4c6694d2d9a5a2cfa772c17b1dca03027f2cff90c5618cc18e813915ad3f8e2f58ac09cdb096c33d4cd39cda334a7ecc5930b1e0c825bfcb7f152d352e15d818f049e352a2b3c56f0ace1992554c48915511e3e2ca86048e2f1c5c3c745c58b8a1992158c69105613ef60e681cb05753eb64cf848713353ae60698fac9cdf0c642f081ea85630ac41a44e6d8daa2b346a38dc3876a2e0a678c043008a0c822ccc599135d09b61368dc2980b0f2c7d949d580120352136c36d04d91c0638088af014a275204bc09719e10f7e5fb83df180938061de8fb29b8709b4084836f132134ee29781791f262b9c2ee80c0992b14ac70085f515cd1c060518e6e8b333efc451426d84da1c042cc854707963ecc6d4413b827632522cccb530b3213bc16d8d6a99c30e641eb45998e021a8c2cc4adf83e20d1a3aec6451cd91c062cc86a915c609b42cc83cd16a628747fb8ffd04861d746298dc28dbb045c6b846898bc234ec18c46138f2a3bc22cccee9021216622f0c3190b3a0c722cccee9152d13be75c8fe3140112fe3098fd8870f0c6c2cc8ce0862b17841ca426d84da402c7b9831484db0c547ff8b5302ea1a247de8fe305b63f941d280a3048613bc56f82e10dba1a3c2f4826d0e021bfc35d8f9d09ce12fc1d783868dbb090c05183a51fc605d4283852b0dba02fc58784be9fcb1a248044fe385960b244e54fbd8d1204245004689862a1a8c5a98a1d062a3ffc70d86890d1617a429589ef074a028c164824320063ef41364315862a23ea63dc1391fc52bce09a8c7a862b2bcc18a44ef874a1b5437d818509de099a56fc3a506360c740e881171fca0612277c1171fc513b60238e72862b3ffc5a98315153228044e583a7167e028c16482430db61b7c37f87a104ce074419081391dde2a3225fc2e105ca1c6c1d98a56862b05d47ff8b53077e28747fb8ffd074a090c806831505c20b943a78fe915fa151c0d381431ff629cc56f83b30cae1c6c27684ef097d3fee121867514e20ecc38d4fe984860e947fb89671fd20edc1038a729fd33fec4b34b75822e04e45ba89e2862b028c1d28b530daa1bec18a8fe8a01b028c1d28b5306360c740e88fe50629402e08488d8a0132d4c08489caa00f358c1eb4fff9ffe2d42734ce69001239ca593cd631ab1217e172885e8f3b118458c4613874e184c3ce8b26a00b15140af81aa9fff3dcc7ff5003874a2ba46f350018cae124c0a384be9fff18ac7fe8ff99ff22b8a7fecb5313dd3fee1d38675076e03141218b3f0daa0cac5384ff99f7e23ea7fbc2c913dd3efe7df8b3e9fe707c411a4fe59f7a099a7e7c9f1014623f27e2c0ab04fa3f140124fc78b6a3f1a7e0cd7b07a93d7632b8493005f14ec0174f5b84920b3c1414d2d876a34b2796c27906313c46032806905713bf60ac8f5c95cf3aac06085470b7a2b9a5bccb7913213b660f288e49d9707945a74eb1877a0f92696c6d51a8e34b2713c3a90ec92d4e5798b53077e2a5a6e8c3a91ac936fe6e88b769a5b2e0c5434d2385ca0d1a5a9cb5316a1332e0d3806d1a9d2d4e1b68b52998f04ec058818c9843389c6ac4b918c8e0c6a5bec2e10d652d4e5798b5307c22a5a5bac3a91aca1b7c7ad4b73893e14125a9cb5313592d9e75e8e6496a70b545a8caf3152d2d3e01d8280908f079c4234b3185aa3512579c3cd0211117e1e4845e91ef0b8418f48f1878e359a472c0b10501217e0af834a8fdb050c0d346b58a522dd2349c6a91935082e2a383cb041517ce1ce867c8be3198c34f45558be615542f8468596ce23ea2e9c139064111d6598831888bf185c30a8d2c849b16f476c4109821204c47c8847515c5081e6a380c5065613b40cf410988ea04241038ae3049a0d8c5be8b7f05ca0f045a88c9b1b160e5416f82a50546094457886b51f12332c61084230cc213cc65e8dff0902217a126c10906c60b9423a820715c62c7c1268b7f0532117c45788f7112e0e641d8853b07ae1c946a3819d02862bc4451445f88ea04241b1820715c60934172836305322dfc57983c108be07ec578834902b21a4c34885d307262dca2e9c66107360b941b182990782362c1ca82510ba61b5c39383d707621f6c7658fab0fd9174e1cd83150ba636fc18e445f87362dfc4b889a3120e) (q (ReplayFast.packedGroup 6 0x18d46c087950f361c4438686b906620ccc182866f00be38b4366499b9ffe27f46f58a56849b2d4452686d90d521b640608eab0cba0da45718b510c6a093469088fd86b62a5a126c24d0c911b6617a86d90d461db47318fac8fdb1fb41ca46d985ea1b64168899b11fa228c4d78907133e0bd436c82d1190523f65a889a9147e231447e88cd112e18d41718357076a2abc5324ae78bb23aba532c3a30e121e541828de71c4528fe4d482d116a229945278933144a28fc6c94a6593520efc1688a6506ae29c2532cae3049218d46c0879f0d761ec404e80df1b3126a61df82d11ead266e17a86d9135a0b4459a47ed8046092462680c11d561854312857705de17640ef801b001a02ec14046d9877e0bd45a88a650d461db436c8e611146260c4cd83a10a3202940c48dad0da91b6653282f516a22b9c28385271fe2268c4518983200604741d086d90e1a1d2c4d4898b05c60d5c3f649a98d4638544d48f598c7235c2573c3bf02f6362c351868d0bee2b9a532cf5914ca26bc80a88a29eb329944bc8f7513160ecc5a8898313160b8c2a388a3135e0efc0d3814306ae36043ca871106662bf432b89a894cb0bd47ac8a649b330e8c6cc82850e1a17a43cd8e2294cb23ec5328ae29e0f18e456c4a6594ca403a51fcd471b8628fa532c3a90cea3fc40ba82d514ca249c4fe86351b020b8c1da83570f2a1e6c3cf871b0e1a1aec1208f0694cb0ea433a8175077e402c3d8809d01be18d46c087950f36351c3868a6507660b8c1ab871b04823662532c939076e2e0c5324ff185aa2cd27f5c5e905113fa62438a3e9f9f125c2824f59877e3d6417a429b83e2183c14d4531874218046c182850c5602742984f078f623c1c1824fc3813a02946c4860114fd31e67e18c79145d3f0e1ad835714ad3dc60638a3e9ecb0bb41a44f1985c60c12772c2cf03f60f046ce4eaf849207f415b85770bf2179a011c57300460bba734c01b001a02ea71fc281167208d26f3c5e903a23d6a1a5c34d069607fc1c79013050936561d090031bcd363e1658275873609d2696c2e306aa34b2342ca7106aa1a1266bd0031b2a3c5a64acb89152d301e08e8cd6967300ec05d4b35877a363a587c2eb06952bae2cc8c9a955f351c55742f585ea23ea46fcff514e10bd617a8b5115d629345bf835b07b21c9c36b88df09ba2aa2575c2f5152d276e1aa8a7093673f0c4a0459981820ab467142f58b321a8c17a89ad0e870eec7b2453199ae06121efc20305850bd64f783df16a214c417a8a01124e27d41d88a131706351c3a142f58a620f7c17a47438e4a0d6c57542f589de0b6c17a87431fd517c61e285f085eb13bc59c8b3504862d440518bf71cd2305c0628933128238144d9872715d6276c17a43e386ca0f8a298cb0f0a6223ea587cff7143914c65a88a4d0a62287245fc11d0fdb18e4183453187be16643518531076e259a298ccc50486301c3f686e30c1e259c7038531033d0f7e1ef89ee853f18ac14f47ed8486301c71f43df87be13bc5a882db0796151c58788a3118a22fc46c8243075e0d6c5758c8f0e4a338c381871101860a743078b770ca60da446687ed0e892c3e5a88b0f149931e61ac8a24961f2c3c50e4c6986b60f42587c3df161e31a41d783b313220da452b4c6986a6090c1d284ef180e1c9c1e88a96980f028c36b89b309ce3e72587c3df05b613bc58783af152d2c3e12180a3074a05d41e58c8f05ea1b5c39383d713222c3c63442f581460e940ba8f9d030a139c17a4b0f84861b544ed8703161e030c7398297008a00ec7f949e98786401217ac2fb05ea31e413349db873e3fe21efc9ef143a1664351817b077a362c64a89db05920f7a4edc3bd1ee21662082c07b020926ce1d281750dae1bf4359818505ef0bdc13345998b322b8a158c1fb065a063c1c782b08b33166447d46e1980e0cb22ccd01913d2245c2cc89c316a226ec1da8d910dc63fc22ccc9e92032245c5a889bb075216641d890228b3327a480c85991366272c16981fb06ca0ee448b8b511376364437189db0dc23c646d5c19b02863e2c57886911d5d276e169836507720f8a4d9d019136627a448b8b51137636443718dfd13b5301e1c78af093d33fa44f889e915320b3447e83a502ea2d445278fcf02f616641e586a906b63aac1ec86530e4a1c9c38886d71f3a139c80e8a731dca0b8c1d68745180e1c6c0a182411e460e5473986251b554076060836902aa341480e8f22a0473644393902186b60f5280fc2eb15e13fa64f48fe911f5407615682da9fd3403c28d8fe906b61cc46b18b7f07b22a5a24bc499092e0bba772cee505b5406e159809693d327a45714ff98daa1b6c38d86ff1ff127a67ba89e8a0332cfc36f87a11b02403a7fcc38505e6099a610cd41168927a67fc8b511376270c457863506ae2bf461089e8a02f0b4c1f44ff99ff2403a33dc7210f4219ea7fcc6351ff125c66c089828b3316644b8501596a2260c6c087951b5b351c6d6420184020ae2809c0b5015e009409b82eb029e3cf2808cb83147d0a7e0e8830485370a7c1bf829aa01f2d44526500d8b260a22805c6df0f423602804ca011ca23ffc1e84599935e2d444c186350b31267e4c58fe10dc6370c4cf50038742145408e81869fff36443934f498a3604747a44fe99fd2272a7fec7271ff70eb41ea4fe18752) (ReplayFast.packedGroup 6 0xcdc19e839505663c8a04bc337067a0e5404b8f228bcb3e4409185e51f451ffe45781ad122d19be296812f0cdd1fb60a7901e8e571cac0dc81b3112d1cae46c81ad12811ca60988f2d1ed91b661b583e48d9718cc522467b873e096417e82f30cf51b264ba82a91f451a161ad8a4c860f0e5c183467f82861d12181c0b716ba0a0408b81d1060519be05981948bcb3df45f3449784fa0b6a22bc9db14990e161ce867e85eb090c1cf86b285273cc416d427195c63f8c4f7409f935a027c36c82f5052609c422b86a9092e2d441c2829c892f2d4463c82cf049228bc46c89411f86295c17189b3150e3d0c24b8a93023a1354546445796a23b9434886a908ae0e14526835b12ce14c656683b109c73f345c1445787920b3c77282f90c2a09240fd8afb11b220fc4a08fc309c60d4c1a484571e11138e543883f16a228bc24b811d151a38446c18f08892f2d4451783a1030a1b546a38b83090e0df42988a7e84e30a4c04f82f50792092436c8b5102f6362c2f2827116a217941e4824902f61aa424b84e3072917961e485471aad138e784888308ad125e0bd824907920e5457d82cf16ee37346ce8625019a2b9c177800d01761b2c6c444579b06176414dc62114ed0a4e04f82f50db20a4c14d8ae30eda3c221c2c397073623121a5c5e517050be600e80171d710a6e14d839d16a2293414e835b06d2329a14ecebb16a229344b38acd14e22e0c1aa8d491ff50a6e1678b51145e23646c08c9b0f3e1aec07d87b085270bd404f83c902f6362c06086151d560a6c441829285372d4417a809f079205ec6c5817b059e0f2412487ec85270b3c12481fb065a0da45b680cd03be176471f427180460e52126c1fb06d225d204fc6d916a2027c451898312f226445bc83a1075e09341eb8dad0e49093636c809f132225e41d788a316a2260c1d08b7905ea0f5c39386d70e161e5c66a8971053a26ba103c3a1204504de6c8872706b60f62082c11d189d02862928478813f23ec14d80a1013e2e246b540a18536027c17a8b51020a02847f48a3a81430e6c0508d0306b61b5c3938b8907b1028609b83cb0a8e0e6c1d782cb07ae1c9439387110dae1d941ad80a114c20b8c24b40a186b60e6c16583af07ae1c9c36b876510aa365439486b90e4a1c0c0aa8369070a028209bc39b026e340c36f87a11b02287a09bc2cb075e0e6c1eb8727049a1b5c3b28ac2820b2d44526817b0796362c2a3829b0736027c17a8b51026e082c72882070ffe27f41aa8ffb0e4e1cac12686d70d92287c80186011b0614ac50b862b1712190431e82931a5a15dc0e88ce31f8e0a240618239013a0412103c207053604dc36c82f516a20b2c13886a88527115c7e78ec4849b19d439387970dae1c940ba87b11aca356417c8b0c826f05ec1e58d8b0536027c36c82f5040e09343ff86a906b62e241ec872702aa1b5c09b9003142d0936165839b075e0f5c3928703079605ec0ba815506d23c8c05080c30d220a5c1ad8b6b05263d4438d42078536027c17a876d1d56194c62d8a1f0c6a0d6c7b441d9874220e209bc3691b0618043b68641049a0d2a04fc8fb16a2293404f866f0db20b143428a96813f19bc36c8137013e0bd41628b5118f220f4702839b07a61c946a381d9202224ca0ecc2f50db2027c09b866f107a0e6c7028b5118f20b141e987270dae1c946a38d830c56180480188fd14d2257c50b8d2d040e03140e88241033e0a1c27181d891fb1b6409b866f013e0bd441e839b1c0a2d4463c82c507a61c946a384d5191120f65a88c791b0618ac5008a2f1282295c06283a105c63d0c54984d5151a20e660390028cdf2d4452686d911fa04dc1b48fba8bc7007400b80d0826f04dc47d4385879605ec6c5866f0a4e0e14347429d86b6151c1e5829d19c504de5a88137149907fe32b8670826f151c1e5809f05ea0b1436c8b5107420a6c0ff8e51026e31e453883d105c61c9439387110dae1d9424bc1a70286055c55e8332826f0bd436c82c5013e0a6c0ff8e5107422d441eb8c790e4a1c9c38886d7200604dc53482e31d42050c0ab83330cae2b4a09bc29b05ea027c0ff8b5102f6151c2958d731b060f2c09b81a684e30f2c2a38ce31ca20e843008d830c560f5c63c87270e1609c20ffc3a1058a05541b484970ffe0d6c1ec87270dae400c68181ff142d125e0aa836907420f2c0bd8d8b058a0ebc24b85e30eca365442a835b0a4e0f4439287290e061ae405083850d1e19be2fb85fd16d90e16315838481433c8c06180a08bc70ebc5ac4497875e055479180c306d20e841628d830c560f5c39287290e061ae41ad80a1070b194c3384297870a0b8456f8296853b18046c1862b04e3332c0bd8f6b1b2e399209bc17b1b16054c0a68d37072a09cc12582711cb204dc0418409009d0a6e36c8a9683ff3c8c6c186010eda0f2c0bd8d8b0c8209341a681ff041a3992126c69116d22db2050cb7705360d3204fc09f0db21aa46e3409f91f62d44526824d058a1b645a883a1013e287c54c8a7307660f5c39287270e061c4436b90030eca2b6456186a90a4a0ecc2a383cb02f60304755860f0ca61d140a18f2301860a741208395092e178c5a2409f8db2093435483a1058a1b6417a825516a23aac3298c792012402c3d88d65013e028408c899b076619bc7ff83d68cdf0b8c1d08839107a))) (q (q (ReplayFast.packedGroup 6 0x6c00680bc95bf072456f4b0d8a5e1a3a096c49902592be61d28af8825304a41ed4ae78736062256fc1cd0505282e285850914152b4e6788e66937f17a4008449d893a26fa55ecde5081637e42cd83208c171654747860a957716442084aaf8376232a471c50f0a1614244714aa99f561a3a36cc6d9152703fc07c810317291ca670f86468db31ca436c4a7f85ce0ba45b94a659e5e0c7418d81c90251251e0e48946947f078402749db85ca27561e28346825b0b9c09649bf85ce30aa4d9c0ef114526be0df81bb114126a63a484a6933f1f1c0d887ae92f306dc0de87a491eb1434287850911e9251e0e582348b2f31f41328ca08827165c2094901878a19747b248e587360e641ce88b2915f22bc07180e91725237e035803f011522be5f480f51739228e5b88c1684df14dc137819c90730ec420247db85ca3b4a3ddcddb1b791e06299854a8e5303ec0808b928db339245d5411585ce049408a469980da01bc6914685818a1fe225dc17908af362c588839487c715a42ae8646866f07240e7833686ef3a0c7c74365873a401c2f9434183b63f2a19ec9050596240219bc5750aca2e4218ac7cb073a35f2181c1bf036a2412176cfcd033d0af61db8fb0854b0d64485429d8b5a1e0214dc50d0a16142455d42938a6e0ec41bb41d9863a1874087c5e11e49042e29984ba821314ec0a381a081cb0ea436b87970f622c3404e8fea813f18e40ec4097836624ca014c9910366241a011c9ad013e025c0bc8023058a0cf464a8b7f07920be4124839500522d440be81db1aee3b644a3810b06220dbc22f858d1f8900a6011833d192a0f2404b817916fe09241ca82e1013e00a41628a4d152e0cdc46f8acd08ae0e5c371870b06063bfa014c3c5012e05e401182c507c62dfc64a8249072a0bb47728615065a2bec04f802903be3bca014c2bd1cb60a02011c09f067a008c19b8b508047027c084833d0052025c0bc80e5160e3e4c2ca810f004630ec4d98839072e228a011c0d707920be40118698821f025c1a080e5867a00a404f8109012e05e45548eb501120f245e382930d361a6468b854314e2043c0728c3a821f30941598cfb072a0cbc63a806d021e0582149caa90f76345426e86ca81cb027c4d980e510720e5c14e402986460cf4084809f012e2aa4212808906d22f1c6828eb5051607ec67d805503ea1bdc361807d00523164098868480470acc1ca80230535042604b81090a5e358404b8109160e3e4c2ca8179062a0d9414983c90d3217741528617072a188477942938526025a1b2c09702120d065838f930b2a18740c8864c862b025c0848b071f260efc1f282d305aa05e41b28f911b52043418a4109812e04241a0866706de3584279869b07120f2439482da8ccf0efc36c43418212027c3ed828b07920b3c169869905560ab41a08221045e08b433389b3137e0da445146679552312461a8c3318822e8c21286670b0215f462386f30c1a36ec25684a11d7e30fa1a0c3410fb70cf404b82db1a863c2219ec3711dd10426084836f02120cf4169809706d21eec3ed81910d95228e54b833705391f6e04f87da907f185c33247bb9df21eea084c33d05a6027c41f8337021120fe1a0833c90733dc4499434185a61a141a0433d867a0dbc1b880970322183404f86cb0fb70cdc66747bb8c3a19242ae8de08d971b2c7838a4e8d9718d4365433d813e025c77482db0f76331419e47bb821204c40ed810b031a3e3c18c8191198e02ac30e8647039e0b94173855d004a199403f815b02e50cf6774833d0d0a30f21a0cee9013e0cdc65340198bc600642bb433d813e035a19bca97061706cc4b3410b8fb606cc41f409f935a0f2c2a381a719c6025c085809f18ae03047558179066e32545bf86150566350c6c583950616043c663894711fa158c30143379eea0f2c2a381a719c6027c75580c10b7a220c64d8fa1029a3504332857511fa020c07f8bc684e70774472410b879605e46c58d3a813f027c06083cb0a8e3aac04b8179115e338c0d3810b1b16220c6a088fd025f02c4097818c821705e4087810b04e60632185c341066d027e75580c10b7a0f2c2a3809702f23ac46718ccb0b32027c1b5883906162d9a04fceab1d620f2c2a381a7067a338c0608179066e0e5480d827302ca063204bc09f12f2228c4cf809f12f2266c3dd872b0796151c0d3814d1c2e03046718c251f423aac2de80971a82199447e856103ba1c1446c499f813e25e439583cb0a8e3aac06085991841266e3dc81b910751eee3dd81b9107d25e604f8e33077e3ddc04b8eab077e0f942a381a7067a03040bd8ed5066e3442005c00b13a9007e005800901a5006600c801f01a125c600e80d2812f025c04f872b19c603042a38e1707963e8475585bd203605ec48bced10cc923f65f38b4491b308dc11a80890ba122be2cc82da812f025c719809e8fff150c7c44097877e1ffc0bd8eab0182151c7b98ce307ce069c04b901b10720e5436c8337821e215204bc337012d228e4c881b911451a163428a968fff1ffc04f8897952e06e447d48558c4a0bba3ffc3bf1eee293457189ad013e0dc442a87ff1d56151c70b89c31602187431a83571a41215604f837107d20b4c16283a30cea23ec7198a1d02ea03042a38ce30486183c70b80c31c4a29c241ec3b51e8120e62cc82d8866f) (ReplayFast.packedGroup 6 0x50c0ae87b70a760bfc132825905e621445db8bb50f1e1a0c5dd48518f4a03740cd86e30f4a05dc4288b17162a1acc1d58d8a90a3005c4b842ff802e072400e885081a307240e58353039e25d400b801d05fa0bfc5d48c4b01ba3054068816715e1202604e8f6d026636a472488091ca3207431c8874901302740998f6d014e36bc4044851975203740698c149013202431d88509c9b18cc4064e49813a3db42b285751b5204cc3278571039232141328605198538fe0e581cf12e938b61dc8d8a9c5307ec6f64e2589162772711c48b12b10afe15f8fbd17cd004e00980090175356e0a383570cae0ed46ad4e1d9f9a067228cc2e506c60c72052c1b90a3202945b84b5f8c022d7a34ac3b105961a545b345e7878e39da128c2510bcd384608b8b649af3151c6bc4e079c0e29c212bc3c704ad381e7038f8514e9381e26d8a6b1c0e29643e5879b0e9618cc289852309ae29bc6b8811707b5382e2c78dbc9c0f3de45384d4587760b4c6a24de58aee1a6a2c3c5230326161c1ed4a719bca29c26ffc5331b5937e632f865b03f1161e61e80430b0d37a61ce8f4707ad379e1cd80a31fda267a6f2c48b14cd374629f86a5077e1a6a6cbc1170dae37420d4c5410351095e2a08e7704ae069a345c6a10d151a7629f85210d3615dc34e45158a2a04746cb4dd98b6e18940fc4081810a020401240438122010c12b468d859a395c7ce45778b7a1a342ee85769baf01c46ee4dcd983e03a45dc4dad8a12152a003cdd1000e1ec2233c57f0b46119c3584d518fb619921fbc5df012a0fda12bc2571aa12f1e12b8bc68253095c0944a6584ae29926bfc2571afd2aa612b8aa89b3b095c79748fd84ae23f222bc25708ad12ee12b84ba9a6b095c75945e584ae179253bc25714ed2f9e12b8be688bf095c22f4c6784ae319a5b6c25716d904ae12b812a9093095c4244d0584ae3d12090c2570241306e12b8faa915f095c72c479d84ae38422bbc2571bfd07e612b8576804b095c0124183886a1e720a4c5a900aa00ac0a481f900fa16040c186c0829301540158e46825b379422c846b098e05244578169025a37a4035806517fa038c60d48af8bae131c25688af04ba05ac67dccb5197219b464f48af8292131c6f2845908d604b46f48cfb00e222ba67dcbfd01ea2ec2669c06b1e09262e1068d34841f16cc031820f1be1240e4c581b512052e5624985131729324e020840c921f25441d3890e92ff169c6f844f78b0600e413084f692fb25f41ac897e946b3e0c51a8a3893670ec41cd81b90a1e062436b89b31fdd1a6612b8285050602446eb420184ae0f0412482e5056a05f40bf8b7916ea009434c820097ff0e3c18c442984ae10a43f14bcf8c3a3d92590c257120229da441c1311e9d21961668ce0909b0e6c61f47a78a1a36b234bc53f0d2d15ce25c8c9286bf0ee41af456b87760b446ce42959916332414a8c1e8ac71a8c703435f86be1bc2292c5371f3d0fd62168439179d0fce231846117fd095e43282570ad6158c26f884d0ba2341212bc8650a7e095c0bd8cfb0a49095e1f98cfb0a7e334c2b987a7077e095c34d43f38ad6158c1fa83f309be17445908d5e90cb2194441425789ae095c74d4dc7875e0f5a6d6c39d1c19364670583d48a4b3aac70b8d90896b149425a4da3877e0e526ccc5151eb1365e8018f3b09512d961ad8635073a1cc479a87a106fa2d926cac6a31c35358e6b18fae9b2718645bb4d918ad615cc3328d7d87963e8241ec2e306ae195c41e4d7b8d46008a6bcc3cb18ed1d361ce874c9ae70e8c6bc8f169ad735ec0c34d6785ca0d7c18e4d65863e05bc18d4865891621926abc7971e2d334e0bc8cd29a930b446c44d3b86da395269cc2611651345e1e38fa09a2313cc1ed42b1878a0ac2669c52319a534161fa83f31a0a32a42168caa9a0b109c2198cb49a0707140e386b299f7153c2a68d7288cb11946564cd58c56045c7ea4cd38a7e35ca662c55d1f69329e029802b00f92fb63228bec8063118c0184c598b063162627c585189d326e2138d390f3932562c080868ed701343b58d3499130154075447f80ba11fc7894c59806631623a9c4530a221d4a63ec0571d0130360248c0c98eb00b462a462f8eee18bc2f644378afe10dc75f4c5b808a09e47334c5988ce0ff262bc43719dd1cae7cd872a84bb132c12e4c4f84c2075202dc05b051a03aa624c069007e368a20bc42708c2160c20b800107f903ae2d480ea988306e43b24c3f86b23fea61ec541077a069a181c02d0b060ffa014c30300510c4e1898cd289fb359c27e4a5d844a09e452e4c358b663932619c265176930ae0ed8dd8980f1a9c1f34bed85ca0d8c78d4be98f1617ca5e3c3c70a8e338c0d3814d17cd2eae1aa83d2974716e420d45e78bea179a320c5fb0c821a3a5cec39720412e5678b863b1ebd2e4629d900096ff2fb470e4109876a04223f6c3690fd92bce1b78af296b709445ad4213806a084a5bcc393002217a414244b3807212ca424cfbd10912c6e2ca8b1a824315a40904b7187362dc2423c58f108d2dce1d3867c933f0e940c4497992f2267a5b8cfc103111276092849c96d710ec27042bd818a0af25b4c3b11c512d9e0628fdc96b301d42104b458026002405c49b38a6e1b546a380ef033d104e23884129147228c4d9810117392cd61c4831a9623)) (q (ReplayFast.packedGroup 6 0x329401a81d318a20bf40258ccc851f0a3c66480311962112c2d98c2f197e16d40188e7b1961105e3c28169197605c46328ca50eb230443798dbb090e2c621fdc66d1949000e23085db0b4610cc2bf83eb08fa125420b8c5516320fec39f8003006e321c3178c5103da333224ac47d0bb61ccc3be861087ef14a40bc84950a0a3e446d483f709622c323c5c50d0c6a1e2c398414b820e0ca40a5484787363832414c35b05e520461cb88108fef0ed43fb4823823a366240ec17b11e120560e78dd888ff10b423f46418a56190237ac39b188111b670388ce87ef11b41fb467b82f61bd2132c2650cf50cae1d9832a852f0df414b4811875a34b2406c39114fd0a4e0db82929007163442345a586de1692090c575024120062a18df704a237e23fdc5430ac70efc3518de50ac51fae1ad83388fa3360c30080b716ba07b459747b98916268234ec3b110c91a167d98132878714344d842f39b22152a126c6a10d3902ee202824d01761fd416282f307861a1440043c38f720c9a126c7f5049a0b2c42043278786037c18f87c681771fd405d824d858a2b7c2f4801101cb07340e78da2817702ec42082cb100102ee05d87f50d0a210205dc7f5079a073c0e482c50fa202ec3de839b1112039439387eb06a603c419387ef049a20aa3f5c2c50ada15940e581c911b21fba19bc36f066d1f4616287c3839a072414080b715be15c42b284050c051d961aa82e3060d1016327876481c70e6c1d8853707ae038c20247ab8fae37f442d47659f0a15b42ba85650ae23bca372c99b037e3e62342c3bb05a21b920cdc19b0fb9178e0e783ad075e20a412687fc86870e843b2416582ca0d0a17cc3bf05f102ee007801d058a1a143da85e301751a160e681c9058a036c14087b48c9f122c43043c387861f1c0df87d6878706d40d9883a8283201418f8815103a1ef43d586850a1e0e6c404879f0f421c8c3978781187e204440183c30fd61f0a082c31f0f7a0e6c3d281050f56205440e880d0a1e20243cf87a10e461cbc3c08dad187e204429b880307861f0a082c021001e050418f87bd020a2214436835b19ae3d240d782e30fae3dd441441058f4a15942ba864f037a04141ad850f037a0e6c43a8d8110a21fec3cf87d1075a1c8c4118781078621a24eac35b06b2200a4a3c51b07360f5c4a38364863f1ef40dc8889063e1ef24dfc39b0dc6351c0728725058a0f5a4bcc6651d550c7e4bc831f07620eb43ee8f0f10550c7e1cd83150ff621c4315868502720c7a4bcc35306b621ec40c431f839e072418f4975892614524b8c3611c51251e31587271b2e0c8243dc1cf03920c6c66a8318866f073c0e4833690ef144c3198be8866f0c6409c833690a314340db839d06b6358c39847f19b661e023d6c00f003a02e43d68839061a1fc23d5c7ab037a205241cc1b90f59202628685f28ff72c9c1ea47b982f61ee23fbc1471eb90f0e1e181cb039e057c58447eb8a6e1f96286854a8f9b21dc408887b0a1a18d42f947c18d422c1a3dbc7ad0cae1eda3dcc3cb1b15065629781948f6b0b5c42047b38a6e06d45b347a9848638aa06dc3bf07c205c406d87ee8f4b394431a8e4c8f1f10cc35840db8396072406d46e5839a073c56f89bf07291a1640c86351111178e3008ade8b2f0ef46c5458992f23edc3dc43438a82005c00e8f1f034e0f1c06a43279f5e1f72179c5710aca350c3018ade85af0b343fa42598fba06b43de40f181ca3ff206fc1b3035a1eba068c1cb039e072416b82f30c5603441e2834701be058c19040df903203440b482d70396073c4ba82f3039239c42f180df01e2066e06280c70ff503c60e482d705e6072c0e78e710bc6037c07887c081bf306417e8c1481a3072406f81cb05ae08ec17980d1002e0c8c0cd8bf317ea2fe45c9858905fa00ac0eb86e701b2393c1938bfd0686300a0cdc0df05ae003c00e80b904b2066c2cb42f3878a0bca2cbc1cb03920b6c11a42f385e60b5c06885650396003c0e68575039e072400e832306920d1c17c80b917e62fd45858bf91d5a128425884ad17de2fec5f8858b19d61b9c37680d90e72393c1ff8bfd084a133a17cc1791b150bce00e800f05ae005c0688c01017229940cd8ca31c7e0bcc1e085e3183a0be41ad86850f8d0be63e180c50fed0bce5a38d8a85af0da406fc0df0fe909660bc83c11b15037e06882591616037a12cc00f003a02e40bc80df81be15b42b28575039e1f941e08c66833705e471640df801e0074068828b0592037c05c8179039a073c76940df96162fdc71682d681a31fd4053819b04b2034404e83c501be362a078c0c90f99037e0bd85e301be2cec078822d15d909661e082591eea0be212cc7f50146029c068809d0ae215940e486e50f1e030c06e8ce305be09646d486050b2e08b4179478f81a20f043c787a506d230623d2c0171b4a362a3c7c7f5014e0b7c372c2d303350ce641c83d881a303443fa42ff9666099419c42f398662ea212cc7a5018e1eca0cdc09d0f5236bc3f540d186a6072c40480d113b61ea405181cb039e25d43d281c9028605743db853b063204e40b187b5128e0bcc06e819b0dca36c412c83490ca635ba179caed1b1609661dc83c105b50346068816906a6072c0e789d481a30d4c0e581cf13aa20243d480a30f5603440e58353073e073c4ba87a50ae2) (ReplayFast.packedGroup 6 0x1bc6e6403180f604b464380311b9904b609680350b3e3034110806c825b01742128035194a04b40a48c99190e03d46018279062e023a096c05d084a32942e5807b006a0b14096805700de074a096cc8b047a052464381ed011d015e02b806d8202326202bc05719920aac0748c1f01ea39ac601405780da32ec02b8035095e2c8c07a857b1806104c01e406d8876017601a804b199a19b4652816f006b00d4652806d197e023c02e81c1197600d4652806d197e314474584ad1772131c2188c7d0dd2321a02ec1c1197604b401a8ca500ba32640368cbf18a210942248bb918fa1b043618de30ee61c643368c87199a334425685cd0af600f413d8e90838300d4652806d197e10ec0e08c87098e12b404741c1806a32940368cbf038207c45dc41c1806a32940368cbf0382322c1128148838310ec746412d806a329402e8c9900da32fc6288b4b0b4e16a42d18cbb1916332421d898b0b562c1479082ab190e319425b8bb91b8a1c64029810706461b3a01ac05d193201b465f803500ef169c03b8cba806b017464c8b4b025a322c10a8171177200d4643804d0b3e08144fc806f0522300a01ac12d1916017464c821502e22ee40368cbf0b020cec7078cc9051a00d421d8cbb00ae2c8a01ac05d193204b4645821502e22ee419d8e0f199201b465f829d180635a401e85db0b02314401a81c10fd237c43b88de30ab6084c0eb861b199a0bc42cd8afe867701bc06a429d82e21402096c12d190e05c45dc806d197e00c406a428d851a08960368439197d04b602e8c9900da32fc5a5859f044227e46018225084a131c2558171177210c465d812d0982375c148c0dd183d0a360b88bb8844b017464c859f044227e460180f5177211244cc40778b52168c6458cc900ee085470740e79d1a322a02ec0e7190e08b4224805d183e0194026808b00da32fc1168e8b199a039c643822707f5039e02e8c1f00da32fc628803501ce0a7401e82250ee2378c68786cd1806095402384711ccd08965dc8cbf051a089465d428d804e322c65f85c705220a342e382b71d790a765dc8027191632fc01a81d1058a313c3768de30d861dc41128cbb0b8e0a446f88ca70b4631946648c1306763092148c42509890896218897e81cf009c6458cbf0082039c6f18771044a32ec2d381f11be23294212821b13a10896037893681cf343c3668c4f1806095401e84711d0d01760368cbf00ba321c2c0822501ce2ee421f8cbb08fe3a54043428d99ca3322112c05d190e01b465f8c51006a009c64580e1180608947468cba844b35a401e8c4f0dce1cf423f405d8b3e01340368cbf1696039c5dc8225042201a43b581971976170402e8cc9090231242128f1301c21d04601877f16c60a4401e422581ce2ee4061806d197e322c1468ef50dee1c7c112847f197508961628cd30b7e063c1128ca500da07c465f4225844e25ea036c06d044a32640778c1e844b111c1128eed1771089603680d581d2307a036c0d500ca01bc5dc8c8b00da321c0808c99044a16c206ac0d5190e111c14e8c990b6208ac11642fb82e2329214ec2250bad035606a8c8b043232642ea822d82022ee20fbc4cb18c901b60138c9903ee2ee40158591001201b463284471d523a7c2088c51199a128425840d5804e32640188cbf03ee2ee4116822f194a0354212842f19761e8c6e78ea9099612dc6648c51053a319206ac031197e009c64c81f7177208b41178ca50056015403e86c10d7e378c3c88ccd01aa3144025843d197630a4048826281ab00c465f8027193208b41178ca503ee2ee4015805500fa1afc39e86c11bc60bec0eb85530b0a1e3401e828b1be632ec70c847d01a908b60188cbf088e08b2131c0f5180508b60188cbf004e32640fb8bb9045a16445a587e701ea300c023809108de1044207802508d612642828dfb0f4632ec61486e71d5212b46288213199908b62c8842f0f0e32ea0fbc0650462337a018c02719321114601804703ee2ee40328031084a105a018c065004e326402385a90b0217343b8876f1bc603643688cbb087e022c1168ca50e32339c01841f7888a300c0138c9901222c7401e858101862d245a6802b08721d9c64487710ede0a2c6f180d90d9a075c131825b1ca607dc65d80711cd51116222850181ea2ee2222c065089201040138c99082f022c1168ca503e33a2c047c66d199900c6628816318c9009e0808bb9011e32ec0188cb10a02010421f806b058a07440f88026806303bc60f81011772023c65d84171992373c2128445006232fc3758c02882f03bc60f81011772023c65d85ad0a5200c46018c2d197e111420b4529811e32ec0808bb900d6109421986ef197d107620e8c6483a7039c60f408f83a6023c2178bb8811f074c0478427196112ce0b48c64811f023c2c881d3084a010420884a102d23a2c7548c65199a314401a84b1820e1d1a0e9c10103a62ee224ac0f3180503566118cc8811f32fc06a8495177203cc047449583a603562168cbe811f300c2c085b300c62d245a68495177200ac25880d90eb615f460f828b01220354036808f18c912c62c08ea2892b16042d98ea3051f03643688ef5183d074e2d98e7f183e074c65f8581010e30bc3b786d11805074e73f8c1f00ca0a3c601803b0da21b9c39984b31962112c6b48cdf007a08cc2c28c4f04c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1192029c5370d29006620282c5111200640298841037e06e40d9887f0f7a1f747c38f0f103220ac4ea83ad1ae6136c4384053803215d4029887f05f209642a08c3d1c2e055c74d8dd080a706ec0da87bd0fba05e42cb4019880a2224327887f0032210418f852307b6045c0298d4310ae145c5b28f871031014e202864f10fe006416d884100a60c7a00cc4050ae215b42b2857501ca05ec1c6805b05a200640cd805480b705e42b88565001e072400e860501721fd417f8b0a80af0c7c372405382f2014a02acb151b15014e2b685650aea073c1e48c66806f0d6c3a6403583be3d6a019c52b0d1d00c60f28d9c805b08f401f8236800719dc32c4001806a32fc0188cb1086600c46588035197e00045dc802d0066326401b8ca500061b046dd8b8118ea317422e803d1806334413e86090d06023a001c0350062000402e844f177203a460f807100a6015464585c70005014e0188001177233bc6584037806a01740188001089e00cc64c8bb9006e1dcc361805e806f00d401880331932018c6588ef7197d00ce000822c804f34440d3400380a607dc6e54001800200f402b8c990006322c0138c87007e072401a8cbf0b5200c4658892f01b211ec6018cbb183e0244187827f00d63a1c73984730251000601a8cbf0006322c2d48057193200c4658857f0b9a016c3b88c1f1b76019462c8c03012231540008ecd01d5000e02e8035197e000c2d3806c8007000c02e8031196200d465f857f0b9a1ac43b7845d0e7a1184497803d1806110c65d847f183e30b4743827f190d000e01a8cbf006232c401980370072300c6288c87042207b45b18ccd007a000c1fd4057806232c401a8cbf0afe018401e846100ae1e3c01b816d18a1015e01a8cbf0b52168c02b8c8a80c3088c643807719923c846458145006a32fc0188cb100ba019c666806118a2110c65d847f02c6307c7508b8a80cf17740188cb10b2a33443418da10c06095422e806680ef00c46588223190e017401a8cbf0afe168c2e6876f0e7a24bc6018c2d183e39f4036400380ba2d2c1048cc9000601b62218cba800700d465f8031000632c202fc031196200d465f807718ad0176668805d177200c46588035197e00b402f8dbb1702118c6018c55007a117421b80e9183e021c6438c5b00d9021e6f18031196200d465f857f03ae18e4666868301cd01de02a8053191636e46324063806a01dc65f405f8ee200c46588035197e15fc2e685a70b4632ec664805d1772373c06a405d806232c401a8cbf0afe017c65d805d0ee2021a02ec03119620174645806302da314401b8035197e15fc3bb8dbb1bc60ffc34084a1199a0bec0348031196200d465f857f16961c646438cd1007e16740f5819704aa17041f18cc90cf21a0c2f7803c80c70174645805f1976018c64c8035197e169c0188cb10422321c27b803d043632943368ccd19a21a0c07387711929039e6dd8de316321344594845d094209543054063806232c401a8cbf00ba322c7908cc90332300c0198467007a3124643816d18a2018466681710292329202fc0e700bb018c01e805d190e088c64c805f1976036601a8cbf0b5200c4658857f010e1dbc497828f1805017e02e8c8700c600f41118c9901b2017c60f40d9806232c401a847b197d017e02e8c8700c600f41118c99006a32fc0188cb10afe373c664878300be1072031c05d190e00d465f85a9006232c42bf85cd0ede03640318cbb11be089c0968ca480c700c46588035197e16a42bf85cd0ee236ec62c8c030ede1cf406c806316263c4c36880c9183d017601a8cbf0b5200c4658805d1e29052601a8cbf006232c438c8cd10dda1a0c39c8b1a80bb017465d806b006232c401c8035197e2d2c6dd8de317021b3422e8255029200f43048cc508423174601803b017a02fc04a8f91031613020a4c035197e00c465880391b7631520a2c031196200d465f85a919d904b675284b280bb00c46588039006a083c65f4035825a2ee422685d7025a2ee401a805d191504b60188cb1086a04b46528035191600c46588149190e009c64c822f01ea300c0a28cc903061e1c65d847d0df2326c1458ea70079060e01a8c8b0b5a00c4658858b005a070c1f5858d0b1e00f4666818308c2176c39987370e761ab43bc86b70bda18c40eb4145825a329401a8c8b0292321c0138c99045e00c465885b517d638c401e85d70abe060c2208733028a32ea0a4c12d194a00d46458055006232c40168c45045231440a48c9900fa1b046dd8681199a0c4c24a414994ba098a096c035191601540188cb1005a04b47238035191601540188cb1005a1cd40a48cbb03821e4c63241c1806a322c02a8031196200b41928ce70aae07d42d683fd0516332461184610079052601a8c8b00aa00c4658802d0d8a00d46458e4f06462c4c145875918ca30d470c84b7029200f4611829516ee3a4a0a4c539006232c40168b49169a160c18183fd09261d4a096c031086a32c201ac035043e04b201ac035025b2ee40808dcd0432326201ac069006a3b6c65d40359696085c643803518a216ec096844d1d0a3332096c0311962109c03040579e42332201ac03501d2307c10c806c806b05b45dc4031806a00c402b405d846208ac64c8027190d00c602e803108922ee2018c0350062015e7548cbe806300c4645807b00ae) (q (ReplayFast.packedGroup 6 0x8ac0b281cf0a1e0fac1f881d3044a129c41088070c5614620fac1cf0a6e038411581650a1e082435181cb839e08ac0b2850f03960fb40fa8b6b171d038643c824d039e14dc11581650a1e070c3c082090ec20e0c1bd86d71f62062412b80e11041095e12681cf0a6e08ac0b2850f04120e0c1bd87810ed21cbc3b086d703123ec45f682572042210a12bc37b070608ac0b281cf0a1e201c070c0e11c1909360e7822b02ca143c104822d8a4e0fac3518f6f095a2e1a115c165039e06c43ef81cf02ca06f4421812b9afa21e47508143039e14cc095888b02d63dca038cdcb084601c4791422790d6204c112c16507e2066a111c39b035e051c29d8e1c84430f1432e869e8437126c3144219875e363a095c1650a3619d40ba812a842f0ec418a42158d52008a109c0830fda01fc00b420f9aea1d92102c397187d08060ad8da9016702b4059801681bf1a4406f41d78b1e163458641c18a6e14d43e74165839e0814284887304021efc0b281c103ae150c1fb420582ca0704102888a84130fc41f781770a6e31ba102c2010f7e14bc0748205037e08046be81b50f910816421820505821efa102c20503e214d429b87cf00861efa102c35b103508060b28878838321e40e782010a6e0702100cd7d0fbd07b61e5866310bd05963df8165039607b4247848b109d07b6429848710b905960f68164838305dc10241658322082429681650fa619bc1008dc082cb05940eb8c530382122c405420982ca08240eb41c387e20fb40e1420982ee14cc102c1b507de0fc433a850d18dd05960e58887040a08243ec8177032221bc0b28c53102d082610281cb18a619bc104881683470f1c02f81a28383144c0e0420983960fc41f6854707963a8403b81431f6612f409987511aae21ba102c1cb0a7221720b2c67507d60fc41f785130c7605920f6c20503da072c6bd4205839e210c0c881bf03a621ca100c0ad03f3019c75041d38a660fac1f885091b5a074c0f887610cd226a20f8c3f107de152c0f8875f06f60de438e41f78a1a1fc439841f587d60fc41f78b87170a31ba0f8c3f107de0bcc1c0838318dd07b6245886283af122c433400f8a4e003a0e9c3f107da042c6db8dfe839f072c44040439d4236a47c8804319c504ae1f883ed025507367e385d08397072c24488628397137c42541c98c8a360a0e1c14716ae380c25e4193808e354a06dc19301560f6c05880da83830fac1f88f170c7638e20d5c3c901b1066e31c851483330b941b18b1e825704ac3a884bc832f18cc71c418b8e3a184a0c1c3c501b1059676f84f082c7058c06480c512b1058e50a80c71251052634882c2828b017c0d5414184da191476e412d85ca0c72095c3ef07e21b1a02dc3c11e19015602a805a82530b3c19641058cf20bc431a860d194503ae12482c2801f003c2b140e9801e1fea073c00f1001010e00780428103003c04040e5801e37e206fc00f0aed036e007825681b3003c12640d5801e161a068c00f040102ee0078698811f003c5904087801e04aa03bc00f178d01b60078aa880d7003c47e4067801e34d2031c00f0bc901860078a7680bf003c5f3405d801e2db202bc00f0cf500960078c1a8043003c682401d801e1e7200cc00f03f1005e012800f80ae101402f806105f2152400c8693001e06fc02f400f80ae017c010840500c2152417c88450032159400781cd002e15d400e83cb0976192402e86a91a29018617c80bb04aa1ed202fc87f0fde015c0108523003215b42b281cb039223640b283da80431fbc02b805f05f200642b68565039615d40e487c3080a2364354833706d2192426d87a50f6a20ac26b81cb003233e42b68017004215d40b0866518e60cbc689405f880a06442b28575066e192400c857103921e943e186051a7a33cc68a82610175017631a880480af006406d805d00ae101418f4057880a1ebc02b87ef039221141d4805f013a1ec436f87a11b02356477881410c5620c41b785d280bf211402f836f10f5017e42280190aca15d40e488050c9218d464b8c851802097c05d405d80be015c3f7805d0f5e1f1c030835306d20dbc40f880505c620f404f883509aa20c2030c83b0032072c0e4823501121244417405d80be015c02e87ef003215b42b281cb039223643de835300c21f5c1cd8019039607341ea87251a8e1eac42d87fd0a7a067c0618f3e80c30e6c1b783530a1e0f54393872d0f2e1c8c3c08405020a13543e6405f80ae01743f780190ada15940e58575039223641a9836906de017c6be8665000220ac3db839b07aa1c9c3cb8657080a1f3202fc56d0aea207c6be88350cca195c0004057880a1fbc02b805f003215b42b281cb039223647cc883b00ce207c3d7836f100a0b8c422836f100a0d4c7a484db1061015e1e6805680bb006402e80db00c2018c0338057880a015a033c0df1f321f1c787883a80c7006406d8841075a20e2030c01901a201841d682d70f59018600c80db001e00743f987af0f6a02e4186405d80be017400c8255075615b42b28575039e02ec59b8d7e80bf006406d405d8fde017402f840500c23c3c193406180ba00641d5856d001e073401081cf103e0ecc1da87f90f8e0afc0bd84fc80bf3e6441d405d880a0f343de831f00ba16240de85e280bb0064202831f079a095405d869280b70fcc5fd405587e6) (ReplayFast.packedGroup 6 0xcfa0f7c3b5044506560ca81ee8563132c15840e38376038a10cc36f110508060dc821882a3054410044238772392a029c1b500a510760d988ea88330c9c0e04129849204a220bc3c112e1099633a826488270ec470e434b835a0d2a207c1b90d1910260d98694880f06e46f34405875e0ec449443ff8a1e0e6c17943fd8a16142455c43fb8a6a248a1fbc5350a6e24f21f9c3af058e33821f8c399187d07be50182c91399065616582cd136903ce0798bac809307bc02480450329089642a822487df0efc6e443ed83ae17421f5c407089d0eae34385f708310e362c6900c86f7150c2f8437993622294713899c86bf122c2488996847b08f47e382f68413076c10442f7847a0bdc11a403f84923c44045803f169d00666f7801886a3123c507433f87620b2c61387b282af15140ab81448677122c544433789ea2d52197c2cb12f50cb6247894e8653254c3e5895a864f136416b43238596230218fc48f11cd0c5e295806c8627142480186d70ec2152c31c84eb0a290c3e1658dc6861b122c520430380c2039a17fc66306990bee287850911e50be6287850911a902d620480b508ed0bde2c985d08563132415842f58596286216bc48b09222a7a161c2491d850afe1d88b9c85632ddc6e78f22853b17dc6748b0c852b0b2c49442919a8609e2147ce75146618cc516428d85ca0d4200cc5ff0bf2006213fc633095109e6245848f156105161e3814484e70924167827282b7056c13c404d8156013213ec48b091e29ea13cc151002d09d62428958844b22bc1ca420997fe3cac190410d821a3a7458685611ec1074e0fe82388383095c7c28006818f031c19c40f18406319a028c6fd072e0ebc12182f705e901360588016804317f42fb8018800f2b8400382570042013416284551355013602889ea8043095c00382c51df6013412b8007135603c454a896503660ec401088f90412146c37189bf0f2e076c0e040218a463e1c6a1819107b6292c0108e1081e300ac0788a95037223e2078c5e70a820f1c0d380cd00ce26ac0ee802b1e1e0b1454a839d14de23e41ac80f0813f0b8c1ab809e809b013400340c9867e18942e24027829a048c0134051859a2a52026ca1b05962a5201bcdb50de9001e0038ae0805704bc03b400780a2001c02683bb006e095c0e98d8d09b6032401541d385a626aa0a5c5611dc103260d6896480a3001c12b804d0a820eec35285990e0a0fa2026c00704ae01343528f8101ae032426d828d00a10136003804d04ad01f660080ff173501463068c46809b0ef42a08e091842374201bc257000e3de447c400784ae001c01b8a95073a01340dc896507620892026c8f91f0e2b2c4b28a4b018e14f40d987ea806f3c3c54a8037075a29ba01bcf0f00ee09fc02881b9079214fc1ce83d70e4e1b5c3d8809d0a3637a42f48f0f09b61c1401b8477009a251a028ca6f075a136c0dc851b04ea0d943198ab4806f0a343a6803706b2288a010c5130a2e2ad2003c021152a0e7450d88f9075e146c0dc8de707ae37a41b2827d13d61c9439385e90c5618cc6a386d715aa08245738139013a001a010c257004214fc7c385230322370454a81b3180a074c4ae814b1261008612b8f8700420b6c0c8802b8c1a0a3464b402184ae3e1c2918255025e350c0c880211b8218341468051192e0b7424b827900fe330c6428bb70b0a00ac0ea86ed0d8601f4212840d086a32ba146c6350c66290a13fc8f9015a2b2c2438abe84fb04dc525426386e20b6212fc0b31b5d096611382ee81f714dc07d41a385a234ea056c52d1b5e19bc1ed80ad0246019c0d141cf8796151c34240c9839e2494064895484af38bc56e40a18bd20282126c3a701c108b64578fb3072a063474e822b90aa089e2b4856f1b2508961eb87251a8e08265658b8312c9036e29180da800f30ac16e8285049635e2001c003000d07d600186aa83e3000c35641d387620ebc49241cf818a031c50841cb9c3e354207dc53512a9014e1ce805281c726cc07d80e2838707ec15880c31b5507063988a4a82cb0b9436440378c6a00da0a5c35b1ae504b61e385e7034e053402f412b998e3db4048806681c33bc46d98dac81bb09243e882cf16bd01c60a1835e801f16f477140058b8601c2001c0050006151c1158165039e143c431853503e20d6470b882c800b0014421400380061f7a002c00304560efc002812b0fc21a8c06e8543001e1f4c1128f770f890376002800302561f84351822b02ca073c287817507e20fbc3ea853318de08b40e54005845605940e7850f02ea0fc41f7867518de14cc29a800515fa2162002c1cf02ca143c1f883ef0cea08ac0ba81c118dd000e001822b02ca073c28782090cea222a001c22b02ca073c287800500060dec1044005845605940e7850f07060822001c0e1039e14dc11581650a1e0fb4104854b1f6209bc3b086d70312061c5a084c9045612dc5a68003167a05c406e8aee800700142ac832902961b4c001410b8b36102a070c1cf0a6e08ac0b2850f07d60fc407082090a960dec3b087690dae1d243978187022e07d40858227106e21ac0f88c3f094e0d4c413862b0259042e1158165039e143c104837b0a6e152c3b086d7030e045c1c1826f02861da439787490ebe1d3c1f883ed0386042c32981d3106620940f89021078a0d4c378880e83a7))) (q (q (ReplayFast.packedGroup 6 0x2af402783eb03d2132416f85d70576009432f86170b910fae1b784d509b2055c55e8a3e82af12740ab42a392de25b4426889c83972bf41e38d8d02f601dc6718ea1055a0a8c03a8b77039616dc042c27905ae02141f54375921a0dd449f40fb8a6603ea240c55d0abe1202272cfdf0ec10e3e1e3817b071e032415d44d19bfe023447942bb871e0ba403082ba804b0f1c0bd8e43004a0c72264c2b7165a3a5a261c1fd1a9901d603a8004805f2d5c0a38d470ebe1e04272802e8983122c56344bd98a609e225dc50f11fd12ce0dd8898890b0b040c88951121e03844a544259f7e18cc4b04059875214dc7d8805904dd0fee286850f11350de6393879709160ca21bac3a707ee03820f6ce0d03da1092177c50f0a122252115c50d0a122b6a0c3cc531f3504fe4fb807180ce01c42588c53036a0fea038c067027e061c49482ef00e2064420c850d0f021d7c6a38b570ec20db41158af505ca27fa115c48b117101c620c850d0f021d7c6a38b570ec20c9c1b6822b090a01c2115c7971dde2bd417289fa80e314343c087610e9214dc33c88bb04560de413f837505ca045c13781d900e112167038385826205e41b683b905ca320c2d08c6c85df019c09f89290a6e0bbc0c889b51f3e2302177c9b5074e0bba0c3c067030e0e140db81bd111e314c1fdc921090a248a1c2c1b5123d061e0338385027d016600186d70ec21f92001c0590006061a1c2c929070a280c07188c0870b24a409885370a1a152c3b0879714060e74325838510120b140ca85e90c5625ec0ed8f00827f0fec09f44b1836a06ec44743fb96a628821bcc4b1117904fe033813f06f206dc0d88a05058222da1bcc91f125606f41bc43618a1e142445d413f80ce0d844948a210a6e070450183b101c6230409f854b04de1da40a3872f1c0e1a74172897b043226d209fc4e50a120fec50c813f1c0d12c645d87f711690fee0a3802e86c3019c1b08a2109aa0fec50581990a6e152c3b4872f0582280c4ff884d11810fee0cc84d50a6e280c50c89ff076214241ac83ff05e623041cc8d4313690d861b0892a86f30b044474361923e066448e83ad06b20b0444783fb07fd0bbe0708a1884f70e74070422b81c222ea033c22b00ce09667ba8ea1029a0f2c2a38ccb19c605ec0a0800b072a089412c422d8a8e0f2c013c17b025e009c70b8ccb045908ae2a383cb00ce05ec70b8ea1029a02841ca822b05dd094e31382ee834b15241b0853304ad00160028e9916ed028667185470796094c80d8d4116ed019e6be84b1034a0f2c1b68f731662070467180670796151c7d98c77013209ec452850f03761e043b087970dae26c41bc80a11fa109ee47a88a503761e043b0879713623bbc4d242099c3604e41b7827b041112c66be81c10796151c7dc853306c106960d2833a895b0e9c77888f286c338947cf84ac84f71914136827b0ba50a361d98b7c84970d6425741ed837a125a0afc3cb13d20dec0f6866302be0a341b08c128137092c04d41a5834a122c50a41cf83b60d8463641a5839e06942588043118d12c60df839b061e10643968723011912be32b8876839f06940df82cb039e1da43978deb07b20d647ba8a28839f069425784b10a1a14240e78a48896306fc3c08d7d038112be20c8533059606fc1d784970f4e23220d2c1bf083214cc16581a5075e0b0424b84ad891623b2255c4dd05ad12a60058e66834b1d5c16581bf075e106429987a70a660b2c0df83af092e23fa058c48b15a1019e0988f6d07b602c405584f300ce069467e8172894f314c5698f6c892f143c423438b85c60e7c393838b0e163c6224acd5b0e2e07fa1c5c6750e4a1c9c38d87971cd90e1e0a78b0e8317144c0c5400d801a00240b04347855636fa18bc6cb1a410c0e29e8acc84a30e2c1c78369068d086e1bd819909aa3e9c6748618824f0bac0938f3c80bb14ac1b182e500ba1a3c1c38497082d01761e4864300b9080e41186bd0929014636b899f030a139c02840e781ce17d42fd830301ca18fc10d40e78a561a3c5ad83170c86185c073405d8c7e01740308ded04a2080c01240df8a7614f4564405d8a56037c128805c89330d6c4c144978bea17ec02e44818bf60c5a134c24307e62b9413440498a5e3d9c024447f9722380c084429f8e161acc120829e88a7114c509447b88a611ea22fc3630901079e1b1847e80db09241418d89079205f40f388490c2e185422f84f900d912561d088be89030b94344447f83220b946b0813103b239e2092c125026a005a0f7c52f1ac206447c98f63160d071e1ac81ee8337124c0cd41c5838a071c38d447d8a421a9c2a8427f892609fa0c5c493031507960f2801688f714e47c644738b760fb2238c8550d3d060e29081790a7e060c35087c11f26165430385dd0bbe1a5c28284c30acd041e2fe80348007041c001446f82f20b0a235c7130e89119e1d683fe88cb195c3c540bd812602f2139c17905860bac13943858a1a0e12231c50d158900be1da8657005d118652a841514a5111e1b08d22853f0a0c14f868e8283151c1e58f6a827f0b9409f86b50eba0d840a041c3877e0b4c0e19016888b37845bb4437849e10da139c27300be04a221fc38f063910f6101856a86d70dac80b443b83f608ea21bc3c11c9510961cc888c867f2a948018a3881d314bc0744223836a) (ReplayFast.packedGroup 6 0x14bc0318e89049e04341ca4135804a26f2042c639010903c61b48f8a81cf35f40d2408181021382065c1bf118502a60df88dc810b0d5c0ff407786ae119203acf1707660b8c3d4407185c60d5c101402580e2013c1788549004a019c16d81951f36061c1608f6d19ea1aa40768c3a804b01c425e804f0a923e6c4d78f7500ee0f247d08af3004a1aa47e480c10c3a20fa012c07701060dbc0f08af3026a3a842a383c90c7e190c0308b771a820094266823a80e30bc41b68071077a019c6cf8d8d05e2019c0b28fa119c601dc75082ad00ea2ddc6ed8ec7010901c6054807118a60cb2054c04f096601c60da804e80bb08341a4404f833e064406582f1009e019c054805d07f6106403887810ed21cbc1f9894305e2013c20c8067015201741fd87810ec21e5c0cf813901ce359c315818f0276226a073c2f1009e019c02e889901960e940ba82f106da013c20c8067015201741fd87810ec201c4121896b0cea2bd4146893a819701740cc40a9833e0644054850f00ba0bc40278067113102a60cf819101520bc402e804f083214cc03380710a961da439781c507e6250a054c2f1033e2fb402e804f083212dc033888d01e2039a02ec19f032201740e1850f0a1a0ac202ec0cb05e2067c0c881c504da17a45f68645009e01c41db81770272106425b84e70a1e02a402e824307e60b1c1cc82690e4a1c6c0e888f6838b36540cfc2f1009e019c20c85330276067c0e281cb18a609d424241cb912a2234126889a838b067c0e18f0b11e9070e178804f057a01c20cfc13b05e2013c20c853300ce01c40cf8b5305820bbc448888d075e0b1c0f6419f82760bc4027807116a60b04065850905f222b41f987251a8e37f447440cb85e2013c20c813b05822d4c03883b70a663ec42a580cb0ed21cbc0cf83f311a5067e178804f02760b0403883b71f62032c455413b85e2013c20c853300e204ec7cf819985e2013c03389188277143c15e40f1922a0a94485853308cd039e6ca890c80071b5c00140a9919600bc46b40039a8e19d40bb819f038a000a02cc8ff109a29d2027c4ab0152016409887b906de066402780e71276013c07380a901e224641bc83f081f70dbc17287ed02ae3bf409d801681e302a4073804f0f7235141ba894481cf03c405480e700b204c43dc81cb0385039e07883cd01f614dc02c85490152039c354854b0ebe1d846a3879703ce078c5ab89e10f9627b20f1c9c70f9627020e5c36f03330b940ec841681f701640cc80f101f60b040e1c22b073214dc2a587690e5e30fc70340fb81e20f342a18199079214dc02c85490152039c354854b0ffe1a6c3b087630c2a194c3cb86b901ca03ec31587b906de078c7c740fb8be6271c1ac867081e31ee46a2833a81cf143428489e681530b0402cc05905d1017601788a680b3017445885370a1e152c3b4872f0ec21b5c02c80a907620e6c1498d3f1f5e3834061811706a60b1407382e51dfa146463685e10c7e03c2073c7690e5e017442689c48153017402c81c31399017602781cb113207a402781cb05de0164073893b03320174054878112c902a63b086d70152253a073c04f075a0d641ff8af901f6039c4a741e98396016402781c31285072e29281cb11e614241d883990a6e152c325829305e609bc3b482c501860d4c0a1872f114a1b8461f846c83871a8c0e141cb8a4a01643dc88db0d460daa0e1c36b0f7101660e580590a6e3e7c47a854b0ec21e5c25682b080b3016424588aa80b30bc40f481cb11ea14dc2a5875f1a8e1d843cb87b906de070c1da8dc313be14dc2a5876102ee19d41d480e11a0601620e1c53703860a6453a41e991ea09ec29b854b0ec21da43cb872f03d21a740f582a283d323d429b854b0ec21e5c0f488e501c622cc07088ac83d307a4151427b809e09ec29a83f71222224c7d286df0f420ca213dc8f50a961d8436b879706320c747cf889b04f6224218ec88d1dde246a18cc963112a2cfc48942e9809e388a15dc2fb0a950ac624588ee854723747cf89ce8533270477788a683d707a47cf8b730c6623520f4c9c91dde22a20e5c04f12d6013c48c84251131063e6ac8b73111905860a3841282bf0b9477e8157024903c603083c9085203c40c7415782fe10da067ce6f03d60dda064cf6d18a62c443808160809f013c05fc1691d4100962a383c71f8e2054012404f8a8e072c1e3854919c61c1402782c1032235f470b84a70f763f22027cf750a92072c0278fc90a8e0f1c3828ce3017e032403b8af30c3a19947e384c2819313540ab81e115e636f47058dd5168502fe2a481cb009e3f2467180cf019a04942a383c70e0a02fc1908bff0c3a032433282df1899032626c835e817f072c02780bf038214cc1e188a50a961d843b486d70e5e3e9415140bf8a92072c0278fc902ae196c0f480610f31013e67180cf019a04942a383c70e0a072c0bd804f02be02fc18c832117fe0ba4321806116ee0e3c064856705be205411d40bf8a8e0f1c382815f017e078403b415f85ca0a6205fc1cb009e070467180cf019a04942a383c70e0a132416f815f0c561914321863f09a201843b087630ed22ddc36b86b90e5e194c05f82a282bf0f1c0bd843f063a115c0f482ba817f19c47d2889f06b22282027cce3019e03340928547078e1c140af80e709aa13640ab80bf0562)) (q (ReplayFast.packedGroup 6 0x388a010c01d004e00941e4817d009e03a420c824900d605ec01580571c3e02d401087610ed21b5c397806d0152213445240a99512121c540406d88da296437a8a6280d7009c012801d079205f402780e9083201ac058806d04f2350c05440b5833e1e02058c46d1276038c52c406d8ebe351c5ab890880a705ec70f805280af09241e4817b1c3e00842a3817d0a5618042408b5b1ada01b402b8347028902a60e484d080d709241e481db059e35dc0108f5b0622048470f40538d523f2441f80c08043076c57d80211eb5013e1b1815702be0b946368efd03c9009e005830c803b002c00e80e1083214cc09f8027075e019c0278d43052a125c44c404f80160074033832c803b002c09f802701c200740278d4301c6014c47f404f8832013c3c0850b08c5013e09f806b0831007607080b1001604fc054850f003a350c463401d8a6e00740e4804f057502c600584190152143c2858a3d07fa0c7c5f6802f1c0d02a600582bd027d01ae3af8d471981013e09e87b2804f002c03380e91286009c287800b01ce04fa013c0a901d2083446d401d9a86013a005c01d037e03a400e806b0a921cac750814d004e03841e58f7505e202c46c18d37103a002a058c1bb091e2342035c01d037e009c6d480e901c202dc13e401d80d60074013827901c2180416b80b5080611640fc4077859a2792035c4190a6601ac15d807706b61d7c3b087690dae1c2c39783d9058a01dc03580e1173a0ebc1be835b072e009c05886011b0618ac18281d105060a24124809d06c22b9c46040b1973a0e0c1c088e301620c4c37a8ab8816323cc476847b11cd01de074807700d700740218026803b00741068327038201ac058832c824b0da40fb40b1872e0ec40f3848b0a162ac2054c0e904f9023608381f6806f0da41c3804d02b23e5200ec06b003a0c9c0e08397006e226409288e6806f038c0468037129d0076193806b003a0e5c0e082fb03ce0ec412f8960803b0c9c013806b06b60e5c0e0853301620f2405480e1049218046c1864111322d6c31e8061036e058400e80c307be11b2054c50f011a1d84054876881630d6c1cb80b11132088c46040b1880a06f2054c6d70e5e03840c483d90492180404e82c5050901de46d8313151d01ae074833a80b30ec40f1402781d203841938027038202c402c81bf1a8609f202cc0e90a921cac7ba81bf00ee2aba013c0e1004e03a40df81ff00b206ec01580a880b3009c07482f104b207fa013c1cb004e00ac25d81cb004e05041ad80e9064e07043c087690e5e0f6416285491f92194c3b186b90ce6172c793802b00b21e6456d89b119c6049c30a82b700d60da4016402783960f2c2a382f1004e12ec19381c102820e5c0f58a2083970504112850b0976350c0e54225864e07041cb81e7076225aa0a0c0e909162a2a00cc3bf0032185c21e40e981c203a40d1830d01d20504750822501c1050613c81410a9203846a181b0844b05ac6fa420d9a8603820a0c0b1028209e20fbcee5011f07ec047401984920b446a48b79003102c620c81f7016103a613c80e902831a8c3b680e081d303a403382f104b20382005cea1029a151c6658ce302f605040058395044a089c0aa40e981c203a46a183510322350c14d80e7065903a6058820d096204fc19380e8841b02c4711850d01cd049628583b103cd006e00d812483d70ebc0f341bd8742143c0de81e6836f14dc1d881b68007000c39341b786b606dc176412586de04947aa415f86c6057a0e1c51304fd06c61158e32829f0e5c0e14135835e2da208ec1b30d39037e29b80de822704fc4fa40af8226094a04dc0af013503a60fb800681c312ac07480e113c9039e0da82bc81c3039c29b80e9004a04744f989bd036a0e8c070411d829e06c407380e9023a03a409a411d841a22c2073c0e7123203a626080e90a6e04741d381b501c1047607481b5049a053c28482bd1442367c4d840e9823a093407480e7004a07ac49a826309b2001a131cb95022e123c1ed852d129d07ae12681ea823b047429b81b504c60c4c126811d0a6e06d4131839f01c223fa131c0251f3e231a08ec24d01ce009449a822b073e047444c424d829e06c40a7850901ce0094126822b04be0c4c15e88c10d461d0c452425f862622620c7c3bf0d46063a126c8c70a4a24d20d8cf9102de3dca074c0e7004a12440748d5f129214dc51b839f01c22aaa074c14f0362152407484e08363124401280e71abe28dc18988e0823b142408e8cd7036225aa115c1b50965083e31c8ada836314dc0d884e50a9508360d88312840718e41ab849483ff06d44a241ed8bd62a6a0f5c0e712d507a610781c283cf14cc41441e3875e24aa0e5c48b156507162048a1883870eb45d5414f829e0cea0d2c3690875053e25581c3034a039c0e2814f12310716012875f0ed2351c3978919076210740e2414f8a6e053c3928d47083a36b44ec414f8a6e0afc012814e838b2e744db41c3895606940e185370d3a1cb439187251a8e10746d68ac68387039c71141a5836a039c0df894280b70bdc30b805a829f36b44dc4127829e049a02dc66100b5067e287850b11cd05861aa8160833304cc0568fb282ab05547f2418f87ca098c1f341879e961c92073c0e702cb09e409dcea1029a0f2c2a38ccb04bd04362438a8480c702b41e3817b1f22) (ReplayFast.packedGroup 6 0x12dc0bc8a8f016a114428289930fda07ec1b48901093d02d629d81770cea062a040c02f09b600bc7c2860d01020d6c787852307b625ac56d81b30c7205bc65140b1878207ec07882510291025e1b482de810300bc7c28a9a805f002c526802f004a367c039c00b135901b600589ee80c7002c571405d83660582029c3a307a61d34274838a805f00bc0058080805f002c012802f0056018c54c8fc913e23dd47508653059a29cc0a1846b029d00be017805280af002c4b340538016009c4b3800b0a7606cc4f78acd06b60b34063402f801600bc4b48a99076206cc1cb835b09c62b3a017c02501ba009c0c8800b08de0b84017895f129a0d6c31c85111f22045c7ac86bd060d00be00581b3072e0d6c2984025804a00bc0298f8713ed014e0178f79005e12dc036802f1f0e00940298057073a00c449a4057805e3e1c0128a3080a700bc0128f8700873e14528402f80160094017811305823db46b08191143e13cc50b8043124e385c4fe824b1c022802021c00b16a2064450b81b31402010c4fe80ed08fd010e1b68191058204c41c282e518da0ee4641845f03b20172017c0430cf200940178f751d42338c1e5820b00ae064409d805902623db46c6836d02563a1c73382d9094e014c5ba4057805e338c750805718a63db409584a880af002c01783cb0a8e010c0128f75144a08b463c8a2f0cae26ec43b8f7f148a066451d40438016009401780430a8e0f2c7dc8a4e80a735347ec8e82805f002c5c68025096e12840398057005e04c402980c1019202d41df836d1b1a13840b9808905b1014e0128057005e025c05a82c100a500be0058a25005e24ca04bc00b0195015e039802502f2015c04b80b119060b6402c8c5305ca108c7b685a50179025e33c84a102f2025c09882e50fb60d8c087856f18d63db204bc09701c102c600589cb145e0b241218633097d015e005802502f202c402b8c8306ce3dcc52782d90262108c0738c6c816305e405880e302620b943ed836318da314c34480e79eda078405e40e3801626ec4998399006102c60058a99058228ba039c00b004a02c403980c1016a0efc6e480e30152241c017890281c7002c4c140c18016030405481b3127232342574073801619e425083c5149a04c417283630a3208640ec834907c601cc37840e1875e0b2c70940b1801600940588f33149e0e1402940b18016009405880b50197030405482c1036625a2060c00b144a24cc04b87f6816b002c4a0802f14ad02c60128027016205e404b81311eda1f6c1b1827718d9025e00580968163002c80740a980162d4202cc00b1499009625b802500da0162043c00b14c23dfc4e140598016016433c802505e205e47ba8ea10796053409d8e0704b202841388609072a215432b803c80b301645108043004901660128059096e01b6750814d0796338c291854102f23ecc63b8133013214143118227093d0166012800b1eea010c7508ce314e6050c0a9808707660b8c1ab865706662b6438887890109009602c84db00da0164291802500bf017c4b0406d80b2136c02c852300da14ec01283a300be0712053c7251a8e1072040c679042901b602c8f7900b2136c02c8025151e01ae291805f87b6045c5ca40598016009433a8059124e06440bb853b142e124c78b8513172a1e5438e811707b614b42298a0c80b3002c4b3800b004a19e401186a903220efc062805f00d6016429683db022e2e5456b406b80160bc4012867900461aa40c8860d0c6a031406b8c1d077e017c641806b05b214b46d783db024602cc03f80ff1741016600582f1004a19e40c8860d0c6a09c402c86090f2a1e6c6218d470e96397467a81090a0e063436e8a6880d7002c64182c506ce0edc29d817705e2009433c81910c1a18d41d1827100b218243ca879b1a3a310c6a387030e1a1d2c72e8cf50342141c0c68c0b0286045c14b83091ae209944f1405f876e14ec0bb81911a8601643ca879b0f42351c381874b021206840a18a7119060b140058dc903220e8c33a84b702f20d9c14b872104820e54175805f022e070c4d1405f832206340b980ab0101016600587311e2e145c55b4025804a017c510402580be25ac012839700be0b2c02c81b31982351c3928c6880bf017c7c280678016287202fcf85001600944b38397006314ec2044025804a00c402bc00b1a863de40c78ae28063002c01282f100622a644a28a05018a350c0ca82db09b60a3c3068c3880a7002c0c88f7912d2287c56c8a73005f031423f4025804a014c017800b1ef2121c561402f9e6600ba029ca9b00633e14013c00b152d0096012802705e200bc005860903223de41388ac312d2287c4f8860d0d9603140538c0b19ea310a017c6a303dd009e012819505b6009c0178945152228143048a83139e04cc06281ed19ea30da017c00b0322060c5464027804a0b6c0ca82f10942009c3048a83139e07b4147860d1a19009e0c1800b150d00960058a891e663de45674021849220740188280803b0b147f0400b803a008401280270796002c033817d01d2338c02f8cc7037e06ec46d4027803a008401280e90a920a443954021801603a40138165001603a401040278376032a010c1bf036a24b200ec0e90a9200741e48027004a05f41248327009e008402980e9003a009c01283c902fa106402780b1005e)))) (q (q (ReplayFast.packedGroup 6 0xf247d080d9129e01dc562408789ae0322042c4db019101e6290868a80ef0ec4103404d9eea06c201dc07305a6019c70482d31e6e288416982d5136a1a947bc86671182010c6d386351f7e06b4580892880231f8c2148393002217a47ed402995fa008e01281c080170d4c0118029004e002c01d804d090e032a026c35b01b900ee1a98023015200a67ba872b00c200a2005c027001602a401480848017009c011839b009a002c33180a90382009c0118353020a021c02e802f076214ec204808f011a01e43928d4716c2067406181430161002e026802700460d4c00580a9020a021c02e81fb011a03c41d88077028601e406f8fe6801702a4026802700160e6c011808f00ba00ec1eb87251a8e021c06280d7182e0b6c6c18b6104360702043c35b01c101367ba8023804e03cc07d8359015206cc02680230582038c0128c5301ca07040438d1701cd023e1ad8112810b0d6c067406185ca009409881910582070463681d902ba0d340b984d91891016622580410821010e02c8043001f018449a800f1afa292a007c05900c224d400780851461003e059805900c224d47878541011e28c457e83bd0e0a0fa46e88e090b32003a047c059017601640308085126901ae06a80b480c3030403080c11462023c46380590a7e01ac37186d70dea02f2035c0c100d628c2005c00b1c090416005849881f7002c63c40f380163b22076c00b0e1d03a6005887c81cf002c4fe40e5801629ca071c00b12710386005893281bb002c51d40cf80162312065c00b159903260058ac0818f002c56b40c1801629343528a410016293429f8487017b390451e408f801629347bc808e8177135c52540b380161a94526408f801602d45264061801628c452686a114a20e740d983b100be231c28d8407137a2614047806113ee0b2c0188e1314961354523408f801628c41d88a4d144e071c1ac8a4b062a134c523406186d2004c2ec81f6806b0f8c6aa401380263b941678035071a02cc1448229011d00d601a81df024900d616781fb06d208da009c013078209240bc8def059e3b94094806104e6396c0ef80350b1a2bda009c2cf1dca04a40fd82490122004c7348e5f167202ec0ee8e450b1a08e205ac5231ac2017a059c58d1c8902ae1e48dd28133323c0798bf8809b002c46681b914ad008e00583ef009a2d443958ea102a6338c05581db00461aa404c86831eb6399204cc2090a8e338c0ed836f1b062bcc18d8d091cbe07e414380990d0e2032056c00b112d02ae0268d7d0e550136015802506de086409881c105ce3db409780ab009a056c03f8172814f002c47d40979d42195c33f4003862a06bc1d8851b073604d420980030e4902167878a270496136c5234081814e047203cc00b10ca27ba02fc0250382135c014404986ae28aa014c02b004a07040248079010202cc26a800b00523ea463c80ad012d00a6005860d0d96333c02f82330051017e005860d0d96333c02f8097046231e468a815d010a03dc10986e10122303a059c07901021aa2056c23306e502060b68f9080f300bc35480ad1f22048c02481d71b5200ac01281c11c42020458683ed1b3635f42a185b90b7633146fb815100f202ca040c049015a06447d383ec809300bc02486a880ef057417f405f801601dc30686cb0052328a024cf9102de00940e08d7d1f2205b40568f91024600ac01281c1009205e42a180810476017c16d82a1054e07ec1558470815b009426c81c0810301dc16f8027015a323c0d98080815b002c76740978016183418b4085801613ba040c00b120d01de00584991321017e11a8473047d00ae01281c109ae00aa01ec03d134e18d44c0403d8c6618e44c3402b80e60fbc015403b80162e2201bc02509ae0702015c0250382135c02e802f0056037401281c102f2150c0c8829d00762c342fe80368077002c0bc82c30c42193408389ac806f03946fb80611b52126c05583aa805701740058a1d001600940e08d7d004e0c2c0058027004a07046be8d43006e31e4015894d090e255a01bc00b1b5200940e08663078a00dc4d6402f8016008a015c00b059603141818338804b00ac012802f06da358427983bb1b1a068c02f82c1032212dc01d8d4f094e0ab41f184448077002c0158f87005e06440128d9f18a60b041b681a300be18241388131031a12dc06481730076033c6ed803c80bf03ec22f402f805e00ac7c3805d80160852017c2c1005700bc7bc805d00be350c01280ad005624d44de811d0e4a351c035c41d1481017e0158a3080bb01740158a41147a120c51b403d807a195c703405d89be00ba029c541025900ae0158f79005d00ae01784db005e3e1402f802b00ba00940c0835b0c6a01ac040807708da27941d680528103036c05e406b8496381a02ec02f00be3e14015802500ba01ac49f80ad021a29f202ec097151d00ae040805d15b600940c0846d12d6021401582cd13e502160428f39029d01761cb853b012e017453640978406381a040c02514b62a441018945015a2a0c2438a8a80bf00bc26d80b5010200bc7c2860d004a3c3c291835b017a030416680970366017a04bc635020a025c64b40c1923227940d98216817b18d41ad852302f2350c16183db05c2045c5ca83071e6a1c2428b8d47155a10744a540b5810200bc01284db1e1e250c1d1853f0a46) (q (ReplayFast.packedGroup 6 0x346200ec44f00aa003e0078a79003a009626b800a803b002c00e8f0f1abe00947bd802905e2136c3068a35199d0076014800b14be136c6e886531e6e0bc451a8357003a238455380711ed22a92014c00b1f0228da012c6a5001500760078a791ef2002a007c3cd001602d40078a09075e0074470800f00520f342d7804d1556146c5b7840706ca37a4042872713a618ac2f481170dae1ec404e8c2b13310076470800f0052002c1e68025038200ec2d7801d0dc633040188948804b003c50482cb00161a8470a8a5f06b2003c6ae88e1073600a41e88727003b007400586a10eda274c36b802900a22ba40218e1b15450076012801d11c2002c0358948804b003c01280028077003c504401d801e000c1008487140d003e00e800f01022a7a015cf85001500764a4801d11c201ac005401d803a003c12a8d87073200a455580a3026e146c59f8fbf0086101c20786db0c5618cc1bf83530dfe2a8c63d8266803b002c00782551b0e00a401d400f93a6003c47083cd004d003e015894900160f2406c83b1001e070400e804d80522aac1038a36803b0ec41cd802902fa01343718d470e4a0f5c00e8aaa809b00a45ab804f14bd003e00583c901b2003c02b84d30099015e1d8839b00523ebc1eb884d06a6015a026c00b0e4a1c9c6a38797083a01343e58a9c809b0f2406c8aa0801f00a400787270dae1e5c02e8a351ab20cfa007c04d001e2aaa02ec4d30015015e16280d114bd013601482be805f136c005402b82f60a2c01789d3009a00ac470804d14be0eb41ac80a500522134393879700160f1c06c82491556010c0018fd10bd235b4029404d878e002c2a080291e1e3e8452f81a7038208140a1818680771a84575402f8016036c4e9402b93a6010c15a8a088053002c1e680b503722382012c3cd004a2384013c0b5001500961cd83b1069608045034019811a010a005c00b0052095c0128019008602a41b680ac803300a412b8025014e0064538802b004e071c02b80610e4a1c4404b4029801600a40058353003229c401383ad00ba0134021806700be0e5c1ea80a70e4e1b5c80180748057002c014c37100e5002e058800b00c6017401d802900063dfc043806c805302c4005805d0076018c33a82c5003229c404f806d074e090c0148057015e05dc06280a9065600ac36a8b3f014d00a6058800b00ba00ec036824300c60e9c017801914e20ecc14583dd0cea0b140bd802901423a8467180a7072a053406181750a36028c17087070e36183c37d879516ee099c33e8eef10aa074431585d3018d02be33a8057036205dc629802a813f002c02e80b1010f0b54039400b81620b1401786a3004e0064538804d0086019c00583ad00be029c0528003010e01b46c1862b10220e5c0f4811b013e328433c85550b0a1dec35b81d4810f027c00c8a71005e1a8c02680670086017c053802700160eb405280b1058a0f6439386d70e4a1c441cb82e30cf203a40518087030a091c122811b0232328412d88110c6e18b42f6877503ea07c432a81f30661027e00c8a71005e1a8c02680670086017c053809f018e009c00583ad014a000c05882c507b21c9c37e86d7072e19e42f486830c0203b416d80a30792021c0c2826b0482045c18084dd18122dec6b48395015e12d2058cf5300ba013402f80270016010c03380a702ea006453883ad014a000c295801914e20814393839705c619e41d68c8f167a0b3403680ed053d01d626a80c680c300645388027015a02a41028042809b02a416080ac8057010c1d1801914e2064401580c700ea01b200cc04d008600647ba81b1005601b41cf806701620ee41f0803b04860644063863900ae0edc062828b058a00940e0817701ae2c7c1bd821b05c2183c5958706809b02c4030804d0031019e02f80ac803302a40218f7500ae006401380cb083a351c39282be80333dd402b81770152010c058802f0032029c641802500560b1401d81c100da03141db839f04861a8c58f837b00c60b8430786750e0d006600c802f1eea015c05480430d46018c6c08cd70f2a031c6a384d51982095a00cc02f0152010c03386a300c6360431a879f1f7e1aec03683430f62000c04e801880a305d41cb805081630da4039405181460142047c23f1dce08d2046c635041d021e0ba83ad029e0d541718b710e4a139c38d407d80fa03e407a8650810b0e6c0dc8d6b061d01de2218f1c80ab015421983f480ab015421a842717b101565e8842f1a4900ce7a6840d1aa600ca009c0550007000c06480771f02010a001c087157e032403b80431f0e239c54081b90026000c53180851572092c3fb8ac5129e00c61e580d88007032403b80431f0e239c78783c5129e03641d8853b00062b12009c0c900ee010c7c388e707360d64531899d1e1e0f144a780d907622b1428d84070062275c0098a0e80ef023c4a78d7d157e0bc40468077004a06e4473408f85e202340d98076811b032426b80c9150202347bc88e6811b032454086af019202345318f0f129e2afc0d6819a811b2afc047894f00520234473408f8192356c38a875517221aba03bc04300ee2afc06483cd016a239c0cd86ae811b02140388ab880ef03241e680b511ce01dc4a78f0f14c6021404f8ab880ef01dc1ad839707620f443928d4717062ac203bc0c9079a02d447382cb141e) (ReplayFast.packedGroup 6 0x1c65d9806117610176040805d00c62f9202ec061010101565e580611799013e02a805d00e22ec2004c025005e013c6ee855d0011021e2248c928107018402c8bdc802b005403880631a510206699805917bd01ee0138050807316e401c4049809a05fc6c2400b8092002a01bc037001501d623e800a80e73bac005406f8a9a002a036c51d001501ae2a0800a80bf1544005405b8a9e002a007c5d7001e366a029c1cd001e175a024c51f066900ee2da80398bae1744007c5cf0072000e00780028073157402780390b22173c2c9858f0092016c07f8053007608c41198d0719fe05b417e8321008500ee2c88593007201242e7858f00161634039805b01fe014c61885030aba15840098bc3045e2f2433482fd17aa010c01d8d0915a218cc6a884d3158d016e648823100ab2ebc0318ca880a7027c1188bbe809300e42e780730b1a16442c98103195a01244ee826118fd0126081858d0b22173c0398477013a0cdc2c780b71b0623b456883a90f621b7c3d08ef11b022b1c0218139096900e62c685910b9e01cc23b85930b1e15742bc807100ba0124077810300a600e402a841f196d01560388bb480a7320420f84c5173d00e604e845d0072098469c89dd0dda02dc6c1873911da2b442008fd71ddd01262e7805d00e216342c8807308ba164c2c7855d0af2013c024809f04622f02027cfd30015012601c8049045e08c45e580130f221bb401d873915a218cc20040499a162f14119821f02d2340467b8c7105fa0c940218a67166a111a022cbaf00da2eca01fc071195500c6018805d00c62f5a018cbdf00e234aa016c6a10015008603b80068027004c693806317a5004e0388012802f32cc02e8cbc800f001c655805d1969001e036806119510016050800b000e0012008c909035a2292002c005001602d40288010802b2f5402e8bdc802701745ed401180260044162802106de0054018819503b6025a00ac00b09ae00b401f801300420dbc05a84db00220b1402286a10db2228c01a8cf1012239cc00a834100de005a022cdd301561a5c1c481950b6a3554794403f9bb6366a016c01300420dbc00580b509ae00441628b25007e0652010c00b09ae070405a84db00260044162802d0062008201fc6d9114600fc75b81d2807f1b644518b4509da021a018c36903f6016a016c043009e066c17a8a8e8043002c26b81c1016a136c00280430042258441e8a6a8043066c236883d1131004e03a80110026002c018810100422eb45db85d70cda2eca010cbb709ae070426d800506c605ac0b78ba7174a0154010802d049200fc4d284930946129404089b0805b0cf401681470c66263201fc98f120a26543fb863313122c0c3ed4031801602d426b84db008600c40e089a512ea2292018c9a50c72010a009c00b0062136c0d583e309ae004400282c51d0a106c36c88a3003a3a7c72d40118022008401882c5079200fa008c00b02060b140098b7f09b605c40b68011032a014c049809b1f0a0b140228049043a0a0a022c1db0c1a0112029c195058a2dfc05a808300fe005c59c801500a63e1430640539b060112008c07f058a00445bf80b509ae136c041817102d205b437083c91f0a017c15c82110092183402984ff012a045400b405f849e092405c4053879214fc30687bb0156153c282861f093e05f478140498642011600c80ef1839004e26b84db010601fc00282c501ae004408180d31bbe396c71d824f058a14fc7c280451aee0124282849f0ac2052c2088479002501267c2851f1926182400940458c1a00640818e3c805b263c1658976800b002c7878005058a00b4018820b0796150426f80bf0e0a08f2018c32f132500b60058007858a3bea002c00b000a0b1426f8031078e014c2a08007005900c61e38fa10bce3c3c0bd81fd056e0abc48b8b76805b1c140164007878e15040d38fa100a6179c787817b1f8e17442b08ddb0b1e2ddc57982b30151001626f8007000a00864b982cd132500162eb81a9078e3e840038f0f000a179c0668541034e014c03582c50492036401880211d960292018c1c100ea0b141b984db02d226940228493007a25f428a835b1141001e01883c71f420b1460380071b1a01ac02188a50336028a022cbad00f6026464f804700be3272018c1a91a2e150426f8ddd078e069c02985e71e1e03dc07e82c50382029c03a808302d6059c04781e1008a2e645cb8031079e0124230408f878e05ec11a808f047e0abc2b08fd9015305541ca40a79a2e06a42a084df1bba0f1c0d38053058a11542eb816915260296023801c80eb264c01380748147136c4d2407583722292028c07500a206e444c409f8142027c66e806100b22ef466d8171069e19aa04fc09f19b6028c5de844d001601741ae8cd88147027c66d80630143137c00540098012104204fc11f177a16e42208e3500e2336204bc23f1006023a046cbe100c634ba043c421003902162df8b588103065c3e540798a7e002a03ac1b300a1003e246800e80e712240074071886a003a036c433001d019e218800e80c710bc0074061885a003a02fc42b001d0176213800e80b310e4007401b84623b5a00ac0150035015e2c8805880ab01e4005403b80761a3a028c8db035a250a027c32311b5013628f800a805300a4007403b8a42002a018c415001d00a67cb8bc9085e))) (q (q (ReplayFast.packedGroup 4 0x376c010802d003300640b18c1c806f12e467d402184261fb43118048800f000c0288006802f000c750803700a2015400b8025009a01b405080870041005e7508025002e016e001807a802f022403b8017005e021c02cc04d00ab01e402f4021809e175c010404f809e00e401f404b80120112001c003009a01ca001c0a1000500f601e8000808f0234030805917b50026050802500122e8c01f404580e2018c02c8cb4807f00fc022403d8ae6317a019cc6100c2318a00fc05500c6016468d400b8016007c206400b803e396c0698f4d0015008e16f80eb05b900460198079078a004426584cf010a1a7a008c02500660f1403c801d02d200bc26380231eea05ac0b38159005600440c9859b0c8e2f3c1108e0f0db100460158321002200f40468cb900ce2eda021c08317c6018c6984033804a00cc00e8169005e131c02d804709f6140c021804b0216354c2cd8469001a05ac0358bff08ea1b6416f8075077a1ca2035c02b0c19016e00e802f009a016c206840b001a15842ae8978808f007401780431aa600340bd806b0221010e015816b005e00742638167064200cc0b4803d098e01f40214033803a00bc0238d1f032610442b083f9010200bc263817b072205e40198d65007a00445a3408180f23b0200ec16904ba007201fc059007d) (ReplayFast.packedGroup 3 0x440b384c704ba069411d823f003e0d1416d8043039e19a43068046800f01640038001014200bc004845b00610026003800101420172003c00501420972002c0070016028401c85d7001e00040048005045e05ca005c0070142012c000c16900010026050804f00123aa402240078006009c7508050800302840128f1d1d42000c0138001000e003c00d8051000b00940e080050079000601280a11e3a000c0e08027002e01bc0b8816d005e3a8402b80871c6e3a2c2638051064200cc005807f00ca01a401b80011bb61a441e2802d0046352c00c400b9e3a015c00181c1004e014426383210082002c04580370002)) (q (ReplayFast.packedGroup 2 0x2ddc0064001800a0094050802f000205ac001800704ba131c008823b008a08fc0048ce300b50026154820b1d25001e00280a1000205ac0178007001e00e401a8015005219a40094007800a028400e4003800e01bc00080a11eea0f14029800300b600fa001c003005e00140b580a1000e01bc1e280530002) (ReplayFast.packedGroup 0 0x158005014200bc0128003000e000401d800f1576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24833 : (runProg 6 (evenMask 217) (s24833,get4 s24833 0) p24833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h40 h56 h60 h64 h76 h80 h94 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4406 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z5537,Z979,Z979⟩,⟨Z1737,(R Z6943 u80 80),Z1737,Z1737⟩,Z2780⟩,⟨⟨(R u76 Z176 76),(R (R Z4695 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1142 u94 94),(R (R Z5721 u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1996,(R Z7402 u80 80),Z1996,Z1996⟩,Z3183⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z5194 u20 20),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1327,Z6014,Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z7634,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3533⟩,⟨⟨Z671,(R Z5345 u20 20),Z671,Z671⟩,⟨(R u29 Z1475 29),Z6550,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2526 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,(R (R Z5582 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1815,(R (R Z7081 u64 64) u80 80),Z1815,Z1815⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z258 8),(R Z5077 u20 20),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1175,(R Z5766 u103 103),Z1175,Z1175⟩,⟨Z2136,(R Z7439 u80 80),Z2136,Z2136⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z483 u12 12),Z5226,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1359 u94 94),Z6130,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2358 109),(R Z7731 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3596⟩,⟨⟨Z750,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z750,Z750⟩,⟨(R u29 Z1506 29),Z6745,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2575,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4538 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1042,Z1042⟩,⟨(R u108 Z1852 108),(R Z7162 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2989⟩,⟨⟨(R Z299 u72 72),(R (R Z5111 u56 56) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1199,(R (R Z5807 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u108 Z2217 108),(R (R Z7478 u64 64) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3352⟩,⟨⟨Z510,Z5263,Z510,Z510⟩,⟨Z1402,(R Z6315 u80 80),Z1402,Z1402⟩,(R u109 Z2412 109),Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5447,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z6797,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2614 113),Z4198⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,Z5675,Z1108,Z1108⟩,⟨(R u40 Z1936 40),(R Z7298 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u8 Z356 8),(R (R Z5153 u56 56) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1254,(R (R Z5858 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z7511 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3460⟩,⟨⟨Z564,(R (R Z5294 u56 56) u120 120),Z564,Z564⟩,⟨Z1441,Z6426,Z1441,Z1441⟩,(R u113 Z2508 113),Z3759⟩,⟨⟨Z923,Z5488,Z923,Z923⟩,⟨(R (R Z1653 u80 80) u94 94),Z6871,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u113 Z2714 113),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z5547 u56 56) u120 120),Z986,Z986⟩,⟨Z1756,Z6989,Z1756,Z1756⟩,(R Z2784 u120 120)⟩,⟨⟨(R u76 Z187 76),(R (R Z4714 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1147 u94 94),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u40 (R u8 Z2037 8) 40),(R (R Z7410 u64 64) u80 80),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1332,Z6030,Z1332,Z1332⟩,⟨(R u45 Z2330 45),(R Z7651 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3563⟩,⟨⟨Z695,(R Z5352 u20 20),Z695,Z695⟩,⟨(R u93 Z1489 93),Z6578,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4494,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5596,Z1030,Z1030⟩,⟨Z1821,Z7085,Z1821,Z1821⟩,(R Z2942 u125 125)⟩,⟨⟨Z267,Z5091,Z267,Z267⟩,⟨Z1180,(R (R Z5779 u56 56) u120 120),Z1180,Z1180⟩,⟨(R Z2159 u44 44),(R Z7444 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z491,(R (R Z5231 u56 56) u120 120),Z491,Z491⟩,⟨Z1370,Z6154,Z1370,Z1370⟩,⟨(R u109 Z2362 109),Z7739,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3616⟩,⟨⟨(R Z774 u80 80),(R Z5403 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),(R Z6779 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2579 49),(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4560 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5636,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1859 108),(R Z7172 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z310 8),Z5125,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1204 8),(R Z5823 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2223 108),(R Z7484 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3395⟩,⟨⟨(R Z533 u12 12),(R (R Z5273 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1408,(R Z6341 u80 80),Z1408,Z1408⟩,Z2435,Z3708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5457,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6829,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2626,Z4211⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4650,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1117,Z5688,Z1117,Z1117⟩,⟨Z1956,Z7309,Z1956,Z1956⟩,(R u60 Z3056 60)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z5165 u103 103),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u93 Z1287 93),Z5962,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2301 45),Z7525,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3489⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5305,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1447 76),Z6450,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨Z929,Z5494,Z929,Z929⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6886 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2734,(R Z4275 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z5560 u103 103),Z1018,Z1018⟩,⟨Z1762,Z7039,Z1762,Z1762⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨(R u65 Z221 65),Z5062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z5736,Z1158,Z1158⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z7424 u80 80),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u65 Z447 65),(R Z5214 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨(R u45 Z2334 45),(R Z7681 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5368 u20 20),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u93 Z1494 93),Z6674,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2551 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4526,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1034,(R (R Z5604 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1828,Z7092,Z1828,Z1828⟩,Z2953⟩,⟨⟨Z290,(R (R Z5098 u56 56) u120 120),Z290,Z290⟩,⟨Z1187,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1187,Z1187⟩,⟨(R u108 Z2178 108),(R Z7451 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3320⟩,⟨⟨(R u76 Z497 76),Z5241,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,Z6246,Z1382,Z1382⟩,⟨Z2382,Z7785,Z2382,Z2382⟩,Z3620⟩,⟨⟨Z781,(R (R (R Z5413 u20 20) u56 56) u120 120),Z781,Z781⟩,⟨(R u29 Z1556 29),(R Z6784 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49),Z4148⟩⟩,⟨⟨⟨Z88,Z4594,Z88,Z88⟩,⟨(R u93 Z1083 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z7200 u80 80),Z1871,Z1871⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z347 u72 72),Z5139,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1229,Z1229⟩,⟨Z2241,(R (R Z7488 u64 64) u80 80),Z2241,Z2241⟩,Z3427⟩,⟨⟨(R u76 Z542 76),Z5283,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1412,(R (R Z6346 u64 64) u80 80),Z1412,Z1412⟩,(R (R Z2485 u80 80) u104 104),Z3718⟩,⟨⟨Z883,Z5468,Z883,Z883⟩,⟨Z1627,Z6842,Z1627,Z1627⟩,(R (R Z2675 u120 120) u124 124),Z4226⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4658 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,(R (R Z5698 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1969,Z7334,Z1969,Z1969⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u8 Z364 8),Z5173,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨(R u45 Z2312 45),Z7559,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3498⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5322 u20 20),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1456 76),Z6470,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2517 113),Z3794⟩,⟨⟨Z936,Z5501,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6907,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2758 u56 56),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4454 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,(R (R Z5568 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1789,(R Z7071 u80 80),Z1789,Z1789⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z5069 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,Z5745,Z1170,Z1170⟩,⟨(R u109 Z2116 109),(R Z7432 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z465,(R (R Z5218 u56 56) u120 120),Z465,Z465⟩,⟨(R Z1354 u94 94),Z6114,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2338 45),Z7688,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3581⟩,⟨⟨Z745,(R (R (R Z5378 u20 20) u56 56) u120 120),Z745,Z745⟩,⟨(R u29 Z1502 29),Z6722,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2555 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4533,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5615,Z1038,Z1038⟩,⟨(R u40 Z1837 40),Z7115,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z294 u72 72),(R Z5107 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1195,(R (R Z5798 u56 56) u120 120),Z1195,Z1195⟩,⟨Z2209,(R Z7458 u80 80),Z2209,Z2209⟩,Z3333⟩,⟨⟨(R u76 Z501 76),Z5253,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1391,(R Z6303 u80 80),Z1391,Z1391⟩,⟨(R u45 Z2393 45),Z7844,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3639⟩,⟨⟨(R u8 Z791 8),Z5436,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1580 93),(R Z6791 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2604 113),Z4170⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4627 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1101,(R (R Z5659 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R Z7237 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3025 u63 63)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5143,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5845,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7502,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3454⟩,⟨⟨(R u76 Z546 76),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u60 Z1420 60),Z6382,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2497 49),Z3735⟩,⟨⟨Z908,(R Z5481 u103 103),Z908,Z908⟩,⟨(R Z1631 u64 64),Z6850,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R (R Z2680 u120 120) u124 124),Z4235⟩⟩,⟨⟨⟨Z139,(R (R Z4679 u56 56) u120 120),Z139,Z139⟩,⟨Z1133,(R (R Z5713 u56 56) u120 120),Z1133,Z1133⟩,⟨(R Z1974 u104 104),(R Z7398 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3158⟩,⟨⟨(R u40 (R u8 Z368 8) 40),(R (R Z5179 u56 56) u120 120),(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨Z1317,Z5990,Z1317,Z1317⟩,⟨(R u109 Z2317 109),Z7575,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5335 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z6486,(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2522,Z3813⟩,⟨⟨(R Z960 u20 20),Z5522,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6935 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2770,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R (R Z5538 u56 56) u120 120),Z980,Z980⟩,⟨Z1749,(R Z6944 u80 80),Z1749,Z1749⟩,(R Z2781 u120 120)⟩,⟨⟨(R u76 Z181 76),(R (R Z4696 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1143 u94 94),Z5723,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u40 Z2031 40),(R Z7405 u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3195⟩,⟨⟨(R u40 (R u8 Z373 8) 40),(R Z5196 u20 20),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨Z1328,Z6018,Z1328,Z1328⟩,⟨(R u109 Z2326 109),Z7639,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩,⟨⟨Z682,(R Z5347 u20 20),Z682,Z682⟩,⟨(R u29 Z1476 29),Z6554,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2528 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z5592,Z1027,Z1027⟩,⟨(R Z1817 u103 103),Z7082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z261 8),(R Z5083 u20 20),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1177,(R (R Z5770 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2155,(R Z7441 u80 80),Z2155,Z2155⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z486 76),(R Z5227 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1360,Z6134,Z1360,Z1360⟩,⟨(R u109 Z2359 109),(R Z7732 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3613⟩,⟨⟨(R Z771 u80 80),(R Z5398 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),(R Z6747 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2576 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4539 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5632,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1853 108),Z7164,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2990⟩,⟨⟨Z300,Z5116,Z300,Z300⟩,⟨Z1200,Z5809,Z1200,Z1200⟩,⟨(R u108 Z2218 108),(R Z7480 u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3357⟩,⟨⟨Z512,(R (R Z5264 u56 56) u120 120),Z512,Z512⟩,⟨Z1404,(R Z6326 u80 80),Z1404,Z1404⟩,(R u127 (R u109 Z2420 109) 127),Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z6819,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2615 113),Z4202⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,(R (R Z5676 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u40 Z1937 40),(R Z7301 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z5158,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u29 Z1255 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),Z7512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨(R u76 Z593 76),Z5296,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1442 76),Z6430,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2509 113),Z3760⟩,⟨⟨Z924,Z5489,Z924,Z924⟩,⟨(R Z1654 u94 94),Z6872,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u113 Z2719 113),(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4439 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,Z5552,Z988,Z988⟩,⟨Z1759,Z7028,Z1759,Z1759⟩,Z2785⟩,⟨⟨(R Z190 u72 72),(R (R Z4715 u56 56) u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,(R Z5730 u103 103),Z1148,Z1148⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z7421 u80 80),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R u65 Z434 65),Z5210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R Z6042 u80 80),Z1335,Z1335⟩,⟨(R u45 Z2331 45),Z7657,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨Z715,(R Z5358 u20 20),Z715,Z715⟩,⟨(R u93 Z1490 93),Z6582,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4498 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R Z5600 u103 103),Z1031,Z1031⟩,⟨Z1822,Z7086,Z1822,Z1822⟩,Z2946⟩,⟨⟨Z281,(R Z5094 u103 103),Z281,Z281⟩,⟨Z1181,(R (R Z5784 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u108 Z2173 108),(R Z7447 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3317⟩,⟨⟨Z492,Z5233,Z492,Z492⟩,⟨Z1374,Z6159,Z1374,Z1374⟩,⟨(R u109 Z2363 109),(R Z7740 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3617⟩,⟨⟨Z776,(R (R (R Z5404 u20 20) u56 56) u120 120),Z776,Z776⟩,⟨Z1553,(R Z6781 u80 80),Z1553,Z1553⟩,(R u49 Z2587 49),Z4138⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4575 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R Z7188 u80 80),Z1860,Z1860⟩,(R Z2995 u124 124)⟩,⟨⟨Z320,Z5127,Z320,Z320⟩,⟨(R u8 Z1209 8),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2224 108),(R (R Z7485 u64 64) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3417⟩,⟨⟨(R Z536 u12 12),Z5278,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1409,(R Z6342 u80 80),Z1409,Z1409⟩,(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6830,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2628,Z4212⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1118,(R (R Z5689 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1957,Z7310,Z1957,Z1957⟩,(R u60 Z3061 60)⟩,⟨⟨(R u8 Z361 8),(R Z5167 u103 103),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u93 Z1292 93),Z5966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2302 45),Z7533,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3493⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5308 u56 56) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1450,Z6451,Z1450,Z1450⟩,(R u113 Z2513 113),Z3765⟩,⟨⟨Z932,(R (R Z5495 u56 56) u120 120),Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6887,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2754,(R Z4278 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4447,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R Z5561 u103 103),Z1019,Z1019⟩,⟨Z1763,Z7054,Z1763,Z1763⟩,(R Z2810 u56 56)⟩,⟨⟨(R u65 Z226 65),(R Z5065 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,Z5738,Z1161,Z1161⟩,⟨(R u45 Z2084 45),(R Z7425 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u65 Z452 65),Z5215,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,Z6102,Z1348,Z1348⟩,⟨(R u45 Z2335 45),Z7685,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3575⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R (R Z5369 u20 20) u56 56) u120 120),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u93 Z1496 93),(R Z6716 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2552 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z5606,Z1035,Z1035⟩,⟨(R u40 Z1830 40),(R Z7094 u64 64),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u60 Z2958 60)⟩,⟨⟨Z291,Z5100,Z291,Z291⟩,⟨Z1190,(R Z5794 u103 103),Z1190,Z1190⟩,⟨Z2182,(R (R Z7452 u64 64) u80 80),Z2182,Z2182⟩,Z3323⟩,⟨⟨(R u76 Z498 76),Z5242,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,(R Z6294 u80 80),Z1383,Z1383⟩,⟨(R u45 Z2383 45),(R Z7786 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨(R u8 Z785 8),Z5426,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1564 29),(R Z6787 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2591 49),(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4603,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,Z5653,Z1091,Z1091⟩,⟨(R u45 Z1873 45),Z7205,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2999⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5140 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1232,Z5838,Z1232,Z1232⟩,⟨(R u108 Z2269 108),Z7491,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3430⟩,⟨⟨(R u76 Z543 76),(R Z5285 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1413,(R (R Z6347 u64 64) u80 80),Z1413,Z1413⟩,(R u49 Z2490 49),Z3719⟩,⟨⟨(R Z905 u20 20),(R (R Z5469 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1628 u64 64),Z6845,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R Z2676 u120 120) u124 124),Z4227⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4659 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,Z5700,Z1124,Z1124⟩,⟨Z1970,Z7340,Z1970,Z1970⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u8 Z365 8),(R (R Z5174 u56 56) u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1309,Z5978,Z1309,Z1309⟩,⟨(R u109 Z2313 109),(R Z7565 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1461 u124 124),Z6474,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2518 113),Z3799⟩,⟨⟨Z956,(R (R Z5504 u56 56) u120 120),Z956,Z956⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6932 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2760 u56 56),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4455 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5573 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1812 u103 103),(R Z7073 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2893⟩,⟨⟨Z244,Z5071,Z244,Z244⟩,⟨Z1171,(R (R Z5748 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u109 Z2121 109),(R (R Z7433 u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z476,Z5220,Z476,Z476⟩,⟨(R Z1355 u94 94),Z6118,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2339 45),Z7699,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3589⟩,⟨⟨Z746,(R Z5385 u20 20),Z746,Z746⟩,⟨(R u29 Z1503 29),Z6728,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2556 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z5620,Z1039,Z1039⟩,⟨(R u108 Z1846 108),(R Z7117 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2965⟩,⟨⟨(R Z295 u72 72),Z5108,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1196,Z5800,Z1196,Z1196⟩,⟨(R Z2210 u44 44),(R Z7459 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3337⟩,⟨⟨Z502,(R (R Z5254 u56 56) u120 120),Z502,Z502⟩,⟨Z1394,(R Z6306 u80 80),Z1394,Z1394⟩,⟨(R u45 Z2395 45),Z7846,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩,⟨⟨(R u8 Z792 8),Z5438,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1581 93),(R (R Z6792 u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2605 113),Z4172⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4630 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,Z5661,Z1102,Z1102⟩,⟨(R Z1920 u103 103),Z7285,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z352 u103 103),(R (R Z5144 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5848 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7503,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3455⟩,⟨⟨(R u76 Z547 76),(R Z5290 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u60 Z1426 60),Z6386,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2505 49),Z3737⟩,⟨⟨Z920,(R Z5483 u103 103),Z920,Z920⟩,⟨(R Z1632 u64 64),Z6853,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u49 Z2682 49),Z4236⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨Z1134,(R Z5717 u103 103),Z1134,Z1134⟩,⟨(R Z1976 u104 104),(R Z7399 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z5183 u56 56) u120 120),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1321,Z5994,Z1321,Z1321⟩,⟨(R u109 Z2319 109),(R Z7577 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z6522,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2523 49),Z3817⟩,⟨⟨Z967,Z5525,Z967,Z967⟩,⟨Z1733,(R Z6936 u80 80),Z1733,Z1733⟩,Z2777,(R Z4390 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4426,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,Z5540,Z983,Z983⟩,⟨Z1750,(R (R Z6945 u64 64) u80 80),Z1750,Z1750⟩,(R Z2782 u120 120)⟩,⟨⟨(R u76 Z182 76),Z4702,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1145 u94 94),(R Z5725 u103 103),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u40 Z2032 40),(R Z7408 u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z3196⟩,⟨⟨(R u8 Z374 8),(R Z5197 u20 20),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1329,Z6022,Z1329,Z1329⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7642 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3538⟩,⟨⟨Z692,(R (R (R Z5348 u20 20) u56 56) u120 120),Z692,Z692⟩,⟨(R u29 Z1477 29),(R Z6565 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2529 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4487,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,Z5593,Z1028,Z1028⟩,⟨Z1818,Z7083,Z1818,Z1818⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z262 8),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1178,Z5772,Z1178,Z1178⟩,⟨Z2156,(R Z7442 u80 80),Z2156,Z2156⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z488 76),Z5229,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1368,Z6146,Z1368,Z1368⟩,⟨(R u109 Z2360 109),Z7735,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3614⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),(R Z6749 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2577 49),Z4122⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),Z5633,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,Z7165,Z1854,Z1854⟩,Z2991⟩,⟨⟨(R u8 Z308 8),Z5122,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1201,(R (R Z5812 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2219 108),(R Z7481 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3359⟩,⟨⟨Z528,Z5266,Z528,Z528⟩,⟨Z1406,(R Z6330 u80 80),Z1406,Z1406⟩,(R u109 Z2421 109),Z3649⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5450 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6820,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2616 113),Z4203⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z5682 u103 103),Z1114,Z1114⟩,⟨(R u40 Z1940 40),(R Z7305 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u8 Z358 8),Z5160,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u93 Z1281 93),Z5954,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2298 45),Z7513,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨(R u76 Z594 76),(R (R Z5299 u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1444,Z6434,Z1444,Z1444⟩,(R u113 Z2510 113),Z3762⟩,⟨⟨Z926,(R (R Z5490 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6873 u64 64),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u113 Z2720 113),(R Z4258 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z5554,Z1016,Z1016⟩,⟨Z1760,Z7029,Z1760,Z1760⟩,(R Z2786 u120 120)⟩,⟨⟨(R u1 Z195 1),Z5058,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,Z5733,Z1154,Z1154⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R Z7422 u64 64) u80 80),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u65 Z440 65),Z5211,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z6054,Z1342,Z1342⟩,⟨(R u45 Z2332 45),Z7679,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z5361 u20 20),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u93 Z1491 93),Z6586,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4499 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5601,Z1032,Z1032⟩,⟨(R u40 Z1824 40),Z7089,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u60 Z2950 60)⟩,⟨⟨Z282,Z5095,Z282,Z282⟩,⟨Z1184,(R Z5789 u103 103),Z1184,Z1184⟩,⟨(R u108 Z2176 108),(R Z7448 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3318⟩,⟨⟨Z495,Z5236,Z495,Z495⟩,⟨Z1377,Z6186,Z1377,Z1377⟩,⟨(R u109 Z2364 109),Z7761,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3618⟩,⟨⟨(R u8 Z779 8),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1554 29),(R Z6782 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),Z4142⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4576 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1864 108),(R Z7190 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2996 u124 124)⟩,⟨⟨Z340,Z5133,Z340,Z340⟩,⟨(R u8 Z1215 8),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2225 108),(R Z7486 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3418⟩,⟨⟨(R u76 Z539 76),Z5280,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1410,(R Z6343 u80 80),Z1410,Z1410⟩,(R u108 Z2467 108),Z3715⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z6833,Z1606,Z1606⟩,(R (R Z2651 u20 20) u56 56),(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1119,Z5691,Z1119,Z1119⟩,⟨Z1960,Z7311,Z1960,Z1960⟩,(R u60 Z3067 60)⟩,⟨⟨(R u40 (R u8 Z362 8) 40),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u93 Z1293 93),(R Z5970 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2304 45),Z7536,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3495⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5315 u20 20),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u76 Z1451 76),Z6454,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2514 113),Z3767⟩,⟨⟨Z933,Z5497,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6889,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2755 u56 56),(R Z4296 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4450,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1020,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1020,Z1020⟩,⟨Z1770,(R Z7068 u80 80),Z1770,Z1770⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z227 65),Z5066,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5739 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R Z7429 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3255 127)⟩,⟨⟨Z455,Z5216,Z455,Z455⟩,⟨Z1349,(R Z6110 u80 80),Z1349,Z1349⟩,⟨(R u45 Z2336 45),(R Z7686 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3578⟩,⟨⟨(R Z722 u94 94),(R Z5371 u20 20),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z6719,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R u113 Z2553 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,Z5610,Z1036,Z1036⟩,⟨(R u40 Z1831 40),(R Z7106 u64 64),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u60 Z2959 60)⟩,⟨⟨Z292,Z5103,Z292,Z292⟩,⟨Z1192,Z5796,Z1192,Z1192⟩,⟨Z2187,(R Z7455 u80 80),Z2187,Z2187⟩,Z3326⟩,⟨⟨(R u76 Z499 76),(R (R Z5243 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1388,(R Z6301 u80 80),Z1388,Z1388⟩,⟨(R u45 Z2384 45),Z7789,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3633⟩,⟨⟨(R u8 Z786 8),(R (R Z5427 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u29 Z1565 29),(R Z6788 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2602 113),Z4162⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4604,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z5655 u103 103),Z1095,Z1095⟩,⟨(R u45 Z1886 45),Z7206,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u60 Z3008 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5141,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1238,(R (R Z5839 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7492,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3451⟩,⟨⟨(R u76 Z544 76),(R Z5286 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1414,Z6354,Z1414,Z1414⟩,(R u49 Z2491 49),Z3722⟩,⟨⟨(R Z906 u20 20),Z5476,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1629 u64 64),Z6846,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2678 u124 124),Z4231⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1125,(R (R Z5703 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z1971 u104 104),(R Z7342 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z5176,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1310,Z5982,Z1310,Z1310⟩,⟨(R u109 Z2314 109),Z7567,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3503⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5332 u20 20) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z6478,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2519 113),Z3810⟩,⟨⟨(R Z957 u20 20),Z5516,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6933 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2768,(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,(R (R Z5577 u56 56) u120 120),Z1024,Z1024⟩,⟨(R Z1813 u103 103),(R Z7079 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,(R Z5073 u20 20),Z247,Z247⟩,⟨Z1172,(R Z5761 u103 103),Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z7434 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z478,Z5223,Z478,Z478⟩,⟨(R Z1356 u94 94),Z6122,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2356 109),Z7724,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3591⟩,⟨⟨Z747,(R (R (R Z5386 u20 20) u56 56) u120 120),Z747,Z747⟩,⟨(R u29 Z1504 29),(R Z6733 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2557 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4535,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,(R (R Z5621 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1847,(R Z7127 u64 64),Z1847,Z1847⟩,Z2978⟩,⟨⟨(R Z296 u72 72),Z5109,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1197,Z5802,Z1197,Z1197⟩,⟨(R Z2211 u44 44),(R (R Z7460 u64 64) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3339⟩,⟨⟨Z503,(R Z5260 u103 103),Z503,Z503⟩,⟨Z1396,(R Z6307 u80 80),Z1396,Z1396⟩,⟨(R u45 Z2397 45),(R Z7847 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3642⟩,⟨⟨Z793,(R (R Z5439 u56 56) u120 120),Z793,Z793⟩,⟨(R u93 Z1582 93),Z6794,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2612 113),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4631 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1106,(R Z5664 u103 103),Z1106,Z1106⟩,⟨Z1924,(R Z7293 u80 80),Z1924,Z1924⟩,(R u127 Z3038 127)⟩,⟨⟨(R u8 Z354 8),Z5146,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5853 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7506,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3456⟩,⟨⟨(R u76 Z548 76),Z5292,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z6402,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u113 Z2506 113),Z3756⟩,⟨⟨Z921,(R (R (R Z5484 u56 56) u103 103) u120 120),Z921,Z921⟩,⟨Z1641,Z6854,Z1641,Z1641⟩,(R u113 Z2708 113),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4693 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1137,Z5718,Z1137,Z1137⟩,⟨(R u40 Z1983 40),(R Z7400 u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u8 Z370 8),Z5185,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1322,Z6006,Z1322,Z1322⟩,⟨(R u109 Z2321 109),Z7625,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5340 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z6534,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2524 49),Z3818⟩,⟨⟨Z969,Z5527,Z969,Z969⟩,⟨Z1735,(R Z6937 u80 80),Z1735,Z1735⟩,Z2778,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z5543 u103 103),Z985,Z985⟩,⟨Z1751,(R Z6981 u64 64),Z1751,Z1751⟩,(R Z2783 u120 120)⟩,⟨⟨Z183,Z4703,Z183,Z183⟩,⟨(R Z1146 u94 94),(R Z5727 u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u40 (R u8 Z2034 8) 40),(R Z7409 u80 80),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,Z3198⟩,⟨⟨(R u1 Z408 1),(R Z5203 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z6026 u64 64),Z1330,Z1330⟩,⟨Z2329,Z7649,Z2329,Z2329⟩,Z3540⟩,⟨⟨Z694,(R Z5350 u20 20),Z694,Z694⟩,⟨(R u29 Z1483 29),(R Z6567 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2530 49),Z3857⟩⟩,⟨⟨⟨Z35,Z4491,Z35,Z35⟩,⟨Z1029,(R (R Z5594 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u40 Z1819 40),Z7084,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z263 8),Z5090,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1179,(R (R Z5775 u56 56) u120 120),Z1179,Z1179⟩,⟨(R Z2157 u44 44),(R (R Z7443 u64 64) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3306⟩,⟨⟨(R u76 Z489 76),Z5230,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1369,Z6150,Z1369,Z1369⟩,⟨(R u109 Z2361 109),Z7738,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3615⟩,⟨⟨(R Z773 u80 80),(R Z5401 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),(R Z6764 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2578 49),Z4124⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4558 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1858 108),(R Z7171 u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u8 Z309 8),(R (R Z5123 u56 56) u120 120),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1203,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1203,Z1203⟩,⟨(R u108 Z2220 108),(R (R Z7482 u64 64) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3366⟩,⟨⟨Z531,(R Z5269 u103 103),Z531,Z531⟩,⟨Z1407,(R Z6338 u80 80),Z1407,Z1407⟩,(R u127 (R u109 Z2424 109) 127),Z3651⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R Z6828 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2617 113),Z4210⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4643 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1116,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1116,Z1116⟩,⟨Z1943,Z7307,Z1943,Z1943⟩,(R u60 Z3054 60)⟩,⟨⟨(R u8 Z359 8),(R (R Z5161 u56 56) u120 120),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1286 93),Z5958,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2300 45),Z7516,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3488⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5303 u56 56) u120 120),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u76 Z1445 76),Z6449,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨Z927,Z5492,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u94 94),Z6876,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R Z2731 u125 125),(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,(R (R Z5555 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1761,(R Z7035 u64 64),Z1761,Z1761⟩,Z2787⟩,⟨⟨Z218,Z5059,Z218,Z218⟩,⟨Z1155,(R (R Z5734 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u40 (R u8 Z2045 8) 40),(R Z7423 u80 80),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u65 Z446 65),Z5213,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z6055,Z1343,Z1343⟩,⟨(R u45 Z2333 45),Z7680,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3570⟩,⟨⟨(R Z719 u80 80),(R Z5366 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6599 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2550 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4514,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1033,Z5603,Z1033,Z1033⟩,⟨(R u40 Z1825 40),Z7091,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2952⟩,⟨⟨Z283,Z5097,Z283,Z283⟩,⟨Z1186,(R Z5791 u103 103),Z1186,Z1186⟩,⟨(R u108 Z2177 108),(R Z7450 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3319⟩,⟨⟨(R u76 Z496 76),(R Z5239 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1380,Z6194,Z1380,Z1380⟩,⟨(R u109 Z2365 109),Z7784,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3619⟩,⟨⟨Z780,(R Z5410 u20 20),Z780,Z780⟩,⟨(R u29 Z1555 29),(R Z6783 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),Z4146⟩⟩,⟨⟨⟨Z87,(R Z4591 u103 103),Z87,Z87⟩,⟨(R u93 Z1082 93),Z5645,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),(R Z7199 u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2997⟩,⟨⟨Z343,(R (R Z5134 u56 56) u120 120),Z343,Z343⟩,⟨Z1228,(R Z5830 u103 103),Z1228,Z1228⟩,⟨Z2235,(R (R Z7487 u64 64) u80 80),Z2235,Z2235⟩,Z3422⟩,⟨⟨(R u76 Z541 76),(R (R Z5281 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1411,(R (R Z6345 u64 64) u80 80),Z1411,Z1411⟩,(R u108 Z2473 108),Z3716⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1623,Z6839,Z1623,Z1623⟩,Z2670,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4655,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,(R (R Z5694 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1968,Z7314,Z1968,Z1968⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5170 u103 103),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1304,(R Z5971 u80 80),Z1304,Z1304⟩,⟨(R u45 Z2307 45),Z7554,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3496⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5316 u20 20),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u76 Z1453 76),Z6458,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u113 Z2515 113),Z3793⟩,⟨⟨Z934,(R (R Z5499 u56 56) u120 120),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6902 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2756 u56 56),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4451,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z5567,Z1021,Z1021⟩,⟨Z1788,(R Z7070 u80 80),Z1788,Z1788⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z232 65),Z5068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1169,(R (R Z5743 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u109 Z2115 109),(R Z7431 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z459,Z5217,Z459,Z459⟩,⟨Z1353,(R Z6111 u80 80),Z1353,Z1353⟩,⟨(R u45 Z2337 45),(R Z7687 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3579⟩,⟨⟨Z729,(R (R Z5374 u20 20) u103 103),Z729,Z729⟩,⟨(R u29 Z1501 29),Z6720,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2554 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,(R (R Z5613 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1834,Z7113,Z1834,Z1834⟩,(R u60 Z2961 60)⟩,⟨⟨Z293,Z5104,Z293,Z293⟩,⟨Z1193,Z5797,Z1193,Z1193⟩,⟨Z2189,(R Z7456 u80 80),Z2189,Z2189⟩,Z3328⟩,⟨⟨(R u76 Z500 76),Z5248,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1390,(R Z6302 u80 80),Z1390,Z1390⟩,⟨(R u45 Z2386 45),Z7835,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3635⟩,⟨⟨Z787,(R Z5435 u103 103),Z787,Z787⟩,⟨(R u29 Z1567 29),(R Z6790 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113),Z4166⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4606 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,Z5658,Z1096,Z1096⟩,⟨(R u109 Z1905 109),Z7209,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5142,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R (R Z5843 u56 56) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7501,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3452⟩,⟨⟨(R u76 Z545 76),(R Z5287 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u60 Z1417 60),Z6362,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2494 49),Z3733⟩,⟨⟨(R Z907 u20 20),(R (R Z5477 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1630 u64 64),(R Z6847 u64 64),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z2679 u120 120) u124 124),Z4234⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,Z5712,Z1127,Z1127⟩,⟨(R Z1973 u104 104),Z7390,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u8 Z367 8),Z5178,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1315,Z5986,Z1315,Z1315⟩,⟨(R u109 Z2315 109),Z7569,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5333 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z6482,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2521 113),Z3811⟩,⟨⟨(R Z959 u20 20),(R (R Z5517 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6934 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2769,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5579,Z1025,Z1025⟩,⟨(R Z1814 u103 103),(R Z7080 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z249 8),(R Z5076 u20 20),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1173,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1173,Z1173⟩,⟨Z2133,(R Z7435 u80 80),Z2133,Z2133⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z480 u12 12),Z5224,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1358 u94 94),Z6126,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2357 109),Z7725,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3594⟩,⟨⟨Z748,(R (R Z5392 u20 20) u103 103),Z748,Z748⟩,⟨(R u29 Z1505 29),Z6734,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2558 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z5627 u103 103),Z1041,Z1041⟩,⟨Z1848,(R Z7136 u64 64),Z1848,Z1848⟩,Z2979⟩,⟨⟨(R Z297 u72 72),Z5110,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1198,(R (R Z5803 u56 56) u120 120),Z1198,Z1198⟩,⟨(R Z2212 u44 44),(R Z7477 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351⟩,⟨⟨Z504,Z5261,Z504,Z504⟩,⟨Z1401,(R Z6314 u80 80),Z1401,Z1401⟩,(R u127 (R u109 Z2411 109) 127),Z3644⟩,⟨⟨(R u8 Z797 8),Z5441,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6796,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2613 113),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4632 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R (R Z5668 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1934,(R Z7295 u80 80),Z1934,Z1934⟩,(R u127 Z3042 127)⟩,⟨⟨(R u8 Z355 8),Z5152,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5855,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7510,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3458⟩,⟨⟨Z557,Z5293,Z557,Z557⟩,⟨Z1440,Z6410,Z1440,Z1440⟩,(R u113 Z2507 113),Z3758⟩,⟨⟨Z922,(R Z5486 u103 103),Z922,Z922⟩,⟨Z1650,(R Z6855 u64 64),Z1650,Z1650⟩,(R u113 Z2713 113),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4694 u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1140,Z5720,Z1140,Z1140⟩,⟨(R u40 Z1984 40),(R Z7401 u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u40 (R u8 Z371 8) 40),(R (R Z5188 u56 56) u120 120),(R u40 (R u8 Z371 8) 40),(R u40 (R u8 Z371 8) 40)⟩,⟨Z1323,Z6010,Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z7633,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5341 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z6546,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2525 49),Z3821⟩,⟨⟨Z970,(R (R Z5528 u56 56) u120 120),Z970,Z970⟩,⟨Z1736,(R Z6941 u80 80),Z1736,Z1736⟩,Z2779,Z4404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24833 ok24833)
