import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s20258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7895963151853741735960) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 114359612391446) (lf 7046766629) (lf 7046766629)) (node (lf 1843415) (lf 15972810856) (lf 1843415) (lf 1843415)) (lf 3457357)) (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512784544503578662) (lf 114362498113606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 139653010940118) (lf 819744752043212816)) (node (node (lf 2214731785) (lf 8264961095818015064110) (lf 2214731785) (lf 2214731785)) (node (lf 4362592311) (lf 8707745983091911983112) (lf 4362592311) (lf 4362592311)) (lf 8389501005) (lf 13691543628)) (node (node (lf 1253525) (lf 137997836943368) (lf 1253525) (lf 1253525)) (node (lf 13758980235) (lf 130851950936086) (lf 13758980235) (lf 13758980235)) (lf 3195139) (lf 963886879429279828))) (node (node (node (lf 7158066364012550996100) (lf 9298113859841822457880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 108856349032475) (lf 15906152589) (lf 15906152589)) (lf 778323) (lf 3473755)) (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953493657) (lf 130855843618926) (lf 12953493657) (lf 12953493657)) (lf 1876131) (lf 864780748853870616)) (node (node (lf 7748434236364146507923) (lf 7527136373262611120182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 882782497342226444) (lf 581699) (lf 581699)) (lf 139654017663206) (lf 17046683715)) (node (node (lf 990878240020267148) (lf 891797947766325260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912724033677) (lf 129756331606048) (lf 114912724033677) (lf 114912724033677)) (lf 3178765) (lf 6420169578360718196752))) (node (node (node (lf 11074117765) (lf 6420223628153316507676) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 16845668388) (lf 855780147877691534) (lf 855780147877691534)) (lf 9224371956932425629850) (lf 3285391)) (node (node (lf 9731940491) (lf 112163071557696) (lf 9731940491) (lf 9731940491)) (node (lf 1564861) (lf 1071986464089030764) (lf 1564861) (lf 1564861)) (lf 7315693637) (lf 878297595318222876)) (node (node (lf 99516339626117) (lf 8265105220901695832128) (lf 99516339626117) (lf 99516339626117)) (node (lf 5839069255) (lf 6124994653782087483412) (lf 5839069255) (lf 5839069255)) (lf 69826975260759) (lf 900818892459933748)) (node (node (lf 1351843) (lf 891797947900542990) (lf 1351843) (lf 1351843)) (node (lf 123709085556881) (lf 8707755006783841157158) (lf 123709085556881) (lf 123709085556881)) (lf 3162407) (lf 6420223621556246741008))) (node (node (node (lf 9597689991) (lf 7822338307344378200092) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 16845684774) (lf 12282388627) (lf 12282388627)) (lf 14832804045) (lf 3359103)) (node (node (lf 783705509597364358) (lf 123159530176596) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362575901) (lf 8707529810309797806088) (lf 4362575901) (lf 4362575901)) (lf 6912794663) (lf 11677491246)) (node (node (lf 7896026202252887867526) (lf 130852286586990) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729259970569) (lf 8707754996888236507156) (lf 57729259970569) (lf 57729259970569)) (lf 139105000063196) (lf 963875884313002048)) (node (node (lf 88859811120685952352403462) (lf 1130511268542185492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916741) (lf 130855037943876) (lf 14295916741) (lf 14295916741)) (lf 3506497) (lf 7822122132363240767512)))) (node (node (node (node (lf 1204357) (lf 8264952076524132401176) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 1062934734277804054) (lf 92919941079177) (lf 92919941079177)) (lf 1761433) (lf 3457359)) (node (node (lf 79791760605869320014209028) (lf 98967723868206) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12282290327) (lf 1062958374113345606) (lf 12282290327) (lf 12282290327)) (lf 1585320401457348640) (lf 954870333050617872)) (node (node (lf 114908697043081) (lf 9298167915131978907694) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341871) (lf 108860778528776) (lf 8523341871) (lf 8523341871)) (lf 16980484325) (lf 14227767363)) (node (node (lf 1286299) (lf 1130534357481406472) (lf 1286299) (lf 1286299)) (node (lf 59928551661581) (lf 11006148640) (lf 59928551661581) (lf 59928551661581)) (lf 3318163) (lf 1135023665269669972))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (node (lf 129753781928076) (lf 16845176864) (lf 129753781928076) (lf 129753781928076)) (lf 1827037) (lf 3408225)) (node (node (lf 1006739467) (lf 123157382692916) (lf 1006739467) (lf 1006739467)) (node (lf 1482905) (lf 16846028918) (lf 1482905) (lf 1482905)) (lf 1892515) (lf 918823944382414872)) (node (node (lf 46731190509587) (lf 8265060179407863906358) (lf 46731190509587) (lf 46731190509587)) (node (lf 1630403) (lf 9396092940) (lf 1630403) (lf 1630403)) (lf 139654017630382) (lf 918826693899681832)) (node (node (lf 18143888220177) (lf 137998105378828) (lf 18143888220177) (lf 18143888220177)) (node (lf 8117504253868195217548) (lf 852000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3162391) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 8264952078723155656732) (lf 13221798021) (lf 13221798021)) (node (lf 4362461225) (lf 1130512369261789222) (lf 4362461225) (lf 4362461225)) (lf 8389402717) (lf 3309941)) (node (node (lf 10537279629) (lf 138551351017536) (lf 10537279629) (lf 10537279629)) (node (lf 2056381) (lf 16846258284) (lf 2056381) (lf 2056381)) (lf 15906676933) (lf 900827138327379996)) (node (node (lf 7822122132367603810436) (lf 8265096220299510841420) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6912794631) (lf 747678904554356756) (lf 6912794631) (lf 6912794631)) (lf 1040507) (lf 963869287243235380)) (node (node (lf 1351717) (lf 85221681463310) (lf 1351717) (lf 1351717)) (node (lf 123159329702032) (lf 11140923430) (lf 123159329702032) (lf 123159329702032)) (lf 3309863) (lf 7527136352371890192400))) (node (node (node (lf 10134610055) (lf 8265096193911231774748) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 138002669535300) (lf 64324987297813) (lf 64324987297813)) (lf 14832738461) (lf 3473791)) (node (node (lf 95667176464518) (lf 138552827412566) (lf 95667176464518) (lf 95667176464518)) (node (lf 8389107741) (lf 8707538817509052563464) (lf 8389107741) (lf 8389107741)) (lf 130857387475110) (lf 12080144436)) (node (node (lf 18143619768341) (lf 698139315229851656) (lf 18143619768341) (lf 18143619768341)) (node (lf 13490512069) (lf 9932963860) (lf 13490512069) (lf 13490512069)) (lf 1139548160517701820) (lf 954873083104755784)) (node (node (lf 127005875364007) (lf 137998642249748) (lf 127005875364007) (lf 127005875364007)) (node (lf 65426781003847) (lf 13960265798) (lf 65426781003847) (lf 65426781003847)) (lf 3195205) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 7527136356769936703512) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 10403102742) (lf 1400875) (lf 1400875)) (lf 1745049) (lf 3473749)) (node (node (lf 92919001325703) (lf 112161863598126) (lf 92919001325703) (lf 92919001325703)) (node (lf 12282405017) (lf 138001997791302) (lf 12282405017) (lf 12282405017)) (lf 15101321425) (lf 734172511369134104)) (node (node (lf 114358941221000) (lf 7896071253637961613364) (lf 114358941221000) (lf 114358941221000)) (node (lf 12819292335) (lf 114358337060872) (lf 12819292335) (lf 12819292335)) (lf 909415) (lf 14362894422)) (node (node (lf 18143888187405) (lf 16845438984) (lf 18143888187405) (lf 18143888187405)) (node (lf 12249124504285601153036) (lf 891820483057057824) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3482023) (lf 83572547584016))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 2056224) (lf 1433647) (lf 1433647)) (lf 1827027) (lf 3514795)) (node (node (lf 13624500363) (lf 109963377180726) (lf 13624500363) (lf 13624500363)) (node (lf 1384601) (lf 138004547862632) (lf 1384601) (lf 1384601)) (lf 1990851) (lf 1134996726496591896)) (node (node (lf 29139004465157) (lf 9298167919530025418806) (lf 29139004465157) (lf 29139004465157)) (node (lf 97926681079912863791333380) (lf 9529720846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 909417) (lf 1144021519011135528)) (node (node (lf 53328528777233) (lf 16845471756) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707854109071898083468) (lf 966688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3391773) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 7822239228152575868956) (lf 2617319431) (lf 2617319431)) (node (lf 385041) (lf 137999850209318) (lf 385041) (lf 385041)) (lf 6241820701) (lf 3219847)) (node (node (lf 13758603405) (lf 123158724870216) (lf 13758603405) (lf 13758603405)) (node (lf 2056383) (lf 16846274670) (lf 2056383) (lf 2056383)) (lf 7449944167) (lf 954870333855924252)) (node (node (lf 7822230220957885309060) (lf 9298167936022699835476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 963880284776317062) (lf 1062930883167911956) (lf 963880284776317062) (lf 963880284776317062)) (lf 2089211) (lf 1144013272338382900)) (node (node (lf 11342749829) (lf 1130534357884059662) (lf 11342749829) (lf 11342749829)) (node (lf 1744981) (lf 108864805060676) (lf 1744981) (lf 1744981)) (lf 3506485) (lf 9298059812248247402512))) (node (node (node (lf 13355901063) (lf 9371909845535072895004) (lf 13355901063) (lf 13355901063)) (node (lf 12148170917) (lf 1071964473856475204) (lf 12148170917) (lf 12148170917)) (lf 6510338135) (lf 734172510832263184)) (node (node (lf 18143082831885) (lf 139654889193596) (lf 18143082831885) (lf 18143082831885)) (node (lf 16980123837) (lf 747672307484590088) (lf 16980123837) (lf 16980123837)) (lf 7449976939) (lf 13087719478)) (node (node (lf 1261025489527685140) (lf 1130494775062216712) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14027399365) (lf 10066591766) (lf 14027399365) (lf 14027399365)) (lf 115457101795695841518534718) (lf 1144024269602144328)) (node (node (lf 1384489) (lf 16845537300) (lf 1384489) (lf 1384489)) (node (lf 12617996332616565440534) (lf 130855172161606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3162439) (lf 105563317338136)))) (node (node (node (node (lf 1335435) (lf 7822338305145354944536) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 91269867290656) (lf 11745452171) (lf 11745452171)) (lf 1646745) (lf 3473751)) (node (node (lf 110511187435657) (lf 138550143057966) (lf 110511187435657) (lf 110511187435657)) (node (lf 1581239) (lf 13959913576) (lf 1581239) (lf 1581239)) (lf 1892581) (lf 13087473688)) (node (node (lf 10134659219) (lf 8265105214304626065460) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702560) (lf 9127657480) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8523735147) (lf 16912769148)) (node (node (lf 85837127663781805736280084) (lf 85221546655756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724082829) (lf 114362497417248) (lf 114912724082829) (lf 114912724082829)) (lf 3178761) (lf 7084234350616960499728))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 1130512369127571492) (lf 25841409253391) (lf 25841409253391)) (lf 2056403) (lf 3342691)) (node (node (lf 15944059559941) (lf 123157516910646) (lf 15944059559941) (lf 15944059559941)) (node (lf 516147) (lf 10402840680) (lf 516147) (lf 516147)) (lf 7852597349) (lf 13087506460)) (node (node (lf 117108525670547) (lf 9298077853035035983936) (lf 117108525670547) (lf 117108525670547)) (node (lf 8412634141899923931268) (lf 114358739599374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727329415253) (lf 1135014320159031342)) (node (node (lf 53330676293657) (lf 738675560569667598) (lf 53330676293657) (lf 53330676293657)) (node (lf 1504262754990112838) (lf 1062939679261524004) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 3178789) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 7822284264148849655836) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 1130534359494672422) (lf 3691421747) (lf 3691421747)) (lf 15101305045) (lf 3441021)) (node (node (lf 3154255887) (lf 117661435084876) (lf 3154255887) (lf 3154255887)) (node (lf 1400987) (lf 666607513789169672) (lf 1400987) (lf 1400987)) (lf 7449927751) (lf 11275624488)) (node (node (lf 84023517546404981246148614) (lf 9372081019704308629600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1646665) (lf 747678909788897300) (lf 1646665) (lf 1646665)) (lf 14020088513050675347548) (lf 918839888039215168)) (node (node (lf 8412526037914533249156) (lf 85222083526676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 64327135043605) (lf 13960249412) (lf 64327135043605) (lf 64327135043605)) (lf 3522875) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915996881045) (lf 107762542362692) (lf 103915996881045) (lf 103915996881045)) (lf 8523604055) (lf 756694357259911184)) (node (node (lf 2214731791) (lf 8265006128515753967656) (lf 2214731791) (lf 2214731791)) (node (lf 1548445) (lf 1062924286098145288) (lf 1548445) (lf 1548445)) (lf 9224444023324234301610) (lf 13087801408)) (node (node (lf 10268893321) (lf 1130512367248523272) (lf 10268893321) (lf 10268893321)) (node (lf 936859236700815496) (lf 114359276470294) (lf 936859236700815496) (lf 936859236700815496)) (lf 1148555359906676926) (lf 1008918473160097859)) (node (node (lf 2751782921) (lf 1130494776001740822) (lf 2751782921) (lf 2751782921)) (node (lf 14430036119) (lf 13959610472) (lf 14430036119) (lf 14430036119)) (lf 3457353) (lf 117657945423896))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297915701458217795608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 138002669158422) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101255833) (lf 130857722298476) (lf 15101255833) (lf 15101255833)) (lf 3490125)) (node (node (lf 79791760605864921497911300) (lf 123156577386536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512784544503578646) (lf 138002669551686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843297) (lf 864780748316999696)) (node (node (lf 79724190736521) (lf 9371765740242601426990) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362592303) (lf 882780301540491272) (lf 4362592303) (lf 4362592303)) (lf 139104127639757) (lf 13690830915)) (node (node (lf 1253513) (lf 1062934733338279944) (lf 1253513) (lf 1253513)) (node (lf 15772246155) (lf 747687700647411744) (lf 15772246155) (lf 15772246155)) (lf 3219847) (lf 963886874261880899))) (node (node (node (lf 1089541) (lf 9371900836136794882072) (lf 1089541) (lf 1089541)) (node (lf 15906349197) (lf 108862053597216) (lf 15906349197) (lf 15906349197)) (lf 778315) (lf 3490139)) (node (node (lf 7379454317793297612932) (lf 112162266251316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1581237) (lf 138004682899566) (lf 1581237) (lf 1581237)) (lf 1925351) (lf 878307490654584856)) (node (node (lf 1220629) (lf 7822284278442500816950) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 8707745985290935238668) (lf 614467) (lf 614467)) (lf 1144045712696983726) (lf 17047249022)) (node (node (lf 990895282651873428) (lf 1130512367516958732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 130306155323533) (lf 130855843250208) (lf 130306155323533) (lf 130306155323533)) (lf 3244301) (lf 7084252365015470014480))) (node (node (node (lf 13221601413) (lf 7379454319987958022172) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 882796796832153638) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810525) (lf 3482023)) (node (node (lf 112709673787531) (lf 116561118134336) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548467) (lf 1130534364192292972) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 810737553593761820)) (node (node (lf 117108525670533) (lf 9371909865326282195008) (lf 117108525670533) (lf 117108525670533)) (node (lf 6912811079) (lf 8707538824106122330132) (lf 6912811079) (lf 6912811079)) (lf 69826975031351) (lf 900827139937992756)) (node (node (lf 1368227) (lf 1130512367651176462) (lf 1368227) (lf 1368227)) (node (lf 123709085524113) (lf 114360350212134) (lf 123709085524113) (lf 123709085524113)) (lf 3211559) (lf 7379481334988652527632))) (node (node (node (lf 10134560903) (lf 7896125283639350624284) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 891820488761327684) (lf 16308953267) (lf 16308953267)) (lf 16980353237) (lf 3383707)) (node (node (lf 79174434898054) (lf 138552693194836) (lf 79174434898054) (lf 79174434898054)) (node (lf 8389140541) (lf 666607519426314248) (lf 8389140541) (lf 8389140541)) (lf 16040911047) (lf 13087653934)) (node (node (lf 963870386017198214) (lf 10402881654) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1477237857281687620) (lf 114359142252564) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 139105000063164) (lf 1008911880586788928)) (node (node (lf 100617059377319) (lf 114359612375060) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295802005) (lf 114362497695814) (lf 14295802005) (lf 14295802005)) (lf 3522881) (lf 8264843990133075312664)))) (node (node (node (node (lf 1335429) (lf 9297969744653746339864) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 1071941933532561430) (lf 11342766217) (lf 11342766217)) (lf 1843413) (lf 3375445)) (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (node (lf 855784546461073558) (lf 1130533262130511942) (lf 855784546461073558) (lf 855784546461073558)) (lf 1585320401457348640) (lf 1008913528579162128)) (node (node (lf 79724123619464) (lf 7527091336166825705524) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575607) (lf 114358336946184) (lf 12953575607) (lf 12953575607)) (lf 16980484301) (lf 14228676692)) (node (node (lf 1269907) (lf 137997837041672) (lf 1269907) (lf 1269907)) (node (lf 12249124504285601153092) (lf 882796790993436704) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3326211) (lf 1144030864524427348))) (node (node (node (lf 4630585349) (lf 95667980976156) (lf 4630585349) (lf 4630585349)) (node (lf 129754989936780) (lf 129752774836256) (lf 129754989936780) (lf 129754989936780)) (lf 1810635) (lf 3440993)) (node (node (lf 9597722763) (lf 138550545711156) (lf 9597722763) (lf 9597722763)) (node (lf 12953395353) (lf 1704091) (lf 12953395353) (lf 12953395353)) (lf 1990891) (lf 918817891968114712)) (node (node (lf 29139004497941) (lf 8265096208204882935862) (lf 29139004497941) (lf 29139004497941)) (node (lf 1663171) (lf 882783596853854222) (lf 1663171) (lf 1663171)) (lf 1144045712696983726) (lf 954855490918711336)) (node (node (lf 35736342732825) (lf 1062934733606715404) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707800064226900869260) (lf 15838576672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3277079) (lf 95667175669776))) (node (node (node (lf 1105927) (lf 9297969746852769595420) (lf 1105927) (lf 1105927)) (node (lf 385065) (lf 114360350629926) (lf 385065) (lf 385065)) (lf 6510321693) (lf 3252619)) (node (node (lf 112710479126669) (lf 139650862661696) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564851) (lf 138004682145902) (lf 1564851) (lf 1564851)) (lf 15906676901) (lf 918820090991370268)) (node (node (lf 7822230220957885309074) (lf 9298113888429124780108) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 98531217821732469624815622) (lf 882786895388737556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1007731) (lf 1008905279020490804)) (node (node (lf 10773348921001831055364) (lf 137998239596558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 1062940779310055462) (lf 1728595) (lf 1728595)) (lf 3326247) (lf 7822284257551779889168))) (node (node (node (lf 11208351879) (lf 9298113862040845713436) (lf 11208351879) (lf 11208351879)) (node (lf 11363464594523139899412) (lf 107762542248004) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16980353181) (lf 3506559)) (node (node (lf 95667109314694) (lf 139652339056726) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953559221) (lf 675614718815289352) (lf 12953559221) (lf 12953559221)) (lf 7047274569) (lf 13087703092)) (node (node (lf 13745439023113) (lf 698140414741495816) (lf 13745439023113) (lf 13745439023113)) (node (lf 14027399367) (lf 130851816718356) (lf 14027399367) (lf 14027399367)) (lf 14093884496544902529118) (lf 963880284506996808)) (node (node (lf 8486285992611741450374) (lf 1062934734143586324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834326425623) (lf 1062958370959196230) (lf 47834326425623) (lf 47834326425623)) (lf 3227973) (lf 95667712540696)))) (node (node (node (node (lf 1335431) (lf 7822284261949826400280) (lf 1335431) (lf 1335431)) (node (lf 1433771) (lf 16845553686) (lf 1433771) (lf 1433771)) (lf 1843401) (lf 3359063)) (node (node (lf 110512261111943) (lf 116559910174766) (lf 110512261111943) (lf 110512261111943)) (node (lf 1499317) (lf 108862053990470) (lf 1499317) (lf 1499317)) (lf 15101305041) (lf 878287699444989976)) (node (node (lf 1204243) (lf 8265006135112823734324) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 13959757832) (lf 17114325175) (lf 17114325175)) (lf 1040495) (lf 15033720928)) (node (node (lf 33537319477261) (lf 698136016963354636) (lf 33537319477261) (lf 33537319477261)) (node (lf 12249124504285601103884) (lf 114362363183136) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3514795) (lf 6198790635077291409424))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (node (lf 3154436111) (lf 747687708499165220) (lf 3154436111) (lf 3154436111)) (lf 2056415) (lf 3539297)) (node (node (lf 7453250302387237781643) (lf 112162400469046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 864791196094234776) (lf 130852286480488) (lf 864791196094234776) (lf 864791196094234776)) (lf 1990819) (lf 1143997876692082712)) (node (node (lf 46732801187861) (lf 9371954895824997842998) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115941660810297348) (lf 8707745986390446866446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 893033) (lf 819750800632234030)) (node (node (lf 53330676293661) (lf 698139315632504846) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746447) (lf 91270471270436) (lf 5033746447) (lf 5033746447)) (lf 3440925) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 8264961085922410414108) (lf 4764803079) (lf 4764803079)) (node (lf 532521) (lf 1062940781927301158) (lf 532521) (lf 532521)) (lf 8389369933) (lf 3375485)) (node (node (lf 7526974222789667537028) (lf 138551887888456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466539) (lf 1269876) (lf 1466539) (lf 1466539)) (lf 7986815079) (lf 1008895937198424092)) (node (node (lf 47832447000599) (lf 9372081013107238862932) (lf 47832447000599) (lf 47832447000599)) (node (lf 1035937878814244998) (lf 81371645345812) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056435) (lf 900827140072210486)) (node (node (lf 12148056197) (lf 16845488142) (lf 12148056197) (lf 12148056197)) (node (lf 64327135158341) (lf 114362363478084) (lf 64327135158341) (lf 64327135158341)) (lf 3424567) (lf 7822338300747308433424))) (node (node (node (lf 13356032135) (lf 9298167905236374257692) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 1130534361507938372) (lf 99517816152213) (lf 99517816152213)) (lf 794719) (lf 10939924496)) (node (node (lf 1140973581) (lf 6715398561528040243240) (lf 1140973581) (lf 1140973581)) (node (lf 1548469) (lf 882780298318970888) (lf 1548469) (lf 1548469)) (lf 16040960235) (lf 12885426211)) (node (node (lf 1261025489527685128) (lf 882790748243132424) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 114912455598217) (lf 936856484699471894) (lf 114912455598217) (lf 114912455598217)) (lf 140204511707358) (lf 954875276826345539)) (node (node (lf 2751782949) (lf 85222217744406) (lf 2751782949) (lf 2751782949)) (node (lf 12618104422856248672278) (lf 129756331606120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211591) (lf 109961363914776)))) (node (node (node (node (lf 1597579) (lf 9298077831044803428376) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 137999849668640) (lf 15772016811) (lf 15772016811)) (lf 778333) (lf 3490135)) (node (node (lf 110512261177481) (lf 139649654702126) (lf 110512261177481) (lf 110512261177481)) (node (lf 12282306713) (lf 16846028904) (lf 12282306713) (lf 12282306713)) (lf 1925349) (lf 756694357796782104)) (node (node (lf 12013707411) (lf 9371909858729212428340) (lf 12013707411) (lf 12013707411)) (node (lf 12953567420) (lf 1062924286635638792) (lf 12953567420) (lf 12953567420)) (lf 8523735087) (lf 16912449603)) (node (node (lf 85837127663781805736280076) (lf 747682759690207244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 130305886871693) (lf 108858631045152) (lf 130305886871693) (lf 130305886871693)) (lf 3211529) (lf 7822104113566684741648))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 90170356203556) (lf 34637770711055) (lf 34637770711055)) (lf 1728667) (lf 3178857)) (node (node (lf 42333143965709) (lf 138550679928886) (lf 42333143965709) (lf 42333143965709)) (node (lf 516123) (lf 16845291624) (lf 516123) (lf 516123)) (lf 7047258181) (lf 756694358065217564)) (node (node (lf 86321931657349) (lf 8265096213702441074752) (lf 86321931657349) (lf 86321931657349)) (node (lf 8412670170696942895236) (lf 1062927584633618446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727329415221) (lf 1144021519413788718)) (node (node (lf 53330676293649) (lf 747682759824424974) (lf 53330676293649) (lf 53330676293649)) (node (lf 1504262754990112782) (lf 11006705700) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 3195173) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 7896071240443822080028) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 137999850307622) (lf 12282405043) (lf 12282405043)) (lf 15101305037) (lf 3473789)) (node (node (lf 9961448974183116652550) (lf 123158993305676) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056363) (lf 7231790284410349322248) (lf 2056363) (lf 2056363)) (lf 7449927719) (lf 11274838056)) (node (node (lf 819738705199775878) (lf 85221547401228) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 57729259987013) (lf 936856484565254164) (lf 57729259987013) (lf 57729259987013)) (lf 14020088513050675216444) (lf 918839882200670272)) (node (node (lf 30239724216359) (lf 747682760227078164) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544308438262509879364) (lf 1062957271447568452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3350935) (lf 6198808653873847435288))) (node (node (node (lf 40133852274697) (lf 105564391079976) (lf 40133852274697) (lf 40133852274697)) (node (lf 846776247694688404) (lf 138001863589956) (lf 846776247694688404) (lf 846776247694688404)) (lf 1040479) (lf 783715955024183312)) (node (node (lf 18143082815497) (lf 7896107275837910876200) (lf 18143082815497) (lf 18143082815497)) (node (lf 2072765) (lf 74774575579144) (lf 2072765) (lf 2072765)) (lf 1941613) (lf 13422362691)) (node (node (lf 1253527) (lf 114359612276744) (lf 1253527) (lf 1253527)) (node (lf 630859) (lf 1062963871335940118) (lf 630859) (lf 630859)) (lf 1148555359906676926) (lf 1008918479804039244)) (node (node (lf 7046766631) (lf 882790749182656534) (lf 7046766631) (lf 7046766631)) (node (lf 999917328870719638) (lf 1704040) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375437) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 7895990173451506008088) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 85222218334230) (lf 7046766601) (lf 7046766601)) (node (lf 1761481) (lf 15838658668) (lf 1761481) (lf 1761481)) (lf 3359055)) (node (node (lf 79791760605869319544422404) (lf 138549740404776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388647) (lf 108862053875782) (lf 12282388647) (lf 12282388647)) (lf 193520556818524) (lf 918813493921603600)) (node (node (lf 114908697059469) (lf 8265006131814288850990) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523358271) (lf 107761266884616) (lf 8523358271) (lf 8523358271)) (lf 16980484331) (lf 13691805772)) (node (node (lf 1269787) (lf 1130533257969762312) (lf 1269787) (lf 1269787)) (node (lf 1053954476615417994) (lf 882795691481792544) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3227907) (lf 1008922871206674499))) (node (node (node (lf 872488965) (lf 9371909843336049639448) (lf 872488965) (lf 872488965)) (node (lf 103365502861452) (lf 13959913504) (lf 103365502861452) (lf 103365502861452)) (lf 680011) (lf 3318163)) (node (node (lf 7379454317793767399558) (lf 116560312827956) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12148088985) (lf 16846028916) (lf 12148088985) (lf 12148088985)) (lf 1990887) (lf 900809545872900120)) (node (node (lf 15944596496403) (lf 8265006136212335362102) (lf 15944596496403) (lf 15944596496403)) (node (lf 680003) (lf 8707754992490189996044) (lf 680003) (lf 680003)) (lf 131407344877742) (lf 783718705078321192)) (node (node (lf 990895282651873420) (lf 114359612309516) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 130305886822541) (lf 1703968) (lf 130305886822541) (lf 130305886822541)) (lf 3162383) (lf 9297861653864642740240))) (node (node (node (lf 11074183301) (lf 9371702679952213475356) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 1130511269750145062) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510321749) (lf 3178869)) (node (node (lf 10537246859) (lf 117660629778496) (lf 10537246859) (lf 10537246859)) (node (lf 1548459) (lf 129752774901868) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 864780749122306076)) (node (node (lf 117110136348821) (lf 9298167925027583557696) (lf 117110136348821) (lf 117110136348821)) (node (lf 6912925767) (lf 82473304375316) (lf 6912925767) (lf 6912925767)) (lf 65427854778423) (lf 954862087988478004)) (node (node (lf 1400995) (lf 114359612325902) (lf 1400995) (lf 1400995)) (node (lf 123159329734856) (lf 1062963872409681958) (lf 123159329734856) (lf 123159329734856)) (lf 3227943) (lf 7084360451406527102992))) (node (node (node (lf 11208302727) (lf 9298077833243826683932) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1130512371275055172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14832803997) (lf 3408255)) (node (node (lf 783705509597364358) (lf 139652204838996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094074909) (lf 81372987424776) (lf 4094074909) (lf 4094074909)) (lf 16040911015) (lf 12080021539)) (node (node (lf 963870385950048390) (lf 698134917183275016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1477220814650114056) (lf 1062963871201722388) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 139104999932092) (lf 1008911876090257472)) (node (node (lf 96218610196615) (lf 138002669142036) (lf 96218610196615) (lf 96218610196615)) (node (lf 990909030104334484) (lf 1062963874557165638) (lf 990909030104334484) (lf 990909030104334484)) (lf 3547567) (lf 9297861658262689251352)))) (node (node (node (node (lf 1597573) (lf 8264961083723387158552) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 1130534358420930582) (lf 11342749833) (lf 11342749833)) (lf 15101239449) (lf 3391829)) (node (node (lf 92918464454791) (lf 105564793733166) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953510069) (lf 1071965573368102982) (lf 12953510069) (lf 12953510069)) (lf 193520556818464) (lf 1134996725959720976)) (node (node (lf 114358941237388) (lf 8264961099116549947444) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953575599) (lf 1062963870396416008) (lf 12953575599) (lf 12953575599)) (lf 1135037413930598604) (lf 14362632278)) (node (node (lf 1269899) (lf 137997837058056) (lf 1269899) (lf 1269899)) (node (lf 12249052438445024641036) (lf 114360349671456) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3350935) (lf 1144030862041055299))) (node (node (node (lf 1409392645) (lf 98966515908636) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877562298508) (lf 138004547862560) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 2056413) (lf 3473761)) (node (node (lf 13624254603) (lf 139650057355316) (lf 13624254603) (lf 13624254603)) (node (lf 1581225) (lf 2056400) (lf 1581225) (lf 1581225)) (lf 1925315) (lf 954852741401444376)) (node (node (lf 46731190542357) (lf 9298113876334496874550) (lf 46731190542357) (lf 46731190542357)) (node (lf 1728707) (lf 114358739009550) (lf 1728707) (lf 1728707)) (lf 7449976937) (lf 954870334661230632)) (node (node (lf 53328528777241) (lf 1071941932861472780) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854109071898132620) (lf 15972810784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3424537) (lf 98965710602256))) (node (node (node (lf 1006706695) (lf 7084369465202851627036) (lf 1006706695) (lf 1006706695)) (node (lf 4362461201) (lf 138002669289510) (lf 4362461201) (lf 4362461201)) (lf 6241820749) (lf 3449251)) (node (node (lf 13758505101) (lf 116561655005256) (lf 13758505101) (lf 13758505101)) (node (lf 1564843) (lf 138004682162286) (lf 1564843) (lf 1564843)) (lf 15369543845) (lf 918841536836894748)) (node (node (lf 7822230218758660702340) (lf 9371900864724097204300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 127008023044231) (lf 891794094777696276) (lf 127008023044231) (lf 127008023044231)) (lf 1007723) (lf 1008913530995081268)) (node (node (lf 88255274414891845003001860) (lf 1062934733740933134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839167571) (lf 936857587298123844) (lf 5839167571) (lf 5839167571)) (lf 3391797) (lf 9298023783451228373008))) (node (node (node (lf 13355835527) (lf 9371900838335818137628) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 138001863475268) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 9298167940976408625308) (lf 3539327)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (node (lf 1581245) (lf 82472499068936) (lf 1581245) (lf 1581245)) (lf 7047028777) (lf 12215148598)) (node (node (lf 18143619768329) (lf 1130485978969063432) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912455614601) (lf 1062931982679539734) (lf 114912455614601) (lf 114912455614601)) (lf 14093884496544902398014) (lf 1135017068199903304)) (node (node (lf 8486322021408760414342) (lf 1071941933398343700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 65426780905495) (lf 13288407110) (lf 65426780905495) (lf 65426780905495)) (lf 3293509) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 8265006119719660945432) (lf 1597575) (lf 1597575)) (node (lf 1400971) (lf 90162369658907) (lf 1400971) (lf 1400971)) (lf 15101141145) (lf 3408215)) (node (node (lf 92918464454789) (lf 117659421818926) (lf 92918464454789) (lf 92918464454789)) (node (lf 12953510057) (lf 13288824902) (lf 12953510057) (lf 12953510057)) (lf 123709958095056) (lf 10939990040)) (node (node (lf 1543675923) (lf 9371810779537410097204) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 1062924286098735112) (lf 17114325167) (lf 17114325167)) (lf 8523735087) (lf 15033172035)) (node (node (lf 51129505521677) (lf 698139315498287116) (lf 51129505521677) (lf 51129505521677)) (node (lf 114912724082885) (lf 107759119400992) (lf 114912724082885) (lf 114912724082885)) (lf 3547567) (lf 6420151563962208682000))) (node (node (node (lf 4630814725) (lf 112160655638556) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 882795697320525860) (lf 7449468967) (lf 7449468967)) (lf 1826971) (lf 3162467)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 138004682096744) (lf 499739) (lf 499739)) (lf 8929278100447367282850) (lf 10940022812)) (node (node (lf 86321931657363) (lf 7822338327135587500096) (lf 86321931657363) (lf 86321931657363)) (node (lf 8412670172896167502018) (lf 8707754993589701623822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986913395) (lf 864786796906020910)) (node (node (lf 35736342700049) (lf 698140415144149006) (lf 35736342700049) (lf 35736342700049)) (node (lf 6375923727) (lf 8707755005684329529380) (lf 6375923727) (lf 6375923727)) (lf 3490077) (lf 112159850332176))) (node (node (node (lf 1543626759) (lf 9297978754052024352796) (lf 1543626759) (lf 1543626759)) (node (lf 335889) (lf 1130533259983028262) (lf 335889) (lf 335889)) (lf 6241755165) (lf 3391869)) (node (node (lf 1171471) (lf 139651399532616) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 2056308) (lf 1466523) (lf 1466523)) (lf 7047274567) (lf 1135014318951071772)) (node (node (lf 47832446984211) (lf 9298167937122211463254) (lf 47832446984211) (lf 47832446984211)) (node (lf 8486466154191170060422) (lf 9932374036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056427) (lf 954863187500105782)) (node (node (lf 15369412773) (lf 698140415546802196) (lf 15369412773) (lf 15369412773)) (node (lf 46734814781461) (lf 114362363576388) (lf 46734814781461) (lf 46734814781461)) (lf 3359035) (lf 9371900831738748370960))) (node (node (node (lf 7305658333200028598407) (lf 9372080982320913285148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12685058213) (lf 107762542346308) (lf 12685058213) (lf 12685058213)) (lf 8523620447) (lf 9664225296)) (node (node (lf 18143082831881) (lf 7379481348182792060968) (lf 18143082831881) (lf 18143082831881)) (node (lf 12685058205) (lf 891787497707929608) (lf 12685058205) (lf 12685058205)) (lf 15906726091) (lf 12886237248)) (node (node (lf 1261025489527668744) (lf 1130511267736879112) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 13490495625) (lf 936857584211116054) (lf 13490495625) (lf 13490495625)) (lf 140204511707326) (lf 954875284275494988)) (node (node (lf 22542605918217) (lf 738675561106538518) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134471) (lf 130855843250280) (lf 14430134471) (lf 14430134471)) (lf 3227975) (lf 112160387203096)))) (node (node (node (node (lf 1335443) (lf 9371864807339775852568) (lf 1335443) (lf 1335443)) (node (lf 15906201765) (lf 107756703186971) (lf 15906201765) (lf 15906201765)) (lf 761939) (lf 3359067)) (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1499305) (lf 129756331991148) (lf 1499305) (lf 1499305)) (lf 1990885) (lf 810737553325326360)) (node (node (lf 14161191059) (lf 9371954894725486215220) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 129751499767816) (lf 1597507) (lf 1597507)) (lf 140203773485231) (lf 16913031292)) (node (node (lf 85837127663780156267462668) (lf 882790748511567884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 121510062301381) (lf 13288128544) (lf 121510062301381) (lf 121510062301381)) (lf 3293449) (lf 9371630615761105649680))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 1062939682415673380) (lf 61026049777679) (lf 61026049777679)) (lf 2056395) (lf 3211625)) (node (node (lf 9887797105876965343236) (lf 139650191573046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1007679) (lf 1269864) (lf 1007679) (lf 1007679)) (lf 7047258149) (lf 878294296783290396)) (node (node (lf 99516339658901) (lf 9298113881832055013440) (lf 99516339658901) (lf 99516339658901)) (node (lf 8412670172895966150788) (lf 9530310670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727329169461) (lf 819754099167117364)) (node (node (lf 303139) (lf 882790748645785614) (lf 303139) (lf 303139)) (node (lf 1504262754990080014) (lf 1062939679798427684) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 3309861) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 8265006121918684200988) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 91269867946022) (lf 12148170899) (lf 12148170899)) (lf 16980386013) (lf 3506557)) (node (node (lf 96216999387275) (lf 138552156323916) (lf 96216999387275) (lf 96216999387275)) (node (lf 9224227824150015983770) (lf 7305577260705321746440) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986798663) (lf 13087604776)) (node (node (lf 963853893275631750) (lf 90170356359204) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 40136939708425) (lf 882786897804951572) (lf 40136939708425) (lf 40136939708425)) (lf 14020088513050138345532) (lf 954868685058244672)) (node (node (lf 88859811084653856798556166) (lf 1130494775867523092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544200348022960848916) (lf 13154189380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3375425) (lf 7084252369413516525592))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 13154607172) (lf 1499191) (lf 1499191)) (lf 17114603743) (lf 878297594512916496)) (node (node (lf 1140957193) (lf 9371909852132142661672) (lf 1140957193) (lf 1140957193)) (node (lf 16980091037) (lf 9127067656) (lf 16980091037) (lf 16980091037)) (lf 8389501035) (lf 13423370312)) (node (node (lf 10268876937) (lf 138002669043720) (lf 10268876937) (lf 10268876937)) (node (lf 614411) (lf 1062931982680129558) (lf 614411) (lf 614411)) (lf 3162371) (lf 1135019267223158860)) (node (node (lf 57727112241161) (lf 1130511268676403222) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101255893) (lf 1071986467645800556) (lf 15101255893) (lf 15101255893)) (lf 3391821) (lf 138548666662936))))) (node (node (node (node (node (lf 1138821) (lf 7084360455804573614104) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 137998776467478) (lf 11342766245) (lf 11342766245)) (lf 14430052505) (lf 3408207)) (node (node (lf 79791760605869320014209030) (lf 139649252048936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819292327) (lf 138001997692998) (lf 12819292327) (lf 12819292327)) (lf 1585320401457348640) (lf 954842291477438480)) (node (node (lf 114908697059465) (lf 9371846805035894243374) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341879) (lf 936857583271591944) (lf 8523341879) (lf 8523341879)) (lf 139104127590605) (lf 14228414548)) (node (node (lf 237595) (lf 1071941932593037320) (lf 237595) (lf 237595)) (node (lf 1679437) (lf 90166933094432) (lf 1679437) (lf 1679437)) (lf 3293443) (lf 1008922877850550356))) (node (node (node (lf 1409359877) (lf 9298167903037351002136) (lf 1409359877) (lf 1409359877)) (node (lf 129754989936804) (lf 10402725920) (lf 129754989936804) (lf 129754989936804)) (lf 104576584825608356753915930) (lf 3375457)) (node (node (lf 7379454317793767399556) (lf 117659824472116) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1482921) (lf 13959913590) (lf 1482921) (lf 1482921)) (lf 1892547) (lf 900827138058944536)) (node (node (lf 29139004465171) (lf 7822338321638029361206) (lf 29139004465171) (lf 29139004465171)) (node (lf 1614019) (lf 1062926485121990668) (lf 1614019) (lf 1614019)) (lf 139654017663150) (lf 864783498371137576)) (node (node (lf 8117414155484147122316) (lf 85221547245580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8707854109071898132676) (lf 129749620686880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244303) (lf 9371648630159615164432))) (node (node (node (lf 13221666949) (lf 8264925057125391384604) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 891803996086911014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510321741) (lf 3195253)) (node (node (lf 9731940485) (lf 123158187999296) (lf 9731940485) (lf 9731940485)) (node (lf 1548443) (lf 138004547928172) (lf 1548443) (lf 1548443)) (lf 6778560549) (lf 878307490923020316)) (node (node (lf 6641530511650192507012) (lf 9372081002112122585152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5839052807) (lf 738671705165398036) (lf 5839052807) (lf 5839052807)) (lf 1024123) (lf 954870335466537012)) (node (node (lf 1466531) (lf 138002669092878) (lf 1466531) (lf 1466531)) (node (lf 123159329734800) (lf 1062940778773151782) (lf 123159329734800) (lf 123159329734800)) (lf 3260711) (lf 9371756716550672252944))) (node (node (node (lf 13355786375) (lf 9371864809538799108124) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 114362363895876) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 3441023)) (node (node (lf 95667176464522) (lf 123159664394326) (lf 95667176464522) (lf 95667176464522)) (node (lf 8389107765) (lf 936831194992132104) (lf 8389107765) (lf 8389107765)) (lf 15503777959) (lf 12080930868)) (node (node (lf 1253401) (lf 1130481580922486792) (lf 1253401) (lf 1253401)) (node (lf 114912455614661) (lf 1062930883168501780) (lf 114912455614661) (lf 114912455614661)) (lf 1139548160517701820) (lf 1135012670153392192)) (node (node (lf 100617059360903) (lf 85222084116500) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761367) (lf 114362497794118) (lf 1761367) (lf 1761367)) (lf 3178821) (lf 9371648634557661675544)))) (node (node (node (node (lf 1138823) (lf 9297978751853001097240) (lf 1138823) (lf 1138823)) (node (lf 92919873962120) (lf 85222218432534) (lf 92919873962120) (lf 92919873962120)) (lf 1745097) (lf 3424597)) (node (node (lf 110510650499207) (lf 109962840309806) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282405033) (lf 1130534361642156102) (lf 12282405033) (lf 12282405033)) (lf 193520556802080) (lf 1144003925214478352)) (node (node (lf 114358941237384) (lf 7527136372163099492404) (lf 114358941237384) (lf 114358941237384)) (node (lf 17114341567) (lf 114358337044488) (lf 17114341567) (lf 17114341567)) (lf 1957999) (lf 14362001475)) (node (node (lf 1286173) (lf 10402988040) (lf 1286173) (lf 1286173)) (node (lf 12249124496039062568972) (lf 91266444738592) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3449251) (lf 1144052856904466556))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 129754989887628) (lf 1269792) (lf 129754989887628) (lf 129754989887628)) (lf 1810587) (lf 3490145)) (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (node (lf 1581209) (lf 129752774836328) (lf 1581209) (lf 1581209)) (lf 1925283) (lf 1008913529116033048)) (node (node (lf 46732801155093) (lf 9371909859828724056118) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734412161093) (lf 78072305156110) (lf 46734412161093) (lf 46734412161093)) (lf 909421) (lf 1008898686447255592)) (node (node (lf 35736342732817) (lf 85221547360268) (lf 35736342732817) (lf 35736342732817)) (node (lf 8707854107422429315212) (lf 950304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3375389) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 7527091322972686172188) (lf 1543577607) (lf 1543577607)) (node (lf 532527) (lf 91269867831334) (lf 532527) (lf 532527)) (lf 8389369941) (lf 3187075)) (node (node (lf 10537246853) (lf 117661166649416) (lf 10537246853) (lf 10537246853)) (node (lf 1564827) (lf 15973179502) (lf 1564827) (lf 1564827)) (lf 1892455) (lf 954852741669879836)) (node (node (lf 7822230220957683957892) (lf 9371909876321398472788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1035945575462789314) (lf 114359141662740) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2072827) (lf 1135006073083625524)) (node (node (lf 12148088997) (lf 1071941932995690510) (lf 12148088997) (lf 12148088997)) (node (lf 8929188018558074372242) (lf 8707755023276515573828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3424565) (lf 7527172381168909221904))) (node (node (node (lf 11208417415) (lf 9298122869240100470812) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025196665124454420) (lf 1062957274601717828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1826911) (lf 116561319460899)) (node (node (lf 9346855575561) (lf 139653010145376) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953559197) (lf 738665108095631368) (lf 12953559197) (lf 12953559197)) (lf 13282128667113555558440) (lf 12214362166)) (node (node (lf 18143619751945) (lf 85221278220296) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490512009) (lf 1071939182068498454) (lf 13490512009) (lf 13490512009)) (lf 14093884496544365527102) (lf 1135017070347386952)) (node (node (lf 8486322024707295297670) (lf 10403086356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672326) (lf 129755660517446) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3342661) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 9298023787849274884120) (lf 1204363) (lf 1204363)) (node (lf 1925291) (lf 90170355646496) (lf 1925291) (lf 1925291)) (lf 1843353) (lf 3424599)) (node (node (lf 92919001391241) (lf 123156980039726) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953510041) (lf 16845946950) (lf 12953510041) (lf 12953510041)) (lf 106994141370981130044981282) (lf 10201096216)) (node (node (lf 3422740499) (lf 8265096207105371308084) (lf 3422740499) (lf 3422740499)) (node (lf 1581121) (lf 74774576168968) (lf 1581121) (lf 1581121)) (lf 909359) (lf 15033983072)) (node (node (lf 85837127537679366701088780) (lf 698140415009931276) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 130306155323595) (lf 13153894432) (lf 130306155323595) (lf 130306155323595)) (lf 3383707) (lf 6715299469142098378768))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 7449468943) (lf 891802896575283236) (lf 7449468943) (lf 7449468943)) (lf 1728715) (lf 3309923)) (node (node (lf 15944059559947) (lf 117659958689846) (lf 15944059559947) (lf 15944059559947)) (node (lf 1007677) (lf 10402824296) (lf 1007677) (lf 1007677)) (lf 7315726437) (lf 10469531676)) (node (node (lf 99516071190675) (lf 7896125303430559924288) (lf 99516071190675) (lf 99516071190675)) (node (lf 7822338331541218279556) (lf 108861181181966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 137455262646450) (lf 1135002774548742190)) (node (node (lf 53328528744465) (lf 85221680873486) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449665551) (lf 13959987236) (lf 7449665551) (lf 7449665551)) (lf 3522845) (lf 116557896908816))) (node (node (node (lf 2617368583) (lf 7527136358968959959068) (lf 2617368583) (lf 2617368583)) (node (lf 532497) (lf 1071947981182058534) (lf 532497) (lf 532497)) (lf 8389369885) (lf 3416479)) (node (node (lf 1140973575) (lf 116561923440716) (lf 1140973575) (lf 1140973575)) (node (lf 2056371) (lf 2056310) (lf 2056371) (lf 2056371)) (lf 7047274535) (lf 1144021518205829148)) (node (node (lf 47832446984199) (lf 9372081014206750490710) (lf 47832446984199) (lf 47832446984199)) (node (lf 1035945575395639430) (lf 738671710534139924) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2072701) (lf 1135007169977540662)) (node (node (lf 15369281669) (lf 81366008160276) (lf 15369281669) (lf 15369281669)) (node (lf 64327135158293) (lf 114362363592772) (lf 64327135158293) (lf 64327135158293)) (lf 3391803) (lf 9372080975723843518480))) (node (node (node (lf 1122313) (lf 95668786282536) (lf 1122313) (lf 1122313)) (node (lf 12148056213) (lf 138001863573572) (lf 12148056213) (lf 12148056213)) (lf 778327) (lf 13087408144)) (node (node (lf 1140973577) (lf 8264925063722461151272) (lf 1140973577) (lf 1140973577)) (node (lf 16980091061) (lf 74773770272776) (lf 16980091061) (lf 16980091061)) (lf 16040943819) (lf 12885450816)) (node (node (lf 10268893333) (lf 891797947497889800) (lf 10268893333) (lf 10268893333)) (node (lf 14027399305) (lf 8707754997987748134934) (lf 14027399305) (lf 14027399305)) (lf 140204511576254) (lf 1008918477656555596)) (node (node (lf 57727112241189) (lf 747682760361295894) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134423) (lf 13959594088) (lf 14430134423) (lf 14430134423)) (lf 3293511) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 8265096191712208519192) (lf 1597587) (lf 1597587)) (node (lf 15906349221) (lf 107762541953056) (lf 15906349221) (lf 15906349221)) (lf 761931) (lf 3391835)) (node (node (lf 7379382255801213173892) (lf 105565196386356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1499289) (lf 138004548681836) (lf 1499289) (lf 1499289)) (lf 1876163) (lf 878300893584719896)) (node (node (lf 14161207443) (lf 9372080995515052818484) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 130851011411976) (lf 565315) (lf 565315)) (lf 140203773452463) (lf 17046986878)) (node (node (lf 846763051944411276) (lf 1130511268005314572) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 130306155323589) (lf 13959495712) (lf 130306155323589) (lf 130306155323589)) (lf 3326217) (lf 85771570872336))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 1071946881670430756) (lf 131403384938639) (lf 131403384938639)) (lf 1663131) (lf 3309929)) (node (node (lf 86321394720907) (lf 109964048269376) (lf 86321394720907) (lf 86321394720907)) (node (lf 94905178124558540946620442) (lf 2056296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852630117) (lf 783715955829489692)) (node (node (lf 117108525703317) (lf 9371900858127027437632) (lf 117108525703317) (lf 117108525703317)) (node (lf 1630279) (lf 130851414065166) (lf 1630279) (lf 1630279)) (lf 13724904574675183108148) (lf 864790095440904244)) (node (node (lf 319523) (lf 1130511268139532302) (lf 319523) (lf 319523)) (node (lf 114912724066449) (lf 8707745999584586399782) (lf 114912724066449) (lf 114912724066449)) (lf 3326245) (lf 139647641436176))) (node (node (node (lf 4765048839) (lf 9298023790048298139676) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 137999850324006) (lf 16308936883) (lf 16308936883)) (lf 15101304989) (lf 3539325)) (node (node (lf 96216999387271) (lf 139651667968076) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362575925) (lf 666607518621007880) (lf 4362575925) (lf 4362575925)) (lf 7986798631) (lf 11678277678)) (node (node (lf 963870386017198226) (lf 129752774959212) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 57729259986953) (lf 936857584076898324) (lf 57729259986953) (lf 57729259986953)) (lf 114852565098911132447113276) (lf 954868679756505152)) (node (node (lf 88859811120682653817520134) (lf 882790749048438804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12544308438262509879316) (lf 129755526299716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3408193) (lf 7526974227183351070744))) (node (node (node (lf 79790579942186610048679940) (lf 112161460944936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 65424633159703) (lf 16845930564) (lf 65424633159703) (lf 65424633159703)) (lf 17114587351) (lf 810737552788455440)) (node (node (lf 2214731789) (lf 7896026214343152943150) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 936856483759947784) (lf 1564735) (lf 1564735)) (lf 8389501029) (lf 13690830883)) (node (node (lf 10268876937) (lf 85221278810120) (lf 10268876937) (lf 10268876937)) (node (lf 15772262603) (lf 10067181590) (lf 15772262603) (lf 15772262603)) (lf 3187075) (lf 1135019269370642508)) (node (node (lf 2751766537) (lf 891797948437413910) (lf 2751766537) (lf 2751766537)) (node (lf 1761493) (lf 15838576744) (lf 1761493) (lf 1761493)) (lf 3440973) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p20258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195c15f45fd8cae17f230ec6630c3915f6327857c892f18e424b461f8c6e125a213c621084d187630e84268baf188c21345858c3e109a15fc5d7057d000e2c280028afb15f400145878b0e000a2c5c58b000532f60c48cbc99c3138c1a74cb580be32d21a9c32906a5047e196811e98df0cac637414b8a9e052a2c1c3270b050d46038835098bb01c462e41218316048229bc5530a6d15ce2a885728aef15442bb41eb838607aa1c2c32b0709067e0c4819e834306240d041a78312069a0ecc1c103b10cde1938336867b0c9c19e44f98aaa13e22b2c54f0ac9158e2a785628ac3153c2b0435586520d52132c1c704c90f3e19683ce8b730ba42dc4339864e0ce219ac3270669337e1898c72989b01cc6264c61864e318260ec46718390b161d08338845f11940a6422984520b141174cdd80ce336e2718c5899b313cc28641ed899207b212dc31104b5172e2ed85ca875b0e041d64285850a0b72634c47f18d131b623a8c6c99af18a4306c6570c19313e0398c4e86670c7c19941df837e077a66ac0ef010532ae0df8caa99a7135c6594cd180da0d5a667c0fd010533361ee860d0cae18a42424ccb8972325a664c3f700fd331e2e584970bb618e2662c35918b1322e0368c8a9987130c1ec853e8b4b193c2d2464180a605ac08a827f07da190465a4cc182fe00e405145d58cc6175415f4cb3837e07e46594cbf82fe00e404f4baf83862eba325c2ed0449169e32585a701b50cee193833a997b11940d04cbb893614922d4c64f0b5107b6193804303d932b608a81588bef129c25480208bdb08c40724589864209fc6528cb5195a17da0f6c3a5067102260e181ec810f16242f64001810e00040444cb9863e00ac1994c6389e614920bbc17718c532de10d82dc89bf06fc26f827f03bd32d60df84e103bd32ce11981dc996318fc2774caf87c60522656c6250b9132ae11a81dc995301cc6054ca784fe3112652c4dd07da0d2a651cc9700a618fc042859d8c4a1672650c179193f018c0514c45837e31122e2c1bf0466077406d85c50c96169a64ec009000a056a64dc00502b9311626b805b03bd0d3e194834e8c8305642e385ab8c8216aa1a9c06d06a52ebe0398c4482c710b421483130aed057e0b1801102bd2e265d78b8904d22d5264ccad915f609a45774c9789aa13ba259c4b3004132562a880e899270c34628415182a2324a2ecc2bf0bca1762141c2830ba7199c32685d299271fec648c1a91075323e6478c9103761fc2648c7fb191f06dc0da88c6834b06240d24c8d991a06d40d787d8991b1fc40d488308ca306340c480d28c8f19443234c8b8156038a644c1c5042a0082643c01309693216190805f069531c60bc8c7099070b1c16c82249903070c27284b487ef149c2cc411f823e0fdc1e74c7f80c204322ddc5bb0ca2166a2f8c0830be2193c2cc4c7d842609021edc3db18f71964307c64d0c1d31e61938375007a0cea2acc4490ab10cc618f833098ef193c2f841cb837a072a4eac2410a4915662a3855892d7289c4f3816f02d225fc0318a0492d327544b5816912d127560b7816d13a931d61bd8447071931ce2a8847f0aed159e31786310bc10e4e23e8566871f0e3c20f83928af3111424245698a9e118c2b445678aa20c3c2bc4151836e06c43ec414b88ce159a053c14b00120542052c0a7000a0292638c0630149160e02383368b03000c2c1858098df13dc1c244318aa215dc218853698db122c2b78c6b8cc2189a2d6c64d0b5931a618a857a98cf12f40e54c5d86523172632c26305b9318e08c81608af715442bd435186520d42324c3270382012401045898b1219224e8c9d1139e1102630c4cd00920ce262fc6510b750d461fc836b06a131761fc836b06a916fe08d82dc8b1b16342df40b3831a02ca62dc32906a13166194835298af138c62ac4e70485302e1948c548c13302c3044c5589ce0d4a0f7c1c303dd314e17c81a28c0b1814331862698a3084c12241a388ca068a1abc32906ad186e30d848a989f0ca42738356988306246204c4d8386139c0f74c4b85de0c6a2d1c64b0b4530fe0c48c3e9893198c3024c478a9e159a2f4c6510bd1311627381ec8c27198c3094c438b6218a22c8c5910c11186e32a86288c2f18c430d458f8b1e185a619c189186531062348c3f85de069261ec5ed0c4a16f261dc467075d30e61768c1e8b6b11a42da4c378b9e19342d94c3388d630ca2bac5510ae930d60c680e298670bf40d24c318b9e193432c4c2f8426090a616c4a509561482615c49909361482614c5930cb9309e05a84fb183d309633086528ad7152423d85130ad5308e14582d3048d30860e281c705b9307e109822a983b153c17d850b0ad116e62a385b89837178c18c4c198bbe16c632b85b0982f073c60ac2f30449173632b85cc98270cac196844098230f341ef4c0f879a0fca12dc25b181b084c17982dc8c6b061c22b81988bc719542ef45c1834a068417a814c8b73115c2ad45298b72149e32785c081d3149c251852881cf039c00780e88b2b16542f1457f8afe18d424b4c0b8c8619a232ac6570ca9198633186608b2f198433485970b22194c304855d083e0eea604c2f3044d16d60c480d105f206922c9c5930b69301e239848a8347062409f81a2891f06240d1448d830e112c17081b30331106e247841b0919) (ReplayFast.packedGroup 6 0x344a6f5cc0b041d378e0768c351bc537a61668a249bcf376c4fd4de58a622a826f1c0f701fa264a4c3c531130d347e1008d1e9bc3014c1a54ddf89e632026eec4c91ba9376e0c583f902b9134e26984ee9bb3074c11244b38316063425884b29baf13241b88dd5873e0ce22fbc18b031a17da6e9c18b1ba305ec0ae4dcf859a28aa6e6c36b19b5372e027816b00fd372605480f30179371e511835b144d3716029818d01d608fc4cd81f909c236f2698c18d1a6132761448c9c9b87013c0b58cac9b830b1c16c822a9b7f36fc11b823314ad36fe21f8435085e10ec4dd823513a1275616c82cf13a936f60c680eb186a08c40768d069b770fdc0414db99b7208040fd8a329b7328ec0f98a4e9b6f041c61a4cb180a6135425d8cb1010536d62318db385ee15926d0c1bb1b4136c62248c1b0ab913de2aa84f7088136be0e281c3048136b62258d4e9b5711d42a48187089616126d4c4470721369e238847512853696621848a9b4711d44654da1836220c25e9cbd316160d745f14c7b88ca367a2afc44f0a7a157c63d8c109b3f0bf42b24d9388d6364a6ccc46b1b31367618a8c72997b04fc65e4d8b85ea362a6cdc3cd0c39366609e8d929b2f032c6194d9588fa12526c9c2fd091d068606581a09b2302d40cf426d8a7a09b26c7c2f11b010f7e1ef86588b2f144c2cb4d8b827a067a6aec4530ab9356e18385d09883032c6204cb382460f721c8c37b0721185e20588cc859b0b3418b86171ab635743f98d7319650f7e30783de9aeb17746a5c6610ba1185e16686fd082e23440d981bb10661ecc2da82f91ae603240cf813d1b15174623d8d74859b22fc30b8833059a23440d682af0fe50b3645f82ed059a360446942cd9a96235430b8833117e0bb422b8299055e35a418d88b10fe60a8c16688a104b2174446683fd02be338c07485131701352e6b688be8c2f22fc17686170886117c235846511a2234c4668d8f1a9623526c7c475090a18a432a888f1b1b0a8c4504d6188ea35666b0866a911f0b9c29e855a8c2f0abc3f982ed1a761ecc0db88d11ada23546b48d59111e0abc3f985150532102c20088b1119a338c4678479079a150c2b883f38c2e0fca6c5c08b078a04426c4c2ed08d60604247408b85f203240cf81350276022c04b8c891ae1361e06380c100413616264833a9b070bec6c0c45d0ac9176e2ae85db071535fe06681109afb0dec1c54d7b8a7a30c26bcc501071530c61738c310ab535de22f848e9ae70be46b94d758a2615ba6b9c45f1a7535c6064819f0456089409d8d6f899607626b6c30f05da0c6a6b5c2e908ae13ec2ae4d6985da351a140c0c91865076e0ed828087770dec1dd4d6780d6008269cc49d1a71165e2cb856e9acb01840754d638cba358630184849a8308346a04d5f819a08aa6aec7f3036a1eca6adc833117e06ac3f94d598612223a6abc2f11a8d355630483b89aa7072411245d185ce14f4099826d0ba2173c2c98659033a157c05a84fb0455354628d856e9a9f04ac0cc4c31986209b26a6c56f0c120eea6a5c30f063535260a2848e9a8f0c3418d4d4588be328a6a1c5430ad9350601d80a28c2f185c33545db8bb6197269fc385088134f632d8601072134ee06481a49a7312ac2864d3788be30fa69ac07118b500be263802e9a6713840ee411b82360992698c23f01d534be041859b18be072a696c59d0c7e325a695c47d0aed34a60368cda99cb0f6467244278bd201440df802b09761604199833106fa11341dd8591084d1936035864c9a4f135c2774d258b32149c3174d17899a345a691c06f0512022230ac61507dd348602183369a3f12f40174d1d888204741e74d1b86be325a68cccb119ab00940268cd48233046413b814c9a2f012419d4cb18b3a32c268ac3671a19344e25d8d0a8b070f8c2c14d11899a0dc46864d0f898e072a686c0430589342e1998331089a0f34655c3910c02109a26dc4db1955342613b81d889f3136c312437f86fe13e2683c08307ee0772682c4e703d5340e03280a2805f00bc0e54d018152171267dc03506b633ec0e64cff8932316267ec2f3183d23d60fd823311e933ee62f863d192d33e626681d899ef0b341154cf5827a0bd4215c469091d0ec626b81fd03b90eae1d5842b076133a629385ed196a005c67445ed89c2017c29385ed03b933ce27281ee8c9b08fc3264cf1891216143144cef89461432676c4c90a1933ae25d84ee99d309f40b04ce7897213ba672c4c30665338e46781531161334e11981dc996706e44684ca585820a2a651c2ef091d324608a802d01521602633c06718b528e651b8a390881308e1888c228cc7015c11984d703b9195e0318179013d193e22f81a08c9b13940f546438976325a31cc4e706a918de22584888b2f151c2cb45c580ae1712318c35f194517060c485c0858b0c9c162462f809a334a312c0511965162602f85888c470c846524621837a319a2f2c1b7192106660c381988abf151c2af41cd837a07320cdc187033506760c3819c832f061c0cb41e1837e07821a5c321069507760df81dc8ae315242b8456d8a9215b22adc5470ab515762a3855c8adf15242b745b78bca16da2ebc6310bad180e318862e8bb718c4301458b8bb6162a2cfc5db0b3d161e31285868c03190c30045f98c8617e22e7c64d0b9d161632b8584857f)) (q (ReplayFast.packedGroup 6 0x25dc5378005153a378c0be89ab012200b46fb40f192ee29bc54e80f11a0a07c46e08a53037e25dc53784d100962a744af8185058e06242178df31bc626ac0548a2b0cea1e7c0c98195188e1ef46fc8091130637d42cd85990b02331408b823b0472176432f855c9bf32a744bb8a6f1bc626ac0c4879f032227ac26880050be137d64bb8a6f09a2012c0028df89be734146e0897714de13440028a9d011a37d46f94df980fe372c0b38df78be227aa6fac2c5099a083a6f9c4d11a0a023406a810a9a0b2a7416c82c71a0a260c6f6817d1be30424115417d92ee29bc54e81891bc602944d58a2b0f3e06440be89ea9bdb25dc5378a9d01e303b46f189ab01e228aa682c0d51b82294c16c82cf1a0937066e784d100e6019466dca8913060d7c5574ac18a4e07724bbcdcf12ee260c1b08aae92ef13440338a8906b62aba268c4d11b81192661a89cc89a32abc54e82d903160b1c0c684d10212260c51582cd06c229bc324822689a32abc54e8de314de134401b898306c2373a268caaf153a37b45448cdb158213441948de314de12ec0c5818d0bee371c010835314a607044e68a3d00ae08f401a81f712ed37b65578ded1b9d378e0218de29bdb2a741af835b130629bc01b8de3874219426eac0fb1455371e0c5818d038601cc0104d2f898e00d4697497792ee072a6dbc2d9058e089a682c241046607e443b4cc98b3208cc662c5a501b5105620a8403069d32be2fb8c589817115c174855c94670dcc03389bd06b62702369ca330d8a1a440dc86d294671bd4512c1ab0d29211642286f892cb289c0fd8a188be3062c0c48cae87ef07e41028a4e81ff138c63140f99bae08aa079c0f3005e040407f80f912ca01844c940f3805e266407980fd136e01844b7402f9b8200bc2f8837307ee0b1c16c820d044926e64ce89a706b6268235ec49f094200821b9c4c9007a0dcc6ea43f785b20b1c35e83f689b30ddc05243f7858e0b6401783f709b206340c580210dba127c19485f1005e0ddc0fd82010bee028c51982cd13720764605835b144a290a605ca25148d26e610089b906b628da519c5f7142e28640ec8a2585220222363cdc7143d136626c82d9058e1af60e0822489b3269c2f8802f1b820b641638db709b2289c35e822505b2062c0c482cf031a132c01d81d90bee008412582530d821b1c120828d01111af60c889e7007205fc1bb80a289b3269c017818b031a289c26c819113ce00e436e802089b300bc16c818b058e06240c686bd09b117c601785f1144a13946e08a330112320c265803b05260762519c02f146617c24d6c531135928ce16382d904120892512caa10a622a624dcca6b040228d2422c1ab0d31157e097855e8cfb27241198a4e8c8328cc11989b88be300bc0c5818d0be22a041948c83038200ec01045f1934a17c407f8a248be3292c2f8864103f62a62320c02f031606345128c830382192401d802114ce1b7404d8a9906b60b322f8cc35149600bc16c818b058e0b3c0c68241138a08cc33e867b09b300841fbc03b044900be01785f1153107ae04183f709b505960288cc909b500be2f881eb134e2acc4bf802501fa059426c802f149e07e402884db0b86172462f859d01060d6456789c9108a17dc023804514d6190451d402f8652062c0c681c309ce0084023804514d628ec0ff802f0b7a167442289c906d62b3a422ccc519a9136616c818b058e06346f185f112fe059416c81eb059e0dac567824509b2269c4e48ab313ce29ac4228c0b149d211618f80a9009a00940df84db0b8616041a88115140913660f881f91a0a293a0b2c5f1134e07ac16c818b058e0b3c0c68a851bda090c6f18ab3150a13644bf805301fa0094535835d144e0594041859b18be190451d8513031210d416782071bde15ec4f3819110890596029818b03fe28ec55c8def13ce05bc040859918ee378431183e7140a0a240b24def8316062402282770302051a6f6c5f103d62acc0c683b701d627226f5ca57148e0edc4dd4dd38ace301a6e8c025005626724c3c3bf186925de29481dc8c8307fc01745f586b20d7466d8a8489bb149c31289c883d717c416c82c7044a25dc4c389a701fa00946e68a8500a607ac26785f709ca011455c8a4f13ce07e43208083140a16646e98c7707ce37820f5cdcd150a014c07e8025157213740f881f9149e19340f58d23139208c450280a90c46169c2fa44dd89ba014c0c580830b3231dc3118de1140a0f9c6e849878be225fa4bbc18d031619241ac8cdb12fe29ac1ae8a848be30b640c582c7031a17c44c38deb1bc625ce1ac8cdb12e60d841af8a7492e725dc1ad89729bd717c416c818b058e06344bd8de38c9208924bdc97b06c2299a4c3c2d9058e261c11248419bd621024c3c5f1130e06340c5864906c231562988a70959f0b64167818d01d631541a945f18be214c456749ed939e27b4505862f022a05ac52b815904fa07ba6e2c04d009e31744da4aab8a622a322f8caab0be2373454a4a759b9a298a2f8c98f1556320c2f880fd004a06340c58649040a014c041859d0c7e371464b84b914e937164c78aab190617c407e8205004a32c22f8c18d031619241028dc109f626740158531135a37346f18dc51342135402985f11bc137160158dcd1bc62684029895b040a061404184770b3637142f489930766) (ReplayFast.packedGroup 6 0x288c26a834b07ce30d40ae89b302d626d211fc18d00a601440268a47138208fc070418589760c7c048818500a61354041859918ee0d2c1f5854b0a9a25740de857e87671634310423b800208ec0768081087e10d4217843b01ee14c44e88aa103ba001461a423b80020ecc55580910102014c041859b18be14c4310823a87d711dc25d833106f6342a1dac3a3074a299a1d9c081005214c411dc221147d07ae0828c3482ab014400280231b790006017823b00d6000426c8091005e08ec035800101020fdc1d981eb02aa00944d64155805e012c07980910106166429383b10a2e00bc025809109ae03cc04185990a4e077c63b859b05b20b3c035824300d203540028077010206145468a0b12c20c841a5847707d6055407381111bae109c53841eb805e012c07989a7149e2acc01281ea876700bc0028c83076613e454243b386be0eca000c3f7005e00140408001076a320c20383b315090ed611d802f00d201ac1fb804b01e602442f283b51342291c4ff802501061664293861a876b0244079802f00960fdc11d806b00d200042f280050b02035404880250106166c2cc859d0a4e31dc31f83b51996283a1dac4d5069611dc19080810a1e02440c2862307d6297465a815512c6109c1da4001805e08ec034806b07ee02442ec80010bcb2a145278a050b122ae2000c3f70bb200bc025800501e602442f285c90b3a020c0008dd1004a009c0b385f11329179604883f704761764017806900d6179452389ff0c37329c54945e5805e08ec034806b0122292c5008589154d176654c835f150116064d38997133626bc1af858884770fdc11d8a9487672a041ac836105aa298a11dc3f7005e012c00280f3012216041af85d900de08ec01280830b32167463b863f005e01bc508804b0c460ecc553800501020ed66eb8a7887670244321423b89aa0d7c0488081030a256c4c9823b0b3616642f48c7706960ecc1da89a51bae3744689899c8bb300bc00280810bb237440128dd71349176603b802f00ea13541af804b01e6024404185990a4e31dc1a583e70bb226ec65a827d02f6057a2ecc35f005e012c07980910106166429382cf05b209040488435059e198c6f5857701d1167e25d83308b0300bc025800501e6024404089a71392009427c80830b32149c2c08a0500de293c27086248b03269c01780f30102001427c804b004a024404185378b3231dc3118ab889f32a64203c35f06ba375c53543f787ee320a1b3c3671bb90fde167802f00da0b64039824100e2012c079808107ee03fc048840709f2273c29889c889f308ec2cc852709b218bc27c8ab289b3293c2988a5689a30d9c16a4407812202041ac82d51ba213442038361148627ec6f7862f13be17242ce8dca880f13446e889a7140a19f420344d193920d844de43f7805e01cc03680710096001407983f7138a0d6403b8091010213444bd8a01134a292c6c28025015208cc1f18cc513c616646e544d1934e281433e8025080f02a466285991bde372c4f343f78122012c039807100da27144d28a4b047602a4664423b8002335411d43578c36157216ac39f18c107fe525823313890246040809107ee07fc110802f00e602440ff8221005e0fdc0358015040a272454284cb05aa10ec1db8ab309e614dc64041ff840a07fc51d40918122263a163c0470be10b162038356810f021c661423b933205b44cb42398df21ae40d987168123060c04841dd87461942048c09103ba019403189f703f628120eec091005e00dc2fb822103e236e469189f504022812048c091032b001401b802e832732343c8417d829209ea08bc18b031a1af2077c18b031a12b42578020812303bc0488bb704022a62077c09103e2132c0ec8277044203cc0178065022e03bc3c8411798fe00ba077c96512d605a40fd89da812307c404881091906132c0ec827701220424017806700ca023c1b980ef13b607ec4f340ef831225941668169137206443ec409183e21362040ca9d012206540778a8900a6045c5378081147a00d4048835903122abc101817d010a020c0c985e51455064e209809082fb020451e8091155e080c0778a89022e29bc26383591a5903be048836b153902060488a9d032605f402289eb0046045c537809106b202046728ac48103024455780ef09aa05f401d898300a601144f58023000a0d640c585e70bde31dc2cf8de107ce02040b3816b02ba2822077c17d0076260c0028041135603b4077864882fb2abc0488a9d02fa06561bb898282fb024454e817d03270dac544417d840a135408b8a6f097602441ac817d1a3202d4048811700a61354537802b063e0d644af8185139a064c0768083005e166c2cc806900d6149c63b8a0914a637842988c4507d611dc0aa84268327014c08b8a6f005602441ac81930b323754041419380a6149c61a80e700d608c40ee8a5282fb014c08b8a6f005602441ac8a9d031206344d5817d139a04140698987070e01ac19880e714a6179c1188ac082fb045c537809106b2257c0c280f700a600ac041859b0b320ed41d985e918ee342c6f0411781220dc454e409189a2373c04889cd00da018466d40919b9e13440488a0900c601c466d40f1858e08aa048c97714de13440028a9d01e202444c18029004a28f44d584cd0589024654e82d9058e37c426880f11bda))) (q (q (ReplayFast.packedGroup 6 0x392116c22d04f5109e1e38ba484e309c416e4407828a069a1fbc27704510fae28f84b4876b165418c43b385f2034411541dd85ea07721d8c5011ab908b6169822c811703fc04543a58a9231b21b3c2e31b610d2e2638cfa86270c246a842cf8972134a162c2e70abd0a260d68dac847f0b946a7423b80ae334a082c3070209024e1748092846f017c699420f80e2376a0ffc44f111d00ce0198ce483d70be469d41dd88ca35220e5c1fb0cc5017602e8622832b0bbc0d1418588d6367a0b2c0730c710556223848a8297050c0d34117889e04b41748198820b11e46a1410388fa0c4c2bb408588aa0212080c475091103fe0648d8a81ef11c431b40f3860e22c2077c48918d615b205dc243048a02ac6b3409388ae066a048c4690349023e285814a810b02ec0cd407f80a20ec203bc4f300df138c290400180ee0004033836f032a32ba026c0cd0a1900fe0c1809e800300044c7808500fe0204026803f005e07b46f48a8106b6299a01fc04d1502013403089c5012201fc042804d00ca018c0258195010206240c6808f10fa01bc04680f303da034c110803e811f0c84048808106b6299c5258a01099231e40f681bf0cc60f8c4d285c31922278a037c87d011a1eca026c195010a01fc048808105b20b3c1b9806f009a00bc03280610482024c032808f148e268426b8d008127018451982cd136d023e032808f0d8e286447a8233011a1f0a047c4d5059a0d6c4dc8d01148502160008091010225fc5428195153201bc026802f134e01940308a4f13921384680407f80ee0dd41bb81951532024404082d9059e021403f8221005e01940308241012501fe047807f005d024e0488081044200bc079809300c207fc3e0408599060d64048807f03120634069803f870e299c25d8bb7006a00fa03fc09b0206023c08b84b301de17dc2988aa113aa1b7464040778002263a037c10903b9014e01a8d0e809b03b40ee80f280830054643403f866230f40e5402383661f62000c0770122020416c8189059e0004029835903da01bc1af836112f6298c0428005004600fc020897313be28d45388acf048a12f44de804d01ee08dc42080ff00fe05942cd85991486317c2d484e70c7231340e68c5d07ce09f4093815913f503fe0b3816b1bcd021619480910102371c0ee8a43020a088426b89bd146a189401485290c4101be029800101020d640f6807701220b641678a6b06ba2a1454c832900de371c0ee81050442090433e820f10ed01be54c835d150a00ac1ac82d9059e001401f823b0bea279c5598acf13920914026806f00fe05942cc8a4f0b52139c31c8c4d18ba0f9c13e8cad140901be0b3816b1bb62812029c001012202140378a6b0056014c5278185150a03fc08084e100a2020c0aa84dd0b3103fe0428053149e014400080ff010106160428053149e01440008081030a001407fc0ff03d5061619480850002062c0c68185147607040208020830b00040298085149e0244028806f14d600ac11d80830b32149c26d8ab309c6166c62f85e900ee06240e484c701fe083c19981cd007e279c09781330fb60b144214053810a000402983291b8e01cc11d8185009e28140bd8c9c847703b407b8c3513910616042800100de29ac02983291b8e00fc0c289e680a70204542805303d7088451d405380a601bc53580ff007e279c0f581018202289a0f5c053030b00ac04880830b3617a46728ab681ff01bc5358091010234bc07681dd153101be0488081031606341938043074a194411080ed147600a407f8a4f0386371c0108a85009601bc0418537140903fe01480ed00a2020c2cd8c5f0396131455b40858002020404280ff005600a40c2828904422eda07fc0850002020407f823b047e07ac11d8329067e371c0218a7514cd08fe000808501fe0ca411f8dc70086315211fc001010a03fc11d8091010208fc1448de4847f290c1d98051137a03dc11f80828513132468a423f9b7e0a2211dc081076a0244002804b00e601b4328834b01da0d9c0418a431a4a26f207fc0850002024404082d9059e08fc11d8005009601b4120834b01fe07740768221010634bc320828886970fac525423b847e02140008081047607ae0f58a4b00a20d2a0f5c2d9059e03fc0f582408697135c1a543eb938a03dc6dd862e8697024404082d9059e03fc6de8240847708fc0008091076636fc11d804d051203dc04142898b32149c1d884d8847f0214000823f051201cc07b823a851301cc6988dcd01ee271211fc091010a0ca46e38001008201cc1a5859b0b32317c29385a9047e37343108bb6847f01cc1948dc7007e0b6416783b3048a313414484e7047e01cc2988aa113da0dac1f386388767035411d434b89ce01cc041804d047e34c411dc531047508fe0268dc5138908ee21f8435085e10ec4e881eb154106161108a34810b000411d8085004600ac014808104420d2a042c091010206240c68085030a03b406981dd07d608842f783b3176d06160428185047d0fae1c3859f0769061604880530106166c62f85e9010202d41108621030a0d2e5db8dd7146908fe04880811502077408289c10442013451b80830b761882042c041007e010c00280b5012210fc21a842f0876031c04285e918be188451c8a35030a040450b4085847e062c2cd85f30106021407b810102ce) (ReplayFast.packedGroup 6 0x2ac0248a650a5629ca055caa3150634a44e3404980920b6c16480f880ff12dc25c8ac7154a13445484069957e13a44c38a3f00a207c455f84e90c7e1674012863b18ee136c0e584d703be09f403f823114e626fc4cf80ab14f6329c4fe806914e2299451e85ed07ce03b40bb8083004e2782538c5550aa229c251fcabf09d2261c31f859d00fe00ac1288a3e930f08ec0f88d2689d301440f884db09d22a8c55f807f04623252274c1f1157e14cc02884db14de13a4271898689d329bc27484d11585261e537807f046215444c3452b8aaa0b6c168855109c634a4120852a81f3344407c4a7994de138c55a8a951352088453c4a9585b60b2405a822b09a22a6a483c513120d13be1b084ee95270e241984a55949a291452484d114a92a3e2aa855100dd2a3653f835d132127064e081af0f752a2601187fb118e06ac41d4a858a622a8a534ca8306b629a2540c53115a129e62978ab094ef0fe469a405f949a017c5414a7586da286e1668a1a94e3138c2954a6f8aaa154c0e08327099a12d252ec3290aaa154c0e08a5d096a133c2718ceb14d714c45394a678a622b0a52ec4cb14ba135c531c53314a929762998ce7158d295e2988a8e94a72a1c536835d130108ee25d84b914ed014e27081f3047614a40294a4f85e21592525c5011431291e177819e83fb192410181fd1705190e09686430c45145628a83a4896715442594a4385ee360231bc6030c6d009601281f9199d28fe02881f9010528f62708c84947716c451cc629180d28de17780e08ef700443bd4a35819a08a2519ccd7090d08b617981cf04590a0e12c82828a070c542ba437f8a060dfa1efc1ff0a7a0f7a2afc2e503310b66184855e85130b9414440f185b2000427d80f0805300a45db46c780d233a205dc6c7017528ae17c8d70943311241ab49fb85c227ea50bc20103e62f0a508c6b9035a1a62507c83f141706b43ff4a098892112c36a4a0585fe0b72500c475110d27fe45781051195273e4e786f489ab0b8c26a49fb8c6a066a4fbc47508e223aa4fac4750f7d139e27384b493db04740a449df8382277a4f5c3050749101e17a840693cf02d44f1c2e10335277e0e2822693b713ec00047d3888e11143e9404380860cda49ec449088a24f2430c44b088e111443049d5890605443c881ad0f3d274622384450ee9050617b8c4681df11d4077404385ea0504021819e90cb1124225844710c9273e0d986b490d71124225844510d527362d8819a939323040d988348047008c3f881ad1061008e0dc802284eb132419a4137807204dc051425d84ba09ea050c06700760282138c27504e1271625283ce938336843d881b30f3d26f6224844711b926ee22484471271131661084c505b902460658090846f07ec11b494b8892111c222894a9373120c647879103721ec24dbc60308350d9603d8364936b11c41f749b388ca07aa4d7c30511dd26b61608576935708ac0228d6e89b30ba42d886550126136405a8972934f0c4c61283b08eef04fc0d3467d8cfa22e2070c4650349010607080408cfb1ddc3fd40cf819e04ec0cf45d38a7a04cc57141db860e150c33e85d303b526960c3883a934319941e685848bb3095c2ec88c6933b1064166499b865e2f620d7c8c7035e20ea2eccd690bb110ae17c842a8297119417c80cf0295256e095895a93330bc423149978bba265633087b293270b8c2ae498f825e30424c3c0e909d1260e17d85648d7b006400986bc92ff0bec16e497b844a13cc4bbc4cb0a19038600c801301c125ce27d822892cb0b9409587c3047d223e174888e84db0b9447a8c3704d9078e0f18311185d0ed618283b492c70f245d249618a662ea24afc4a9095e14824aec53d089e04bc618467d88f219f24adc12f10d124ce17383b0923323d461481fe8ac318d411f446388c61592291c4990a450a0e0a982828a0f0c04182893288cf119c28385608c87190c2d94283860e150c14181048263049c098858a9203098416e426d826609b247ac2e508a204cc0cc48e788ae04cc6bd45df8bbe1602421c2e908ae16c432a8842916300e40a3488f8bee21f661483b09087024c613855c9083041448c47db809233e23e1c5b30b9e09aa3e0c12d15b11ece18285d087d714741f5477b800a05222b4c2f70ad1118623083af086e0f923bbc15311cd0ed61da856e8d8f07140e182428d7b038c6d7467d8a8615c2331c555196d1946122824109ca0222324caf715e207dc57746438b5a05c2320c7770ef6008231cc30911dd18d660c83188c471144311462f88f63532312c45105c2188e09681988c43129c25685208c37003400f81488bef0ba404245f585d218d22f9c54302a62baa2f8c35b160d166612b85988bcb198408245d984a2225a2ddc06302b516a616982248b3700dc04f45998546231a139c27305b916360328cf289670c54259440788ca101a2c0c301063115b6169827a8967147c28e84b282c7058c2b2455f88f635421dac3b50cd90e3e197838e8a9b071c262454b945e28c412d45379852024a27cc555042e0b7226ec3411731136622b855c89ab19542ae44d38316097460644c7893232ea09bc1370041021e0438032898b097401044b385e63034610825f096901ae121806b048910fe18088b8886b0c0c21a406b80d6022221ac3011201010602084b50036)) (q (ReplayFast.packedGroup 6 0x6fc0de80fc8107003400a804906b20c9c055832917222e541af8af301ae060c051874d007e02d404141318b9216f40e58d1f01fb2e2c1048b8481af02ac1938329172201245ca835f15e6063c13389190f0e03f406b8b4a81fb007c006817f028d035e09584110d5d00fe055832706522e440248b9506be2bcc5c98359002a00345908109007d02ae02480a186b202841ae835b173e2bdc00a800d0306027c0518107041a082c5978b8700a62e3a050c3291739021e1b085f08107020c32e85930bea048c17981cf0ada305a041cc0b09f6020a02fc0a10be90126043804900e21bf40c7805f01562d3c20c861a81571e1c09684190d5d017e0248071010e1e1c48c80ab00be1bf41748457031e061c2ab8547095a127c00f8015001a006c1df864108da14341bd83b10a02194c32e8081145a164c60985f508de0f5430e407180e22e92043c40f0df9020e0e782288093115c603815101fa017c37e831d064e189c3148c490b62195404185f5012616e46058123016a012427d85e70bde11841d5866f077e1a2427e80b708e6021c29d8747045a095439640878986021c2bf81310a22035c1a483bc82a3017c0a886290b62195404983891815054622b8c0681fb106c02f86fd0c52020c07e41378b66183c1ee412185d60c6a07ec40f0ee903e6182831881571a2c2cc874c814330a460540838b6219542fa83d90b7101de2a8847d182501c65178491092628c4609406f8a6e302a02fc327172d01461438284809706ac3f440498982064201ac4f30a461432013c0350665009602884cd064e15542a980251902009c542804900a100ce2968ac8804f00cc028402580a2012454d802500a2012455487db154a14d452684cd00c2279453784cf04ce012c25c81fb1a4e18f431d863f0c8e149c63b859d0a7e072c65383d1138e280c68b8c7902f60da44be8a8300be009c6f0808307ce03b4363405d85d2306c605405180a201c4543805d00a2012c07c405180ba14cc038805114ca2a2c5438a57004a08844d18031150e12ec0258151070e167c2f585e90b4618f46e489c30c9a29240fd8d2680a3012c01285550aa60704194806f14da2ac411084cb135201dc25a803114a2133c2718ab5046a01444c0803b00ce0db4050812103b101460fc80fd00a2341a037c5550aa201bc0e080ab02ee01dc2658ca906da04da0bbc04b03f6081453a89708157012c0e080ab14ce132c03b8a5c815718ec29381c10a622b0c265807714b205dc566405d80ba0544055419180622a4a0a8c5550a9e25da09bc2051309046608481a480ff0b34518407180e22afc5688a7f00fe14cc564407f8976012c01285550a9e154411084cb0a1a26c41c380310662179c2f585270b4637244e9864d01d22984118823680e314c455f4061808a342202ec43d085a0ea411083a6809701c4030804b00b901ce0a889d50f7501c6030807106be0d6c4ba804912f901c60258061023225e2030c02500c21f6c01d804b06b201cc038810903060292039ca6915350186025807300fe01840328a8305a20b6c12089c70aa203a41db8aa280ff01cc030806500960d6401282db0592060c052810900fe04dc1ad819106e608aa0c8c2d105b6090452289bf046607ec43b413780e601840328183004a0d64052810914a2272c11982d105b6090421682c9034a20ac4d48a29032209dc4f4407f85a20b6c120802513862924119887703f62a1a039c02500760d6409b4071804a0b6c16481d9099608aa025c04b00e229e4536407180960d6403884ed067e00940e08073099a1f6c5378d1700ee099c27183d100fe14c45518acd159614d429f86450a4e05de6538351141901fe52a852d14b101ce5478a6a80e30cfc03f823a80970ca42aa82db0aa60b442a882d703820c7c0bb84bb06c201cc03b84b5099e138c0ef804b00e201b4033834d12da0a2c123896712e226344c4827f047a06fc47f890303c214642a08cc683bf05dc1b081c100e601dc1ac820712e2154c2aa8329096a138c4c6897d004a0b4416b835112da0a2c13f898912e20b6c168824303f6077a103c025040d01ce0bb836106b2132c24c84bb063e0d4c67f804b00e201cc033896d12e226144c5896709ae2a3c4c484f1047a26340df853504fe125c2e581e082ef00940bb898106b2019c103c03b026f060c051412185b610f416b8439020e04240598021026e3284090417786b2009416d82d115362aec1a88a0702ee2ebc528827f151e2ad412181f903bf08d4479417785a20b5c654828a82330d84541804914c903e61b582cd145102ae54d8533153d01de2aa85530652139a034c5510a410176529803380922a6a012c207041a07c455f802512e201a452280ab1492297c52d8361097600ac16786310c7a18ec0b385e918ee01dc019805d07a227744fc8045023102ae1b08a1b06d62932034c025157e29341b882d514c50096012820d1321009655f80ab04762afc03485270c7607c468d802481572afc03485270c7600941af8abf03e2325c25c8049154901de25d83611971009655f802514de012454184e31509009655f80250aa22a0c2988533154601dc54f402580d2149c31d85c90b3a014455f84d701560d641b580250a66268c1108a8a815708ec0f884ef14ca14ac535406980a22afc0f8806906b20d841af81cb09b6) (q (ReplayFast.packedGroup 6 0x3600f871700e2006c33b800d007e0644351403f836a1a6200fc01f00360d2a00fc03f00d6007c39140eb82020e9431486550a5e1572071c44b020202862b3801480930b7c18c401b801a006c024871702ba028206bc47501333564189406b860a106c6a58626809300340388d730659006e00d80490e2d010623e85728037006c01fc00d0df1006e03586fd0036103c04c8405003e120c240812701ae1c8a00dc24701c610a4020801f001a056c256849f0036143401f80c919f9038e0f5824681af144c145409993a2006c1a440778a260e92020c01f00ee189c330804101321ecc39d409985b208dc12482a70e61010602081de80ef11cc03b801b1412122a03bc23b091501ae006835102ba1c5a00dc3bf01f9005617080f8801b003438b801f002a003438b84730131005600d800d00ee0b4403580148133035c006871701c6121200ac7171422026400a40d78c4e198439183130dc5006e1578015003602660648c3301ad006e35c833f01c6003438b809902b6122c3138c490cc2005403b81f70e461c1418986e31926035400d40e3802a003438b84430892112c22381eb0d9a07dc36a40d7802a12b424f80c9188208dc523850d07ed010616c834c8037144c1dd40158cee003438b801f0082003438b801b0696035c006871700360d2c00a4041801a1c5c00d834b095a129c24f84b11ad201041e380eb1659035e6b48c1d001a1c5c50481df03de035a00dc07700d60b4412886e2802b01dc00d801501c6003419485b5078e2cb45d183b717310aae23a831283df0c2428a406b80ee129c0f7830d04260aac14b806a83df129c00a829703dd0b461868c2e8303032411240d78d82035c39c417b96d605bc58f4177861e15d204cc00d013103965fe853117e5009e184851b01b218ba006c00d082e104c0bb849308be1174072400d9b1e105c2098177001a009c072c331059a05ea013c491004d00366b4800d00ee0e4c391801500360394289818101d703ac371418180ee2cfa075c0d90ced00361778d47091e062400a800d0036312c07582d10302304c248810f0757104c0a843a9881605320f0c44f079a04bc1ef4027804e0782145c28b13d50e9e5dd81fb17650cae18383a4864f06b408cc119051103f6195832701f90d4e197835188260b3203bc62106a201dc04c43518c4202643108d6d00e2105c196c8450d710a1e4e68628848f0cfc35c423b848e153c14341df83be1e3a0adc4750e4503f6234823a8133007c38b408981320f1200fc083003e022414e86f904a61b7201fc15d0e3a1bac01f82e70d72292c382815d06560c9c0658469075e13ec50c401f8d320054041801f02b60cb407e80150106007c0ad808902ba2dc2196c329065a11fc1fd415d8d3206e437c40fd81fa1bc2044c30f02420c3c041801f002a31cc0ae8299189600340a38351094e0ab404486dd0d321ae437880fd08961bac095825912ca07cc5a0435198962842123c443048e0624609434b8d3206dc33b42d79b4a23d2041c0830696106411cc483078a2e92050c32701422e5a041c34b05ae10442048239055e1c14140871d088e1404388870b0df211c404185788473120c11c434b85ae120c116834b04730abc11c434b85ae08b4208834908e6121c31485b106950d36360803f0e710d2e208870b0d7223d415486ea8693112c22286d0867f00fc38e433186520c9c1988bd306b60cce1af8afe85af0b5c15786f885af106424183c908120ca416b871109ba1bf2198c329064e2f340438be2863b180431642eb86820ee216bc1bb0ced0b563028484859f159c18c428b837206cc34942878892111c3bf4285890e310c144427d82a6190a123c44b088e1b32121c37b1a7908f629e8b52846f007c00682f9046d08ee06583a8846f03244d9814d033d08d605a8390845b11a40f5420785fa069a0d0c469034107de19583270a16033461d41278a9e06242358c128233310c20d40ab8c5217f46be4027804e304c08c8a2f0312049c205832714fa062400f800d029202ac4f74119804e304c0c0832714fa0cb44f783e501570f64385402786520c9c16b82c9004a2a5c0138119015605fc546899d146102ae0128a41064e29fc19689f107ca02aa08cc18104f5009e1938a7f003e003401383d107b2081c4f8814d004a29041948a97064e29fc253801505260a9c55f808903ee0d2a013c32714fe130c0128a4106522a5c2a8801f002a0034196822d07ca103c1ff8235028e046401386a70ee21dac3a185e90c7a0a0c3a98abf053a325c10180a3132104661948a97064e0b2400a800d151a2ab408c809e846b00945208267054e330455f899104060d2a116c0251482129c00a82070e8e0a4c1538abf0e5a02240fbc1f714c1081e0128a41003e00341338269029a27c20f0c32b065a2b4c56a844083bf00fc36b41d98c5219540ff41bd8362121a0c8c1b50df101de0c4845f00ed05ee3b7803f0d9105de00a800d02a30ab40514131861a31f2093ca110e2d04962948d1e81fb054c38840d7836200fa055c3d904d21d1a041c4d50c51012620986fc807f01c4024835906520c9c0558b9117262e541af8af3007e020c20d86290b6219542fa8c0b030613ec0168123016a0c9c1948b91063a0054006809f0146041c5958059015204c406b8587024e0494116869e81af) (ReplayFast.packedGroup 6 0x34e174887d048901a600c81c5038201a40c780d303861d9c35084d90c5209142db865f181613ec604873f12321d7403d83ff0ec603dc3b0424588ae07140e08093047e02d460a873e8387070c16881a10aa2257a034c245095e12a40e182ff05a201a40d042ff803212bc25081c503820ea4362401980320ebc0c780d3075e00641e882c105fe277c27d805d06a90f4600c86bc875f006425784a1038a070412286b507530be44ef8225050f03442864019838a07040c080190d6907d62a782fb13be13ec000801d813e0b7200cc1c5038e070400c854f05f605844ef82250e0213ec05a8455000228144fd4019838207140c0809d0e321c4c26c84571471004e18a82dc8017002c009801d003227ec0fa844b0c8109ee0be868084030b841f2418185f206020fac45513f5027e16083a903ea0f2404f82b10e4e1aec1d782b10e5e06cc16084630e56114417081c503820fac18a8c1d044a280439480b5050e055204fc463075e0ea41e4800b003a071c0e086d302922d5413d809e83eb070c0fa81f304022f221e4c3c91aae092c36f43c9855a1b621d4c281048b19cc12b86f50752091418682510dbd0ea61d4854f03430c340d043a9875e1c4c1e482db05fe0c3c36f871f07521ad21e4c1b10d690efe12b82510e690ef62d883b38c520552042c2e501090eae1e78d3e81a7002c00c83ab02c2034a1d7ca4300f90eae0e281c105f608921d4c44b0a290e9e37a867303761c4a19fc09d0de905f635a86e70386002c00e81c102fa059c0958147168e2d2414e81f30db105f614f8694813b100419f8317013a11f420b89ad001600740e381c1081605f219fc33f062e0aa404e435584ae1a3219fc6b5144a0c5c04e82930d6a0b8438683df0e3e0c642ee8661020a1bb215cc3d10572257219ec25912b908f617086350c49027e11e809f0d5908f61de833d0e89081e235820683eb070c0e083a6834307140e382ed13be276c16e41618a160bec4ef4151939e1c4a04fc69d02661a4203ec417013a360c205809f001600740a6807d0d3a1ab40a882ad0d350546358853d038607040a8845b19461a442e9813316ae07d45ac41518d6212bc25081c303821434354850117962ef40fa8b1a813f002c00983aa80fb002c20b809d0026104c0a8809d055a004c2548417013a01ec250840b001600740a68413067610041aa809f02c20b3436c807d069206841d9873d0ea217cc3a441a18eaa1e2c2f98780813f0a6404e407b813a105c005801d05da01ec22f83a9091d01ee0d0801d082e002c0a38d830942004c0e0840b082608f419d809f07aa19cc03d8b890d39068604e82ed1b06013625784a1038a07044ef804d0449027620b800b003a027422f833e813b02741d78417001600740a3840b077e06841e4874483430684097833d82561b3a0d0cb530a7a1c1a04ec3af013a360c34681a108160ebc6c183c90f11068620b800b003a102c0a681a11b061df43a784170d621284005833d0f1204bc5a58413065e1db21d7c3af08661ad40d586f48867105c34a43d583822bcc56c8c9915f60f643a2423d801600740a686a50eda1d043b4812f0479027604e83af88be105c005801d067f102c0a681fd85f2123a04ec1fd082e3234076809d003a105c00581471b0612a425080130816100420983bf06aa1c6404f833b067e0ef41d78b530a7a1d0219fc75d067e1d121dfc417077e1ab20fec47d095e12a41ea409d81da105c005801303e202740e181c1191a07f21eac57707aa15ca1fdc73f12661d620fec1fd0c922e3c0fa8b8687ef12bc25085b505f214344ef43eb849e094c158872487cb13642ef433f8f121b3c19f878a87bf0c1438f426d84b209b21eac3150a490f460ff85e300910f266c186b50dce246438c43bf9b061a7435889190d210ef6096812f0d850ebe1de812f075e01ec3388679077e2d340d582ad0d050efe1af835d16b90ef633f86c300f606a43e043b380fa04bc1d7cadd15b60d6c56f43938cd617421bfc2e503561582122c1890a9e0bf46104237848a08dc12043738a160eca1abc547089e16121a8c38d084a0f7210dc21b06fd0d36238803e8107084c041434b84263144041c241183e020c112434988fa0c3c2bb433f860a0cc60d582df08ae158210fc30501dd087610e821f05b90cb60368c5a8653116c1e0849485b70bc418d42c989ea02b41c2400d801a1532145c00d0989091e00683ea8477003425940bb801a02ea11bc00d1bbd08160068d868117003404541f9801a32220fbc00d1901077e00684b4804300340104197889211d41ab4191879a057622783de82b711ec2cb403d807a0cda093c65d0b260a2207ec5950b0101fe02380fc80cb145c4834033957e00cc54b806513220d7c03f406582b6060c03280630306009416d82c9155a049c112406595ae00cc54b802505b60b24219843914260fec1f6806514c216241ad8a7f155a0dcc113406580662a5c105806511f6028c1ad803d14fd056e0128201148100ce55f8aad02b62a3c56880330aaa153c2968ced159100ce1cf803282b701fc53f8abf06c2264466e8a80824f04242cd40fd87c6053207cc12d032d020e00684cb1bbd01c60048c9a80d7272446d401b80362bdc0fc8b8e803708140fd8af0801b006c38b8083001900fe222848a803f183c2ff401b882e))))) (q (q (q (ReplayFast.packedGroup 6 0x111c3b942f786d20cda168c287030a01a4384871b19ea0e9a15ec44f07250a1e34b82870d6d0ade192832309120af431382b7056a1872143c27108e20b4414382f70dee0c74384838b037211c418784470e361c0c6cb839a87170774374431d8372112417182bc861f0b7c15ec3250646007415d82bd19e10bde17782f7091e119438442f788e20c7c19182f718821c243818465088e30fc05a82f585ea121217bc12302a619d437781b7083606dc31585ad02ea0a5436d42f5863a0e32168c28704e21adc16881b70e1226cc33a42d184e211c4190832507e2163c315841a8593111418f8325148e048c6664287826e0c7c19182870e2a1adc0db84710372111433a86f718821c0c164838d071602d461985010e350b2618f8325064217ec2ff86130c1e0fc40b483dc850f1adc143871b089e04dc19283210e2a11c41c9834d0dd2189c30983f102a60a4c3774287863e0c9423582fd04e211c42228a33061d09c609b8714843f0c7c192832304e104de10f813706921c8210fc137050e0c7c192854905a211e4164818708a20bd4305821f07ba150c09986ef051a1ba2164c6b70752116c16482d108f204dc1438413063e0c946518c4102461bec33a839f07ba1a5c17b861087530ea438d8703059204dc143831f064a0ebc2ff860f0d6e117c6598ca2875f0c7c1918d788753363c09b42c985a211e41908323075218642c882c887530a1c22782d108f204dc192832107de150c6c782990ead0e7e09b8287063e0c941908ca302460a5c1ee860b0c260fbc2a186ee85eb0c94191854908f2187210fc3250642087a168c4010e1d0a1e205870884e3113400fc38d003e0f7209bc6f7082e0e6c14382f505a204dc22d83c11b2a1c8209bc2710d96102c09b877285eb0e6c13886ab0782116c6ca82d10d650a1e205839f08020bd43c1878d08f20a1a17ac2710e06365c048871b05ea0e9e22783930dd10e7e138847d06521c0a1cec03308810e6e12b8674850f0c84191828685ef17e417b4339869e316c24c800506710e4e18f832503fe14f41ed421f843e185217bc31f06420d92138c31f064609c417b871a84e309c40c286b684e30e4c22a81870e420c142a48325064611ec138420184020cda1c9cd2b062a093c370436d862a34aa1aac3b1132a194a1a5c51307690cfe0d5823c861f32cc24742f785c6114c17b42ff85c6114c17f4137863e0c94228812d026e027a168c3050ba2182416842ff863e0c8c17bc5010bb50b4623d832106460b2628983b8850f1ecc2898d5484f7140460542718bae0e4a0bac07902e9091e17b8162838f071c416402783de107c013424581c2090e6218084843f0c8c192858482bb0ba450c414783fe057432e84210c0600fa080c39f04e903862238100818b00840a3814d018a03820d2c2f90349082618a8c2e83cf150c10f41a18412079a005c00b0341071600581c48463002c1234205801608120efc00b03bd0086005802080b7016c26f422f85ea024210ec22f033d0176280805c83a711246b181fe823f047c220400d83a6003202ac11500aa15f2100c00518b507d619c833b073a0e541f0844083cf00ec68141c7907a07fc41b41c58316081407841c38512310c07c41c1910a21fc0d7c4530a02090c2ae404b9052012c43d41a18622084c12081e70a9e0bec0d08205031624020d0c2fb0a9e0c4410980f118ca0d2a0bec0ff14550546012821c81f306b407b40d388a203e204fc1ab0c4902761cd82c880fb0db466e404383ba010a03dc02504e101be6d081ae80d304fc215404d861e31ca00ec2cf0911006617d850b1abd002e0fa801900160fdc00e804d00de070c36f401d85da0bcc1fb801c80330064005401d80fa054200cc019003a08c4127806880df0cfc1d3401d803207140e0818102a201bc4ef804d09f6000400e406f85e601f200ec1c5038e027a00cc2ed13be13ec000809d079201341fb807b003a302c329866104a20b64347400b838a071c00c800b05da277c27d800100de027e04f816080df12bc25082ed13be07140e08225050e01ba04ec1c5038e154418782dc80df01bc39b80d300f70944346406f838a07041768225016a277c27d806f0d7e013400ec2510ce1002e00c81c5038200744ef822918120bec17c800b05fe01a61df8682801702d435a809d00d20934181807b019a002a03dc6b503821a34100827a80d31ad40e08068803b006400e817d013e01ea0bec4fb000207140e3816100f701ec12783bf0cf505862a7897e80f7093c02682f3038207140c086b500d31cdc100817d0e65007627d84af094201a400e87670342143200ec22309f600040e281c7003901a627d8019038a070411282fb05f20bcc3b386c50e7e115c605865d0b2608fc35087350496091200cc1c50382006403481c305a20604362835502c203343b3822509b2115c179807a86ab0bfc25784a1038a07041aa822505f614321aac1c1038a060436282ff09f600040e380b5044601bc3b3801d8a9e007217fc1c1038a060436289df0452302417d80b5019a1d9c04985b70cbe0fea03dc62900f6301c3b142d18d060954122c2b10e4d068605a80d100de1b12069c2ed009901a600c806901a60684176854f0099034e0e081c503021a8436281f50ece091406985b70eb2197c0668973181507d60e281c703e9) (ReplayFast.packedGroup 6 0x12e404d84b5850226cc14c82a3096912e60fc84b909831ffc25dc2ab088e358225cc1ad088e035c41f44b78fce06c43ce44b591e22394456833d117906f662181bc89670bbc06481811356291a258c865133221821dec473077912be3138c4907a9101625787fe86e723c449988ac842f0ba410b4239907e09ec478421785ce20b20fcc4050471075e1028373045608a410b81f903ae077a257c83f064f0c9c456430986121faa250c47302a911be289889a84f306b4237406185f20182122c1b10489051e13c8146866706e4199440780e60542181c213061a03c4176807a837b112c0de42d586060c1444d423d88920b8c00e409b85aa08f404d84a111220e2c44d42d5911a08f6127823d088e230211ec4a10136368c24586270cc20b64465409b813608f41278890847b026c2508407047a0b5444c423d8fd6337c4458c7306020b042318893047a06144154407849e026e04d84a1137611cc46088c907a7151c1bd848b0c5219542fe8501076209ec1648da91afa156415a8831113e02d42c2840707a6230a04dc073111a337c04d40d3906208fc44f409b918211cc25084470916189c624851707aa0354250818508e6111c24587f10c5216c4418823f113e111c241848b0c4e18a462485b10bfa20c428b824b07aa21ec11984af078a026c08580b51b52034c27d8569118512be0878ba30b1a2e32256c447088a2062254c2e10b01128625081b9094f093c3f544a18942008c4dc88c9118226ec28084a71366230a253c473090a18a42fe8d7d065e101416644a19372127e140802281a3285c5db40618856034403040f391aa03cc2e8407b80f6089224bc2150165125611584810a19123e24c8cee81cb0394297853317e909960c585be83ef1124223881a82630c341768c93026209946168c2b0cc607da132c30d04261944649801104c901861128061090308ac265822488ff11cc16442d788960b5a23cc6370cd511be01f8c43022d11b606c888c80e701cc202846088d314b45d444618906258a226c2e3149510f6241842688670c1418088bc883f069c41f43fb9186227c47a883087ef1124225885e87d7112c222883687cb247c4a988f510e90f761ee87d487bf1e8c47a87c487bb1e9c3e389190fad004e2a8821300250f6e280899287ab11cc1dd43d18bc2180c0aa43c98fa6069a199c305009109ce15a8356828f0094139408797a6021c1998bcc825f04bc0a343bf85be16021d7c26102c10ea649c893503fe243a1d3c445088e235a039c483074e102403943a788120e9c6b489b8874f0e7c1d387ab0b6a1ed402689f50f7e111c04c43a7836e10241d2c2510fd50e7e20489b887370044002814c87270bec23142ff85fe17221c6c44b088e218a1c5c447034d0dce284850503bd0da623980d906cb145c1dd40fd8c660b7c07e4265985a0992138c2710f71066e172819a819f0be4067431f85fe0c7a1a5c47b07690c962a98c6480ab0c14475404380860152001c04300050c8e021858a8643010c2be431f8086187a18ec043092d0c3e021857e85ff010c2c342f78a662af217ac457047d0b56171827485a319546b542c985ce292a15bc44b10dd05463dc815104e3095c46241519ad20542131c8430c5105463dc82511129020e60f82250106098c0a841a78a2627aa09ec0e7166104ee10983728087010c0d3870e8087010c09d86f7027a09c42258471056d069e1ff813d0e1209c40d38473007d069e09d86f7034e1c8466f86ef060204f4021828785c20b3a09dc287062e04f409d4287834e1c8213ac4731495087e17d8c1d04ea158a0d3c2710086112c09e8325064636ac51c413d808609c40d681b30dee0abc34b413b8dee04ec02182710896121c3138177189204f209dc47304e1024617c80c9034d010e09d86b7012209c410f870f0086102434b40438e1e112423a8549063e0c941908323050e0b246788489056a18a432a855b05a2310450e8a2106d2010c6308a150b06275c13486e885a31124244862d0bf20c7c190867506ca101437d42c9836e19d40648c3f08ca11d41644287850e112419284750646152467882b5032e0aec15ec52f07490a1e0dc86f6843f1adc0c2871a827f0b7c1a5413d8a1e04f209bc3010039024635b813b030a1c84048870f009a1bda048c71b026e095c38a82ff08921c3c33a8703027e0b04048413f88e611fc2bd850f05aa04f61908323077104ee35b8271050e0b4418e813b027a364c238831f064a048c09f830f199a1dca09ec28705a20c7409d8d93024604fc61980b5043e1c2209dc71b071604ec157813d08e20bd4342831f06460af217ac47107160c7c19182570eb60af624286290bfa0be46c8838c827b0abc38d81370ef20bfc3b2413b8e360e2c18f8323024604fc09d8393016a04f423882bd05ea1dca15ec13d08e20e2c1cd413d826e1e1410f8778827704f409f8137057a04fc09d81230716151c18f832506420c8c238839f0d0e1d7c0dd8cf1143a0bdc510439f88e20e6e18f832519990e4e38d813d027e04dc1c982bd857a1e121c9c13f08e20b261648708863b0a1c18e80c919790e2e09b844908a61de218ec28705a20c7418782710e12364c6198123016a0c7c19283dd0c22180463a8702861f04dc1878785089a1de215ec2bd0e950c76384871b0192362c1d3430f888a)) (q (ReplayFast.packedGroup 6 0x5c61c681a682c700ac012829911b211d4015817102c612e20b8c47502e2107409088b282e301440fc88b282c300ac0b081b9118205840158475004a12e446c829902c722cc082828302a6150c33388a30b1e077460788d682c326f4015816100a22374314865502c6230418282bd1325058e01580510c4e1984082829911650586015802511b1048608281530519034e0a988ae80ab14f44c7405188e21222015c0510372120c1298ba5078e0f141bb837106d603b41ac8afd172e2ea45ce802b1961014602881b701da10f2028c05500a204843d88025004607742238281118a230c4648471079a1214314865507620ad4069412180aa014401187b1004a26cc140889f118a230c0f088c880ab048402a82a3004a057c4628161115d0156090802500a2015446287b10192111c23884890c5616b444f8265040e048c457815302e101466b6805082430a4c09040d386f60d5a02ac055088e034a02ac447077a0152090c051004a048414c88c505f2227c0b18265888e11c424486290caa24cc4644121804a111c090829901a711c424486290b62034a090c4a1088e18a42d8829900ab216c11f891080a3014412b805480930b54024405584ca0484028802500aa06e418b8447086609cc186837304e211c400e82e3064e1f5a1b9c2130192305c1298886864f11ac6d9430d849e226a139c4330372111c1398471003a0b8c16f891f05021f1a139c1b90f72246c14089b312ae0ae44a74055804a014409082650526015422384710372122431486550f7e0a041b9405588e60154139891b051e094c47e427383720f440244265804a0144090844704ca09cc238883f08660b840dc801c84e706e4438892f05c216042f0860309410996149840482430484028c05104e6232a093c6270c521984624812680f309940a6405180a209cc03c81b70f7d01e601281510f7e111c23884890c5616b414c8079055a221a03cc8bd02a601e215dc1530f5d0a362a183f284e701442038475088e073a093c447013d01460128051024e12d46d38943088e1214314837b0caa0a044d98947127e0ec41e6827283f317943134127824e009423a8447039e2312093c051053211d422381f9090a189c33082ab020a049c44541f9804a12ec0938894839f121431386290cc2312404fc54906f6144c2b585d107720fa415d858480a3009402888eb03f2232c04f815f117a05860a98b70813f0a342024051804a27dc22380510046122c31386611892231408288af05560f4c289888d119205841dd40518a9200944fb8447013e12143138661189215ac2e8851306f6014204fc02502b627dc223809f0912189c3308d5b116d056e0d68838813f111c01289f7091218a42d8828d107208fc453409b850620ba028c3b905760fa430e4025813e1fd4039809b02b6073c04f82810426032417c822b09f6009416d830d11b9009610980c905f208ac13084f3030200940c4831100a230ba186c1b906cd0b6e18088b2850f28ec144415b8136027c0ad8d9d11bd056e04f8835039e120c04f815b00d6038a0e7c15b013e23020b9c301067d056e0ad809f098605cc093809a82e7056c04f84b882b7027c0ad87f480f301e40b9415b80e6027c02688df0136056c093c2ad0546049a0adc4b1013e301c2898629065616c4459828d028720d411f88a28243111c0dc81a6813f01cc04f8d9d013503f623980fd02a9027e04f81210286127c04f81210fe20e2c3ff41438ffe1ff43f884750263111c6b183da8243013404d830d05b6027c3fe8501013600043fe87ff05460a6415687ed0fde04c4173815a813f027c03940c58a26085a04fc12102860484062809f013636740e7426185f2032460f82610a19073e31985950c4e19840dc843300920a1c2238181039e094c0d38886850f1ecc456426185f2084c06484808303084c0c04121888e048411cc473090904860628121115e026c31386611b3a356c465414383721282062c09b013e0c4417c821301920a4c0c08083033e009402280df04ca031209cc1430272078e06e80df0041020e188818905f2084c064808318a1052e17c82130192052c0c08c1f090235bc28684f303c5058606a800a813f048404f80230941027e04d8d9d0c6616540908023064e027c2198049050e20b412982a71051027e193809b042604840118311013e0bec00580d501be12bc0e2850f02c20c94617826103d2075a04fc6330b2a18a432a8239013e0ccc149882c864f18a42d886270cc2048401184471196034c1498d5b115d027e2d88447013e08fc14983ff1149048604d830d18960482093c21309650486026812701360c341d9883f02420c9a1d9c30d07660b6c41e43b388ea0c340d68299024205540d684470c4e18a433085b1047e356c44e421781aa0f52093c09b024e06b42808001009a20fc1518299042e0ab4417813102b70c1c06a815a824f0134093883f08ea292c1518216824f01342ab82a3076611d41b9812711590ece1768843076507e60d6883e8137026c02681f889731fd40d6883483f312e426081f91121130625c88de83f312e40fc84c109871ed40db87f48983130425c87f4898312e40fc81ad106a11d4155866b0c060a044de8484897312e444d84b9013611d4223829911160c1c24286270cc211bc2b744b9898207e425d81b70f7e) (q (ReplayFast.packedGroup 6 0x18341a8433f8f6e1ef40ecc1d906990076182801c864f10444714325912607fc11743238a2e11ba18fc947127e246448a42398c0608e2169c08f084d0aae45682ab045d0a3642a81ff10a109e622584471069090e44f81b3105908f6121848a847706cc1df422b88e2073a10cc7f7036e1eda0fbc411106d077623a8da3036620fa09bc8c9036620f209ac8c103761ed2078c4b7036e06b43d340dd917623c408288e880f724b4082895280c30a4c03d82a304ce0514030805101ba004c0fb847301e103761518267028a01840288213026e04d40648c1701b904de133814500c2084c0668c170546014406ec7f104a61fa203dc267028a0184109801905460144132813503ba12b403d80dc826b037418e807a81e3122c31486550fe2030e3fa83db0ff901ee3f887ff03ce1fba030c2a300a2050c3f8405184ce0514030855100a228bc12d405184ce05140158061002616d402840138aa20c5426982f3019a030c078801280a3101c13381450546086403082f300f602d413980510c5216c409a89e3107a04dc417407b862a0bcc10980f100f504d641888431191030e1798213019a030c175822b090204d4010421980c2099c132814480c3099c0a2854b00c103ae0af8b7080ef0ffc11d406180563074151806105a60a34219813708920b8c07588bc80c3099c0a282a3005630741798213080e033460b822b09f601840ee80770866094c1b3888480ef368c464815d106101860158267028a084c0668c1700ee01841338145042600ac0668c17183a094c44288291102280413c4077854622bc46588c3060e111403b40dd804a08f2061c21901ba0e0406180b2826b037c09a4075811a079403a431d8896111c3ef430d881e1182175c21305e6376206cc0d90f210b6e224844b0fc90a3645d828d11e10b4e457828d1195056e0ad87f8828b0a8c0a242cb8ffa06b441e42b78ffa06dc3de42b183de23c2139c449089620f212fc10d1aca044211ec02b0ff108ee22482b6828b08bc1278144846f112422288e2828b08bc153824b10f504a61e681290a72051419189b50a8a0c72118c411112508be444822785462234153825310ed08960d6882a843708bc54442079ac609ea102c4731ac507a6314834c83bf1124225884a83af0fb45ce40ef8a8603ba09bc471026d0586173820682830b0c652401b983a0504151801a8283006c0eb818504ca36d40b0814083af0744153801a83ab153c005825b01be07120e8c23d120a092c47c4161918e20ec47089af067d006e00d8d570036225c12582ad1105006e46381df02820a04132801b0a0e05840e8891d109206ac254833f0bba245c33083ff108107460a0828103be099400d85070435058628381d48037084c0a0816705f6002c18880dd01be2a240e28161064a081401081d7044a00ec0f481d10036220a0eac90d10a60754494421b91b6075441d41df857a231a0eac45506fd050660e8035055e0502047c31508ce075404782c3086208c410d81de83ab147c281417d859604d6169825f046d033e109817d05f2033c064819f04e604d40f14141918e0b6c158803481770bec1098227183e0c542a884d303aa02ec11d842f02810b6e129888285a3104412c88e711c1099618a826484130c5410982fb0016037c0e28161064a075c0f4851f04110af61278896851f10641e24273812e042a132c983085215da11ec253049e23da0b8c2d10cc9036606c87ea806b1fec2008035047a0a646b482ad0546144c13287eb0fde1fb40b887e884cb20141258800847b00d46b687fe806b1fec11e8034848f11dc6cd423d8fe208f40a141af85c606ba11ec7f1047a1fd417183b10cb61804280845308161fdc1a98d7c847b1fc43fe87f5047a35cc20083930fb2061c22a87ff0ff21fdc1bd87b308f615244d0423d86da129a103c47b134d07e623b837b05d5076e1c886010cb6302a0b8c25903b5058e1a487fe806b00d43fd416184260c441d741218fba204c0998806806b360c01a8120829735a41d28790806b1fd46b68d690ffa14045d58035175a14c45d441218ffa1fec3fa812102061fc417183b10cbe16542c087ee8287095c3c841218ffe1ff43f887f505c60d52015c02b030a0582015c14300560094090826511b211c446082db047a2372090c2a3028600ac012812102a2052c01584c28297057c0a5413788920b8c09b412182420a040b0c143004a057c01584b911b2052e0a58b708243050c01581211166228c46e833d02c1052e0a988b2824300ac0128865097204820a1c2990296050c0c480e30aa200ac460824f04b622420b0c9b311ad052e0a1802b029605844608281040d05860a1814b08d6293a0a5c0250056050c46c829911ba228c46081e1049e081c46b814b1121050e01584b90286038c123802b106a00ac012844b024105161a28347063d050e43280250056236402886290b620a4c0a1412191b2014431485b10285038e01588df0056009423a816102c607e407181b9035a24dc4908857050604846c9890f079a051449a40e3805600940b8828d1242038c427828f034e1114139428f88ea04fc485428d88ea0c1c2a18121083a03ba139c1dd124d05c649b8271050205c20fcc02b02c607e4132c1b9118107e60b1802b118207e4129828f10fd081e12b87b483f300ac4518475027d) (ReplayFast.packedGroup 6 0x301c3198595077e094c417829d1051023e055802b018a023c034883c818b030c0348238818735b40348830815701a46b6848301562a2400589c08157030c034813d005a02ac22487d9180e031418082530fde0a743f440ab827a00b400c80c30156023c25340ab805a01a416d8dd3015504f6203813d0186050c12b81d908221eda09ec069018604f43fe82df107a06640998326827b307421e40c3818635b40c284068187030c0ec8d6d0fe203fe20888c2818735b40c28d6d0186232424182d2818735b446480e71ada01a409e8b31072611b407f87a280d307e40e98c7b00d235b403982f90b6a09c4015847103460824224848b0c52195420880c28413074c63d82088347068c4dc41d380e635b40e982708413081c03441d38b6a11c403482f9087a06ec3db81d30f7a11ac2b2420784ae1ef2034c1f900d1061601687f081e703cc40b40699ada01a41cf8d6d04e211c403489b918a6230c0e98185119101a610383ff1ada0d141038c7b00d216d410b40699ada0d141038c7b00d2082210bc02b10220b2440b420991920b244604207830a16d46b68267127a01cc1a2848b0c5219541d482c9119108162da802a83d316c40f44139909a0214490409187be1f2a041c0910272020a0fcc5b5003107de4dd893d00d20fda0decc41003104f606c813c836306c40de88f483eb11c423a882483bb11943bb41d5855e27520c8c7c30abd03fe2258471090e18a42d882a907f501b6036810a81fb10941dc40ab805a0efc407829d015503e6066850b05f6307a012c019005a120c544882d004a0512044c089107e11c424486330b2a0224199883081e706e446440df9b2e0062044c0f90896310c11f4025819a0c0a00cc02d005600943fc8471003201843f687f5011200b401580250ff211c43fa801900c21fb406f87d902aa0b2431487fd0b6223d44cc87f681bf00b400c8061004a00ac06f87f50ff21fb423880898592022206fc02d00320184012802b03ea1fd43fc87f10fda11c412787eb059205543fe86330b2a0efc3f78209034e1ffa055c25310050066055802d0056006418e80250fea1fe423884850c4e18a46b686611892027c3ff40ab805a00ac01284830fea1fe454487f108e204c4044c2810ff900664d9802d011200ac3ec80250ff211c43fa899900321ff2044c02d090626cc544406b828a1fb2016c2af0015006622582068017022401682130016006446480cd08e6037c20888c30af2074c314889f0caa35ac67e400b805a037c22588c100160814464400b805a0224460847301be112c13288cb0a2601ac245832b0c4e22bc6248217001501ae016808904ca232c2a488c106f611cc06f844b030e1044461806b0b0a0f340fb406b8cca181c6ad806a805b02240558411042600640798387083211cc2a380df0366112c0c7818701da122c314862d0b62195442185f913c612342dc8c0b05e600b425f834901fa2294372853907ae0f6427e8cf106fa02f42d0830f09d60d0c1b140fd8c66165406f81b3123208ec45a829b04a62202079c0df0366112c0d38c0711e218cc009859501e622aa055c0df011202ac20882e10366112c2398c070c52210c17980fd123204c445140fd9496235a055c419015503ce06f823b11760a6c06ac253110902ae06f81b30896104406a88dd11a6238c2398c0701560b5c31484fb115616c44f38cfc81ab0bec06f81b308960994239848b0c5216c44f180b5183e13ec24686270cc2035409980ff01e602ac07e40d5834e2392044c0d508e6022460e88c90822230c0e9817d8552227a044c0d508e6223406f8483118205f4464827b0a02194c32d8c490c0202241b2417d81aa120c17d84630832230c46083c5117e087c4cd40d588e6093c06f81b3089608bc24586290b6223d411840899b52035405a808881ff0a6c0ea825310f103f60d388de818b0b94167406b8aae037c0c781b300d622bc062800a815715e419780aa81bf0abc06f80fd01fe0a042da817d113e232423f88c082fb05f407ec83101be064411c821301fa09e400c827281fb099c07e8c070c52195420881c681fb084c00c8835034e20fc10480fd105d064606f882d0322093c1134191832220f417181dd04ea20d20eec213019a305c12988288323084c00c80bb04f2107a06fc0df0502032407f8c5305f2067c0ee889f02462324461819103ef102446241dd81be05f614080c9019e314c17c819f024604341278893113206442048894821b093c11740df9062037c204883881bf037c4e4810d08e2111c0be882b0a2e12143138c4903f207da0bec47104ca04c441e40bb8aa20c5417584d30176078c27d850902fa0004606410d83ba20c2044c10b011204320eec83f01be27240ee84471ab21eca06fc5b5106216d406f8239849e20aa0fbc4191065037e06f83870b6a01ac00982430b6a0d340fb40df8b6a20c41c385b500d6112441f83050ba208e4335407581be01d202ac44f00a90bae06382ea863b12b401a41f580560c72028c16700a10516133814481c7059c071402b82ce00aa09bc37103e901ae241806b183a04da1a8cda50bed0816102827a833309cc41e8a3b03310d3623981d28693228441988d3119a0b3448c434588e2231200fc8c3003e106445f401d88ea007200fc447065e0d1431484850846108400f43458bfa)))) (q (q (ReplayFast.packedGroup 6 0x1efa00ec01d00a201dc024844b0a260cac14c889c80ef007402481310896069c44f4051803a04c2024c01d018620b201fc30701dd007601f805108ea007422582e5091218a42d8828900f601dc00c802d004e01243fe40778c5216c4144802d01421fc200ec051007e01ec00e80190186009c41e82e70093065c27d80cd187100760618049010a01ec028808f00ee0072024c04900f6030c00582730111012603d8051007e00b406182db0091021602880c307d60074418407b807e009c07c801880a300fc042844b050e03fa01fc30d007d012600e87dc807f030c013800b007e21ac048804908ea122431386290c6619842d8859500a20b94203819b11ea041405a807b032e13ec00a8c3912450246061803f10d6009c0248475091218a431985b10b2a014417282890336157c05a829f0156065c27d801518720482028c03f018621ac0248475091218a432a81c6809300fc061800b07ba0244028804904ae0c7a028c03f0122014420340498122009c00580b705da012407b826312a50246061800b10da21d409781d9016e1f9a01fcc1d007d023e061883080a3002c0e18050810b030c005883e80a30124411403f818601cc430803f02a211c424486290b62014400e8027007e030c430807302a211c424486290b62014404786270cc2041432a800b010a0a5c176828d10860372047c07302a200ac06180ab03b21f843cd824510310216039815100a2030c04880930092076442f40518186002c1f281d9011d00fe0618861007e014400ec2df0039014620380c310c200fc23a84890c5216c43138661020a014404282f1024d021609c809080a300fc14c80c310c211d424486290b62189c62486610122024c024809f10ad00fe061802b007e02dc02880c310c200ac01f80b708e2122431485b10016021446f4131801622b2093cd47004d030e10280c282330be460f40c58016232a061c5b5023201843f680c30232031423a87fd05921fd2061c0c304ae0bf40138d4702321fc2062c0c50233030c08c8257024d04a614b8291113d038600588c113fe31ac07041278b6a04c409381288263111c1d38195118104a605b84710016122c3138661055e27fa093c0b708e20a5c46081270941046600580c3055e043612b88ca81870434094811908ea030c01680610262112409f880a826304a40d3810c8253030c0de81848233037c061410d818603fe01680c580161ffa061c791016e0abc06280c301721ec418287ad0f7a0a4c22480ef0f5d03160618411067e02da061c0c30822009c09d83c90171030e6c487b08173002c3df40b7805a101a055c7e511ea2082049c935048a2162047c00b0032155c039815108e211244a683dd06a221b2028c00b0faa1e9c024c1e911e900fe01f800b003201cc3f3881d0f3a07d411e403f8016112c2238866804f002c013802d007e08bc44d87eb08ea0124415844b05090126005803f113611d4013822f037a223416f83b500160c8a01fc03f00a20b6201fc027005a051400587ff115a11cc01f88f108920124142883e807f002c239803f11ca009c0168049107e112c4cc808e8093002c01381bd049e232a01fc027005a051400588ad0ffe111401f86290c6616c42ca823f009220fc0de88ca811f051400587ff115a232c16a837e80d703bc4174069880e11c43cf87b703b211e43d6810505261eba013c40700d601a4049808f004e08bc3f581c3050620ac20d888b0c5616b4215812302ea0a7443b40938016226c1288068811f1044203806b011e089c0498c1d046e07ba049c22700c2002c12782a11195023e0358069011e024c11b81ef045e22640ec889281273074035408f88e2002c47288ad036216d441f406b80d6002c03989f7005601a404988df11361ffc04784471b6a0ac4447824f107e0654465409384a200ac11787eb1122091412b882b032a2232047c02b001622b446f87ff02aa095c31488cb0b620654042c085107d01ae005807313ee01a41d3848b0c4e18a43308c490b621954035822703de0da446f406b80160aac035808f06260c9444c408f8016237c16488f080d7095c015806b06261fac448888d048a3624415406b8056002c46f889b0ffe021441f8d89049a232a034c00b13ea1eac3df831300a326dc335400b801601446b6848300d200b410d801880d3002c0288d6d090601cc4e089b904e216d46cc806908e206ec09a81310f7901a624189c11372362c05a807304e211c46cc85b505e6068c4a588c91186230428084850c5217f41c7899c80a301440168069011e06e43f6405180d235b444f81bb0f59002e03580ab00c201446b6800b04ae094c3d4406b81560a940304051815601841488d6d0016101c23880c300a207dc60386270c52184c2d886550de620c43d888c9115e057404985f50b7213fc27e80b9016e01ac07f40c3815635b4030800b080e11c417985b500a207dc24586270c5217f4464854711821404525837b1b520ad412380b503ba230a055c06900a202ac0ef808f11560b8c60386330b2a094c2c08879053a2272055c1f900a2023c034840708e216d4451844d115501461328050811f01a46b6889e80d711cc1e68129068e055c1f8405180d204340348d6d00d6014444f406b80d235b40be806a80d302ac0b380691ada120c54480ab0232030c047844900d2) (ReplayFast.packedGroup 6 0x62065c04d02a9030659c80f5161502be20584930922347203dc401015e058c1838d37006a032c0a88543082600b4289834100f502be14c87ee812b323406087b0811b025404680208147018c0d1409d813a0e14057810a8013002400880a281d30bec0d285648167006c05940d5899231e2043cc4f19a20902032c341005901561bc8087005b03541668055005a03a403288330fe603ac46981170c2d03ae016845d01d636cc45040eb80aa019441988f51332233202acd8d01d21fcc01685b30c1e04e446980eb119e015430b41399b1e00b2075c401005903a620b802c80cb16d4032802c81ab03ac45f406581aa03ac2008417006a22fc16682ef1a8e0a64074806502be338c5b740eb81d6235401680d5859a105c06a87f281d70c1407588331aea0b3400a40eb8b6a03ac12b8139060a0b343e887cf05c6306c1d8413982720b841668513069504e60168d73106503ae075802c826711f419440eb81d60c1416f82cd132e0c62075ca431141003e1a784a50946316c00780110755002e00580ab018a04cc07b400b8016063c04d40d5882e040c2008ce301d503060d5879e81770ff419b40b382720072042c01f05b2009a009c45106fd00362a882eb062a004c05d84d303c6314428e8261001a20f400980bb062a0bac2a884d303c6314428e8261001a20d400980bb062a0bac2a884d303c6314428e826105e635a40068085016a06bc418400d9ad20bac2a8831509a6078c10982410176004c17980b3001a079406080d5119103066b482eb0aa20c5426981e30426090405d801305e602cc00681e518a2021405a82e90382030412988c08183004c17980bb062a0bac2a884d303c6314404280b5018100360e2800c81af078406b41a782da2b820d2c45d0035068e03880a2833705bc0b68b4483332b940b48aec832f2c742968b1e832b24640558121867a04820c7c12d0185027e05c809f01e2246406b40c188a603020c2c01b004505f641a81ab118105d61b78c6682bb2db40ae8af882af083c0ab415d82d62d42060c50103b502ce10a80c101660e0c24a412f869e138c0204097849e04bc04b8331045d049e06b824f024d04166ad810482b700ac00e415792d227644b7816b13e5051601c8037148d04ae12c812b04d5003617982dd05160034063814482ab014400c4145858616a2005c00b12b5050e00581d08037002c00d4035801600d209fc00b0cf904f600589ae8277002c4d241398016166209ac00b0c7104c6005843e825f002c21a412980161fea093c00b1211048e00588728243002c429410d80162432082c00b124903fe005893081fb002c4a440f98016238207bc00b103d03ce005892a81e3002c49d40ef80162542071c00b12810386005895481bf002c45c40dd8016205206bc00b1289031600588088187002c48b40b98016244a05bc00b101902ae00587e28143002c413409f8016217204dc00b109102660058868812f002c423409380162562048c005002208740d2408f8016236a044c8c9035620f2042c21312f6307a03dc4770ae2199c334858f0b2203f41f740778016220a039c2c119ed01ae00588c700c3002c20b801b11da002c20b8061115201ac037c00b107501ae00582d1117101a600585d111dd018600582530536220a028c00b0579012604b8d7e807f0e84690402d80162342015c00b0bb1009e00588ee804b002c4544023801623b200fc00b112d007600587ba8033231c005c01d003206cc0dc800b0fb207e4005801d003206e40dd87908017007400c8317090600b44e0801d003206ec01680730f72314c00587bf062e16d409a87d30455006600c8d690045006600e8019035a007c3f580250896035a011c01f003a00640c78022804b002c00f801d1416006200fc02d0032063c00e8483055e270200cc019003e009c0158d69003a00fc012801d0fb20514112804902b6002c41f84750aae0c4c332865507fe071a024c00b107e0a6404d403f803a1f640db800b01e21e8423a8449013100ae013801f00460072013c01f0032009c005802b009216d401f404985461fb201fc1bd003a130c280844912660d3432d82190c0208d451b402b8b6a038a013c01f003a07e44dc401f855e00b400c801d0906007c03787a2803f00b4039815108e211240058c5311860d3424281290c4e19844ff40198032007c00e81b70ffa0abc464401f8032007c01380ed03aa0072013c01f003236246ab801d036e0e9200fc019003a120c037801d01da26e46c98123186602d462985b5003e230200cc027003a00ac00c87a5005a0b2a00cc02700561e7c60e801880570074015803f037a0abc15b403f805600743e6802d01e500ae01f8d8901be16d40158790807f007406f89b901be11d462985b500e61f4c3e481cf02a1009e00588f1001620fc01380c5003a06dc0058d890ffd009e00580b9004e02e4016801d0016037c5074027928e06f443a401d80a2012400e8061018600b4013841104ae01a2013c01d00c20a8401380510892012405b803f115d0146028801d00c20a84016806b183a081c464406b804e112c0358257003a0184016802700d6012405b81e70f5d01ae024801d00c202dc15080e0804f009c2a5801c80a3012400e8061016e0a84061883d10620a4460e830504f201aa024c01d00c20a84016800b021a)) (q (ReplayFast.packedGroup 6 0x351400540799b1e002a03bc415001501d66b9800a80df193c005406d8922002a035c3fd001501a6206800a80cf100c005406388b2002a030c3c30015017e1e0800a80af124c005404588b6002a019c417001500ae074848e804f13d404e4025801600d41e08d7f003e006c633800b006a0f045f480650ff1008e5eb8b11005a2fe200fc4130015007600584130065006e200800a803335dc0054015836a034a009cb7316ea06445bc400d8816002e00a8d69003e00ac00d8023001604d400c8027001a009400a802b003a310403081670026017a013c00d004a0054015801d188201bc005806105ea01a42d7401980160034013802502c2023a00ac15500c2059c00c8a8905f200ac00e80c9033e07ac21681891366002c00a8181008a01e200cc01902aa002c09e8015010a003403081670056006c00e80630106032a005c00b0532024a028c4e3009b019c62c400b9ada01840b3800d05660144109804d0056007418a808700c2059c0af8075038a015c544800a80af0c54006802b003a0be4064822d0262039c0cf4051809a0144035802b001a01840b38057003901ae015801b024e018404b8018801b0a9c006400b80c200ac005801c80cf019c036400d801a007c1258076801b0a8c0064061825201ac2da806b00560074147806080d704a4157802b003a022c153806a81170abc048800d0115024615781428017002c5b8400d80560074149800d0029022e015806b0039015e4d9802b0036037402b80e280c7009415c80f880c303240458110802b00640288015005600740318019019e0a9403040638216006200ac019010a0b8c015801d049e009c00f80910cca19b432a8595002a046427d8062802b01bc544801481231ecc082407d98560392031c55d088607aa02bc0f101ae02e2029cbdd018a2c62001c377000601f408380570122014c59d81911669014e03e80eb02f2018c0848d4101e62fac0298bb881e706440e58b25024a2ed2075cbc703222f02048c109020e03da02bc00309ca082c691400380fa000c1bb81090306068411440038212041c1bb80f701da015c001809103222cd45928bc10152135c079409182fe03b45938b3b17d62f1c05484e10b8a07c40f98cc1177209dc04880ea80af015c0c880591675015e59a80571781000e07680f701fa2c9c59d8bc716fa2d9c01880a9046606fc08a85a7000503f60c88b35164a2d845e08b77039600c405481bf022a0bfa07bc0ed16662c8c5e78bbf17b602a427080f383f61712077c0710cad038601a83c10f21037e5bd8ba102da2c32020c04106da131a066c8c5035620e2062c19917d9030e5be816d174d02de6708d35184502ae0168b0e814300b4586409f963a2fbc0cc8bde813701945f7409982ba02640b7816915d102660d38b428127058c00c401b80360072042c11b004501a6330806880bf0a6406f400b80de006c01182e902ce04fc049800b020604b4311805f0b5e13ec2808661009a023c0668cfd0109024e0b383ff027d004e173854704b22a2409d806f1ada009c18380690cca173415f812b04220bb40668d528017046c00980930016009408180990242048a04cc1a9003a061419e80de8017002c05980ab016e03dc06280a10a920c1c0c3845705ca096429e81ff0ca6196432e85d50b9e164c108826f033a072405a864a8127046c04980ab01ee031448c80a081270094005811b0132065407f812305ca09f431180e10b5e01343308d5b01250266077809901e6030c08b805f04b2063c27d8501039203f451a815a80272a2404f8133002603bc04c80f301860c041984013802604340b9809a80270ae407f81230602004a099c0ab016e03dc062826d0141046e00d815a81cf12ac08d84f881b32e645c98191173d01ee094807b006a116c0a583c102661ffc3ec8c1d1ad203343fe830904be17440b883ac80f3084c188825b00f102ce3ff812906da11f401a8329009a054420980e701b202ca0d8c065173906b601a85b5032502b605681ac829f06c45798af703222bd20a3c147029d06c60d88b9503322e6a0d8c19b005a2e420d6c399070906962048200825f001419d410f98ce0cb4087410381f2230c156805c81f3012412b87b6816704bc0328b3680bb220402482550f6d012605988a501f235cc074883711c6115c0248d6d1186040c45a806106020dfc3fb404981d203e46b9883711ca01244618d691126017407c80e91ae620dc02481ac8167069405981ad855a230a059c0b301f235cc41b804911ca00341278892834b03e46b980e9106e0174449800d1ad2239402488c280bb092c4404049834a238c182824f1126084c12b82530f6e2204024805d11ad012607c80cd0782305c452833100921fda0d2c1ab0fee105c07c41a383222f52016c3610059066e1af802c83330d74016419186b600b20c7c2e50321021e62b80868273066c0cc409185f20242098c0e904c104ae172812a825f0134097408388ca020a08cc0c9023102ce52180b28073117c32780390b8103ae00488b0809b1004026815a8197009409c8022809b03ac026801b019604c42048a8907fe027a098c13102c70a740854131809a03ac0658185081200640128131027304a4198806e8197032c634851d003608b41304117889e115c04c40eb854e1004075810b84a601da075c401009a) (q (ReplayFast.packedGroup 6 0x6c0068031001500060018001001a035463c8027008a021403e40038006000400f801b0066003c003803b014a00f4153820d002205d45db80050fd9001e0198025000e007c00b4007801e000c000801f003600cc00682a3055a00240038145029a020a003c007014e00460ba801302d20242007c001003e006c02a810f000600cc007807b0359003e000801f001e0254008802f0036003400a82a3055a0a6403c815102a6017445d853d11390056000801f002200bc00d805502ca316c001801b00660034138808f002a0a4c0a0839b0031005600a82ba801f006c0008055003e000c0198011005e05b4196807b02ca008c0a8800f018200d43cc829d016e1e4c12487948023000402a801f14ed003e00f8001005a2f62005c001003e00a2002c09304d20242001cba50003007c00d800b02ea338401b8003000211a45d640018016007c00d8c5b001a00cc002801100ae01b400e8175001e00ac00080bb073217043bd8a7700960102000c00d0016007c00d8c5b000a0d3c24c833b006605d40008189004100de00680330036007c0368057003a002c0ba800f18b600141a7849906760044015800107460e5c2e080bb00431dec0238042801f316c002800f031a06240c5809d0ef60082005c0570002007c01980390016029401d82ad03fa023a005c0390016012400f800d007e00cc000801b00de011c01b808f009704e403d4049803e0122023c01b00660624047807b0532057c4b4400b803e00cc02482c7001500ee00f8033001a0294153803a8073011c5d88001003600e40a84047803600cc0af82990002006c138801f0361010e5138a1f032200b4511817512dd01060368001008a316c1a7808f0022001425281890b820f3c1cc80ba807b007c00d803301dd00ee1cd8cbe8073075c5b84037803a015c036807106760cdc24e8395023d00d605985430f2d001e01a8179193e00f401b800d01460fe40038009193e00ec01b80d900720102003c0071ad2097a020c04b193a034201ecc71006b29dc02a402f95ce2de40168b7280532fec5f4819b1625000e0148003161a2fcc0cd8be48053000c000801b01360542005c01d00ae01b42c1804707c60e841ca813701761274005811d00ce0f3a005c047023a17044f64003800600a40058b15032e006c670400b94ee00b45d38001001603d407d8b3b19162c9a005c02d018600cc0054029800602845f94003805e00a401a808100062fca01ac02917b500be0148bdb0672021c0028c59093201ac19a402980522c0400d803c80532f7c014802f06720204001803107c62d940b58a7716f500be014808107f200bc00180de805f160c04c4029810200bc0018035007a0f9c03583f91a2e30145bd8bb7005232a402784bd04062f1413f805b0b86171c62f85ab039a370c0ac826716ca044c03f403d801a00c662d8031069d00d6033806900ee316c018c499025d00be01a80690349000e02b806d072a000c05d83f50057316c1a780111389009e1ba803c802f00cc012801b0002043c00080648007018c03683e101750006006805100560004026808a800300ac028806100be010419a808b0002014c58a8bdb03322faa000c10700da015c030805f00820cd40158051000203b4001896105ee2ca45ee8bed167a0e2401880a900b202f42d08089017613dc6378027002e02c40178b7f0dfe010c03a822900e6051c5b4408980022ca40768107167a02a405e85a10b4a017c21b86ff01b60c8424b824b0226023443f402f802e017c0308179193e16ec0128097052a05f2015c05f005600bc030805f00820cd40558051013e3002028c06100be010419a8051005602ac0178531011102ae02f80e919b1014603080510a66000c026804880a301442988c02811701445ff4041808230ac028849900c2022c6008bff020200bc04fc04917da041c1db8b3c811714c40208c2b00a212640308c03020200bc044cbe103222fc2028c5330a5e3002026c00100c20142017c00100c20132013c06d00ae001c0028385005e02ea000c06d00ae018400080ad0946009c00d834e804f018408480bf00a6009a024c08917da2f440168b08804f042402f8001004e02fc024400180360002024c061013d00060008049017e0424030809f00c2042405f80538a66014a000c00100c20d3c62d84a5002200341e74089817206440cd8b04809300040248089055e017c176831b061634e40158d6918c610ec21c80250036022c05780aa8113293c024c07501d2018402f802b09f600041e580bf021202d400d834f029e01240348025011205f406681af06f6151c22984771956061c418404980be00ac030834f01d234e4110822309f60f3c08e8061021202fc0a780b504ba00cc03a80e900be0094044804902fa03340d782c5113d0006063800d017606340c4818b004200cc0a4806101760094000896a817f017c0308d0d1a4231840f6849b00c602b403683e11b6e02ee00e8440800314cc000839c81732c640cc8bdc815f35a40bb832281570ab40308167175a05ec00485bb170205a45b54065974a2fa40328075019902760ab8034812f005c05f8038812302445b14095962e02ac581409397ee068c5f3409196be06445ad408f812a064a005c0e100150106020800a807300e4005408b815e002a043c0bb001502166ca800a8107) (ReplayFast.packedGroup 0 0x8003003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20258 : (runProg 6 (evenMask 217) (s20258,get4 s20258 0) p20258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h79 h80 h86 h92 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u124 (R u108 (R u92 Z3088 92) 108) 124)
  have u122 := (R u124 (R u108 (R u92 Z3094 92) 108) 124)
  have u128 := (R u124 (R u108 (R u92 Z3097 92) 108) 124)
  have u116 := (R u124 (R u108 (R u92 Z3098 92) 108) 124)
  have good : Claims4 f s20258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4946,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1002 24),(R Z6262 u40 40),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R (R Z7839 u64 64) u116 116) u128 128),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3675⟩,⟨⟨Z163,(R (R Z5201 u15 15) u79 79),Z163,Z163⟩,⟨(R Z1382 u28 28),(R Z6570 u40 40),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R (R Z2433 u79 79) u103 103),Z4002⟩,⟨⟨(R u24 Z370 24),Z5527,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u29 Z1554 29),Z6843,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2748 56),(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R Z6008 u116 116),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u109 Z1906 109),(R (R Z7394 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3319,Z4650⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5040,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1140 86),(R Z6313 u80 80),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u45 Z2302 45),Z3738⟩,⟨⟨Z190,(R (R Z5237 u15 15) u79 79),Z190,Z190⟩,⟨(R u92 Z1451 92),(R Z6614 u40 40),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u113 Z2510 113),Z4078⟩,⟨⟨Z455,Z5654,Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6936 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4251 u15 15) u79 79)⟩,⟨⟨(R Z719 u80 80),Z6066,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1963,(R (R Z7463 u40 40) u80 80),Z1963,Z1963⟩,Z3372,Z4754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5074,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R (R Z6400 u64 64) u128 128),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2328 109),Z3823⟩,⟨⟨(R u86 Z276 86),(R (R Z5259 u15 15) u79 79),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u93 Z1484 93),Z6674,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2528 49),Z4136⟩,⟨⟨Z502,Z5738,Z502,Z502⟩,⟨(R u39 Z1770 39),Z7175,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z3011,Z4430⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6134,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2071,Z7600,Z2071,Z2071⟩,Z3498,Z4785⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5158,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2360 109),Z3880⟩,⟨⟨(R Z347 u79 79),(R (R Z5293 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 Z1503 29),Z6759,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2591 49),(R (R Z4199 u15 15) u79 79)⟩,⟨⟨Z562,Z5939,Z562,Z562⟩,⟨Z1834,Z7260,Z1834,Z1834⟩,(R (R Z3205 u122 122) u128 128),Z4530⟩,⟨⟨Z962,Z6196,Z962,Z962⟩,⟨(R u108 Z2164 108),(R (R Z7765 u64 64) u128 128),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3618,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z6274,Z1018,Z1018⟩,(R u124 (R u108 Z2278 108) 124),Z3684⟩,⟨⟨Z167,(R (R Z5222 u15 15) u79 79),Z167,Z167⟩,⟨(R u92 Z1394 92),Z6582,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R (R Z2458 u44 44) u64 64),Z4024⟩,⟨⟨Z392,Z5579,Z392,Z392⟩,⟨(R u29 Z1568 29),(R (R Z6855 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u86 Z2778 86),(R (R Z4227 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6016,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1943,(R (R (R Z7410 u64 64) u80 80) u128 128),Z1943,Z1943⟩,Z3326,Z4666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5057 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u86 Z1144 86) u88 88),(R (R Z6328 u80 80) u116 116),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,(R u109 Z2313 109),Z3759⟩,⟨⟨(R u1 Z195 1),(R (R Z5242 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z6624 u40 40) u123 123),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u113 Z2514 113),Z4086⟩,⟨⟨Z466,Z5675,Z466,Z466⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7026 u64 64) u116 116) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2838 u103 103) u120 120),Z4278⟩,⟨⟨Z788,(R Z6080 u116 116),Z788,Z788⟩,⟨Z1972,(R (R (R (R Z7478 u64 64) u80 80) u116 116) u128 128),Z1972,Z1972⟩,Z3422,(R (R Z4768 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5122,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1206 24),Z6416,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u45 Z2332 45),Z3848⟩,⟨⟨(R u86 Z287 86),(R (R Z5266 u15 15) u79 79),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u93 Z1488 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2554 113),Z4152⟩,⟨⟨Z507,Z5797,Z507,Z507⟩,⟨(R u39 Z1784 39),(R Z7189 u80 80),(R u39 Z1784 39),(R u39 Z1784 39)⟩,(R u45 (R u29 Z3121 29) 45),Z4446⟩,⟨⟨Z883,(R Z6146 u116 116),Z883,Z883⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7622 u64 64) u116 116) u128 128),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3505,Z4850⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5173,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R Z6540 u40 40),Z1327,Z1327⟩,(R u109 Z2364 109),Z3884⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z5301 u15 15) u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u29 Z1510 29),Z6774,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2626 u116 116) u123 123),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨Z566,Z5962,Z566,Z566⟩,⟨(R u108 Z1846 108),(R (R (R Z7282 u64 64) u116 116) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z3209 u122 122),Z4562⟩,⟨⟨Z980,(R Z6212 u116 116),Z980,Z980⟩,⟨Z2203,(R (R (R Z7775 u40 40) u64 64) u128 128),Z2203,Z2203⟩,Z3633,(R (R Z4921 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5003,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z6290 u64 64) u128 128),Z1042,Z1042⟩,(R u124 (R u108 Z2284 108) 124),Z3712⟩,⟨⟨Z175,(R (R Z5226 u15 15) u79 79),Z175,Z175⟩,⟨(R u92 Z1442 92),(R Z6592 u122 122),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u108 Z2466 108),Z4050⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5602,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1590 93),(R (R Z6861 u40 40) u123 123),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 (R u39 Z2793 39) 56),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨Z682,(R (R Z6028 u64 64) u128 128),Z682,Z682⟩,⟨(R Z1948 u40 40),(R Z7444 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3335,(R (R Z4734 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5062 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R (R (R Z6348 u64 64) u80 80) u128 128),Z1148,Z1148⟩,(R u109 Z2318 109),Z3763⟩,⟨⟨(R u65 Z239 65),(R (R Z5248 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z6656 u116 116),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u113 Z2518 113),Z4114⟩,⟨⟨Z476,Z5700,Z476,Z476⟩,⟨Z1735,(R (R (R Z7081 u64 64) u80 80) u128 128),Z1735,Z1735⟩,(R u56 (R u24 Z2847 24) 56),Z4312⟩,⟨⟨Z792,(R (R Z6100 u64 64) u128 128),Z792,Z792⟩,⟨Z1976,(R (R (R (R Z7488 u64 64) u80 80) u123 123) u128 128),Z1976,Z1976⟩,Z3452,(R (R Z4773 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5131,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z6428 u116 116),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R u45 Z2336 45),Z3868⟩,⟨⟨(R u86 Z293 86),(R (R Z5272 u15 15) u79 79),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u93 Z1492 93),(R (R Z6700 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2576 49),Z4164⟩,⟨⟨Z511,Z5845,Z511,Z511⟩,⟨(R Z1813 u103 103),(R Z7197 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u109 (R u93 Z3147 93) 109),Z4466⟩,⟨⟨(R u86 Z921 86),Z6156,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z2136,(R (R Z7740 u64 64) u128 128),Z2136,Z2136⟩,Z3569,Z4866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5182,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1335 92),Z6554,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2383 45),Z3978⟩,⟨⟨Z355,(R (R Z5312 u15 15) u79 79),Z355,Z355⟩,⟨(R u93 Z1530 93),(R Z6780 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2682 49),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5980,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u108 Z1855 108),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3237,Z4588⟩,⟨⟨Z989,(R (R Z6232 u64 64) u128 128),Z989,Z989⟩,⟨(R Z2211 u44 44),(R (R Z7793 u64 64) u128 128),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3642,(R (R Z4926 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z6298 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u124 (R u108 Z2288 108) 124),Z3721⟩,⟨⟨Z185,(R (R Z5233 u15 15) u79 79),Z185,Z185⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z6606 u40 40) u116 116),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,(R u113 Z2506 113),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u65 Z434 65),Z5638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z6873 u64 64) u116 116) u128 128),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u39 Z2801 39),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z694,(R Z6042 u80 80),Z694,Z694⟩,⟨Z1954,(R (R Z7453 u40 40) u80 80),Z1954,Z1954⟩,Z3351,Z4740⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5067 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,Z6368,Z1160,Z1160⟩,(R u109 Z2323 109),Z3774⟩,⟨⟨Z258,(R (R Z5253 u15 15) u79 79),Z258,Z258⟩,⟨(R u29 Z1473 29),(R (R Z6666 u116 116) u123 123),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2524 49),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨Z492,Z5723,Z492,Z492⟩,⟨Z1761,(R (R Z7146 u40 40) u116 116),Z1761,Z1761⟩,Z2952,Z4416⟩,⟨⟨Z796,Z6114,Z796,Z796⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7552 u116 116),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z3488,(R (R Z4778 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5141,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z6436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2356 109),Z3876⟩,⟨⟨(R u39 Z310 39),(R (R Z5279 u15 15) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1496 93),(R Z6749 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2587 49),(R (R Z4190 u15 15) u79 79)⟩,⟨⟨Z536,Z5868,Z536,Z536⟩,⟨Z1818,(R Z7224 u122 122),Z1818,Z1818⟩,(R Z3179 u64 64),Z4518⟩,⟨⟨Z933,(R Z6174 u80 80),Z933,Z933⟩,⟨Z2156,(R (R (R Z7747 u40 40) u64 64) u128 128),Z2156,Z2156⟩,Z3596,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨Z158,(R (R Z5195 u15 15) u79 79),Z158,Z158⟩,⟨Z1350,(R Z6562 u123 123),Z1350,Z1350⟩,(R u45 Z2394 45),Z3986⟩,⟨⟨(R u24 Z361 24),Z5368,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨(R u93 (R u86 Z1534 86) 93),(R Z6788 u80 80),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,Z2731,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨(R u108 Z600 108),Z5996,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1867 u116 116),(R (R Z7371 u40 40) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3261 u128 128),Z4603⟩,⟨⟨(R u24 Z995 24),Z6244,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z2224 108),(R (R (R Z7806 u40 40) u116 116) u123 123),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3656,(R (R Z4931 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4950,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R Z6264 u40 40),Z1005,Z1005⟩,⟨(R u108 Z2275 108),(R (R Z7845 u64 64) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3677⟩,⟨⟨Z164,(R (R Z5203 u15 15) u79 79),Z164,Z164⟩,⟨(R Z1383 u28 28),(R Z6572 u40 40),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2435,Z4006⟩,⟨⟨Z380,Z5531,Z380,Z380⟩,⟨(R u29 Z1555 29),(R Z6845 u122 122),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2768,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z6010,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u109 Z1917 109),(R Z7398 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3320,Z4651⟩⟩,⟨⟨⟨Z35,Z5041,Z35,Z35⟩,⟨(R u86 Z1141 86),(R Z6314 u80 80),(R u86 Z1141 86),(R u86 Z1141 86)⟩,(R u45 Z2303 45),Z3739⟩,⟨⟨Z191,(R (R Z5238 u15 15) u79 79),Z191,Z191⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z6616 u40 40),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R u113 Z2511 113),Z4080⟩,⟨⟨Z459,Z5656,Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2835 u120 120),(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R Z720 u80 80),Z6068,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1966,(R (R Z7464 u40 40) u80 80),Z1966,Z1966⟩,Z3375,Z4757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),Z6410,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2329,Z3830⟩,⟨⟨Z277,(R (R Z5261 u15 15) u79 79),Z277,Z277⟩,⟨(R u93 Z1485 93),Z6676,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z4138⟩,⟨⟨Z503,Z5742,Z503,Z503⟩,⟨(R u39 Z1771 39),Z7183,(R u39 Z1771 39),(R u39 Z1771 39)⟩,Z3018,Z4432⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6136,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2074,(R (R Z7606 u40 40) u116 116),Z2074,Z2074⟩,Z3500,Z4816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5159,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),Z6534,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2361 109),Z3881⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z5296 u15 15) u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u29 Z1504 29),(R Z6761 u122 122),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2613 113),(R (R Z4200 u15 15) u79 79)⟩,⟨⟨(R Z563 u79 79),(R Z5947 u123 123),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z7266 u40 40) u116 116),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R (R Z3206 u122 122) u128 128),Z4534⟩,⟨⟨Z967,(R Z6202 u40 40),Z967,Z967⟩,⟨(R u108 Z2177 108),(R (R Z7770 u40 40) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3619,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4989,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1023 92),Z6278,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u124 (R u108 Z2280 108) 124),Z3707⟩,⟨⟨Z172,(R (R Z5223 u15 15) u79 79),Z172,Z172⟩,⟨(R Z1412 u123 123),Z6584,(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R (R Z2459 u40 40) u64 64),Z4032⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5589,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1580 93),(R (R Z6857 u40 40) u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u86 Z2780 86),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6020 u122 122),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1945 u40 40),(R Z7413 u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3327,Z4670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5059 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u86 Z1145 86) u88 88),(R Z6330 u80 80),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,(R u109 Z2315 109),Z3760⟩,⟨⟨(R u65 Z221 65),(R (R Z5245 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1456 92),(R (R (R Z6626 u40 40) u64 64) u128 128),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u113 Z2515 113),Z4087⟩,⟨⟨Z471,Z5688,Z471,Z471⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7072 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2839 u103 103),Z4286⟩,⟨⟨Z789,Z6082,Z789,Z789⟩,⟨Z1973,(R (R (R Z7482 u64 64) u80 80) u128 128),Z1973,Z1973⟩,Z3427,(R (R Z4770 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z5125,Z88,Z88⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z6418 u40 40),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R u45 Z2333 45),Z3854⟩,⟨⟨Z288,(R (R Z5267 u15 15) u79 79),Z288,Z288⟩,⟨(R u93 Z1489 93),(R Z6692 u122 122),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2555 113),Z4155⟩,⟨⟨Z508,Z5800,Z508,Z508⟩,⟨Z1789,(R Z7192 u80 80),Z1789,Z1789⟩,(R u45 (R u29 Z3124 29) 45),Z4451⟩,⟨⟨(R Z906 u22 22),(R Z6148 u116 116),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2083,(R Z7624 u122 122),Z2083,Z2083⟩,Z3506,Z4852⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5176,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1328 u28 28),(R Z6546 u116 116),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 Z2365 109),Z3885⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5302 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1527 93),(R Z6777 u123 123),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u56 Z2634 56),(R (R Z4204 u15 15) u79 79)⟩,⟨⟨Z567,Z5966,Z567,Z567⟩,⟨(R u108 Z1849 108),(R (R Z7289 u64 64) u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z3232 u64 64),Z4568⟩,⟨⟨Z985,Z6214,Z985,Z985⟩,⟨Z2204,(R Z7782 u116 116),Z2204,Z2204⟩,Z3635,(R (R Z4923 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5005,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R (R Z6292 u64 64) u128 128),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,(R u124 (R u108 Z2285 108) 124),Z3716⟩,⟨⟨Z177,(R (R Z5228 u15 15) u79 79),Z177,Z177⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z6594 u123 123),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u108 Z2472 108),Z4052⟩,⟨⟨Z406,Z5603,Z406,Z406⟩,⟨(R u93 Z1592 93),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z685,Z6030,Z685,Z685⟩,⟨(R Z1950 u40 40),(R (R Z7445 u40 40) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3337,Z4735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5063 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),Z6350,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2320 109),Z3764⟩,⟨⟨Z244,(R (R Z5249 u15 15) u79 79),Z244,Z244⟩,⟨(R u92 Z1460 92),(R Z6658 u116 116),(R u92 Z1460 92),(R u92 Z1460 92)⟩,(R u113 Z2519 113),Z4119⟩,⟨⟨Z478,Z5701,Z478,Z478⟩,⟨Z1736,Z7132,Z1736,Z1736⟩,(R u56 (R u24 Z2853 24) 56),Z4374⟩,⟨⟨Z793,Z6102,Z793,Z793⟩,⟨(R u39 Z1990 39),(R (R Z7500 u64 64) u128 128),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3454,(R (R Z4774 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5133,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6430,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u45 Z2337 45),Z3873⟩,⟨⟨Z295,(R (R Z5275 u15 15) u79 79),Z295,Z295⟩,⟨(R u93 Z1493 93),(R (R (R Z6706 u64 64) u122 122) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2577 49),Z4170⟩,⟨⟨Z522,Z5852,Z522,Z522⟩,⟨(R Z1814 u103 103),(R (R Z7199 u80 80) u122 122),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u109 (R u93 Z3150 93) 109),Z4476⟩,⟨⟨(R u86 Z926 86),(R (R Z6168 u64 64) u128 128),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z2144,(R (R Z7742 u40 40) u116 116),Z2144,Z2144⟩,Z3575,Z4869⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5185,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z6556,Z1341,Z1341⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z3982 u15 15) u79 79)⟩,⟨⟨(R u24 Z356 24),Z5328,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R Z6783 u80 80),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,(R u113 Z2708 113),(R (R Z4209 u15 15) u79 79)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5990,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1857,(R Z7354 u40 40),Z1857,Z1857⟩,(R (R Z3258 u123 123) u128 128),Z4595⟩,⟨⟨(R u24 Z990 24),(R Z6234 u80 80),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z2212 u44 44),(R (R Z7803 u40 40) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3644,(R (R Z4927 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5027,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R Z6300 u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2297 45),Z3722⟩,⟨⟨Z186,(R (R Z5234 u15 15) u79 79),Z186,Z186⟩,⟨(R u92 Z1447 92),(R (R Z6608 u40 40) u116 116),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u113 Z2507 113),Z4058⟩,⟨⟨(R u65 Z440 65),Z5642,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6875 u122 122),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u39 Z2807 39),(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z695,Z6050,Z695,Z695⟩,⟨Z1960,(R (R Z7455 u80 80) u116 116),Z1960,Z1960⟩,Z3352,Z4744⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5068 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R Z6378 u116 116),Z1165,Z1165⟩,(R u109 Z2324 109),Z3793⟩,⟨⟨Z262,(R (R Z5256 u15 15) u79 79),Z262,Z262⟩,⟨(R u29 Z1475 29),(R (R Z6668 u116 116) u123 123),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2525 49),Z4126⟩,⟨⟨Z496,Z5733,Z496,Z496⟩,⟨Z1762,(R Z7158 u116 116),Z1762,Z1762⟩,Z2953,Z4420⟩,⟨⟨Z797,Z6118,Z797,Z797⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R (R Z7556 u64 64) u116 116) u128 128),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z3489,(R (R Z4779 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5142,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R Z6440 u122 122),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2357 109),Z3877⟩,⟨⟨(R Z321 u15 15),(R (R Z5280 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1497 93),Z6754,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2588 49),(R (R Z4191 u15 15) u79 79)⟩,⟨⟨(R Z559 u79 79),Z5879,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1821,(R Z7249 u40 40),Z1821,Z1821⟩,(R Z3181 u64 64),Z4519⟩,⟨⟨Z941,Z6182,Z941,Z941⟩,⟨(R Z2157 u44 44),(R Z7754 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3613,Z4905⟩⟩,⟨⟨⟨Z159,(R (R Z5197 u15 15) u79 79),Z159,Z159⟩,⟨(R Z1358 u122 122),(R Z6564 u123 123),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u45 (R u39 Z2396 39) 45),Z3994⟩,⟨⟨Z364,Z5376,Z364,Z364⟩,⟨(R u93 (R u86 Z1535 86) 93),(R (R Z6790 u80 80) u122 122),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,Z2734,(R (R Z4215 u15 15) u79 79)⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z5998 u40 40),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7372 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z3263 u123 123),Z4604⟩,⟨⟨(R u24 Z996 24),Z6254,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2241 u123 123),(R (R (R (R Z7807 u40 40) u64 64) u116 116) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3671,(R (R Z4932 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4973,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1008 24),(R Z6270 u116 116),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R (R Z7848 u64 64) u123 123) u128 128),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3680⟩,⟨⟨Z165,(R (R Z5206 u15 15) u79 79),Z165,Z165⟩,⟨(R u92 Z1388 92),(R Z6578 u116 116),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z4015⟩,⟨⟨Z383,Z5537,Z383,Z383⟩,⟨(R u29 Z1557 29),(R (R Z6847 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u86 Z2769 86),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z618,Z6012,Z618,Z618⟩,⟨(R Z1920 u103 103),(R Z7401 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3321,Z4655⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 Z1142 86) u88 88),(R (R Z6318 u40 40) u80 80),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,(R u45 Z2306 45),Z3756⟩,⟨⟨Z192,(R (R Z5240 u15 15) u79 79),Z192,Z192⟩,⟨(R u92 Z1453 92),(R (R Z6620 u40 40) u122 122),(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u113 Z2512 113),Z4082⟩,⟨⟨Z460,Z5658,Z460,Z460⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7004,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2836 u103 103) u120 120),Z4258⟩,⟨⟨(R Z721 u80 80),(R Z6070 u40 40),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1969,(R (R (R (R Z7467 u40 40) u64 64) u80 80) u128 128),Z1969,Z1969⟩,Z3382,Z4766⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5087,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),Z6412,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2330 45),Z3842⟩,⟨⟨(R u86 Z281 86),(R (R Z5262 u15 15) u79 79),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u93 Z1486 93),(R Z6678 u122 122),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z4146⟩,⟨⟨Z504,Z5745,Z504,Z504⟩,⟨(R u39 Z1782 39),(R (R Z7187 u64 64) u128 128),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z3019,Z4442⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6138 u40 40),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7607 u40 40),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3501,Z4827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5163,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z6536,Z1304,Z1304⟩,(R u109 Z2362 109),Z3882⟩,⟨⟨(R Z349 u103 103),(R (R Z5297 u15 15) u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1506 29),(R (R Z6763 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2614 113),(R (R Z4201 u15 15) u79 79)⟩,⟨⟨(R Z564 u79 79),Z5954,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z7267 u40 40),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R (R Z3207 u122 122) u128 128),Z4535⟩,⟨⟨Z968,(R Z6204 u40 40),Z968,Z968⟩,⟨(R Z2187 u122 122),(R Z7771 u40 40),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3620,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4997,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1029 92),Z6280,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u108 Z2281 108),Z3708⟩,⟨⟨Z173,(R (R Z5224 u15 15) u79 79),Z173,Z173⟩,⟨(R u92 Z1440 92),Z6586,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R (R (R Z2460 u40 40) u44 44) u64 64),Z4042⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5593,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1581 93),(R Z6858 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2781 u120 120),(R (R Z4230 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6024 u123 123),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1946 u40 40),(R (R Z7415 u40 40) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3328,Z4671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5060 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1146 86),(R Z6332 u80 80),(R u86 Z1146 86),(R u86 Z1146 86)⟩,(R u109 Z2316 109),Z3761⟩,⟨⟨(R u65 Z227 65),(R (R Z5246 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,(R u113 Z2516 113),Z4094⟩,⟨⟨Z472,Z5691,Z472,Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7074 u40 40) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2841 56),Z4288⟩,⟨⟨Z790,Z6086,Z790,Z790⟩,⟨Z1974,(R (R (R Z7485 u64 64) u80 80) u128 128),Z1974,Z1974⟩,Z3434,(R (R Z4771 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5127,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1209 24),(R Z6420 u40 40),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2334 45),Z3861⟩,⟨⟨(R u86 Z289 86),(R (R Z5270 u15 15) u79 79),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u93 Z1490 93),(R Z6696 u123 123),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2558 113),Z4156⟩,⟨⟨Z509,Z5801,Z509,Z509⟩,⟨Z1811,(R Z7193 u80 80),Z1811,Z1811⟩,(R u45 (R u29 Z3125 29) 45),Z4452⟩,⟨⟨Z907,Z6150,Z907,Z907⟩,⟨(R u45 Z2084 45),(R Z7733 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3564,Z4857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5177,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R Z6548 u116 116),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2381,Z3886⟩,⟨⟨Z353,(R (R Z5305 u15 15) u79 79),Z353,Z353⟩,⟨(R u93 (R u86 Z1528 86) 93),(R (R Z6778 u64 64) u128 128),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,(R u56 Z2647 56),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z570,Z5968,Z570,Z570⟩,⟨Z1851,(R Z7302 u80 80),Z1851,Z1851⟩,(R Z3234 u64 64),Z4582⟩,⟨⟨Z986,Z6218,Z986,Z986⟩,⟨Z2209,(R (R (R Z7786 u64 64) u116 116) u128 128),Z2209,Z2209⟩,Z3639,(R (R Z4924 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5007,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z6293 u80 80),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,(R u108 Z2286 108),Z3718⟩,⟨⟨Z179,(R (R Z5229 u15 15) u79 79),Z179,Z179⟩,⟨(R u92 Z1444 92),(R (R Z6598 u64 64) u128 128),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R (R Z2485 u80 80) u128 128),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u1 Z408 1),Z5607,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),(R Z6869 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 Z2796 56),(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z686,Z6034,Z686,Z686⟩,⟨Z1951,(R (R Z7447 u80 80) u116 116),Z1951,Z1951⟩,Z3339,Z4737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5064 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),Z6362,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2321 109),Z3765⟩,⟨⟨Z247,(R (R Z5251 u15 15) u79 79),Z247,Z247⟩,⟨(R u29 Z1471 29),(R Z6660 u116 116),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2521 113),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨Z486,Z5718,Z486,Z486⟩,⟨Z1759,Z7140,Z1759,Z1759⟩,(R u49 Z2895 49),Z4378⟩,⟨⟨Z794,Z6106,Z794,Z794⟩,⟨(R u39 Z1995 39),Z7534,(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3456,(R (R Z4775 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5136,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z6432,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,(R u45 Z2338 45),Z3874⟩,⟨⟨Z300,(R (R Z5276 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1494 93),(R (R (R Z6708 u64 64) u122 122) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2578 49),Z4184⟩,⟨⟨Z528,Z5855,Z528,Z528⟩,⟨Z1815,(R (R (R Z7201 u64 64) u80 80) u128 128),Z1815,Z1815⟩,(R u109 (R u93 Z3151 93) 109),Z4486⟩,⟨⟨(R u86 Z927 86),Z6170,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z2145,(R (R Z7745 u40 40) u122 122),Z2145,Z2145⟩,Z3589,Z4888⟩⟩,⟨⟨⟨Z139,Z5192,Z139,Z139⟩,⟨(R u92 Z1344 92),(R Z6558 u122 122),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u45 Z2385 45),(R (R Z3983 u15 15) u79 79)⟩,⟨⟨Z358,Z5330,Z358,Z358⟩,⟨(R u93 Z1532 93),(R Z6784 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2713 113),(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5992,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u108 Z1859 108),(R Z7362 u40 40),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z3259 u123 123) u128 128),Z4596⟩,⟨⟨Z992,Z6238,Z992,Z992⟩,⟨(R u108 Z2217 108),(R (R Z7804 u40 40) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3645,(R (R Z4928 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5028,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1128 86),(R Z6309 u80 80),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u45 Z2298 45),Z3733⟩,⟨⟨Z188,(R (R Z5235 u15 15) u79 79),Z188,Z188⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z6610 u40 40),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,(R u113 Z2508 113),Z4070⟩,⟨⟨(R u65 Z441 65),Z5646,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1659,(R (R Z6877 u64 64) u128 128),Z1659,Z1659⟩,Z2828,(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z696,Z6062,Z696,Z696⟩,⟨Z1961,(R (R (R Z7460 u64 64) u80 80) u128 128),Z1961,Z1961⟩,Z3357,Z4750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5071 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z6382,Z1167,Z1167⟩,(R u109 Z2325 109),Z3794⟩,⟨⟨(R Z270 u22 22),(R (R Z5257 u15 15) u79 79),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u29 Z1476 29),(R (R (R Z6670 u64 64) u116 116) u128 128),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2526 49),Z4128⟩,⟨⟨Z497,Z5736,Z497,Z497⟩,⟨Z1763,(R (R (R Z7162 u64 64) u116 116) u128 128),Z1763,Z1763⟩,Z2965,Z4422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6130,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7558 u122 122),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z3495,(R (R Z4782 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5143,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R Z6442 u123 123),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2358 109),Z3878⟩,⟨⟨Z329,(R (R Z5283 u15 15) u79 79),Z329,Z329⟩,⟨(R u93 Z1499 93),Z6755,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2589 49),(R (R Z4192 u15 15) u79 79)⟩,⟨⟨(R Z560 u79 79),Z5899,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1822,(R Z7251 u116 116),Z1822,Z1822⟩,(R Z3182 u64 64),Z4526⟩,⟨⟨Z959,Z6184,Z959,Z959⟩,⟨(R Z2158 u44 44),(R (R (R Z7758 u64 64) u116 116) u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3614,Z4910⟩⟩,⟨⟨⟨Z161,(R (R Z5198 u15 15) u79 79),Z161,Z161⟩,⟨Z1360,(R (R Z6566 u64 64) u128 128),Z1360,Z1360⟩,(R u109 Z2411 109),Z3996⟩,⟨⟨(R u24 Z365 24),Z5407,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1536 93),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u56 Z2736 56),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R u92 Z605 92),(R Z6000 u40 40),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7383 u116 116),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z3317,Z4614⟩,⟨⟨Z999,Z6256,Z999,Z999⟩,⟨(R u108 Z2269 108),(R Z7808 u40 40),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3672,(R (R Z4935 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1017 92),(R Z6272 u116 116),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u108 Z2277 108),Z3682⟩,⟨⟨Z166,(R (R Z5207 u15 15) u79 79),Z166,Z166⟩,⟨(R u92 Z1391 92),(R Z6580 u116 116),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R (R Z2457 u40 40) u44 44),Z4023⟩,⟨⟨Z386,Z5550,Z386,Z386⟩,⟨(R u29 Z1566 29),(R Z6848 u40 40),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2777,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6014,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1924,(R (R Z7405 u80 80) u116 116),Z1924,Z1924⟩,Z3325,Z4656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5049,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u86 Z1143 86) u88 88),(R (R Z6326 u80 80) u116 116),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,(R u45 Z2312 45),Z3758⟩,⟨⟨Z193,(R (R Z5241 u15 15) u79 79),Z193,Z193⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z6622 u40 40) u123 123),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u113 Z2513 113),Z4084⟩,⟨⟨Z465,Z5673,Z465,Z465⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7022 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2837 u103 103) u120 120),Z4270⟩,⟨⟨Z722,(R Z6078 u116 116),Z722,Z722⟩,⟨Z1971,(R (R Z7474 u80 80) u116 116),Z1971,Z1971⟩,Z3385,Z4767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5110,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z6414,Z1200,Z1200⟩,(R u45 Z2331 45),Z3843⟩,⟨⟨(R u86 Z285 86),(R (R Z5263 u15 15) u79 79),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u93 Z1487 93),(R Z6680 u122 122),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2532 49),Z4148⟩,⟨⟨Z506,Z5752,Z506,Z506⟩,⟨(R u39 Z1783 39),(R Z7188 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u45 (R u29 Z3115 29) 45),Z4444⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6140 u40 40),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7618 u116 116),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3503,Z4837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5164,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R Z6538 u40 40),Z1307,Z1307⟩,(R u109 Z2363 109),Z3883⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5298 u15 15) u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u29 Z1507 29),(R Z6771 u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2617 113),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z565,Z5960,Z565,Z565⟩,⟨Z1845,(R Z7278 u116 116),Z1845,Z1845⟩,(R Z3208 u128 128),Z4546⟩,⟨⟨Z979,(R Z6210 u116 116),Z979,Z979⟩,⟨Z2189,(R (R Z7773 u40 40) u122 122),Z2189,Z2189⟩,Z3632,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5000,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z6282 u122 122),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u124 (R u108 Z2282 108) 124),Z3710⟩,⟨⟨Z174,(R (R Z5225 u15 15) u79 79),Z174,Z174⟩,⟨(R u92 Z1441 92),Z6588,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R (R (R Z2461 u40 40) u44 44) u64 64),Z4046⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5599,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1583 93),(R (R Z6860 u40 40) u122 122),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2787,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨Z671,(R (R Z6026 u64 64) u128 128),Z671,Z671⟩,⟨(R Z1947 u40 40),(R (R Z7417 u80 80) u116 116),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3333,Z4732⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5061 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u86 Z1147 86) u88 88),(R (R (R Z6346 u64 64) u80 80) u128 128),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,(R u109 Z2317 109),Z3762⟩,⟨⟨(R u65 Z233 65),(R (R Z5247 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z6654 u116 116),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R u113 Z2517 113),Z4104⟩,⟨⟨Z475,Z5697,Z475,Z475⟩,⟨Z1723,(R (R Z7076 u80 80) u116 116),Z1723,Z1723⟩,(R u56 (R u24 Z2844 24) 56),Z4294⟩,⟨⟨Z791,(R Z6094 u123 123),Z791,Z791⟩,⟨Z1975,(R (R (R (R Z7487 u64 64) u80 80) u122 122) u128 128),Z1975,Z1975⟩,Z3451,(R (R Z4772 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5129,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z6426 u116 116),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u45 Z2335 45),Z3866⟩,⟨⟨(R u86 Z290 86),(R (R Z5271 u15 15) u79 79),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u93 Z1491 93),(R (R Z6698 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2575,Z4162⟩,⟨⟨Z510,Z5842,Z510,Z510⟩,⟨(R Z1812 u103 103),(R (R Z7194 u40 40) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u109 (R u93 Z3141 93) 109),Z4462⟩,⟨⟨(R u86 Z920 86),Z6154,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z2133,Z7736,Z2133,Z2133⟩,Z3566,Z4859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5181,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1332,Z6550,Z1332,Z1332⟩,Z2382,Z3946⟩,⟨⟨Z354,(R (R Z5306 u15 15) u79 79),Z354,Z354⟩,⟨(R u93 Z1529 93),(R Z6779 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2652 u60 60),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨Z576,(R Z5970 u80 80),Z576,Z576⟩,⟨(R u108 Z1853 108),(R Z7303 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3235 u64 64),Z4584⟩,⟨⟨Z988,(R (R Z6230 u64 64) u128 128),Z988,Z988⟩,⟨(R Z2210 u44 44),(R (R Z7790 u64 64) u128 128),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3641,(R (R Z4925 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5010,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z6294 u80 80),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,(R u124 (R u108 Z2287 108) 124),Z3719⟩,⟨⟨Z184,(R (R Z5230 u15 15) u79 79),Z184,Z184⟩,⟨(R u92 Z1445 92),(R (R Z6600 u64 64) u128 128),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u49 Z2505 49),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R u1 Z420 1),Z5633,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1606,(R (R Z6871 u116 116) u122 122),Z1606,Z1606⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z693,Z6038,Z693,Z693⟩,⟨Z1953,(R (R (R Z7452 u64 64) u80 80) u128 128),Z1953,Z1953⟩,Z3341,Z4739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5066 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1158 24),Z6366,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2322 109),Z3773⟩,⟨⟨Z249,(R (R Z5252 u15 15) u79 79),Z249,Z249⟩,⟨(R u29 Z1472 29),(R (R Z6662 u116 116) u122 122),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2523 49),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨Z488,Z5719,Z488,Z488⟩,⟨Z1760,(R (R Z7144 u64 64) u128 128),Z1760,Z1760⟩,(R (R Z2942 u122 122) u123 123),Z4414⟩,⟨⟨Z795,(R Z6110 u80 80),Z795,Z795⟩,⟨(R u39 Z1996 39),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3458,(R (R Z4777 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5139,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6434,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R u45 Z2339 45),Z3875⟩,⟨⟨(R u39 Z307 39),(R (R Z5278 u15 15) u79 79),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u93 Z1495 93),(R (R (R Z6712 u64 64) u123 123) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2579 49),Z4188⟩,⟨⟨Z532,Z5862,Z532,Z532⟩,⟨(R Z1817 u103 103),(R Z7212 u122 122),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3158,Z4507⟩,⟨⟨(R u86 Z928 86),(R Z6173 u80 80),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z2146,(R (R Z7746 u40 40) u123 123),Z2146,Z2146⟩,Z3591,Z4903⟩⟩,⟨⟨⟨Z141,(R (R Z5194 u15 15) u79 79),Z141,Z141⟩,⟨(R u92 Z1347 92),(R Z6560 u122 122),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 (R u39 Z2393 39) 45),(R (R Z3984 u15 15) u79 79)⟩,⟨⟨(R u24 Z359 24),Z5335,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1533 93),(R (R Z6787 u80 80) u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2719 113),(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R u92 Z594 92),Z5994,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u108 Z1862 108),Z7365,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z3260 u123 123) u128 128),Z4602⟩,⟨⟨Z993,Z6242,Z993,Z993⟩,⟨(R u108 Z2219 108),(R (R (R Z7805 u40 40) u116 116) u122 122),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3649,(R (R Z4930 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5037,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1139 86),(R Z6310 u80 80),(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u45 Z2299 45),Z3735⟩,⟨⟨Z189,(R (R Z5236 u15 15) u79 79),Z189,Z189⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z6612 u40 40),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u113 Z2509 113),Z4072⟩,⟨⟨(R u65 Z447 65),Z5652,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6880 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2831,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R Z718 u80 80),Z6064,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1962,(R (R (R Z7462 u40 40) u80 80) u116 116),Z1962,Z1962⟩,Z3359,(R (R Z4751 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5072 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z6386,Z1193,Z1193⟩,(R u109 Z2326 109),Z3799⟩,⟨⟨Z275,(R (R Z5258 u15 15) u79 79),Z275,Z275⟩,⟨(R u29 Z1483 29),(R (R (R Z6672 u64 64) u116 116) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2527 49),Z4134⟩,⟨⟨Z498,Z5737,Z498,Z498⟩,⟨Z1765,(R (R Z7169 u64 64) u128 128),Z1765,Z1765⟩,(R Z2970 u60 60),Z4426⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6132,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2069,Z7592,Z2069,Z2069⟩,Z3496,(R (R Z4783 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R Z6444 u123 123),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2359 109),Z3879⟩,⟨⟨Z332,(R (R Z5284 u15 15) u79 79),Z332,Z332⟩,⟨(R u29 Z1501 29),(R Z6758 u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2590 49),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R Z561 u79 79),Z5935,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1828,(R Z7257 u40 40),Z1828,Z1828⟩,Z3183,Z4527⟩,⟨⟨Z960,Z6194,Z960,Z960⟩,⟨(R Z2159 u44 44),(R (R Z7762 u64 64) u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3615,Z4912⟩⟩,⟨⟨⟨Z162,(R (R Z5199 u15 15) u79 79),Z162,Z162⟩,⟨Z1380,(R (R Z6568 u64 64) u128 128),Z1380,Z1380⟩,(R u109 Z2420 109),Z3998⟩,⟨⟨(R u24 Z367 24),Z5526,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1553,(R Z6840 u40 40),Z1553,Z1553⟩,(R u56 Z2745 56),(R (R Z4217 u15 15) u79 79)⟩,⟨⟨(R u108 Z606 108),(R Z6006 u116 116),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u109 Z1905 109),(R (R (R Z7387 u64 64) u116 116) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3318,Z4616⟩,⟨⟨(R u24 Z1001 24),Z6258,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R (R Z7836 u64 64) u116 116) u128 128),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3674,(R (R Z4936 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20258 ok20258)
