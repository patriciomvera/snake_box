import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 118757524668552) (lf 7895891089861657165840) (lf 118757524668552) (lf 118757524668552)) (node (lf 499741) (lf 7896026213243641315372) (lf 499741) (lf 499741)) (node (lf 12765570287955020955674) (lf 16510222454) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005338443943) (lf 7084252369413516525592) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 8265060179407863906358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 114361021349968) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 864776894858919964) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 6641539521041959993372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 91268592222216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906709681)) (node (node (lf 83418980732527781374738436) (lf 95663149309998) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098977826827436180) (lf 774706002963824670) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 82472901722126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3187075))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 990878240020267148) (lf 7526983229984559317008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 810743596075876398) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 17181491270) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432581) (lf 783715955024183312) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751766537) (lf 6715371531134182948888) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 963882476215369804) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1153040265016705092) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 96217938927759) (lf 96217938927759)) (node (lf 792729753094504590) (lf 7084324429206577840156) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8707854109071898083468) (lf 7969741112153366380552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662547)) (node (node (lf 810733705035423876) (lf 1008913530995081268) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1107989974220161174) (lf 8264952079822667284510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038939215052822) (lf 11812372500) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 8264916043329066860560) (lf 352291) (lf 352291)) (node (lf 140750441906352) (lf 7896125293534955274286) (lf 140750441906352) (lf 140750441906352)) (node (lf 1585320401457315920) (lf 134155988795496) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 702645109250031640) (lf 1138699) (lf 1138699)) (node (lf 8560081976655523119240) (lf 7084333434206809341976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 1441947) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1153056760912593012) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 1008893184392585246) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106114751766673) (lf 8264952078723155656732) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513254010118275088) (lf 7674737322161552801800) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2023543)) (node (node (lf 118207768879239) (lf 105558753960000) (lf 118207768879239) (lf 118207768879239)) (node (lf 434217) (lf 8265060166213724373022) (lf 434217) (lf 434217)) (node (lf 53332287348821) (lf 17181098006) (lf 53332287348821) (lf 53332287348821)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 7527136352371890192400) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 140749300858916) (lf 1925349) (lf 1925349))) (node (node (lf 81000833945388945089052676) (lf 89620398899224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 7379562404179991855128) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 2097307) (lf 15772262603) (lf 15772262603)) (lf 7315497005)) (node (node (lf 936845489248256136) (lf 864785697394393132) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308920467) (lf 6346436652957855711262) (lf 16308920467) (lf 16308920467)) (node (lf 14027432081) (lf 108861046964236) (lf 14027432081) (lf 14027432081)) (lf 860249)) (node (node (lf 48929945346069) (lf 112163272949836) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 7527172394363048755240) (lf 1564851) (lf 1564851)) (node (lf 6510288921) (lf 114360350015526) (lf 6510288921) (lf 6510288921)) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 1286299) (lf 6346382602065745772560) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 864785692092792876) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 118760409858116) (lf 1728715) (lf 1728715))) (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 8264843990133075312664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1098997068146311256) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 89620667334684) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 711654508668895260) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 114358336749576) (lf 112713566560397) (lf 112713566560397)) (lf 17248886993)) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405351) (lf 6715398556030482104350) (lf 3691405351) (lf 3691405351)) (node (lf 102762974726246480931749908) (lf 107761669537806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302559) (lf 6346436645261274316816) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 7379517380278345973806) (lf 1564855) (lf 1564855)) (node (lf 14832738461) (lf 13959544912) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370117) (lf 864780748316999696) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824421) (lf 7895963151853741735960) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 10402988040) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1153035867104346182) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 819744752982736926) (lf 10671480971) (lf 10671480971)) (node (lf 97318524526761) (lf 7895981168451274506268) (lf 97318524526761) (lf 97318524526761)) (node (lf 13624729743) (lf 891809492369981448) (lf 13624729743) (lf 13624729743)) (lf 1108019665060905138)) (node (node (lf 47832447000599) (lf 918834390481076278) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362526773) (lf 7896026205547059920926) (lf 4362526773) (lf 4362526773)) (node (lf 119311441649815) (lf 129752305074196) (lf 119311441649815) (lf 119311441649815)) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 7895990169053459496976) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 7084369478396991160372) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 134156257230956) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 756694357796782104) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 8264925054926368129048) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 13288824902) (lf 119310502109321) (lf 119310502109321)) (lf 15638257865)) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460905) (lf 8264961085922410414108) (lf 12953460905) (lf 12953460905)) (node (lf 14027432081) (lf 7969930263337716285448) (lf 14027432081) (lf 14027432081)) (lf 16577781975)) (node (node (lf 118209782145171) (lf 1008913531800387648) (lf 118209782145171) (lf 118209782145171)) (node (lf 532505) (lf 7527046293573482151976) (lf 532505) (lf 532505)) (node (lf 53332287348809) (lf 107763145932836) (lf 53332287348809) (lf 53332287348809)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 7527172381168909221904) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 963869282075836468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 936845490657034278) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 1008889885857701912) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059404) (lf 8265006119719660945432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 891820488761327684) (lf 1679437) (lf 1679437)) (lf 130307900154029)) (node (node (lf 82814444134824463330082835) (lf 918828892922937388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557072917) (lf 7084306415907579953182) (lf 3557072917) (lf 3557072917)) (node (lf 15101206673) (lf 129751768203276) (lf 15101206673) (lf 15101206673)) (lf 208914457788476)) (node (node (lf 1677893641) (lf 123156241842260) (lf 1677893641) (lf 1677893641)) (node (lf 1400987) (lf 1008898681950863400) (lf 1400987) (lf 1400987)) (node (lf 119311441666201) (lf 11140972582) (lf 119311441666201) (lf 119311441666201)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 7895909104260166680592) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 900814489111822380) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 135253084520516) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 7084261376612771282968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 8265060184905422045248) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 7969885260326791331908) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 963856087936163868) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 6420223628153316507676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 134149546344456) (lf 121509793800333) (lf 121509793800333)) (lf 140753327947984)) (node (node (lf 99516339658901) (lf 918833290969448500) (lf 99516339658901) (lf 99516339658901)) (node (lf 7986405399) (lf 7895990176750040891422) (lf 7986405399) (lf 7986405399)) (node (lf 65426915254343) (lf 127552879132686) (lf 65426915254343) (lf 65426915254343)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 7527028265980833103888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 127557845188696) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261177481) (lf 918823943845543952) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289447) (lf 6715389545532692463640) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125765) (lf 10403020812) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 9002983999846767853648) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 878307491057238046) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783081) (lf 783712102706954268) (lf 106114751783081) (lf 106114751783081)) (node (lf 13960265870) (lf 1062946278210371592) (lf 13960265870) (lf 13960265870)) (lf 958517)) (node (node (lf 84023517546408279848181766) (lf 1008913531129298998) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362526745) (lf 864777995511398430) (lf 4362526745) (lf 4362526745)) (node (lf 135804116164759) (lf 9002983966861419020308) (lf 135804116164759) (lf 135804116164759)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 810727103401459728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 140752589652184) (lf 2097262) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7453250302387237781643) (lf 783709902542848024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 810731501447970840) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 15570526312) (lf 128107132035209) (lf 128107132035209)) (lf 15638012073)) (node (node (lf 97316510998665) (lf 92369916166184) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 1843409) (lf 9002983960264349253640) (lf 1843409) (lf 1843409)) (lf 7986913385)) (node (node (lf 6715326495144419672198) (lf 109962102210632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516139) (lf 8264925063722461151272) (lf 516139) (lf 516139)) (node (lf 5973401625) (lf 127554355527716) (lf 5973401625) (lf 5973401625)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 7896125277042280857616) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 7527136373262611120182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 1098975077242667046) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 774708756574732316) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 918817892505059352) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 972886381565771846) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845)) (node (node (lf 12013723795) (lf 963864884029186092) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7895963155152276619294) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 17181016076) (lf 14430134419) (lf 14430134419)) (lf 17181884606)) (node (node (lf 119307280507029) (lf 6198790635077291409424) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 119311374549144) (lf 13154779204) (lf 119311374549144) (lf 119311374549144)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 6420178585559972954128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 127556637229126) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454791) (lf 702640711203520528) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 7895918115857467949080) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 918844280784126024) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 8560226106682844512324) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 1008913529384468508) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 8264898035527627112476) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 7969732104954111623176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140753059315888)) (node (node (lf 702645114753925252) (lf 963869287243235380) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505322663) (lf 7379508364282998194206) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 135249460641806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 104464276209814) (lf 6715389541134645952528) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115624304816) (lf 7896071250339426730030) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517712) (lf 135254426697816) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454313395251101828) (lf 1008895936393117712) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 7895981166252251250712) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 10403086356) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1153049062452035672) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 918821190502998046) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460911) (lf 7379508363183486566428) (lf 12953460911) (lf 12953460911)) (node (lf 44535388905489) (lf 7674728314962298044424) (lf 44535388905489) (lf 44535388905489)) (lf 134706416615604)) (node (node (lf 87421443301511) (lf 918839888039215168) (lf 87421443301511) (lf 87421443301511)) (node (lf 450585) (lf 7896107270340352737310) (lf 450585) (lf 450585)) (node (lf 1108004270019068054) (lf 118757322850326) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211543))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552453) (lf 819734302656217104) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 7896071253637961613364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 7969741127546529169444) (lf 827459) (lf 827459))) (node (node (lf 42333143965709) (lf 864780748853870616) (lf 42333143965709) (lf 42333143965709)) (node (lf 15771984011) (lf 7379517368183718068248) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769480) (lf 16375832692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742763)) (node (node (lf 792713258540826760) (lf 783720904101576748) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 918820091528314908) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 9002686724887965515788) (lf 14027432137) (lf 14027432137)) (lf 974937)) (node (node (lf 7896026205551489900678) (lf 1008916274136809539) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 8264961092519480180776) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 135250937036836) (lf 5973385289) (lf 5973385289)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 8265105194513416765456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 900819986669961270) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1153049059096592422) (lf 1990819) (lf 1990819))) (node (node (lf 112711552868493) (lf 819744752848519196) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 8265105198911463276568) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (lf 201218077835310)) (node (node (lf 29139004497941) (lf 864786796906020910) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 6715389548831227346974) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 9002947933666353479692) (lf 64327403610181) (lf 64327403610181)) (lf 2105537)) (node (node (lf 972861642219094152) (lf 6715299469142098378768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 7896017206044386557996) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 15570698344) (lf 761931) (lf 761931)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 237595) (lf 8264825971336519286800) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 2097328) (lf 1810643) (lf 1810643))) (node (node (lf 22541129293831) (lf 3187075) (lf 22541129293831) (lf 22541129293831)) (node (lf 100616656707719) (lf 7379400274593406222360) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 1008906378532257846) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1098992670099800144) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 900809546141335580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 7084261378811794538524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 11812274184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17248919761)) (node (node (lf 83418980840616371656237074) (lf 963865988708352046) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 90169483231246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 990895282651873428) (lf 711647911599128592) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581247) (lf 7896017207143898185774) (lf 1581247) (lf 1581247)) (node (lf 761885) (lf 118761215164496) (lf 761885) (lf 761885))) (node (node (lf 92918464454789) (lf 810737552788455440) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046766629) (lf 7084306412609045069848) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 1008918473160163404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1153055658179723332) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671497359) (lf 810737553727979550) (lf 10671497359) (lf 10671497359)) (node (lf 855780697969082510) (lf 7379472334386467536924) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027415751) (lf 8560036922513145774088) (lf 14027415751) (lf 14027415751)) (lf 16443662515)) (node (node (lf 1237015) (lf 864791194952532022) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 7084369466302363254814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441748167) (lf 107762072190996) (lf 119311441748167) (lf 119311441748167)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 6641611572038928285712) (lf 417827) (lf 417827)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 135255500439656) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 878287699444989976) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 7527055291976643887128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013061) (lf 13153894427) (lf 119311039013061) (lf 119311039013061)) (lf 15503777959)) (node (node (lf 1225023080250851340) (lf 774711505823563816) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953460909) (lf 7084369465202851627036) (lf 12953460909) (lf 12953460909)) (node (lf 14027432137) (lf 7969885227341442498568) (lf 14027432137) (lf 14027432137)) (lf 7986667575)) (node (node (lf 118209782161559) (lf 963875879145463872) (lf 118209782161559) (lf 118209782161559)) (node (lf 434201) (lf 963857187447930910) (lf 434201) (lf 434201)) (node (lf 48934106603593) (lf 140749300744214) (lf 48934106603593) (lf 48934106603593)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 864770298930003984) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 918833285667848244) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 8560262117887677497380) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 83568521404440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 7527136356769936703512) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 747687708499165220) (lf 13758980235) (lf 13758980235)) (lf 13429720636300764741676)) (node (node (lf 936845489248239752) (lf 864785690951942188) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 6420223629252828135454) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 114358605185036) (lf 15101206729) (lf 15101206729)) (lf 208914994790492)) (node (node (lf 1677910025) (lf 963882476215304259) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 7896107275837910876200) (lf 1564843) (lf 1564843)) (node (lf 5973286937) (lf 118758396592166) (lf 5973286937) (lf 5973286937)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 6641530507245635469328) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 7896071249239915102252) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 127556503011396) (lf 1663131) (lf 1663131))) (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707362447522) (lf 6420178589958019465240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1108004267401068632) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 85767544659996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 7895918118056491204636) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 118756383326216) (lf 130306155323589) (lf 130306155323589)) (lf 17248886961)) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309031) (lf 7084333437505344225310) (lf 4228309031) (lf 4228309031)) (node (lf 102762974726248130400518164) (lf 108861181181966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 6420223621556246741008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 7527091332868290822190) (lf 12819226783) (lf 12819226783)) (node (lf 123160135041180) (lf 134154378182736) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 110512261111941) (lf 864770297789153296) (lf 110512261111941) (lf 110512261111941)) (node (lf 92919941079177) (lf 8264898033328603856920) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 738675560167014408) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 8560262136579375169606) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 819741998096760862) (lf 11745222795) (lf 11745222795)) (node (lf 106114751783085) (lf 8264916049926136627228) (lf 106114751783085) (lf 106114751783085)) (node (lf 13960298694) (lf 936845488643768328) (lf 13960298694) (lf 13960298694)) (lf 2007157)) (node (node (lf 47832447049751) (lf 100061195821110) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421737) (lf 8264961087021922041886) (lf 3691421737) (lf 3691421737)) (node (lf 135804250415255) (lf 134150351650836) (lf 135804250415255) (lf 135804250415255)) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 7379517383576880857140) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 135255768875116) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 6715425574329711493144) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 13959913552) (lf 128106595131529) (lf 128106595131529)) (lf 15638257833)) (node (node (lf 97316511015053) (lf 864783498371137576) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 7379562406379015110684) (lf 11879653521) (lf 11879653521)) (node (lf 15101206729) (lf 8560226073697495678984) (lf 15101206729) (lf 15101206729)) (lf 16577781943)) (node (node (lf 100615985488007) (lf 918844286085726280) (lf 100615985488007) (lf 100615985488007)) (node (lf 335897) (lf 8264916056523206393896) (lf 335897) (lf 335897)) (node (lf 6510288983) (lf 108862657576996) (lf 6510288983) (lf 6510288983)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 900799095949033488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1008905279020630068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 972874287676063782) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 734173611149213724) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292645) (lf 900803493995544600) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 936856485035114564) (lf 59928820162635) (lf 59928820162635)) (lf 15906676941)) (node (node (lf 10134659219) (lf 94568939421740) (lf 10134659219) (lf 10134659219)) (node (lf 7852171301) (lf 7379454321087469649950) (lf 7852171301) (lf 7852171301)) (node (lf 1728595) (lf 9396142092) (lf 1728595) (lf 1728595)) (lf 1711431637323710524)) (node (node (lf 5972893717) (lf 123151745450051) (lf 5972893717) (lf 5972893717)) (node (lf 855787295240175770) (lf 6641611587432091074604) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622395033) (lf 134151559610406) (lf 123709622395033) (lf 123709622395033)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 8264843985735028801552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 918828887621337132) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 17181474884) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 963875879145603136) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 8560181070686570725444) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 963877533110681628) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510375) (lf 7084306414808068325404) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 135249057988616) (lf 130305886822541) (lf 130305886822541)) (lf 140753327947952)) (node (node (lf 99516071190661) (lf 918833285130903604) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 8264925058224903012382) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 129751902421006) (lf 48934106488855) (lf 48934106488855)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 756683907872915472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 7379562416274619760686) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 129756868477016) (lf 1843297) (lf 1843297))) (node (node (lf 110512261243017) (lf 89619862028304) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 7084324427007554584600) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 882790748511567884) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153040265822011472) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 900809546275553310) (lf 11745353871) (lf 11745353871)) (node (lf 97318524493969) (lf 7895990175650529263644) (lf 97318524493969) (lf 97318524493969)) (node (lf 13557612686) (lf 1098975075229401096) (lf 13557612686) (lf 13557612686)) (lf 7852433461)) (node (node (lf 87421443301523) (lf 900825489529700416) (lf 87421443301523) (lf 87421443301523)) (node (lf 532535) (lf 7896071241543333707806) (lf 532535) (lf 532535)) (node (lf 135804116066455) (lf 11812388886) (lf 135804116066455) (lf 135804116066455)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 7896017190651223769104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 140752589652176) (lf 135256305746036) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1155085) (lf 810737553325326360) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 7896017195049270280216) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 15838961772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1049465172316979368)) (node (node (lf 114908697043081) (lf 963862690173468712) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1153040260990173192) (lf 15101206673) (lf 15101206673)) (lf 7986913369)) (node (node (lf 7895918115861830975622) (lf 109956800512067) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516123) (lf 7084360464600666636328) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 129753378816036) (lf 53332287332425) (lf 53332287332425)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 30239724216359) (lf 8265060158517142978576) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 864791189650931766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 140749300875302) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 783715955829489692) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 8265060162915189489688) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1044943975603830854) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 14161207443) (lf 1008900880973979692) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 8264898036627138740254) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 9002758782482003574796) (lf 16309182611) (lf 16309182611)) (lf 2097342)) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 7379508371979579588652) (lf 4362575901) (lf 4362575901)) (node (lf 123159866572952) (lf 13288996934) (lf 123159866572952) (lf 123159866572952)) (lf 3506477)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 6641539514444890226704) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 6715425586424339398702) (lf 4228243487) (lf 4228243487)) (node (lf 761941) (lf 129755660517446) (lf 761941) (lf 761941))) (node (node (lf 110510650499207) (lf 878287698908119056) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782921) (lf 8264852997332330070040) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 963880277192114248) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1153035866970128452) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 756694358199435294) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 6420241642551826022428) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 8560027915313891016712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1153051262549885104)) (node (node (lf 810733705035423890) (lf 963869282075697204) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135801968320663) (lf 7527082316872943042590) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 17181032462) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 104464276209806) (lf 7084324422609508073488) (lf 104464276209806) (lf 104464276209806)) (node (lf 140750441922748) (lf 8265006131814288850990) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600517712) (lf 17181638744) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793297612932) (lf 1008885487811190800) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 8264916047727113371672) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 11007123492) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1153055659521900632) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 86867056287774) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702673) (lf 7527082315773431414812) (lf 11879702673) (lf 11879702673)) (node (lf 53331750395921) (lf 7969876220142187741192) (lf 53331750395921) (lf 53331750395921)) (lf 16443654324)) (node (node (lf 100615985504407) (lf 918839882200670272) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362510377) (lf 8265042151815214858270) (lf 4362510377) (lf 4362510377)) (node (lf 1108004270018969750) (lf 127553416003606) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277079))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 7896026197850478526480) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647))) (node (node (lf 42334217707533) (lf 864774695835664408) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 7527091320773662916632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443753096) (lf 16509747227) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059)) (node (node (lf 936828446616682632) (lf 810742501865848876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 8265060165114212745244) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 90169349013516) (lf 114912724066449) (lf 114912724066449)) (lf 7852597337)) (node (node (lf 7896026205551422750854) (lf 1008916280780783688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 7527136365566029725736) (lf 1548467) (lf 1548467)) (node (lf 5973385241) (lf 17181212708) (lf 5973385241) (lf 5973385241)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 6346382606463792283672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 8265042165009354391606) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 936856486444400708) (lf 1597603) (lf 1597603))) (node (node (lf 95118293049477) (lf 819740898585133084) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 6198817663272125448220) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 78074452492296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 201218077802542)) (node (node (lf 46731190542357) (lf 878307492130979886) (lf 46731190542357) (lf 46731190542357)) (node (lf 846776247694688404) (lf 7084324430306089467934) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48933972254741) (lf 9003074034455920082956) (lf 48933972254741) (lf 48933972254741)) (lf 17248821441)) (node (node (lf 118757524684948) (lf 7084234350616960499728) (lf 118757524684948) (lf 118757524684948)) (node (lf 499765) (lf 8264952087519248678956) (lf 499765) (lf 499765)) (node (lf 761883) (lf 15839133804) (lf 761883) (lf 761883)) (lf 3309875))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 253979) (lf 5829873768000938803216) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 108864805060676) (lf 1810635) (lf 1810635))) (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059360903) (lf 7526974227183351070744) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 7527172407557188288576) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1044953872617767000) (lf 7047258149) (lf 7047258149))) (node (node (lf 7526974222789667537028) (lf 900827138327379996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 7379409283991684235292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 107761266884616) (lf 114912724082829) (lf 114912724082829)) (lf 17248919729)) (node (node (lf 83418980840614172431630340) (lf 1008901984982138926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319459988) (lf 8264916051025648255006) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632852) (lf 91268994875406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847))) (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 990895282651873420) (lf 7895918111459421437968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 127557308317776) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499205) (lf 810727102260609040) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 7379454317788934766616) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 8265105227498765598796) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 7969930297422576746566) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745239183) (lf 810734798842003486) (lf 11745239183) (lf 11745239183)) (node (lf 855780697969049742) (lf 7527046286976412385308) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027415695) (lf 1153012773199069192) (lf 14027415695) (lf 14027415695)) (lf 16577880275)) (node (node (lf 30238650343447) (lf 864791188510081078) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220062870) (lf 7527091324072197799966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415315) (lf 118757188632596) (lf 135804250415315) (lf 135804250415315)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 7084333429808762830864) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 963865983540953134) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 17181769832) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2885787659) (lf 734173610880778264) (lf 2885787659) (lf 2885787659)) (node (lf 1044931881915957384) (lf 783709903683698712) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035269) (lf 13154607172) (lf 128107132035269) (lf 128107132035269)) (lf 7047028777)) (node (node (lf 1225023080250851336) (lf 783718705078321192) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11879686289) (lf 819740899725983772) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 8560181037701221892104) (lf 15101206733) (lf 15101206733)) (lf 16577880279)) (node (node (lf 100615985488019) (lf 1008911880586788928) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362412057) (lf 1008893184392724510) (lf 4362412057) (lf 4362412057)) (node (lf 5973401685) (lf 91270471270436) (lf 5973401685) (lf 5973401685)) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 125906229436549) (lf 7896071233846752313360) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878649893058) (lf 7896125296833490157620) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 1153049058962374692) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720907) (lf 107212584943640) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068316684945203691532) (lf 864774696976515096) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1925323) (lf 1044925283906158628) (lf 1925323) (lf 1925323)) (lf 15906726093)) (node (node (lf 1543675923) (lf 878307491996762156) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 6641584558137745408030) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 118756651761676) (lf 123709085524113) (lf 123709085524113)) (lf 208914994790460)) (node (node (lf 48929945346057) (lf 1008918473160097859) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 8265042157312772997160) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 127554489745446) (lf 123709622509769) (lf 123709622509769)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 1269907) (lf 7084252365015470014480) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 120960373571738) (lf 129755526299716) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 6641539518842936737816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852103) (lf 918839882737614912) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 1099005864239333480) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 107212853379100) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 127552476479496) (lf 114912724033677) (lf 114912724033677)) (lf 15638077617)) (node (node (lf 99516339626131) (lf 864790088998453300) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 7527055295275178770462) (lf 3691307031) (lf 3691307031)) (node (lf 1761367) (lf 114358739402766) (lf 1761367) (lf 1761367)) (lf 3416479))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 6715371526736136437776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 819750795330633774) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 135253889826896) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001391241) (lf 878307490117713936) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 6420241640352802766872) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 747682759421771784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1153040265150922822) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 864780749256523806) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526737) (lf 6641611578635998052380) (lf 97318524526737) (lf 97318524526737)) (node (lf 114362766901390) (lf 972874285662797832) (lf 114362766901390) (lf 114362766901390)) (lf 958579)) (node (node (lf 84023517546408279848181778) (lf 963870381587324982) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 450613) (lf 7379562407478526738462) (lf 450613) (lf 450613)) (node (lf 135804116164807) (lf 135249863294996) (lf 135804116164807) (lf 135804116164807)) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7084360451406527102992) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 819754093865517108) (lf 1630403) (lf 1630403)) (node (lf 1153045214430691536) (lf 17181802604) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11476787339) (lf 774702703288090648) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 7084360455804573614104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668971721) (lf 14496235547) (lf 128107668971721) (lf 128107668971721)) (lf 15638241481)) (node (node (lf 97316511015049) (lf 900812295390167080) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460881) (lf 7527136358968959959068) (lf 12953460881) (lf 12953460881)) (node (lf 1712329) (lf 1153035862943596552) (lf 1712329) (lf 1712329)) (lf 16577650871)) (node (node (lf 118208171532423) (lf 918844280247222339) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 7084333443002902364200) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 114360215797796) (lf 53332287348761) (lf 53332287348761)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 8265042144118633463824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 8265105214304626065460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1044931881714122790) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 711654507528044572) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390292621) (lf 7896107267041817853976) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 972885282054144068) (lf 44535388921869) (lf 44535388921869)) (lf 15906676909)) (node (node (lf 12013707411) (lf 94563637682220) (lf 12013707411) (lf 12013707411)) (node (lf 7852171285) (lf 7527028273677414498334) (lf 7852171285) (lf 7852171285)) (node (lf 5839167571) (lf 134149814779916) (lf 5839167571) (lf 5839167571)) (lf 17249001663)) (node (node (lf 5972893705) (lf 123158389325908) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 123159866687688) (lf 135251071254566) (lf 123159866687688) (lf 123159866687688)) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 10478164998020038606868) (lf 6198817656675055681552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 963864884029325356) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 114362497499206) (lf 794717) (lf 794717))) (node (node (lf 79791760605869320014209028) (lf 3383707) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782949) (lf 7526983234382605828120) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 1008911876090396736) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 1153030369411907652) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448974183116652550) (lf 1008895937198424092) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 7527028272577902870556) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 17180983304) (lf 130306960629901) (lf 130306960629901)) (lf 129757943038128)) (node (node (lf 99516339626117) (lf 98966985932852) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 6715425577628246376478) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 9530359822) (lf 65426915254295) (lf 65426915254295)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 8264898028930557345808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744817) (lf 7527136368864564609070) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 14496415832) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6198790635083801870468) (lf 79170474893328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 7527046284777389129752) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 936833944040112140) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 9003056057440805912656) (lf 7986798631) (lf 7986798631))) (node (node (lf 6420178585566483398790) (lf 900827138461597726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 8264925057125391384604) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 140749300629512) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 100615582834835) (lf 900825483422752832) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691323417) (lf 8265006123018195828766) (lf 3691323417) (lf 3691323417)) (node (lf 1108004270019068102) (lf 108861718052886) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 8264952072126085890064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589619408) (lf 17181868148) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 24740152582149) (lf 810731500307120152) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452171) (lf 8264952076524132401176) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 1269870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925227)) (node (node (lf 114910844559501) (lf 1008898686447255592) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031301390908245950482) (lf 7527172387765978988572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712273) (lf 1153049057083326472) (lf 1712273) (lf 1712273)) (lf 974965)) (node (node (lf 7896026205551489900690) (lf 109964249694280) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 8264952085320225423400) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 11006754852) (lf 6510288981) (lf 6510288981)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 963849490866536464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 7896071254737473241142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 9002947947960004640806) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 810737553593761820) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 963853888913047576) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1098987168514752539) (lf 44535388872717) (lf 44535388872717)) (lf 201218077835366)) (node (node (lf 7748434236364146507923) (lf 810743601377476654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 6420241643651337650206) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771729391762) (lf 9002893890470824935436) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2015422)) (node (node (lf 119307280490633) (lf 6420151563962208682000) (lf 119307280490633) (lf 119307280490633)) (node (lf 532541) (lf 7527082324569524437036) (lf 532541) (lf 532541)) (node (lf 778333) (lf 13960085584) (lf 778333) (lf 778333)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 121506572181645) (lf 6715326490739862650896) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 134153707094086) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325703) (lf 711647910458277904) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046766631) (lf 6420223625954293252120) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 1008916274136907848) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8560262135479863541828) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 774708756708950046) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 6641602571436743295004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 1153011673687425032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1990771)) (node (node (lf 810731505810817156) (lf 1008905283517022260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855784546461073558) (lf 810734799982854174) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215151126) (lf 82473304375316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 774698306382430224) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 7527172397661583638574) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348696) (lf 129757942218856) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399558) (lf 1008913528579162128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 792726454291169416) (lf 6641611576436974796824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668906183) (lf 11141341222) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 1153055660595642472) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 963857187447791646) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390276241) (lf 810733700471226396) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750363153) (lf 8560172030501967134728) (lf 53331750363153) (lf 53331750363153)) (lf 134706416615604)) (node (node (lf 118208171548823) (lf 918841539252813888) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362510361) (lf 918821191039942686) (lf 4362510361) (lf 4362510361)) (node (lf 1108003719927611542) (lf 134150485868566) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 8264961079325340647440) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 900818887158333492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1153012775078117412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888517) (lf 900827138058944536) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 16510050422) (lf 1663051) (lf 1663051)) (lf 129758144315562)) (node (node (lf 7674638247921714299016) (lf 810742495423397932) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 1008892084881096732) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 91268860657676) (lf 15101206733) (lf 15101206733)) (lf 958569)) (node (node (lf 1253401) (lf 112161125466188) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 7896071247040891846696) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 11812519974) (lf 6510288969) (lf 6510288969)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 6420169582758764707864) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 918834385179476022) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 972885283463430212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 878301993364799516) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 6346391615862070296604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 81372987424776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248919785)) (node (node (lf 46732801155093) (lf 900827139535339566) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574692) (lf 7379472335485979164702) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327403610133) (lf 1098955282677874700) (lf 64327403610133) (lf 64327403610133)) (lf 17248821441)) (node (node (lf 972861642219094152) (lf 7526956208386795044880) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 7084369473998944649260) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 1441902) (lf 778323) (lf 778323)) (lf 3359035))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 221203) (lf 6198808649475800924176) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 7527136367765052981292) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 114362363281476) (lf 1810587) (lf 1810587))) (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875364007) (lf 702645110390882328) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 900825484228100160) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1062968271127281752) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 918823944650850332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 7526983236581629083676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 108860778528776) (lf 130305886871749) (lf 130305886871749)) (lf 15906513073)) (node (node (lf 83418980840616371656237060) (lf 1008901980485607470) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 6641611579735509680158) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 11812323342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 8117414155484147122316) (lf 8264852992934283558928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 129756331606096) (lf 15101304989) (lf 15101304989))) (node (node (lf 92919001325701) (lf 819744752043212816) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766601) (lf 756688305919426584) (lf 7046766601) (lf 7046766601)) (node (lf 48933703852041) (lf 1008923970718318676) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 8560226107782356140102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911371) (lf 878300893987373086) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 774704903452196892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027382927) (lf 882802293115224072) (lf 14027382927) (lf 14027382927)) (lf 16577880243)) (node (node (lf 47830836387863) (lf 878307492667850806) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 819741999237611550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 127553281785876) (lf 135804250415303) (lf 135804250415303)) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 7527055287578597376016) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 8265105211006091182126) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 15838593132) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 711652308504789016) (lf 9597722763) (lf 9597722763)) (node (lf 1044931881915941000) (lf 7895990173451506008088) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668906181) (lf 13288128539) (lf 128107668906181) (lf 128107668906181)) (lf 13282128667113555558440)) (node (node (lf 1225023080250834952) (lf 810740302842593320) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106114751733905) (lf 7896026204447548293148) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712333) (lf 1153030365385375752) (lf 1712333) (lf 1712333)) (lf 16577880247)) (node (node (lf 118208171532435) (lf 1008911876090257472) (lf 118208171532435) (lf 118208171532435)) (node (lf 532521) (lf 7084324435803647606824) (lf 532521) (lf 532521)) (node (lf 48934106603545) (lf 11812503588) (lf 48934106603545) (lf 48934106603545)) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 8265006115321614434320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 8265060178308352278580) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 882802295128490022) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 963853888912908312) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856059428) (lf 7896071238244798824472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663115) (lf 1044926383417786406) (lf 1663115) (lf 1663115)) (lf 15906726061)) (node (node (lf 3422724115) (lf 900814494413422636) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 6715371534432717832222) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 127552744914956) (lf 14027399313) (lf 14027399313)) (lf 208914994659388)) (node (node (lf 5972893719) (lf 117653516222531) (lf 5972893719) (lf 5972893719)) (node (lf 1466539) (lf 8265060171711282511912) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 129753513033766) (lf 123709622509721) (lf 123709622509721)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1269899) (lf 702640712344371216) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 134153572876356) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 6715326495137909162008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 7896125303430559924288) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 7674737355146901635140) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 963859940924637212) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 6346436651858344083484) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629957) (lf 129751499767816) (lf 130306960629957) (lf 130306960629957)) (lf 17248690353)) (node (node (lf 86321931657349) (lf 878307492533633076) (lf 86321931657349) (lf 86321931657349)) (node (lf 7986405415) (lf 783713202218582046) (lf 7986405415) (lf 7986405415)) (node (lf 48934106587207) (lf 118756785979406) (lf 48934106587207) (lf 48934106587207)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 7084306408210998558736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 7896026214343152943150) (lf 1564831) (lf 1564831)) (node (lf 6510338079) (lf 17181573200) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824393) (lf 6641602569237720039448) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 1044920334828765192) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 8560262142076933308496) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480967) (lf 864777994370547742) (lf 10671480967) (lf 10671480967)) (node (lf 11879702701) (lf 7084333436405832597532) (lf 11879702701) (lf 11879702701)) (node (lf 13960298638) (lf 1044931879700856840) (lf 13960298638) (lf 13960298638)) (lf 958549)) (node (node (lf 84023517546404981246148614) (lf 1008906378532118582) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362526761) (lf 7527136360068471586846) (lf 4362526761) (lf 4362526761)) (node (lf 118211661586583) (lf 17181081620) (lf 118211661586583) (lf 118211661586583)) (lf 3490067))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 7527082309176361648144) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 123709823844560) (lf 16509747310) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624270987) (lf 783715955561054232) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 7527082313574408159256) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 14496784472) (lf 119311039013001) (lf 119311039013001)) (lf 15638241449)) (node (node (lf 114910844559503) (lf 918826693899681832) (lf 114910844559503) (lf 114910844559503)) (node (lf 7084346957107568115856) (lf 864776895999770652) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14027399313) (lf 8560262102494514708488) (lf 14027399313) (lf 14027399313)) (lf 1112522164304265398)) (node (node (lf 118209782210711) (lf 918844288233209928) (lf 118209782210711) (lf 118209782210711)) (node (lf 499739) (lf 7379481348182792060968) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 118758262374436) (lf 5973401673) (lf 5973401673)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 918813494458548240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1062946280223637542) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 756694358065217564) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 8265042148516679974936) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 1044942876092203076) (lf 59928551710789) (lf 59928551710789)) (lf 15906480301)) (node (node (lf 14161191059) (lf 963864889196724268) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 756691604454309918) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 135249326424076) (lf 16309215443) (lf 16309215443)) (lf 2097398)) (node (node (lf 84122774184073) (lf 1008923970718318659) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 8264925065921484406828) (lf 4362575925) (lf 4362575925)) (node (lf 123159866687640) (lf 17181229094) (lf 123159866687640) (lf 123159866687640)) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606860) (lf 6346391609265000529936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 1008900880974118956) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 118760544075846) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 684626312694005776) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 711652309645639704) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 8265105220901695832128) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 7969930296323065118788) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 1008892084880957468) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155303) (lf 7895963154052764991516) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 6125057697579801018376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140753327751344)) (node (node (lf 6641530511650192507012) (lf 98961684193332) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 134149948997646) (lf 65426781003799) (lf 65426781003799)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 87421510402190) (lf 6641602564839673528336) (lf 87421510402190) (lf 87421510402190)) (node (lf 141300197728433) (lf 864786791604420654) (lf 141300197728433) (lf 141300197728433)) (node (lf 53332555800657) (lf 134154915053656) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379382255801213173892) (lf 963849490866397200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 774702704428941336) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013063) (lf 10403037198) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 1153051260938453072) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 918823944785068062) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 7084360458003596869660) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395977) (lf 7305793433487435923464) (lf 53331750395977) (lf 53331750395977)) (lf 16443654372)) (node (node (lf 118207768879251) (lf 900827140743299136) (lf 118207768879251) (lf 118207768879251)) (node (lf 450601) (lf 900806792530427934) (lf 450601) (lf 450601)) (node (lf 972895731106496662) (lf 114359276273686) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162391))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 7084369458605781860368) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904130) (lf 864790090139303988) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 17181884534) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 819738699561877528) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 7084369463003828371480) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 16375513115) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939)) (node (node (lf 114910844559497) (lf 1008913530189774888) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282405043) (lf 900805693018800156) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 78074720927756) (lf 123709085556937) (lf 123709085556937)) (lf 974953)) (node (node (lf 7896026202252887867526) (lf 963880284506996808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834534455200006170) (lf 7084369471799921393704) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287332377) (lf 134151425392676) (lf 53332287332377) (lf 53332287332377)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1008885487811330064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 8265006136212335362102) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 8560262118987189125158) (lf 1990851) (lf 1990851))) (node (node (lf 112710479126669) (lf 810733699330375708) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 1008889885857841176) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1044953871208480856) (lf 59928820162573) (lf 59928820162573)) (lf 1648378493627318318)) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 6641602572536254922782) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610195) (lf 9002902897670079692812) (lf 64327403610195) (lf 64327403610195)) (lf 2105569)) (node (node (lf 84122707067016) (lf 6641512492847125954576) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074925) (lf 810742496564248620) (lf 4094074925) (lf 4094074925)) (node (lf 761939) (lf 14496956504) (lf 761939) (lf 761939)) (lf 3408175)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 7084261372214724771856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 761933) (lf 135253218738246) (lf 761933) (lf 761933))) (node (node (lf 110511187370119) (lf 756694357259911184) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 6641584554839210524696) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 8265105225299742343240) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 9076770969544670511172) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 774706001822973982) (lf 9731956871) (lf 9731956871)) (node (lf 855780697969082534) (lf 6715389547731715719196) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8707854107422429315212) (lf 792724803009429512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691)) (node (node (lf 810733704834072708) (lf 1008905279020490804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974220161190) (lf 7896017198347805163550) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511405016791359471638) (lf 90169885884436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 7895981161854204739600) (lf 319523) (lf 319523)) (node (lf 140750441922736) (lf 918829987132964910) (lf 140750441922736) (lf 140750441922736)) (node (lf 1585320401457348688) (lf 15570157672) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454317793767399556) (lf 734172511369134104) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044931881915957412) (lf 6715398552731947221016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119310502125705) (lf 1441819) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 1153056760107286632) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 1008895937332641822) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686313) (lf 7896017197248293535772) (lf 11879686313) (lf 11879686313)) (node (lf 1513262256791060552) (lf 1153029265873731592) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16443539636)) (node (node (lf 100615582834823) (lf 105564055699520) (lf 100615582834823) (lf 100615582834823)) (node (lf 532533) (lf 7896125284738862252062) (lf 532533) (lf 532533)) (node (lf 1777753) (lf 135249997512726) (lf 1777753) (lf 1777753)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 7379562399781945344016) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 7896107282434980642868) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 972874287541846052) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 918823944382414872) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 8264961083723387158552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 2097179) (lf 1679563) (lf 1679563)) (lf 1941613)) (node (node (lf 936845489248256140) (lf 819749701120606252) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 11812306956) (lf 123709085556881) (lf 123709085556881)) (lf 958553)) (node (node (lf 1677910037) (lf 112155823800387) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 8265006128515753967656) (lf 1548443) (lf 1548443)) (node (lf 53332287234073) (lf 108862791794726) (lf 53332287234073) (lf 53332287234073)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 6641530511643681980440) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 7896125297933001785398) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 972891880533196880) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 864780749122306076) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 6420178592157042720796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 90169080578056) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906709713)) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574676) (lf 7527046288075924013086) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135043605) (lf 81373390077966) (lf 64327135043605) (lf 64327135043605)) (lf 3162371)) (node (node (lf 118757524684936) (lf 684626313834856464) (lf 118757524684936) (lf 118757524684936)) (node (lf 499757) (lf 819749695819005996) (lf 499757) (lf 499757)) (node (lf 778315) (lf 16376004724) (lf 778315) (lf 778315)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p31806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad41c740018126000404a4fe5888600cc22d44c78896131a7f1c7bf0f953f8616b83ea898f01442634fdf847e1adc13c44c7898e11aa7eec8211fae09da7edc42f04710be617c82ed07d53f66798881e9faf214c3f34fd59ee221927e9c6710e6d3dee22684b51ef53f4638f86a10cf93f3e2bd845a9f9b17cc23b85ee9f971a847be4eeb88963baa3cec8530f390e9635f807109010e8e1d183e107493d8e02081491f451f8e11e8f628f4b1f8c43f87a49f9316a42404f8b802200340e847e5847e0a6c13b8f8b01210e1611f816503be0e3413c81af0fca21dc3dd4381870a0f6c1c04fc788ee16d2797c07d1e5d3f162a886529f8710b43b94fc187ea0ffc5f841d983d207b46d241d583b200640ea4fbf87763eda7decfbd054e0a846e84fbd9a1a0a8c67f4fbb848a012c1334fb9882a18bc2814fb787960f1c5664d9d89be14b239fc73f1b4a077c6dc473f83d6079c6ce473b8e7e198c39d40ed803e03b47794fb58c3e036c6ef86e105d23ece44787f190fa1fc27d8c5310a56033c09a4faf818e040a7d6c71f0e713eae09480288523109c21582909f5310941ce4fa782d6074a435c80510d5094611e803705c609427d2c0c702693e8e06381069e0f082c783860c9f43091c7cfc6c105213e76312864e9f3718142954f9988961a842364f9785fe0c1c1688104847710ac11d4225841208927cac0c702093e4e12482d100513e0e02e8f82871f0e3c13c481d823e05823c0c7970f0220742384f91803619f27c7c6b708e311142384465889611927c6c35707d53e2e3ef87969f131cc43978a509f0f091433e47d58faa22143cc4f858fbe219241ac85310693e0e2228471011e3e0640e88830f2d3dfe2c08881911a20ee440883a9efb112c2648f7b808e11aa7bcc67d0e4a18327bbc7230e6d3dd61dc83c918dd22261eb8807112a1ff240cc23d103209523c6c6231eea22243c688570c793dd6311876288b3110c22c4f738fa63dc6441881c9edf371c6fc82991bb93db611e82509ed701b405b4f6988861a0c24d84589ecf137c28c4f658e4218327b1c3690d0a00ec1294f61859e033409a4f5982d60662086c42f0ee50426084800f02193d4e29d81429ddb109c77645038a0618f27a8c74d0ee13cee1028419034a08ba78bc4131ea9377e1ff86e10ed136de1fa86150c5a17e631f85038866217442f880c8473082c11c44ff89fe17e428147dd8c22174c31c47b58ef61e1621187728f0718c410281a7045a14162ce84418f1e1f3221fc2030c7a15f410a41a189ca1dcc1f186dc8337066c00881a0817f11041ec843e817b02fc00680bc89730144233432b8f32002c3c287828197032c282810685630cac78b4085885a1dd2040c69708c9015602c805b00ba015c02a80811b1636d46f98ddf06323d7470c82b10d820212158cf5d1c32091c148839b010b1d5c70f40838d0a0942040c13f00b2015c0408db70a4e3602040c13f00b6015c02a80811bea36346f083191eba3ce4712839b0eae38b2040c13f01060204042805b00ba015c02a8f3b1ea21b0c25c82b10a4e3d743da8d9085631b0c25c831905621ed63b08d8e897311343ee42b1848e1b0c18c8d9109720ac47ac8f53051d1e263c487b49ebf169c2404f5d848e1af4158828c9e970e6c7a54f5b819a0c6c09a4f59889a12e435d84809eaf0d5c1cf4f5587ea10ca7a9c1c315493d462938d848f6322143d84873910621ca7a7c6a500a611a27a6c8850fa93d2e38f874e8fbb16a425b84808f171e2c3ee40d1841e034279fc62509be151428c47958fa218fc3ca88608f933cfc3e44f4985221b043ba4f478d820a3a7a2c247052105c60b881d09e8705ac0e84f41859e0ca41914f3f912a215279ec2cf06453cee6fa8d870a4e37ca11dc20b026608ea793c2091e4d3ce612386c305213cde203843c9e6b1ddc3bc8c909e4b08247924817830a205c3d9c8770f6521be43f886e9e671c7c39b4f31910a204a797c6c3051d3cb6437887f1029210644a88409e571efc42b47ef91161fba794cedf10ad21164208895110d1e3e3c788449e4f18a4792c4070449206640c88530fb53b463148ed09e47204c44288669e431cc41fd87669e3f0b3c18f4f1d8eba1d7c7184e419c6e1d847204f1b8f26224278ccedf1e193c5e20284389e1b0fe47864f1581fa0892789c24904960faa788c2cf06051d4e3a987511c613c3e14c8dd89e1b188c39887668f231e443d581429e1720243dfc88b0f7d3c2612b840905f93c1e0b982389e0b113c228860c9e0717142b685849e0315b42ce4eff86ae3bf6167840907d53bee101862304293be676f88089def102c77ac19104453bce112822108160672614c413082230a2778c2731bb93bbe31187669ddb082c0dd82389dd71a842354ee98fa61f7e44187de9dcf04446c3480f8f2a203a3fcc87d0ff11fd644a87f49dcb05ac0144ee3841608ea770c25d05853b7e44588889dbb081420a843304623b6e4038ed9912a1f2276bc0d306053b5620184389da7102417f4ed18412040420682249d9f104c3e2c3f3040610cc06b880d042e1e4e3c987c49d9b080c06b82171d97050c3d4c7bf11161ea2764c6710cd2082c11c81bd03761d3a111c20904453b1e101861707e60852762c2050c5e1054117464381660802320c6430bea1902761c4e50a55) (ReplayFast.packedGroup 6 0x42164218598a107013423350818962119a83fc6a500a611b283ec2db07d541ee0198090a0f316a425888828f3f00b4354813f0f3e023a83bc6a500a611aa2d1c5a30c191436026850c8f671ecc129507585de0faa238c6a908e13bae0288eeaa0e312cc235504d855a413237dc5290c191be61b590708cb71be432d86faa0e71a4422c50718d1e094a837c6b1005a04fc7c144e189c21b72836c35707411ece3d98184a0d701e482650698d860a32833c2eb07d5419602b83991f020232831c06f01751e863d080e29ed707cc7b54f2388b23c8c36350618b1a11d282fc065071a09e282ec6a304d9416e2048f10a0b303e428d5057836e05d282ac1b51f25414e34c826aa0a31a5c7bd504f807e1a4422d836910361e2c129445b8af6116a826c6bd0d32412e147828d04da3bfc13550498d4a09aa823c04708cd41160228266a0873d341d68252a08301bc15780b48fb301c426080b88f671ecc3ec503f808e132c05c503d8322102c81dc629044514362868466a07300fc34286c710ce3cc47a684591eda13a416e8f62a01f00fc80782528a431ab414f82768a37146c3028520a06f1b0c092828ca02f1bbc38a4f4b82d6405c7d34f498052071409a4e419e923902418c5730e4e05d2417c6c11e95032636d80c88a8300e427a85408caf18f43f588568a831504418882f1e623dc432b503586ae0dea819c6c1051940c616b867c8193032416d502f836a00a2554c5cb155140b62108ee2a057172c2ea8a749ed313cc7b4502988520faa813c7bf1d8d3fc634e846c902b01947f84803902a200c2a0501980824062238cfd508e140960f383910b2a2b72811cf710fc54086392874ea0371f8c7b888651de53fee0f58dce9c8300e47204fdd86b205d27ecc62904413f4601c86ab1c823f642394fcf8d3a402a7dfc07110fd3ed634b846a89c7138c06846578cae11627a4cf231de52bb62e585e115d93c7676c822e9e2b139c2974ef38d061b1a766cf471b89390627a8f688a5b1824296489581ca00a23d2c6270441045608a87a504ed222e2178ee280171ecc005488583a6075c2138ee291071b0c240487f8d76120221fc617087d05ce782817290fb01847fd47e580b61f9242fc2091de521761fe8ecc90a71ac47ee481380d2204a428c3ff1f69213e1238f48909b3c74720484b80ea406a424c44b1fa108f62188fbe810708f4041421584060852115c205045508c61028230906718a478a4255847a0952129c23d04a5085e10182168433080c10c42138406084a22bc44308ad1176221845c84670814119422f840a08ba116c205045909ee11f827a84eb08fc13a4473888a11ca13bc23f04ed11d622284749023127c7e747d190221f423e3c8110f8d1eb640887ac8ff7217c3fd416990be05a2416c85f10b9201642f882c859b2014166482190a62082415c87d1055209643e88248f5721f43d547eb91161faa3c3c88b0f0d20a644588288fff22543ff480390fe20ca3d1c8850f451dfe441877e8c0321443004801909a18023ffc8490c011fee42786008fd7212c30043d790060f5a3d7c80107ad1e1e3ff83d686ab1fec1aa42cd8fd60b320b4c7af02d1002e3c3800a8eff1dfc005439980c60e627efc6270c9d3e3e0348fde874b11341d24291848e0a42128c68b04a11f8e0348f8e89730a8c3f1441f889612e2158c41f0561020622580809eb701d47ad4175841a05d216dc24905b50a36123828c8517091c145421f8412087a110c2090441089e104822684df0914137426d848a09b2134c24504d109ae122826a8513091c14444678896119a236c44b08d9120622684808aeb11442ba4267848a099a11bc20b046d08d610582349ddf10047774469889611a27a3c0791e8d400635f90009faf01d47eb4f5188523d4279cc07d1e713d3e2258f4ea03f0f9c1f1839ea03b06cc014501b855e053405c501982a202d280bc11700510c1e0378247055e0c64146430186020f7418350158c0a14ba7e7c03d1f9d404e25f844d0b4e0e92808c6050a593bfe2128efea01f0d8c0ce47e9900a1fa27f8c29d1fe1403609a834f1f4a03343828304a017137c28e4f859f0a1b1a7a3c24707363d1a7eacfd50d8d402626f852a81db18a40764839911620e27e7c4430d063f3a0b9cf650c1a05cc2ba500782de183222dc44308b509e611f82789fe308fc3568ff09fbb08fc1cc830d1fb91e0635587809f3f01e4123839b1f3d401634d8f3290d704ac014479f8f3e21ac36350038c4a3ffa7e4c07b1f914006226807b0b6612021c2c06507093fee11f86b3061a1b5c7fd82789fff137c3064ffd83ea010c05d4ffb8dee21de3f4880510f5131e34b84c68ffb1ddc32947bb912a1ff41eb479b8f7621dc3cd4ff988461de421e4ff788120e0a409c5931025195e32b84709027111414d86b710260e347ef4ff583ea010c05b4f2f848e3cba7f9c1ef01753d7e02180b488d7112c23548139ebe11ca1c7c813110a01a41c74fe78d7a0acc2658fe68f6f220c3db4ff1871a09e27f7c6090b693fb626f852e812708fc0494feb8dae1b8a7e4c6bb089a12f47e44fd786323d727afcfd71041142628885090c19218e22686b9097a3d7a1ccc6b108e10e5e1cb839907d5197644288630cb90a3e123828e9fd31aec2598fe78d2e1b4a1c7c81f1f1d025611f805b0127)) (q (ReplayFast.packedGroup 6 0x8c28f0c5472015477e06c8216a3af108c5d6840f085a30cc52f8111191618bc11887cf0f56476c8eb51dd8baa321a8edc42314be10b429a853b190a45bc26f91d99f4a01dc29551d781a6108c0a18a5ea3ab01bc15780b8a3a7011415a82f68a1f141c287860c85230a4411c51d1897646ea807cf4d201d473e028846c993f01b40b581ef03ad178e2f185e10ba2327a8e0c20d041e47028e6c04d0215142e34e850aa39701a42384f859f0a09da6cec5431b39472603981daa38b01cc09a4ccf998a333c2438cc890a701a44294f6d807e1a447b651af80ee46ba7c8c01d1f214706122804b0051339e34e804d0a2611b2672c68308b1338e3a685bc88d312bc2344caf80964702656c075238932ae6568cab195d0e9e3a683a6995b32b4673829719c932b614f82a519c532ae65682991955471e34e8464a38b083c10583190269470e0f780b4a3831a7c17d826aa36f05346605129829a14ba3d9c20d041e46da17bc2f722510dbe347836f0f6546fe47980d712b11f563ea84b8a37b0fa41ef8209041e0414084804b05fd46ee0a9804101712c5614b808e94532c5451451b98d66126c14c8e40822b0c343598114962b2f2406b8b14a0df1a0414f86c6a0d30a646e64cf787e6185c7dc4cf38c4610043b44cf180fa41a2677c4a90d0a0a943cf4ced892241ba005c00b030913c627887fe9027125440941e583ca164c7c04ce999d233cc244849f19e133a66748cef092633b2679ccf719e546de33291b58cce00a267bc48719ed46ce226852aa36313043694a29940e28c406f8a28a35f0fa41f2820f04160c7c09a51ad87ca1dd28adc04f22b5142e261850aa35721a4779447380ba11ca8d4c379033d469e2a7816288d31a74234450b8a1611928d2c26105f911a62858468a343017415091a0a3470a6c8d0c1ed0121467e33486f29827467c12848198906304c40c84589dd33ba41284803900611628cfc7db0f3a0152609c209164a05fc609519d904221e28cdc62f22e146662d383a099d711342994cb581621b4426b4cb3996a13dc2798cb2996b32d427c8ceaa32f069c11646a58d8601f4352519581be085a8c9c27d0589464637286eb0cf9463e228844d0b6d42b630b90aca31b156423084daa317071c0e68028a2b70de48ad518985aa0c8a8c3c44b089e145a8c2c427039e08e28c1c427037608d28c0c1bd047145fe21381cb046945f630b916ca2f7185c8b68f2b0c7945e630b916d22ef3cac31f47ad8c82050c3d68860a2eb03f411351738c1216e28b8c2310f931f2431e5169866a45a28b7c5471fd945b61fe80d7042d45ae74c8d4b09163a9a8b4c27d0641459e08f847f0a6145961998160a2c715b42e38584a2c306441c0515f87e244428aec0ad0696058a8adc6a304dd456614182bc864b11fc2994321864a0f8c190512b881644aa8abc12506760c8a859c0770901377e30990b31bbd45563bb8fc2a25f1d348974c4b877e0ecc625501f84fa407c18f515388521d3a8a8cedf2141453e3138ef6a29b03dc110514b8eee3f123bec77d21f14526360828aa28f034c10f51458c2a3c828a1c2cb10a145062b88174a27f11fc6ce513d8a8a193a89dc40708461dec21d5139880610ea89bc075051144d67978530a2674004441839ea2634404446512f83860e82896c4e701a144ae0c8821ea2531a7c13550bd82ee42f2893c77b0ca5449631390b884d31a7c134512384e60c3a890c6271f89447e2ae86250ff944762a4815ea237101c21d51198fe61e4c10c5117a00214c288ac6110baa18e2793c0f71e4d444e2ea8584a2230b2c174510f8dc2187c3b5510d8c3e377a885c4df0a2d44262aa8160a20f1554092852ea20b15b42e2859ca20717f42c2510190761612874c4e721d143fe1428fa8a1fb1d1c3a590fb8dda1b9c33e50f98aa2195287bc41d087143d644990a0a1e7095c1ac837aa1930d0c7fc5097881a03d410f8189031e425c3028097015a00a47c990c9029a0342878c4290ee543ae07890eaa1df0b3c196812521db10b419150eb81ce00a2874c11b01a1439e19e90e584ae0af2871c35706fd438634e846aa1bf1fec44850dd85060e7286dcef90ed143663978c86a1af1ddc85d50d59e7214c240fc42d063e01d4191465d8cba207a869c5510c9d433620690cca1a31f1c41f50cf9dbe1d9a866c627212d432e2ea8b56a19303d410f830305fa063c34f826ca18f100431186df0ed143160c8837ea187095c1be50c18aaa058a85fc47d0cf942f6395837ea177154c32a50b98aa6194a328c5e70ca142de2f3864ea16b1cbc3988c5ca16722444168638a163186c79050af8b961902856c179042942ae76f8f20a15317f42c050a787ce0bfa21ec4230ef610f2852c61b21471cbc3b350a18e5e3bba84fc83b0b013a7e22a85c31d3d42761a380bea137201444850998d4609a284bc0f50449425613e831ca1271a64134509184d2099c32f800d0519423e31382249ea7036c08882311ea642363d587ce9f03016c24a86b701223e042394fbf83de3e9a3fcc699008a09aa3d7c4c11f7d14860398ee486231a1401887990f2e3d343ef808304a614841fb82cb06210156048805500010c46356805b0a4209e41a9841706221fe43d7508b809609aa844c7d504a5403e348900e8d4b1a94029904aa10f013c351837904d9) (ReplayFast.packedGroup 6 0x10b41978cc11df94ab676d823095570f1c1e48aaaa557104c20a8b92a55335646514c179ab2305a953c3c915914a967cf884f254701d411b52a1909e01d4771529f88521dd294ec5751ffd4a6e0698c32a5330ecc5d543e987ce0f741f49030a52f0f9c1ee837c824f049c014529584be02cc1635293831600a2675c44f19d546f693c83e707ba416e1be837f009e09aa7a0c42d246e0b3c09992031e823d1c19346dd89ca1b72825c2cf08123c7c191905b05fe091c0638075237a095c130904b1dfa19b4948c35900514a3e259851aa51b0c3c1c9822aa5172d4c944d21f0f8e224c8508c94a50f0ffc311921f1e361da2942c8871db208c2941c629044d4a063df921ea4ff11dc3a752398e9648e293ec18d005149ee304852aa4f30c7c92f8322a4df102c104835724dd49de35f874ea4eb487c9345273810a183435f87250b5a1d3a938c08524df10b43a58747206149b67128dcd05323782935cd851b060a646c8525d8446497411252699ab22d72818cf1320620faa933c41508222eaa932c04b20a549462099250a4c72024930cedf1ab1497e03a828ea4bb0124083525b9796489c5f350fd885243f43ba4deb9bca37b43a88deaa4b309cc6c252579abe37d409d8d86a4ab01d416052539ec23e947845251882230c2927c13f1abd3cf62168f3c90f3031c784483586b60faa29fc53f106a21e2926c8091dbe201c76c85e91ab22f146418ca7249706ac11552498cc6491e32f874e90df484c1c147d790de1f5a410c4831bfa37d46fd8ddd0dae1acc37a8879104220d43f1853f1be613cc2598df0a3670fac78982d30cf941a622791b29d6b01e44274e759cea41a475a5245809a11b2921c06b046d490639b8e54a47f340c6ee806f051148f606682daa46f10bc3ba522f98b60fd49178c5b078e0f2491b8bd515aa1b440598335058948ee439865aa4731d1c33e5237878e0ecc628827d17a948d613e80b3058920163708804a4670b4c27052318da20cd438a522f984a3c5c4048edf214a31aa916c631046148ae20a8230a45310340808302a44f0fd4886885111260f444078432a44b1fc48af5223867e095c8eb837aa44306ac318822ea43f188c8b6521da09209ac02284daa43714d438a521988f614c290bc6231e3645b290ac357206d484e1f38304900b036c17447f3900a1fca906c33f241948462058222a41f153438c520d8166095c16351fb88120cbc13182cf05fd472e2a687109ea7106c7a95097a3fa425a3cfc4a90f3d15062428540a347123c8e5411580c20452837c6ad20dd468602d91a2982712548d04037806e304a889c611222511c62478470a0d70ab48354e41893639027e8c48f1fa103b600780ec9f9f137c7e751eb865e47ea8cbc62d23d544be214912ea2b302748ac50c58c62465a861c40b218901560168054a06f10248614aed80fa40da22dc03d08b5081e2ee8aec82d3081c0b4435584860d52166c241059946561fe9194986710046194f758c4a3dd28e8c07123a141ce01f90729f7f01b47df510f87fe443a417c5ab105d41e603d90789067082441951cf8d42473a824c05320911fe615c87f8910701f4441520b8ade19f2904c421230146563109194a15b185c1fc85e10c7a3cac85650bd8802188c3df8edf042a42f477752078c3605ec2008214a40b09f47d4455d8c4a157432651df8c42477a901c42b026608d2900c52b0c1a1afc2d684809f9f3f3c28c51ffa3f619f41ad8efca3fb03d489551fb85023c7a3c2c7790f09445e21781230eea445c11b51f98c5a185c31e45058a0a08ba8fbc55123eb14bc302864c8017030c01a800aa3e718c40d3822ea3e3043c11851ed82463b8a8f5c5c11e0142562129094a3cb10bc3b851db8376109c1ce51d787ce0f6c12b82fea14f1024853837c9ab30fd48524c338c46085a328c42323ae322c2168c33085e2eb452f8111081e476c3288c890c6208c43e787ab1ab2479432985350285479621191d70eee322a6acc42314be476c6ac91d719160f640698f7523ca32127bac4df0a8a1472328c42323ae322c3bb91db0846475c64584290ca23dd457051db8846475c6458a5f0c1e189c3128c871696321406c8401042e1f1c86cc8932149356621191d71916297c36f91db190a356430786271696036420082170f8e224c86c876a9ab3108c8eb8c8b23d6356457085e721a535666ac842323b632142168c33085e2eb452f8111085231bc20783d9034a47b41154d59a3d6108c8ed8c8523ae322c52f842918de10bc5d689b7136610b429a87770ede19342d385ab0e8a1d242f38fb10a623b0c33e8c8715c20034376869b034a30147d1872f01b635628f5c42323b632148eb8c8b23d61ff28f7c0751f4147ae2178423175a103c2168c3314be0444644863104621f3c3d583d90a6a47aa8f6c7cf0f5647ae0a180d323cb03641128b4aa3b7108c8eb8c8b085a10bc26f86250a8a476c8708f6723b3476429751db8a8a137c216842f001e003409a852ea3af108c52f842f07b218cc8ed91e523ae14ec64291e98c5208928edc42f08462eb4207842d1866297c088862f04621f2c3df8b4b22fa30142118a5f085e0f8c1ec91e50a6a14ec8ed8c850dde0c148f3d0770a3547963198423191647943088c86a3cb108c2178a5f19162eb4317840f085a30cc08891e38f2a))) (q (q (ReplayFast.packedGroup 6 0x3bfa062c3f5086603144048edf24d14a5616983eaa51b081476c87f5251a1eea931c629255140760dc901c859b0fd49318432818b188c20482dd10124a543df8edf1866477c7778769018a1a1c16652d780d602e2952cfab1dc54a0e9528b34a40304049414bef88120fac1bd82611f252e4e9008b9306ae44bc7768bef06ae430c0c8840b06f61a8c214877525ab1d1c39b4befa5560fd42198809188e1efc5f74c47900e202476c87bf25d12e4e9008357225e0fd420492ed25564b545c98c47166a42f44048432988f0fd40888433161a42f44044b93a55610241ab92ef17262cd4623863125ae08c2977d2ab08120fd4219880710123b6485e92a4a5db10242148357041648dc0dd8f130e961d1c11b92a304ae40dc1bd818b03263eac33287368f231e443e752eb8096041a974d2e9254a4b8c90f8c18a5d32e1490f8b0c97df2fbc90f8b349f5704bc7d552e784ae0afa952cb0d25c62d7a928c60f0bea187c113823102022f02900d25107ea10cc4048edf076635646414871a2de137c09792008db3188c3b442cd8db20b3443886e2a52b20244038203217a0d443dd528b883608c2938d03d192149be85e8b5290d704c4435522f841a0d6477e4f5f8c46100448a8214825b17a40ff4127825a049a424c2610f07064c1c042818a7e48bc1408ae9109230349388f5f0f0615349378b53250e1b7c1e5923117bd1e0e5da842915d230ec08887750e821d3464b8c950ba215b43c14f5f847610a460689c5139230ec8a18c910ab245bc91b812f02521d2c3a687471ebe08e2938c53f050249c2418c40b06b206341bf88310e6d45d60ca9174a4ff0ee45744849939249c421492af24fe153462188490ee949fe4e4820b109248da926d24d18ed49c657483b918ed49361da8bde850314fc4e4922f254a30341408357225e325c945923517be3bb45da863124e22d4c926921f021e1f1c449916f221a3242938c3570412102c0c890c306f61a8c938524d976a30341ff8b5301ae487c3de87c31db21eac3f8823102820f4415082e4850314fc9528c0d245e15349458085249a2f7c3688335016648c494a82c50dbe0a049438b53259e1bcc338927f1d854a2e6068c3b2286324481e928aa54b14fc917840925764a941ab8429255e44bc96a8c3b192e2d4c3ba874b217a1f2c9518bb525c7044420d922ca547476c0dd92a305194a9629f92a5245d4b769268bdea54b31dc95d9299876e2f7a89bd13721a949361db8c76922b3c6c777453fa45e14fc48a92dd254a4b9c94c925107ea10cc971819124994a661d98c3102222eaa926c8071db227a40599251249a07f40d1822b25314b9e917853f122a4b9c96e52a5885e48dc95292e713d24b8c36880b3207a44ac1618ee304ba3e8a973d2bb13d14b960878236a5c749441fa843310121efc970cc030766487c5a449e9878e27a296fcfa5001a3e8a96ec53f245e245492d52dba1f64ad433e52d98e6e0df293ac3050e0a0bf290bc4090dda098c182491587ea245477692ab0a9a310c96c843310121efc76f92db24ea485a96dc42920d21dd41ab840b0322430c789837b0e561a8c3b392390c1e13948ec8226a5b30d5c1fa840925aa10cc4048edf217a49a296bd0bd0f954b56204842925730d5c0c890c306f6095c13187370cd61d1c1cf83a1256701e4146521797de305e60b8f16922b0fd448a92ab0866202476f92b89887083c305852b0a5e11ec09a491588520d5c10592370e961d343a3854d20d221246218ee3047204bc09492bf242e3d7c4c292b312293d7e7a4919108c2146c024804100960e042f787370d9a136a621c54d20d2082c2058f13257e310c26f916f0c52464428b812f0252183422f846100521cdc0b7837e909315343a6874b08520d5c2048f1307d643f416992390d9a098c38a837b252e17bc19f884909b63d7c26952b38c463b3a621d2272566310c969c89325a3203c78b52c58e6e0dfa961c18d032a00a229fc3f5245e10b429f808524b64b149619267086620243df8edf25a249d460152d1a4ce0fd4042842d258610cc4048edf0a9a300c91392a9259f082426f8629259b49cc295504b865e47ec82552cb8e6e0e02962c42d246e491c9618c030766489c6408b490ab24a1c36f9231078e2f62961c32f2585491e105840b207a06448958ee323024b147d1804b06f60e041ad92471eed4b1619792b698070ecc60152c3859e3c7c360927925771b4490652b79e3e3bf4360835b0e9d496e1e483b315bd27a61d98bd88a7f10b418483f5245e120c1ab8fc3255e15340429069258648d490192c5244e4af492d84df22de14ac098812b0a7e1c143858319062a0e7427081b52576356495b884d13d22fa48099239005209947de453f9bfa37d429f865aa593105490f92c79e1610ca962d20307ea2e1420a8433182f202476f8c16a40706ec90152c3a55e0fd411d92bf24de4aec95ccd592571485e9138b5b242e4aca937c0850e9a1d2c2a6906906ae10b4104840b24de3c4c33086cd0bde213442486a30d36134c26d837b24623d7e23d8f5ea5833b6c21952bf87922aea91ac6d1066a48d295ec74706ae102c861819106f61a8c39b52bb9122224c3c9880f243e10cc20a8b0ca5730f2457b52b78e563bbc5ae525b878e496a95ac6cd0e294ace91392a8a5631b3491c52af86ae) (ReplayFast.packedGroup 6 0x100476c883b112608c43b585fd0dbe16242c283050942034c656531382ee06445a98efb88023bea97dc4790a6149a687d86dd0cf949661398dee8563044492c4079a62601e4934931300f20b3c1588101262a27144e492fb26214c5603c8f1f26270cbc03c52fb859e102412b82ff19824bea988c0850d8249e2987c4891a810ac61588078a6170d5c1ce52f78e3e0e0a921c06d24854a66449876aa4df08e40398ee2a47f10240ca80fb043d41d683a821ea1eb37746c3830d1bf9415602080b49de33eac11a4bef881243d243cd2ff00da07422f1c6b90ee90b267b08fa50605021e23b852a80f3040404385e3081201e45f78283087230ec09b926f0812040421c9185192e3bb457485ef0ba237da03cc5e304ae2fbc204843918760b2416386bd1e8a01d403c823520a90b26204843918ee178c12b8bef187627144e4813700de3bc457482c9176a494c08881a51b024bfc0e842c984720b2412b840925fe4c2c43c8ee28593095c204804300820b2243cd18b1f2621e2778cbef00de4bdc2f182b31e72102421c8c77187604dc05380b319163bc45da92530222362c6cc8d910722124c6c081f31b1d178e5f78409087230ec4e4813717be330491f835707d6178c1d086c1051a01d48bf90559b0e04445da45e3a47e0d5c03c828d0d7a37e415182a71b8e340c13090550bc548fe138828b247e1af41538df897df102421c8c3b138a27245f78257057a0afc94c8c7706ae0e7c1ce903706f61ae497f806d0e3e1a5402180290cfa083c94a5299881210e494c927ea61b010405b5299881210e461d8bef04ae0af409b80a7013a3bc4937cbb524a63b9a778c9c513924bca5f7c4090872272409b8bdf1de233046ee8c7705360d5c1ce8d0300da178c0da8bee9aab1cdc1c14d259aaa3492926c1111b0943d6131869506f93d762008efb0f8e43d27adc00f026932b661987a902811f3e3e782a1053637123e7cd01052a33fa362c6c5053a0a6c68646c59bca0a9c68040878686021a1dacfab06b20faa043c33f020210241b1813718762f7c1da8bb50222021c36292dd06ae1f3c65681370502322c0458f5a8f9f0d5c4e4806f051a1b041d081b5195a2fba362c101067e0ed40438c3b176a044420d8bdf0d8a31dc1ab839d034606fc0da822b0f961f3c3d58f5d06ae04044e48363026e0a04645808b19522fba7aec3570202102403f814101a644ac93746c582020cfc94c408798762ed40888bdf081204dc57480871eba32b492683570d8a3d6e7ad8cfa9ebb2ba4204924d06ae0e742f18cfb19520fac03982d10269178e204806d0bc602d21dac33f076a3d741ab90678376419c8ed4f5da5423d72980cd25054239727aec101067e30ec1da810118ee2f7c13989c5139237bc3858f5d04c24bce11c92f31dc53d766f282a31b890ed6080833f17be04dc1da92a106ae3d74833c3a10d820a3403a82349ebb0d5c362820b0812072c7ae90671f791b1620490410bc7098498043b5867e082c0808bdf15d2021c4e289c908120d8c09b8281191602f41da8c7706ae0e7c94a83eb0e9a48e417592970bde178c36286951a9d32b66568cb6a61701b40eb5303884610ea7adcf5b07d52fbe20483eb17de064c7c9428f80de0a3a97dd1fb0dce47fa97bc06f1f4104062188100a1bb072c86e51fb8dda47ea080c0c502020cbc97d930324b53c062e38f00994721cc43642c99e120f9c1bd4101818a4bec164930b07ea0404449880f25ed04061ab90370e561d9c3b2861f0c361b7c651810125e94c2e062925aa5f310a497c53098c3e13dc3b453078c52402a296c52d0b6d4c168a48f39051201e42dd4d559a3a0a646aa5303884a09f478f530180860dea164c2c9018a0cbc934925aa5ff0d640b5837aa5fb2a241d88b4890430f9c1c142c9826e031497b88070fea4bec19f8e0305922082941c3f50ecd208692d835708524a0c81b42c9867e095c204842f1dc6043c11c80731982496c953835708260fac1bd82c9061e09c415e82bf00861c2437e8821016d4bee0628aaaa5071cac94192f98e9a1dd2941c8091dbe201c76c8eef25054bde78b92a689c31b9427052138812484c1bd52f584ae0cfc18052f383663eaa978c6ef06014bbe16b86dca5db18242db527ba4f616da974c7410ee94b8696391dea5ab18c476e52c981ae357a95bc25d06f54abe12e8380a4a310b418f86c1246d480e0888edca2671d043b74c039fd2146a5c9c19306f52dce1f991de84eb01ac03981f8830f043c0c1c4770a61031613a819108162e4c062835721860dec35192d5010903165c980c504ea14fc601922707663202001c1870006060a29fc547259d09d65c98363026e14fc5b9920306ae109490281bf038644cc13e8387066a0a4c1848df31bfa3774034865b10ee09d2901c0c507ea4b843df87c71012224c2198d590822320a126c24d07012dce0628b9313d2480c1e383f517962c649648b72a48f04cc8b7504b84964a425d5cf1b186503165c980c5081206449008137085a4abc82586df248e499c5d55247885a491c91b4bab865e3cf4087819108120fd4219880710123b6476f8bab24a21da25d5c32f085a082c91b9181256d03165c9832f085a3c7c123922f059e3cf42048309018a10542089269175626c41059237024e3bf4360826106b643ec17f52699982)) (q (ReplayFast.packedGroup 6 0x6f497993d98cee19b43a753d795662b044fd914315c54f566138a5718e2450c5fe53d38ce6198416b8f48a7a3048c8c14f0ba32a3c2c79a5165815a45929e7c42723d94f36091888aa797106c8f953a5a09209a47dd851a86a308cc0d183508db310043df8edf18661b6406993a4a79310848f6451f81a6147a9e3c3f51db94e8e39893a2a78b101c9814f9187aa3e4433e4f5b80d63d6c05b426f8d3e09ba8e4d3bb23914cf69dd933ca6df4dbc5ec8bd507522f7a9e1c0fb2783063c10f53bf808a02d29dec5e926294eee00f80190269181e26f85430a2e146c30382f89f233e440118134a773097405382bca76f093c5ef53b58406081458640fd8c52063c07e5385836a4e12900c40d24014ece2108238a72f05e49cb53b189ee1daa9d7c8071e6903f607e8220a62f3eac98b80289ef31afc7bc53ad8e621cec72a53ab8ada11542c053a985960fdc3c352298dde48a2931c3fb0ed5305e32f869f25f91d96087853086cf1d94173c7ef0f0e0d9c173483384123c4c314883309be3c1c93143d58042006c09a435187aa0d4460b830ea74f48cc91c53a58dbe0c029d1c72f18d54e8691c8774a70f4e849c38c5aa7430efc9cfc3ad18ed4e761af839ea73715cc3945357848a470401483eb06c24d5a0d8c3f3086506b68ec91e0800f06c400381aca73311dc26c52e187e64b829cbc17d16b94e569b98f1b21614e4e12c80a7058d4e461228247057d4e3e0208104a71b1d3404247e5892a1adc3f253878766314284ad38721294e2e3bc8fc2a713105479a538787ce48129c2c35d24094e0e20a8432a6ff0bf434f937ea7030bfc025869904d94dfe022826ca6fb224c790537b8d320c029bcc6df0a354dde20d8c46a6eb1f1c4498f0ca6e70fe430e817f04294c461679310a44310649105311a6223c7a9b8c0d30a354dbe9b78c51077631da9b7c3ab075e316a9b6c011003202d294cc62308024a64619536b8042004c082528980920e0a93fc04b00920dea92dc13d1a05475636882c6a1ff005c0068106972709745c9509b80824752428c54d0d9211e426b407990a208ec03c4fa78816426a16bc73726810a069ac804506f501e69b68851050210941ab8079155609f49028335073e0c7c9ad90ff0e9a0f7416b81d31f4e009c9a59238a1370644845912a850301e49b680c5a6d6496c93f4079a6da0d8c09b80c50502322c03c80c5181a4a245a9903d2256325464880d30dc214e422a84ff89fe426c886528980f24a229b6c851085a100c19c8438a6d7496c63b536980e202e22cec5f70b394d9e34c8695070114b623b852ca6cb412428d5363831a450289ad13506414d8633886690e9d4d7e360874ea6bb0b54896535b8492091c18f50ff850a43fc0398320a69b21ac9a6535986f64d2c1355357a5de19f29aad3491f5d072e0e581c500514d361909189050a00a29a4c04900960e0248ac91518654cfe3a88df8a5a717cc6fb4d019a1a340414c8cfe9ad335746b38cf9053e35a295bd34723b241be30284e724b935a66ae8d6719f2356c6b18d6900621a1412984a91e9a219c83752a98bb6329a921d243016d45d6314840b22e921c64389236a54f1b4490752a58ae2183293ec40b032a4ada931cf0525493cd61f88432988f3b643fa822b061e068c60bc271073903b620582090c5240f441980ed24f92146953933f0ef20d8c09b8281182e0b2c4288c47085e08e49978f3525a64aa2623d33f188e1de460b82cb10a2102c09b93491e2e202476f92a924c64d329a4d3491921305e03c8c1718194a9e99f8779254e30ea93ed27d2421458e395817722c542fe297853109ca42fa845d34b21160dea9a9cedf21494d4644390a4a04b40946fb534f801e43829a5c37b0d460dfa99fd33f269603143b9842924b54d369a38224a6974cfc03c8c0d1876311c8a18c91021a4d26314840b044a04dc9a3c4df0a8e47629a2c427073d4d0e2a685f2a683102c0ca83810096087a86ec42721b949c67d99270a67f311c2059302a6730ffc85252fd857e0b1c0378f44a57f18a48f0508da11a0502623c13726424afc5a980c500f22cac1b18281188e10bc11c9227265e2d6a623cb3516a6104c59583ff25fa10cc97c8c46a55f064c95752bf8c464ce499f8ecf267210c406292bea67f10c4953c0c5254d4cf603981d0849b0934172533b847204a48c5424d82ee093299cc07926424a269448c0ca66f3be421953359f4a00347d752bf80f24afc6065333885e4cc611c932f89be151c91b90010a554cae30e932aa65b13cc839532b82f6176c2c5532982f63d7298fc421263d3ece1ff910f1f662012993c7430ada17140d5859ca64b0d5c897432b86560242991c915243d4a663e39298a0fb033c272907c9a471a6c34a87109a2f345c1518d22a643108c21dc4030ef210ea98fc7790ee54c763a1931b8ada1416318850486530b3c19482fea627187498953199f4a00347ca5317837208da98ac4770b6d4c4e0bd82149ce706fc87f4e6187ce0dc417f4aab95562f7c1e58ae89a6b34d473982971cc10406236907f009a0bf203cc079085a040296ec0eb01a132b620091de8203040403c8423085231dc1f0840925ba095c81b837b0e5649fc0bb810100f2108c61d842f176a044420783e308120d8c09b828103224c4c6458c9516a61ef43e087c70c36) (q (ReplayFast.packedGroup 6 0x1e7414f91aa84571554834811b023e043c20588c5157208aca07d2c3048a4f5633c866725b108ae1159210918b185483486332336231496192110c0a14ac96fcfcd1bed231646283c912591d4e18a842d03964eec3a9903d22ea18a49a3885e8ea70c543b6842d081e043c00b81cb08161de4319861520de4b7c89593ef0a563f34a028e391c46466c6fb93ff256e1c2c3a993d4a80b2ac455c422b8c0a180c2df8a2d010e16e477c81a3045528b62f0925d1e6a28b2a01d19b16f24adc9ea93ff942e14ec5bf53ef8c2a14d42a68b7923ba502c77c4b79a336190495b8861101e3cd45bc4f559df208ae1158ed9100e3d5277cd3f127fe3be479a53dd9dbe44329eac3f11e6a433c40452b7a7aa4fbc5c5525d900e202476c8edf10ee18bc11848778b964ff218ac0170396102c10487791e261dd49ee925d0e0a1c2c38792b710ee20d418a9402a56f137c29f8629035921de205906f257a14ac35f8077200212042d3940520de14ac03b86bf0902169c800887723ba2ac41e48319066a02f436285d5154d21de7198e311b7238d436b86a90d021bd443b92b6a80b06448958f6303f14ade95b8319102a378a95bce351c460d3c8f792b71eb60a4c6f18d651a1601943cf53dd88161554092811f023641a4a0192c32422087c301860501de4af4295802920023f7292ed4050eea102c1048f13002e50349ee866b106a1d14a0180cd0a7e04c4837925d090214aaa06c7090ec237e2a05c62f082a478a9eec0170396102c9ee853f0c524adc11253dda80a16fc3ba8017081641bc95e852b20024f740c8912b03f2031c0208106a7bb005ca02877927ba2ae2a04c5d514454f766fa83c927ba14ec1d98adaa80b005c20582091e261dd4a02853f026204ac92e86331bee17cc2f68191225616ac083804103ed501e8b88f6f10622d82975c5a71bed4976205925d0c0a153495e906906b61c7c961838325d6087aa02c775002e072c205863328065014a04854725be501aa04c40b0c664adca03d12b25a5291e27a8a46a80b153495e92b70c0a0892a01c40b041219c491e8834a8030f1c5b053ff843a44349f853fd9ab22f0a5b0cb6d142a489c5b05171a7fa466c20c8a5717fa45c463853fd96f6287c8b88baea7f72db429d8a14a7f3287c8a18bae9573178455c53f796c60ebc5c453f58836466a9f9cb69076e2e8a9f8cb7d0bb22e029f7c41723364fb650f8baf27cb450c5bd4b7987662de21c2c6b307094f8e2088b88987b14f429d8c3ca7b31de48eec5dd23b94af62a6808724ee14aa8b8c53b01b61eb283ac5d514792ee6317862d177217645e1487d90fa18bc83a841904623b6442a863f0b96299429d8c8ea0eb172c63a487d8b962eca10ec5d51779005e214820908160d5c1f5821d22de005c43e870f0a5e1814272907505f2089283ac2db0676497243ec21d002e33ac97c863308521dd495e85ef20ea1d2c3a3840b04123c4c1ab83eb27ca06349a6887d05b648e487d8bef0e2a15349f4487d843a005c83a840b041210a47898ceb27ca0634014835709ca14cc03e807b07390c6e6c78e351bc621f47194017802e139c8b8421d88521dd483a840b04123c4c1ab83eb019a0874387906927b206349f1421d8412102c214835707d603343ba92bd20ea1d2c3a38f1325f2072c9f2818d0aea4f9c18d8eff252a4fac7c8826304394fae2aa80f502c5087631985ef04123e443768301043a183429287150d9a4fa61038df6a7cf01ac01490690aaa153405b53e5881610a41ab82d70ee919ce11380290c0605d218dc4290eea102c104835707d64be40e593d9031a19cc098831b03a63ea2339c4290eea0824205835707d63c4c83a93d9031a033416d867327c700a4039807507394f661ab840b05ad4d8e1358d54a6871814908517188521dd43a592f90a6614bc2a68480a0eb102c214877506ae065416b4ab98baa2b92516c5cb157120c6317841522e1072e0e5888a8cc30f141d88a2c85af0dfc38f897a8397072c16b8661085e48dc20582091e264f94319812f106241d47d581d70cee199483485ab27c541d6205820906b2063483a92fe906320c49b1918fa0d24d0c8c74831a49220c49ec8faa8cc30b5c0e5840b041210bc78992370c664be41ab8eed0e8e19841f5812f0bde25ec0c68f930cca41a49f1c7370e1221329e9c5d515e94b16416864085af48fc0e5c23b081608242178f13246e0b5c1ab83eb258a072c330d23719d64f4a0e5c129247a19cc3308fab039620c2962c357246e1d1c96253df8c5a140a16bd237085e082416b917509be18a42a3916f27c6021c43842d785ae102c104842f1e2648dc9e68ab127be4f969ed823895630f249ee83b315622b6c8a18abea7c7102c1048f1326c248f441a83eb0e9e0d643368faaa6c73eac1ac9362a7c30d647d553df88164604895934124923ddc93f53d78da202025f1c5cb0bba2f8a9e9c2370396139c299852f0a9a4002962c40b032a25ee9a592c492cb302c8868c8e915b18b42cc483387fe2fb216bc2d7081608242178f13246e4f343bc888b047608e49378833025222b44b28f4906ae1d1c0ca934b27a64e824b2d3d707724f52456c97b12ca26f48a188ac85af48dc9e6842f08160824776823b230240f48958ec9111649247d1923d106a0b5a5e3c3ff178d4f761d989f8a7b7) (ReplayFast.packedGroup 6 0x1d2c97c9069252a17b4969813126b61204761923925ce401434f92dea5cf4d6c31985ed0e2a1a6434a92df9bee081c1c0818b03264d32969d2b709023ec295bc07300ea4c2a958c6330bda4fa294ac00304ea10a43ba874b0e8e4be4319862b14523e5437e9277a00a49da948c62f0e5e1e3293bcdff0eba37e292ac1ff03f602a49495253957247ae77e841514593e56214935b0eea41a438a92ef256128a69dd8c430aea183437d84e51f623e4403586cd0e2a1a7426b427588521dd43a5874706ae41a4001820b145204247ca936b08124a54024826121f648e413a83829453082c21487750e961d1c1ab90691452102494a8f1321f648e49bd8714945304cc10584290eea1d1c97c8633000618ac83482391dda3e7c0e285ef0aea183437d84e527d218cc2f78a290e2a134c34e86f294531b4436692391bba37dc6fa8d5f048a40ac29d8a2921b70a546e34ceb8e5e4a624d3d0db0865072e0888978819720c4a0040178c2a4a0a001c01708160824319800319d6032c385870f0a5e14c430284e509ce072c19d834506963bdc16d8fcd0cb6269c961916710f6422c3b6906f9c621d5c71c41cb8006032c387852f22de102c0e5833f20dd072e00180cb0e1e14bc30285310e161c14675916f002e3bdc0e5508b8eea20d493b4ef58c5a3b7c9fe41cb9e5e139c302840b0c663f34908906f044a196c17a92c300e201ec43d8fbd1bc636e41c6831a8197000c67580cb0aaa14c4297860509ce005c84581cb081603d41138f0904923bd20e5c0170006032c2aa908b0c6614c429786051dee3f3427384e519d645bc0e5840b041247ac77a801b0cce3c4c7a186f30eda1c548b986d110fd47ae00180cb0aaa4d0c29751d1881608248c7cf1322c34a441f5508b8a5e139c302853119d6102c32d8ef5044e03d44d34ef5a58601c40b049a78816089c84580ef07c20d641ad877500521afc8b3874e82e32dec9fc8b8a8197000c00b840b0c6605c40c8912b1dea1814299852f0a9a1c245b48f3901964b9c8e88325840207dc2d485ec8197102c00b800302e23bd4302852f0e121c0c2a6853522de18540e587790196477477c81478c5e10548b040cb88163bd4302852f0a6a14cc89580d303221854320885b0f56269c5b48f39019601fc19290f5028e29124d3cf2f0642269c87a8dfb17da1b8461a4b69885a02145b48322a2c30fd42fc4ef9843a4fc477c9227082228727e4d02b08ee29ae2ea85dd14d53e963bc93d90b96175423b8c929ec724cc95b40cb88160b1c162825d1e7214cc30280cb044d269ea00887d87ea3ee213ac6950e2905c600180170ef205c455c82751e7a21f42a687030e12269c12b91d725fa40dc7adc66b0cbe1cda4d3c207157216fc982832490fb33ac205852f0a621814273921110f6196c961487b88f611fc103465b848a092c9ea43259b0e37f487a8ddd0cb60184359887b0fd209dc1d7827a84eb45bc675840b20de14bc2a68207064a2ac4216808526b64624191874525860f9c4bd41718c66000c0b8854d25a505c631992df0a61000e0018ed10006005c0e5877902e21c3c1a2832f067e09d40c6c10f031a2ae49e38efc84eb102c8958ef50c0a47620c6c10f0c2a24cc9f98615021e3d8c406882d0c820f1c9fd417184ea000c0c68615021e005c0e5840b0ef205c455c887d23ba3bd43a9c54d062b11dc7cd417184ea000c0c6923f0c2a043c00b877902e2466c20c8933081e268c4d3922f10d509d6001818d002e072c10483150b7e3d6c0c8912b04ea1d4c7d24f5b862a000c91f8615021e072c77e940b0a6a41a47ad842d245e4d6c4354f5b8b7e000c0c6923f002e072c99e8f5b00d601dc29586090b6e081c26c84d50d9a11b27adc1cb0006063400b933d0b7e48fc2058f6105923e94929916105fa1bf411280b520fe180c26d85b9040d3bf62f085d5152d0c56001818d0c2a043c4188170831b48fc205855501ea047c08d9069043e06349618f93048a0bf20b8c6150006005c0e5840b04121de40b8912b1dea181418a8753885a4c4477e91fb04ae3f2218ac10f1f4a476403580750a6a1534872814482e3000c91f80170396102c1048633062a10b404293111dfa48bc167935b026247ac435883502e2463c3a743158c2a000c08780170396102c3bc83150a6a153438187091eb60514164825724a90c5631993e3062a37d429d8752a7c7095c6fb8fcd0be63ec4368806b24a94f1e31793c6a2c30f548348fa51f62485c8b053378e5646ae1fa93372505458620582090eda1afc41a92689f933ddc8b04b6987ce0b5a0a2c64110b621843d5880f12663d8c0a249339266466a0a2ca1f16d22eb404581449ec720c478b93f69aab104c9f1493390621eb620d8419184d1d4e50e83b714291abe29d87ac862b2e941db8b6c8007005c0e5840b0ef20c541f0840f085a1db43a98555023e046c83486af00061ec607b91e88d5f102c0a5940f043d08ae12286790cce3552001c6150aaa41a408d811f026e043c205821106c608ac0ee819122563bd47b180ef0c0618142958f390d5e37d46d08ddd1a0600bc253805b011a1e643d885d500051abe319919b0d5d231610082c51f9207da357cdf51c0237f46d08ddd1bee340c357802f118a119c2f68df10b5212740ba89330051231602d8483097a12c40468df91be2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad67008ddd1bea37c46af8df90d6a3902270ce311c1235947208e2285b3137c295807720d21bf436782d91a5e02149a38135001e214216cc4e125de0b6409a4db380ca197408084df0a5601dc04386d10e2a49dc0428775277610a40ed8f39058a02cc25f8e01204a36ca5dcce3504eb46e46f140658006197408084df0a5601dc834806504ea1c5437286eb193e3cbc6978085268e04d49a78bb89a5f01dc3b686bf260a1d142404c9fa5f210a4240874b0ee909d626f852b00ee1bf443f86bb0da63fa497c86990d2a146c99a8faf085a49e402483e707ba0e0a032c0030cba040426f852b00ee021c23c871d04ea1bf43728c9f010a1dd49a393bb051a10a45dc81db1bba37d46fe8d5f1bf236cc25a904900ca340c6778dc6993f330426f852b08f201dc834876d200a4c1433c87250e8e4bf4287925f0a2a46f45dcc135001e09ac514427589be14ac23c808704ea4cd47d7842d010a3e5493c804b00921d3c1f383dd25ed197608084df0a5610bc91b865d0b6608e2428c6fd0d9e11ac28d465d8202137c29592370d7e10bc105807720d2120438e865d08121bbc7898275274e1d3c845871f05de429a32ec10109be14ac03b92370d7e120438e8133085e082c83480030ef2197495093610e9e48f433c87250e3e422c97e860f10a21bf428785151772213480982c497731b7c1f686bf0e9e1c7c03b84811772404c61e8c9f1a3f37d49278d02993f28bc5158413134d30f661e8e6d054e347a61ec29b053a34ba5dcc4db243a08e464f8380945337746fa8df11ede357c6fc86ad1c8121469aa82748e43172c2ea8c928cbb1c7491b86bf0e8e197238ec6eb256919761ab873726aa09d4372919127b20094009824723b6066213ad28f0e29040683480030c6618ac13a92d317721024080865d0a563b0c304860b09ce1c743908085238a16f2390c4090eda1d243a28f1321f64c1494a826326320c0238ec00320d218cc315827525a62ee420481010cba14ac27385ed0e3a0214390471d800641a4319862b04ea4b4c5dc84090202197429584e70c163b0c3b692491e261c7431985ed0e4304d48e48df700d607fc103465d80ee197423e93f7010a0f5479c82c9235e15bc87d465d80ee120444186bf235e02149dd93fc82032ee420492d320d2000c390852b1d86182c27381010eda197478987490e8a43ec95a9304820310240428775263204d41f1921700d6040418186fd09ad1976390852b0c163b0c5dc840925a609d4834876d24923c4c32e871da3fe4c4232ed2490a56139c24191ef026a0034035846d09ae214437e874f0e3a1c7c32e47219772102400192d30c6609d4315807708ee11e47b08c0f07ca10b43b686fb059228a437e87211c024cfc6ff4c0f88ee1024660908a97731de400192d30c6609d43158109177202143ba83e525be303c2958fb10c1201cc03585bd0bda07fc9584c0fa77618cc3158615021e14a403b86fb27fa168c6fb91dd1f923be4a05853d0a7630f45aa8ecf181d4ff6240866b0ae94b7e04292df0a563ec430480730b7a4ff4331865f14514ff62958609010a3ec403985bd00d600343ba840f07c21854087846d09aa21442df8a290e521caca0152df88ee11e451486630ce21bcc38a84bd0f5e37dc6fa8d5f1a064a0609f902a9773000c3bc92d30c6609d4315810f20d21db496f93f70a563b0c3048bb90e921d149828667250247bc92f86cf04be1c5480293fd0be650064358380a7fb16dc6fb81a323ba3be49fcc4151ea94a0683492d30eda1de4001810f04ea4b7c319862b27ee3b0c5dc87490e8a4c1429586090c2a4a0438a90050d3e4fe42db85bf057e501a940d06925a61db43bc8003021e09d496f86330c5604249fb8ec317721d243a293050a56182430a86fd0d9e1a6434a93f90b6e16fc9409171106205146af8dfb1b8e0b8c9ff53f980e63ec4940d297063d2ee631986150bda37dc8ee902b17723be420a940b046214f429d87cb16aa4a0460753f780ee4f8e35f8cc127aa120296fc76d00064b4c31982750c5641a496f84770e921d1476193050d9a49dc38a534d9ede37746fa8dfd1be6468c6fc53058cfa4d6c7c852df89064d8492486f30e2a1b44364925f0e9e1c74392871f235e1972435c18b032621aa8d7d1af0df54b4e31980030c5641a4105842f246e4b4c2048f1325be1d243a293d521f63b0c38a867d0d324b9e34a8f9706020bfc0248820a5bf10bc10592d308123c4c13a923720d249249828409025e48dc21792dea5a74b4c2178275026604bc09490690ef24b9c8c0934ca7b319f439b824507014f562d686faa69b18cc2f98df726872ac48ee52e7885e4a8491b936124921bcc38a85e30da61d3c33c835b0e4a4ac49dc8029203a4b6e0c58174a5a748dc217820b04ea41a496984091e264b9c23b87490e8a3b0c96d52e7885e082c2048f13246e41a492492e7260b4bcc7998848a5fb14a47bc52e7825e4b7e11c81d706b205ac16b52d3826648dc21782750ef24b4c23b80870c124b7c0de85e90b6d4b7e11c85ab280a37da969c00304ea04cc91b820b0c6618ac9b092490de61c54364874f0e4a1bec91b936124921bcc38a86c90e9e1c7c38e8483085e4a8432ecdfb1bba37fc6fe8df3088a1ac43f1823f0dae1a1c32e5295859e47ec9ad926884eb09d431984290eea) (ReplayFast.packedGroup 6 0x20ba0c6c77900060194382870b015604cc065852b09be1824319810f20d2091483b818d010a0cbc18c86af10d61ecc02292d68f6708040fb85ab0bd91abe08486330be602f4357858d0b6e068c3d991dd27f23bf23d9ce171c62388c6f18e091aca01a47e846af8d8a2a920c6c52b09be1854273860b021e04d41a7807300d601d420482eb02e606340ff85bf028a24cc36293fa82e70d5c81440cb8a56137c2738ec3021e41a40b986af085a0214197813106321ecc06580a915b2134c0f985e903ea4c2c1c08b6da4923cca56cc4df08da199c35094008197185426b84d90b7e032c550c74b0e8e4c2c0f88f488f6714ac26f86150c661ecc05a804709a616fc2f78819a5f2032e06591708f6714ac26f86150c6613642df85ef25f245c44188fbd16c11abe09a834f263200340358409060a135c23686a1252d05ce29584df09ce1824834824520fe134c26b806b277e02a40f98fb110d63f7401441338ef2000c055863300ca1c2c38280770266327c79781731032021435f90010902169c13281ff25ae064c0fd4265817a3ef41da8e311c4636e46f18d0b09520e340f18ad882e701dc64f852920d2091483b8173010a0cbc97786bf09021d1433e82650f663ebc939851b0c5505ce83b824500ee14a483493bb23b204d41a7851b041e0334131862b0dba1bec9fe847d241504ce03b85290ef2000c05580650e161c14834808702661abc40c8085065e0c649778173257a19e438f940088f318b431e4173810a04ac216847900ee0d5c3a3839d036a05cc05481ef0052199c9ec41738a52043c7de8aa10b7e07c41bd838107da0f7c39581730c1e181c5b8883117b92a867de836309b60804028886b1f5e250c44f88ef01ae35a240cd00d08120d3a357c13308f214a404380770ef2000c055863300ca1c2c382810f20d2091440c8409065e3d8417a826318861b7433e88350852472435784bf096a146c3158f6510991abe67881ff0b7e12c428d861512661b1450a8afb16da036435748198a52021c03b8633021e41a41a79049085a0214095831925de09d4924826b243a012c02285bf0a3618543159171259a20c46688cbd19520a7c5b04275848a0d5c91c839d04ca40ba099c529010e01dc3bc8003015618cc032870b0e0a3f340998f2f03aa09d4204832f2776403413093bf03321cfc36282f995420b261d98aa284eb0d3c04292bd0e3e2132099c07706c60d5c214813308120cbc7b08c4307d504ce21487750e8e18cc7e68529010e01dc834834f06324bbc07f8133203212d405a936d0a36004c01580430aea18ac91c86fb0cfe334c6588cc5197632e41718cb3103104ce08784db025e463422f8faf247235a4094882f0bc22322097c1091ad204a4929882e825334049369281177103fe82493bf09b502ae032870b0e0a41a400187790c6610bc91b8133025e03fc295860909be02ac1648293067e042417c8d19254209d416180a7025207bc11c412982520e0438f87370cce3eac80e8fdc84eb042414982c3016e010c02386330be6346c9a18dcf1c12388c71a82751ac9346e6d38e0b1c3237447188487209d346629584df1d8648dc834863325f20d5c3a58e6d0bda2a940dd91db048e0c1c68c81fc954b18cc2f682071c2e38d435884e085f3137c08482930c1204a4099842f041641a4319824505520ad412e8fab06b241f41b981750366462c2f982071a5d0b2631980ab0a56137c099842f20d20d3c17c82c908ce1194350886e859341a42178133069e0be410584091e2618cc0558ec3025e48dc1649137154a34641c082d71eee46049244d179a360a9c14e8d169a37346c14a82a11a2d346e72d829b1a3534660c9818b1f5528c629e853714612ee65dc8d1905320a946904d199a320a7c72c4bb99cc6353c14b8e76954b082c2178f13246e18cc2f980bd04723ef497f81d70e921d1433e867f076a385c7188e231c6a468c6f143b58bc2177455242f98416102478982eb04c20ed2164c20b085e0d3c2048f13246e41a431992f906ae1d2c164923905f24a8c1468263040e19766e78d651c1238c45dc8e22815714ac26f8ec3025e04a40999237085e41a432e8db31cda4a84055846d0cce4cec92440ab81563b82736d07f085e1d1c3a58e6d1e930e0435093d89cdb04bc094813300a211b43338f49047136ce26984d7016617bc2d582388cbb14ac26f9237069e19746d9871f0d421cda6d9d07f081221bc0829297060921be204804d00a221ba32ec20b085e1024789852b09be41a426b938f0cba4bcc05a465d84c2010c90942c9a46e4be41ab874b254617ba07fd237085e0194385870500060b2407f9331067e10bc91b82c90cba117c2588f33109934be6b2882f9c62388c71a8de31c66342c340805b0f3d197691b842f0a363ebc02580ab231a4d24161882f0471181e31682d98c7a433c42b40ff826610bc3bc834f2662082c21784091e2614a491b870520d2021c07f845f08c24e9c7d592bd21160d6438f82eb06f903fe10584091e26146c30380ff27c10b26294820b0c6618ac37d93d50e4a3c1c2ba4101882646aa032d0690202137c29580770cba019420490170dde3d8435d82c906060bfc21691fb025603fc9ab40658cba040426f852b00ee41a403282931b66327c16c87150dca1bac6978085268e04d479c800f08d6)) (q (ReplayFast.packedGroup 6 0x9921bbcd8f1c4638d46f18bb9061a28c45e74313808e14c4032877900061c1438580ab043a0cbc67884090a5e139c834836324ea030c1f383e304923f243ba811500e20b5c0218029031602d210ec63322de14c429784e50c1641a41a78109085a021435f821d1f9a169c80985ed0962190c12383131e5e3d1c0b9923903ee0ddc3534643864e0f9c1ee929705ae1c7c0f88fa90e9d0876042852f09ce14c48b79069043a091c7978f4700fa4be464f92550b5a04a62f081288b5b38cc7118d651b9e38c427b82e305462f2210ec531085a222c29784e722de18548348363064e0f9c1ee824901863f2408a8071043a477405e80b9193e3be40c9841505d74cdc1c1421d80e211dc1408fbf0086495405a41159ad209fc09d80cb82723422061cd8f1c4638d46b28dcf1c62378c09d80c305320452055c003008e18cc8b7853100ca1c2c382852f09ce13943059069015610b4042832f0d7e04240658fcd0b4e404c2f6847b043a0c4c7978f4702e60dcc0fb421d885a0c9c13a83e707ba49243a7871f20b503fe09d813d19f1032e8b7907f0a5e139c27286090a6241a4065821d20020ab40ff80ff10f6327c79742ad80e2011405c40ff83fe1b141da40cb848a11dc23d84db243a03fc054924900520d5c13a839b25b502ae12286330ef2011c29880650e1614bc27386090c2a41a41a78cf105d6098c13080ab1f9a032c2df852f0c1610240b987791116139c304853122de41a497d847708f612fc934908b00520d6c207818b02ea068c06686c527f64fcc6db8b7084ff36346ab813f19f502ae0328779069e098417a80470a6233c48b7907f0e161c14055821d26d20984122852f09ce14c483486c5076a07fc100807b1dc908767198d8f1c4635947048e3109ee04ec24d8a688157011c297860b00ca1de41a7840905d605cc13082630a62091438584e70c2a41a497d847708f649a4845802906b6103c3b6939b0e5641bc8d5872080cb011c29784e5000645bc29880650156021479e832122d209fc08492571f92087438a86f325d6492210ec8631bed02ae03280ab0006011c8b7852f09ce14c4834821d0e2a0ab42d6936b271e43f479c82c08b5b1c54204853120d20bf412490fd1e720afa156c53122de042492b8fc9057e3ce41568379a5f2220a156c531058e12fc6fb421d80ca02ac00180470c6645bc29784e50a6241a437e86bb0da21b3c10e837908124bd48eb8f9705fe4dac02482ac86f3042492b8fc91bed08762f692f908fe169c79c8775057a0f841ec8ff506f501960558003008e45bc44585310a5e139c10e8cf100ca0de42d684090dfa1aec97386d286f3000c023916f0a62222c055821d00ca33c429784e709ca41a497d83790b5b1c547b786df0b5a495c9c78d8724b637d22d6cfc9142a28cc9488a0686f3102437e86cd1f2e0c0417f801300920f9c156c3e30cfa0e0c38f8774843b14c42168085064244d41428323193e4a5c8028f9480cb042492b8cf100ca43d47f48f6f145502ae00180470c6645bc29784e50c1214c483482450156095c12f81090de6495c38a8fc90d761b4415687f91bee19f42f985ed118a0d6c2d383790e5102ae12280470a5e13942989069015602141909135050a327c91c869f1f2902ae023916f20fe091400186330a5e139c304853120d233c4032826304c2041492b8fc91bee3f3405580cb8bda11fc85f85a900520d6c96d40ab800645bc2988cf100ca098c29784e704c20414055871505e2091483490fd097e303c3b680ca819b18bc3e4822e819730f435a40ab8d761b4c25e8df680cb042492b8d5f21ea37d45238df0808f000c3bc80650e0a1c2c0558047067e0cd406580cd1f6201ac03a82c2831b036c06b8b06819b0cfc19a80cb27760f5499a8077026a003c10780cd0dba087464f8f39031a146c23586a105860e047fa884c831b3ce403b8135019a1b74107800f0a52032c9dd93350c66185431584670df6063423e85ad0b4615bc3ba865d1f22103c8ee93370d4d087629490690c66021c0c6862b0a3612d422f82c31e7210a49d0418d8a521bec2ba835b1eca1c943ba813387b20df2065d335052618cc15482b504be032c2958ec31f62182426f807320fe135c09985ed0b7a1d243a28f90826734bc0ff85b7040d032e12f93bb266a18cc03b8135041e033436e80cb20ee146c31586fb27fa11f42b78f90819701dc09a80cd0dba083c294825d04be4eec99a8293010e032c28d84b11a5e04cc0ff864323920dcc0b9413383a6066439f81298b964f4a065c529010e01dc09a820f07aa043c83486330c2a18ac83f92fd09b61dd42df840f08522de48cd8f6327fe0fc479a85031dea2022023c779000602ac31980650e161c1408781330a56137c30a80cb031a1ecc1978319021204a405e92d7008e064c10e85bf103217b210ec65d23ba07ec1c081a30e563d541e88415043a4fc477c8fb325f240aa094c52b09be042430a8633021e0d8c6b481290d5e16fc2f692f922e220c45b08d0124da04fc9ff8a2101be2812357c10f03fe068c09791dd1eaa345c20a8b60825f2ee441741298a56137c08486331ad218242f9812f02524be47c584670d5d1ece065852b09be185427386090c66043c1b18135263201cc03580751ad204a42df85ed25f23ef40a2893327f504a62db812917c6) (ReplayFast.packedGroup 6 0x11dc023814d02960d1438587050246043c2aa877906c618cc7e684db0a4a41fc3ba8d69081e04bc51687208ae7334c66a8ccb19a232f46548cb10d02016c14f879e8a4b11dc2948483008e05340a583450e161c14091810f0c66000c31585550ef20d8c26d907f1ad204bc39085e123d6051437d8cd3195632ec01b8ca885e314a43fc42ef99821024177816301e20bcc8c742ef814216ba0b8cc9f0f650326023855520d2000c3bc863302e21c5429285730a563b0c30480c905de17cc2f681f303ea16f480287450e920e0434f93d885df011c06481490aaa1de400181710a4a15cc7618715238e047c09282ef07b210243ba86f320661a7c51442ef808e03240a485550ef2000c0b885250ae614ac3048715238e330408d811f024a41a417782f1226e330409b82651ede0ed405085af0eda16d45f145af8eea3c4c8c790050b4a2082178c35708521ca483e42ef808e05242aa852b0c123b0c8e3811b023e049483481370ef2091434f86f30e520bc489b876d04ca16d48ee83c717c5032629280470aaa05c438a86df024a048c087861500061de4319816301a632bc06485bf0bda4be489b89331ede2dbc6758afa8193011c2aa81710e2a058c6578779000614942b98ec3023e049406483d908121dd437990330cfe4d32064c0470aaa05c438a8163195e1de400185250ae63b0c660812505de032437981730cfe44dc9a642ef808e15540b8871502c632bc3bc80030a4a15cc2958609238e330408d811f024a41a407882f30e5244dc7b7918f0eda16d417790eb12a625344a4894f0e4a25422b9c5550e2a471c660811b023e18cc3159069022a327c37d87b30eea0f841ec85af029228a412280450b4a00a42b9897a8b5f18cc31585550e2a330429487f9023e327c3d9877507b2046c092812302c632bc3f185ae8ff3168c2f647e387b20f84376869b2512042a3d9c6fb0d7e4f5481045af822a3dbc319862b19821bec2d7866b08fa1cdc9fe835902de0e0a2d7c615021e327c3c686330c56330437d84810b5e07fa3c6c3b50d710bc620482f104c24582394c4291e2643f2392c7431d3d1abe14f8b6a8a4b011c2aa81710e2a0494091810f0c2a1de429280af014a1abc7f8863309a616fc364c5ef0d7b4be435cc93304fd1abe23b84bf0cbb04a46fb45258c66000c02381710aaa1c54660862b0c2a058c32184d709b6149437d46438d3a4912292c477008e049467885290246043c3bc86330b7e3f340a283798eea103c21482eda33609fa0b8c0470236047c2aa906900061bf40b882ed0a5618241bc85250b6219ac337865f0bc61cdc2d283e107b20e0a2d8c6d30cce4d9c2d2c043252602ea292c55501020bb429286bd00c914962aa811f01020bb4092828d00cb37d40328df1093a340a1bcc6990da6178c35c83d907c60de40a483030ff10de6122863302c6012c01482ef0be617b41bbc1b70b790bbe2da8df7040e062c10042ed8aaa020408f86330c5641a429481150d7621fc36986670d321a5417782ed10c646b42d142ef8236047c8db93f70df61dd42b883e107b200a4021838285db37dc6fd8df51bba371c6f88d03093213cc14b8be082e31bf4023811f024a120c364828d02e201966fd8dfd1be6377436b86b300ca1f8a13fd3f3078e0ecc5b342659c4638246f18e171aca01a42a0421d88521d1c9ce4171808e049408f86c9051a120c37e811b0c66000c315855520d204dc1b18fe9097a13040b18171011b37ec6fb8ddd1be2340c6e385e10d1200fc02d808d052e42220b8c6cd0d9209148e0804b00521bec829857305de49a2055c72107ea02aa0a2c76d0e4a4af42ba81b5261502ae92e8432808f000c31980470a8e153438787030e1218ac05581710bda16340a28dfb1bf2361c6fe8df30d521b5c031806508e905162918cc10b4504561bc8f2e815718cc00180470a8e18ac381870f0a9a1de40878525022a051410e940d1bee17b497c80ab0a8e18547b193ef1266355210ec40925ea095c1949318828b1de40018633008e151c3158525022a043c30a870f0a9a14d40b885bf0bda4be40a280ab810a02ac660860c82e3011c387940d1bed0456105842f246e08e43068f070e4a16c42ba40ab8b4a17b2032d19d0de9011e001804722de14c4032888b01560cfc19a8109022a032c15a807102e212fc8098ff50eea0f841ec837a82e3011c3bc800322de14c4032870b111602ac19f8109066a04540658071056a0abc29784e709ca0b6c30586090c2a41a40618fa502e20f641f68775043a02cc0538c9f1df24004317841503f617e40c5853b0a7a272c014421d8c2a3bf4558862f082a4be42fc925302761d846b3417182e6196c55880a700520d640c592ff02e904563bc86151f9204540b88a3b14c62834530862f0e5e1b843c6411587ea3ee450c8a21140a285c082c4131e15032e13f80ff0196358a055c7790006011c8b7853100ca1c2c382852f09ce182c30a80ab043a10241978cf104ca045408282ed05d61dd41f0927e862714ec93642eb82e61db42d3908a822b1024445877906c649d41f187752026045494b8fbd142a1cac517841523550996023853100ca1de400187050e1602ac10e832f19e210248b7852f09ce182c30a8313020a4e3c1768049009a05cc26d837723ba0994800877507c2103c175426583f2))) (q (q (ReplayFast.packedGroup 6 0x145c3338603005202ac3e7878c81570d6412e9056814b24cc7428e6b1cfe34b425486ae811b300c38a407d808e01948b7811b023e155426f852b220e41a4319807d069602c436881630e2a03cc28984db1f9a0b149c88f3904ba00a40da81f680fb011c2aa806509be14ac23b861522de046c08f812320d21de4576807d0e0a1c2c1a2814b029a146c824846108be12c404680a506ae10a43ba8f332616345c82d81b507da00a44a989511236252c2e08fb8811b04a41bc407d80ca45bc023855509be14ac23b8615023e048c08791070ef201f4057808d014a16fc35c40a5840207fc0c581da811b011c2aa80650e3a04dc26f852b22de120c23b8aed00fa02bc0b180f901e609ac1b1835708521dd479981452616416c1c083df03e21bec28a8511011901f63198fcd0cb901960238555000618cc032852f0a62139c052911701860d2c03e85f302c2057c04c80a3193e042c87782571e720afc12b84090dfa1b3c3d791d7206e21e4799917280fb0d2c2aa852f09ce14c483480ad02ba02ac123807d04ba08ac216915707ba2da2061c0470aaa029488b80650a5e139c304853120d21de408a81fd0e0a1c2c1a2826502a201c406185bf23ba0b242d282d9014207ec175802920024bfc1ec877485b3185405d8efd008a105499b8380818718cc03882d901420bac06185ed0b4e07d43ba83e107b20a02175c071048a09ac2d280290cbe0d6482b848085b317cc05d80450b590996023855500ca14bc27381fd068a1c2c38280a50a62000c3bc863304ca056c085819306490b262ee85d513a109d62ee85cb0baa326a132c5550a62045488b852f09ce18cc2f9815b021600340258049193e3e2c68b873f076a0b2418d41fd808e155405280650a5e139c2989069000607f403882750e2a0b64132840902be32bc17783e10cb616941bd42d9817601040af427580e21aec2d842658142042c0af41fd80ca4424023412f8bba432a052c0470aaa0194052834b01620582052c0470aaa0194298847708f611bc29784dd0c2a1de405280af04ca02143ba92370ae60f841ec840f08520bcc382870b068a04bc2df84b104ea0dcc1f281fd04fe1cac06687511bd6389471e8e0b072a13cc6384275879e0fd413f862f019a18f442a8ed910821ffc13a83ff181509d62cb837683fb09fc31782d8825f136c83f82750e420fd4219880710123b6476f88771d8a068c09781fc84eb2ee413a83f5178d09d630a837307ca2f743a18bd684cb011c05280af0aaa0194298847708f64bec237852f09ce1394305861520d21de43a0876d05e61c2c19d83450ae60b6c13285bf05d60fb413a8ee307cb18541b9827f0c5e18f442a88571db2210476f896506ef1664910856d18e50dce7dc827e84eb16fc9e8930b04ea345c0f883810e56181c5ee8fb916e1099623d8573015e11dc83484db20fe09943a792490e3e1e0c2364265a61609940da91b508d90bce02380a5015e15540328160814b011c2aa80650a6211dc3198003014a1c2c19d8345025214bc273853108f615cc7e682f302a2030c90e86a310990bce26d91cd02b5099600984632471029631980470aaa01942988fcd08ee11ec001816109821c5405280850ae6057c8378caf0bc23dbc55440a58aaa14c4834852f0c16139c23b816109821c54052876d02be042c204872905e6422a12ec049252508ae64f8f3881574ee4872810a80cb14a405580470236047c31980030c56155483482650eea0f841ec83e500ca17cc2f682f1172614ac32d860906ee00a2032c2650a52011c055834b0aaa0194056822b0a5618242da93e88457000c023811b04ca1dd403280ab015a028c115852907ca0d2c319862b0df615c49f4422b87b20f849f38199045501961328775085214a402380ab0696047c092855520d2000c319825d1d86019437e8c17058e095c379406586961c549eb86cb1e8a019212ec3e50696046c08f81250c56155437d8f3906e61bf4160825d04ae190a1b9c3e307b21c5436e86cb0d9e21fc2b7865b0cf90996294804701560d2c08f81250aaa41a4319876d04ca17cc2f680ad25f2169c3a48745109e3b0c16282bd0d9e3e1a132c76d0a52011c055800304ca1bf4802884c84cb0d2c319862b0aaa04dc38a93d70d9e3ccc1b980ad02920ae415980a327ee09941c0852b040e3d6497643738aaa0d2c38a93d7023e0494319862b06e61a7c092811f109e019234fc11f27c50dce3678f330d9641a41ab8c9f0e8e40dc2958ec327b2182c83e923906e616be12382bc8a53011c055834b02361554001863301621b4438a85290b5e0b1c906825d0c87042c0b145af9f9a058c32184d68a531b4426d907f058d03267528eaf092e3522055c0470aaa049408f8573015603240a6814b0e161c1408d8123021e18cc30a90690ef214a42df86bd0bd915ce89b9033253d14a61bc86c50a4b0ed41008193031600a42ee894c86f338c46858d2f053e378a176c48127fa19ac32f801102de4d8a097d1cf06f902ae02380c9029a1c2c091810f0c2a15543bc80ab1d86135c26c907f0b7e0de42df8047023e0494091810f0aaa41a43bc876d206604bc55086b8825f16fc31986c88157011c064814d02961c2c38281250246043c31980030c5618542aa87790a5233c423b85730df604bc0a28775081e10a405582ec825f) (ReplayFast.packedGroup 6 0x12146f94a15889637c2503c44d0896281c702848f1c15281e242849b1c312786226844b1c26121471045958b2a113422589e093e3128c98749e193c234dc2468d3893c312642438d408b2b12842ca464b8c963bea305c60b2329275e12082430f0d19163228ccb139e38ba2bdc57b13ab1134227854d0a552746226844b19691fa64e887e9089619246628f0493a3112c70349cf8c8e3c124bec8bd126b4e544f648bd917a01e44d048dd8a6a41a2457c4010f7e3b7c9848c328e7f13d427989648c973c6c679457f8f7e3b7c77d857f1ddd15ee32586650cee112c4ea87370e5e3d742bd8e368e531cac0bb8f5e8c9716fc226844f0a561ca44e7873f13b619163258ce10c891cfe29a84010c82215c3df91df0aaa22ba394c7290e7e14d44e88935041619144ed862d0c82275c42b8861248e1efc407897d1df63c5c4ea817b136e482446e49d18c5e15144ed473f889a4022394c7290a6a27444f086450e7e276a322c6451e09278629a873f13b6192c670473f8c4618f439f88570f7e3bec2bf89d493a32784394c6230896274431289db0e5218f24f0c9e113b6192c3f449e18a6a1cfc39789d493a3113c22591870a32272e36f80d312cb2eac67947e98896384a2cac44d0896129c24a8e8e811f1bfc180405780ae04f4254808e83c701640f145938d0a1b1a0f1c03103c60a8404844598d1211622a0c5411c62388c2478e168b2316446da85951c3d16462c985911b7d15ee2be857b1c1d15062a08e25092638522a0c4a5091a38621c7c485071e4cb2036c06d238512ee25d81570559018e031813b0a81116601c8458805f017401781e90121025614d809484f71fa413d49519e5e4664441486b80b2078c435493380663da2462c68309463f9243dcc4b18de0eb4629487980960bd40a58fa290ef11347bc405380a646a2437c02d027e023a22cc4f908b121ae251907a855701bc02282ab017121463e38cac909f101c10f46e38dae0b8c371484d8d5a3e12424c6251f890bb605682ec905f105431785f89043202440687bf1dbe20b440cc43f1ddd200e26791ba8fc701b40218ff28f931f243f18d468ff34c0414d82951a391f8e74a84a11d591f263e48d5309163a823e4c487092a34fa3cfc94912960ea44a342b7856e1e7a3d9c03116291e7e17a92648f1b00fc12a4783a58e3b1a3b1c5e10c811d460d2841901991cfe31186391e523bba394c8570f7e3b7c6198cf301a64de2277c5d50e5e187c2b6862d222a215442b88391dbe16043b38763079e13bc3ff4725a74a093c6e6471f8d961c5238ec62d0b9618f2375d0b10e6a44c2372c631264d1b260188c128d8b106492546c182a2426a35ec12b26b90c4614f83108d7701cc7a546b98a6e190235acd3b0936353a357c3ff0ecd1a8e1fe82168d3f443459046998baa2c220a4c18b029119ce397890c8cbb349c14d8e668c8704449fa460b9e364432303c41523e516c685e8c3307ce3b5a2d7d10d147516b644185308b2f04449454573945e0f244f8437386e6119a294c67d05a649a2270cd3b09c2353a292c65f0901145e1fe821482670f840994511848a144228ac4a31d2d0c6e961822284c31024130884906360dea289c3f3042d13062608e9d09163aaa288c24905fd13862448d428983125c2518e9088f7184c3088c3e88db102c961904b0ce505262b8814888c717745aa43e583864c2a1efcd2b053639a21dac69b1fa61bca1cac6950d320df21bccedb1e690dde1bb8ae50b9a324a1bbc5d70b822b9a1b9c05310dd0c962e585d517850c6e2048e6085e7184c30889e085e313cc344880285df102c825837f06fa091496142ed86960582175c1a301990b66217806580ca08e2164c245048e0b0a148c6c11f3e0a42135c2450b5d099606c8afc84bb18bc3ca822c80cb10bc91b91811dda01949ed422b97061b845df420781e600a20fec35703e310a41ce417188362f320a4c35920ad051632f919e822b18bc3e4822c818701d42b9400f801e003409a40ab8a763212046c69d0e2901f691b842f200208e2032c6790cde1d3a023c4092365000e00187790c66011c2aa906900ca137c8b791070a56043c091811f023601f4115808d0696030c0798149022a17cc05587150582145412291c11bee1bec0148571040d02ae37e86cf10fe11ac28b86030155045646282bd048a0972055c0d30c2a18cc15e8245005202ac2f98df723ba3bf41fa862f082a08c43e587bf042e04542ef85d3150d04562f08a828187011c046834b052601948b7811f09be441c2aa852b00fa08ac834863302c6457405185f310a21c5437286eb21c24e44061820708fa19f43a286b4818738c427086a91c690236023806522de047c2aa84df0a5601f464f91070456046c091810f20d2000c3bc808d0e0a1c2c1a2814b029a146c8248d17018616fc29240c38c2a18cc1bc89330be62bec5b7832502ee3d72052c61523550236023806522de047c2aa84df0a5601f464f91070456185408d8123021e41a43bc80a50292023437e86ef0dd63dec28c8603018602841758a2881871e3405d80451edd0296023806522de047c2aa84df0a5601f464f91070456185408d8123021e41a43bc863302c603cc07c80c30e2a1454660817105e21bec3ba83e107b20bb42b880a5059200a2061c6fd0d763fa4369887f20a6)) (q (ReplayFast.packedGroup 6 0x28ae00a8ef0945300547d54127802a049a50bc01520610fa600a83e8942b005491c4a07802a43f24f6c01521f5278600a918a93b700548c849d5802a43aa3f3c015212d1aee00a86ba8f6700547c9467d802a19f2014c015005109e6356805b054200c43d982790fce0ee404847e78d0a410c3cc47b380b61a1415080310fc21f9c7a6879d04a60f0c048431180b60c443d949d1827a3e0a4e7c04f20991a9615486a489770ad425d49c980de0abc7fe46eb8c361baa144d03307420a224dec16b03de010c80749b78d0201824d8c68500c11f960f687e4909b0abc83147b380b61eca030c30d00c221324d0c2370b6614c24c7c41507e6185c4bed2c7042d084e0bd8212840f0f9c1ee837a81d300540748206912b0054077889492af255c55183bf153d255e1e183c917a524d630b83f30a0524c6090918285e718541794927a04e215a48cc12108560b3c196832292271074836490d99820faa482cded1c9e0c346cc48fd81ea0bf23b2c765233523966928297054a39e246ecd611b960b8c70d48c381ae35c244dc1250641165620390f688bb172c8cd401588ba00542ca485d891e12a469b47e98c3615b40be86ea8f2314ec717475788aa3a8a33dc7bf0d4519de3a191968ccb19943ae87551d7d199676087571d79192608780d302b910f61a0843c88a30fcc013443d880a10f2227c0af02c111363c88230836310540d842f387ea140a0d2c5cd0a05051e0d281111b01008e30b8022812718540a3402387e620ba00ec4971a710056011864905e6007422689d50006199433b87370c66005416c88e50be6024c85a8e36889b114442e844d089e14cc834810f0a6a502a228c85d00060efc493436d80061dca011c36d0045009e20984328047217401189130896114442b4023804e217401183b311f9114676f867a8047113422880228cf73564486444b8c2a1c72011c1c319c50076226801d089e008c7e1853311ba043409a42b98bde38ea013c36d118619ec2268027002a113c22580230a6641a446e93e713aa14d444d82b9142e1fa2472c5e10baa239242ec85d11bb1554834485d91ba113400e844f004614cc83489d50f0a151c4db89bd0126184c2df885d026a24c47e1862f000618e44c788bda156215a42ec78513aa26dc04985bf20d2151c4de861311ba0434001898f1e42205e96288908ce7185c42e4649841218a478246478c3a1ccc7814645a6e643442c245958b2a272432385950c8a22f41b686730c92276c2f980928ce724644d081910ce519162ca86448fd302246838d05091234323e4c7390e6237fa306c7351bad16562ca89a10c1a16544d0836d1232101c21c841d075a26c22cac36d1232101c1b1859511791c0e2a48162844f18a407b82268d1b100c8714689885e4602339c9c90ce60ecc4d846738cee19cc1ab840b12f519ce4e483bf134119b6314914c8c93159c4e84647878e255a322c3bf139118361a483c112ad16561a68ff8817f100c84e9139017e0f841a093588af702bc10044e186ae10741ce44c190ae3b7c85844878c4a44f215cc36d12090ace1a680be8127024c260848d090e0ae450b82b285730ae4226844b0af633a4270457b8e120ae2270c649012617742ec89ec8983112c243844d1c09121e0498487093e12642268a171c310ae6049844d089638842438e128567113422582b31d26129474742b38926123474c40938982112c2bd860d0126138415d8594812715ec260864505660aec30682931cd601a415c87d30fbe3dc47c78093070e3a2c73586b700d219b433b90610e9d0ae6225857b0982191415d8e7d0572397c01f86471d0e1a2414986650cee1be41298e8906c61cf2322c6451c61191e32286ff0e063ae2322c60d0912112c704460d889a385a2bdc44d0af6385a2cace7f090a39f22bdc4830cda1994369857a8aff1014864457b889638c42448e0889c3138474b84891d5d138624784851d391306225844d09c215ec26087090f91130626084950956128474944e18af61654384857f09c11656225844d0f9115fe226844b0afe121c2498d3c8af716542bd44e1889a112c270457f9a6e127c6a2457b889a112c2bd8d3b1a8612146a4457b889a112c2bd8491093a3a422bdc44d08963a5c2458ea488bb0db433286770eee452c313867324810db6226844b0af60db422e857f199e332424286448aff15fc22e844f08a2192434686470c191a362268a15142e1502324c44f08a21924306457f88ba113471089e1090e191471d445d8fd211342258e131c0a331424689cf1c110db62bd844d0896281c50b836d1c0a382c249845d0c82215c76f875d1ddd11761b6844b089a38142bd8a07142e382c24b8d051c0e24d445e81571be10db62bd8a07142e120c00e8a290916121c2448e251c62343422e80d302a630cc7fa87bf0f8e369c42b88930c823bbc1b688bc88bb15ec5148489140e285c2418e25090e38c42458d0d1c8a007400a8d67007228b43468ff51ed602dc6d38dbb03ba059422e88570c8225f222ec57f1e32205c22e468d8af6281c50b8a290912122c6868a2b1c49117676f857f1dde1a3422e4a2d89f21c0c71e4a2b82ae37e2514c6650cee1cdc2268a07142e38643ae8e1c942f285c7178a218e1a380a50bc7090e1637d250ac499090a385a503c57b140e2784226870b142a) (q (ReplayFast.packedGroup 6 0x35fa01bc0d512b2044409b822907aa00dc268894301a606c437f82451b06091c6c28d870e0e1c046c680cb1b2a364405983a50d0a468c6c541b1848e092c0d84037848e092c01b81b188520e7a01bc0d5048e092c16491db123a0774268894301a6091437f896f0c62168424180b3057a10a41ce81a3006e0cc44b08415077e08bc4ad8ed92256201c0d888f0806f247409b824512b20f540888d931b0600dc67d45a181aa091c12582c923b6247437f896f0c62134409b85a10b9e25641ea924c8b9f091c65e824b23b624744a1866f0cce19e42129205142e240c0d183ed082a4b0411745a1803619bc06a82c90dfe1204123824b23b61344124838711ba10942d08327821e0c9a2d0c24b09a203544a18387048e0b248ed801b0cde1bfc24088dd240a068c4b3891d12de18c43a0822d0f9a3b643c788070fc23e3c2e785a08fc3109433380130fc23d3448188df04a23db42358e0c9207250c123824912c20cc418f48df848a32ec2128f1307da4e0a46ec91d026e09144ac83d50222364c6c58d831dd23e3a37fc24b225d0b2606a88cb0cce19e4125824505920f0c4ad840325b10de61e1895a8593232c0fec3c912c1035626880d3048e004c12480250496091406d80d703fa0de41cf839d01aa240c16488dd05c60fac37f85591b9a146c09f8cff11be06642648cb91ff6367a46ec0d300260924012824b07d61bfc2ac8e270a3604fc68788df0332132465c8da903d638ca164c2451362034c09b8013003602dc80088dd05920b8c687813f1c4e1c344db42c9848a33fc09f8dcd0e1a0b244a68dd0936f0b2471e894d892e25324d8cdfb13230b8c6e3490399760b8c66948df8026009448146ff920e237c205840713220ef44dc40d589a207f437f89b1026e004c00d80b5016e14d433a8667048e091436893910e0a1bcc72280d51b8a1ab48048e41096a372206ac48301aa1a144ee88671e9a094c37c84b906c626da4eec6c70d5239424dbc6670026009433c819d0e7a36aa4d8c4d103fa1bfc29a80d30cea199c00980251a3e1bcc38082c9198a240e314885e8dff034c1238245120626c437f8d1f1bc2373438082c9136e389237fc247048a1c1c37f82bd1bba371c6fc89b79192022413c49b19a121c1c6814903826e004c00d80b7016a1b449c887070e0a38ba306ccc11e250de606d84d1026e0f641bc813b0272240c1238013003609143068dc71b8a33fc6e682bb016e1c1c6e884831ba626dc6ea460d85c61832481c0d3198a47a44a7460d848e004c00d82450c1a02dc1358ce90585183612384830da24e443068de71c7a1a140308e468c1b1c1c6f08e25136238a21bcc427084a0f5420e82470026006c1228d831b0a0b8c6c98d87069e338c38382c91b2236346ca80b70d0a46e48d18d89096a362a0fec2470c1a240c0fe84d1198a035c123824b23b623ac09b82450346070c487863106f20dec0f7890904d60b0c4ee82e319d204e411687cd0f1e338c1cf87412209338e21283d50e02364a1bcc0d7080623fc20a8379045d240e268860d198a035c12288f519c602cc4818ceb03de070c0f9890f0b9e373c1b48da499d7091c12581f099c71834009802519c6067c0fb4ce389a2183466280d7048a091c161826b0496476c47581a30386243c31889dd05c6338c674c7011a1d338e09f87010e1a1c2c75b49dd81ae23ac09b801b048a008467f81391b0608b409a8ed90662201c9c488fe8c1b1834069912b0412091c12580db004a19e44ee8629044a0f641ce81c3253927764c8873513b9333e39789948c1b034c89586670cf21cf433a8247049609146eb82e31c9237fc37986291fb21c1c1128e2b07b204fc1ce81ef1a21134606981370cce091c009801b0cf2091414987cf199e02d4895873d09a2338c06d899113ba093c3064ce38412256c1dd896119ab10742038f12999f333c47880d909a225a2667c0db01ae13444834cc9848e091486d8ddc89a30a4c09b80130036091412387cf017233246e2829d09a23742664c2930026006c12282470f9e02e414a82a31bca13463ec84d1201133164a180d711dd32e645f80d7119532d63a4876e996709f47ab4a3580f228d2093c32326b6049a655c4771b39326e2e2931c9897186c3f54c438a92402a61fc1a70b9a0332609c123046d303e21581210469300e309841517c71b844d34be190c22f3e4078f348ec714f43b1482f8a76184c41746198bb2115430c858a8d2b1a547994bcd8baa2ac25e4c6130bc22f1e31e8bb9a7ba215a5d5c5cd0c792dae2038627211e2dac1114b798c5a2ac25b8c7490e8a19f25b7c5cd23f12dae9d9804920590b9e173926296d318bc2cb49a787ea269a095c2cf01d604ac89647718ef6108c3b84b6182ee1efc77d4b559db23b1258ac54b0ca9191630e817f0c89027e054809f00512bb6149829d1d990126063804900292b6677183d9044904f67168d99027a344a3d4c1410f52085a558c6110c79002e77d800b18652aa62b6862d0b352a96312855f0ca52a860da81bf01d12a7e272852e89f31a0c35484f91e4514860b9874e802b0054290431b802a0c6a177c01505dd011e00a80468a5300542944a83802a412a236c01508d929a600a918e948f00548e845a5802a1692519c015258528c600a9316945f005480e4a2d802a4e82076c01501d9) (ReplayFast.packedGroup 6 0x78410a4871841621c24d8c5c115511e9e20c87a684271874109464782fe191a435c2a710d526663408fea8f3f126c4f840d581aa1e7a3c6c62f1ea50b0e1a282c280db010c03646918d221e321f4c3e307d1265637492329323105c94648718a8e21c2130c19304c10dce8e383728637102c18d4983885228b24b7c693182d20161ff880492cf137c2a4852e87ab0b3c9144171882a05c2161c0f925e10746124824b08460faa0a3c8a911b225e400d802508520b0c4d181d107aa051c49648fd881a23f20a7c2471bde09146ed830d1c06366c1a2834b029a052c0a78d151ae238bc14b805b19de250c72282e30e0239324afc9771242006c01281db130606ac6e0413b9e1e37b2011c3f3082a18bc011843302764ab24adc42d07d5172612382490b91254e387810c929b091c1228d5b1aba355c6b38d6b061a0a644a2493f87e61e0a49bc3f12405248e001807891f323e406b895e921f185c767490987f2477a06ac0d513160ebc4c449039346105c4bc48b987de20ba2cbc3f30866201c4048ed90f7e085c2fa8617127e26142cb88b891eb091c1228de91baa0a6471f40bb846e19bc00d802502b614c405d81d7015e120205dc013003606f423b80ba8d47072c4c545c9885a0c7a1f2c8f50d46100c4b043a78b9247e20e5c199117e08a41df899d132a185c00b8891105a1c745e683b3133218bc4c483a7124506661f281cb0cce004c0128679048a066496541cb87ca072c45f43e587ca240c125912f0e7b0efc1d9898887cb091c481865b07b20f948c0873d117e0914470c62307e610cc47091aa92071ddc33786790ede454c3b948b192fe24dc08888b091eb102435141cb8452072c7af48f1849609147fb48e18e5620245b083808d47092c122837d0e520dea16fc203100e20243dd87bf05be1a8a46fc777021923762b487fc917f1f841e488be914f091c1228d168fc31f841d988f88fc31f8448781c3114e091c98583d90cb5234e30a801711973ca438e47e18fc2229e1df88f48fc3199c33c824512121cdc30d856d1ab21cbc2e28381111a05dc88042ef8eee380a135c5e50ca904ce009801b004a091401082ef07020664122838102660084009801b05de09ac123824b043607bc1ce83b30026008408188f9114e4b244af47cf9322357a3e6c62f17990b0e10582c28f4f06ac64d43a7884e091c12581cf074d1cf620a841112511bfe31785e10c1b185431e45cf861a39a218ec247049210ac18e43278bae2ac2161c42f1e25072e0e5832711c1072e0e582c31329156621186670cf218342018739075708a46ff431d82420c721bcc49b1e450cc63e48946864f234c0bf88be858705e448441d3848e006c012824b03a64d140eb422d848e09146ed8def05322884722421b815a09aa0f8c411082625da0e5c17b02fa23d206ac3ab0776268a04ac8ff26e626fa01bc1370026006c010803701aa072c395809503e20bbc0818d5f05761d746b341f1848e092c21481f1012a01fc06a8037026e004c00d895b0436476c05b88d30da24e441a483c91315086e123824b073a068c1cf82491246086c193908d045a18c43a689988437248c125897506f20b2c20d8141188e1e9a0f8c73103950256123824b03e2091406a82470586072c149803700360e1c10d8d5b1aba33e4347836b0062094c3e987db0fbe1e747c780951ac235bc43190011aca120c8d0421b826e072c39580130036008408182ef045107f60098021020640ec08341cb8396199c33c873683970084009801b026e00dc6b6810305de07f4198821b084a0f546cb8379077e072c4964379924604444ba421b86620084009801b05de07f41228dd719b2091c124824b073a0fac0d1821b1b560da44ad898b1246105479a91ab100e17d478e43318042004c00d82ef03fa09146eb8cd9048e0924125842723b60fac10d8dab06d2262c1e488d284531cc466740d5806e04dc06a89430592004c0108103020e250c123801b048a1f3c0fe905512c240f41dd895a81ab00dc124824b066203546588379129610741f5840304510de601b80d5066204dc123824b0862357c1a78425073e0de4477921f0c461efc42b874d12a61c746b884d18eee25521bcc2451ab6199c0098249003619e40108a47128e0dac39e8d6c81ab04dc009802102060824198866f0cce092400d8679049609140fe894b01aa371c268855906f2109450b8a470436251c2d0c3691b41156600982490036008421381bb148e23241de894686f3251409b837889a304dc123824b073a3ea4213894506f30f54773891a81ab004c010810303fa252c1a7820906f2102c06a4379884a3c4a198c037026e004c01082c9020608246648cd50026008408181070c52091c00d824b048a0d3c2128fa9073e0cc43e78aed017237442ac903f0e02442a198c0130042040c08386290cce091c00d82450f9e0a54151901903e6379477b8de30e163eb43af8e548593091c1228d5b052a3572114c9470cce19e439c87311ad907f61048cd483631cc44a340d5877e251a065c3f11db900de26880d5128600dc212824704920cd418f403781aa091c1258037123a082c8c2842723b60e7c46583c912c20de433782490cf2100c290403781aa256409b822902220f5401b88cb03fa232c65b8013004a10747898407080623c40cb895b02f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc47a68f7110e63db416e89f11c5a39046b7804102a240e487f81071b3200841cc80611c3e37b425f86c3055e0a3c71c828d084a1d6c22d83091ca636b437b869b137a1b5433e8723074100be700868b1c8600bc14e8dec805f00b43458e4306e20dd2016c02d13e23802016c02d1a260054708868b1c8600cc01c8f3119ca38b427a8d6f1ed2392c02a84e9118a1a0c72786a90d8e21a43ce80571b3200bc6ec88791c0100be7a680151c221a2c721868304a61ccc0178e5280ab1a2c7218293054a32bc6ec4039805a344c3458e43054e219c00a8e110d16390c34187810d8d00b60168e00805f3cc47a690731eda13a416e83b4805b0054708868b1c8600b46f68e4f005e1b046b7803909f2011672587051cad00be3458e43005e0a8c6ec402f805e387c0168ded1c020aac02280151c221b0442581571ade36640318e2c805f38040168ded110601bc12380151c221a2c72182af0d823cbc67886bd00a238e40218dad1022206c3c58055008a00ba02ac06f048e213401481c300a70d748a0404380861f8c014816f0b71014636082af19e21af418b8f2f070e1b0c1838d991106163403782470d16390c4e485a91b5a36fc0b2805f12a2077c1ae81af00521ee40228f4d005f12e46ec402d8d16390c14e802d1bb200bc72591d31c0100be0168dd90d16390c35680151c221a0c36388671e6211646b7802f1c3e266415681511c0100be00a8e110d16390c356901a805b1a2c72186ad002a384414c802d10ce3bca016c68b1c860a6400a8e11007e3d340418f3119ca00b43708e4a805b38043458e4305321ab400a8e110d061c1c7278e2d237201846b790391b31005600a8d1300a2390c0168fe71bd900b601780511c86131c71c80151a26132c0168e1f04e201a435b80530fc636fc2c88e0100d6241423a8823071a09ea029c0511c86005468982bb1c01014600a8d1304ee13243b0402d802a344c82884b504ee390a00ac0531c8601746ec80150d0a387a00ac02f00a6390c02e8dd919ba014403f8dbf20d637b414d805b047e131c71c81ed048a05dc66d8445092a01646cc8049002a35bc060802d00aa0cac3f28f810f321e5c2c787a30fbe3e3c1c5838902d241dc83f84c509d238b409f80e101c60ff416583d680b301746ec80531c863374017805100fe36fc8358ded098e38e424a829b00b101fe01780531c86131c71c805d1bb207b403f8cdd034607fc09e8e1f102637b44e780750272380209ec02f00a6390c2638e3909663bac3af8e5280bb00bc0298e430d2e014402e90711c3d017615081e31bda00bc0298e43098e38e424a803100fe07b402e8e531dd613141c28d99027a0ada0f1c02f00a6390c34b805103c638b4262846a83c700c401780531c86131c71c81e50d6e36fc2dd8d9900e60c4202ec68f00621b241b582a12111014e029805d1bd9014e14f8277090600bc13c8e011bb2014c0f18d6f05ea456c5164053805e1e5c3ef88150eba36fc729816b239e456c768805283c700b402d848310de468471684c31c7101761538e4f03c6387c3b0805d04ee130c716847119da1a041b441e3848e09dc241802f19ba12c42578e391c5a393c3548e010d4a376415280310b2621a43ce80571b3207b40f180551b7e01246b74277805e3bac516405990a6393a017c68b1c86142c01782a304ed00be3458e43145a142c02c8e1f0df21a2c7218dad1f96344c83b8497005e1f546ec450b80b2387c37c868b1c8636b424184c91a260a9c02e869c80b31be4258805904ef41dc6ec40598df21a2c72180591552344a02cc4690d16390c02c8ded04ee09e202ccdad03d21a2c72184b90fa61edc37c84b11c0241e44418dbf0b1a01640b281af070e3cbc19a8f3888d31a2c3c08e4284ef120c3458e43053209c402d84970952387c7168469009a35bc13b86f904a2142a234c4691c962744171850d1add27463458e43053236b401d8271010609de3e987df04ee149c48247818d52393a37cc68b0ec2390a34ec781005d0da61b48d6e8b7712444e842b7a0ca393a09cc07f1c72366415b8d6f02721a142dd859114021c340ad468b9c021c2c72b4685896641da1c2cfd71c010da66738e4a862338041888e4300d6344c14b8369090612442538e1f1c7221fc26385a90b1a393c6d683851b7d0da61888e431c0201ac6898685052e00c402d80910f321e5c7a686f91ca60da46d68eeb09661a721b4c3111c8638040358d130062016c14b868501221e647a6836904a61a2c3808e4a8d3b408c70f468583da07a471c84c71b5901ae035814d057640fa188c3111ade1a746898685094a2aa471c468580d638040a5804d05321ab434286c710ce21947a687df2046387c25a80b70972417c510469d895209e2188c10f19b61a74689805b095204fc677831095533f2c516c75d1ca51a7614c8e4f0dc6392c34e8f7d0ec128866d681ef1b7d142e2858e4a942f1aa4149849b1de6219c798868306f241cc0198dd91a26266615a8e0086eb0a9c68943719c9e0abc1518dd9008a474c72587610992133c7088e2d09e61d74729908720ba0dd41b88dad050200f416e8f691e5a26623b0c7611c7127c63878e5693bb01246d644ff8dc213fa3ebc32f1e21075e008800d03ad1b8e27b868b04a21f5c37149b7a1622c220f0c3f3100e202476c87bf1d8a) (ReplayFast.packedGroup 6 0x6c9e7806900ba15541a5803f02a202ea034c01b06960d144a1805d00d2202476f916f221a253a034c01b06960d344a5834512860fc419d80271289017600d834b067601a402e894500ff053c728406980d2006c091810f069a0d141a5833b00ba250c48d81711e6a201c76c82310c5e1342034c01b069a0d2c02e894a80c7091c12287050e0223946928e5d053e399202ec01b029a00fe1238245007d016e30f894e80af08242068f1280ab14ec6db40458c5e480a00dc045003610dc21a805504123c4a02ac045003610d421b805504163c4a02ac057008a0d0c01b80130042040c00d870b06920ce433a866f0cce19e47c8805d129a0edc47c401b808a0d0c19c80570cea19bc3338247002619e4010805b1f22017401b801b0206015416488f9056246fa02ac037048e247449088eb00aa24a200dc057008a0d0c01b805b0cf2199c33a83390cde3e4402e8349048e018c890801b02224964494401b8cf2199c33a866f1f22091c009801b048a25dc4c2895f0ff2024465580b880c7091c1228d85052a360a02ec34306920ce44a2891b12860b2c1ff8111006e25244c887bd243e0174477405ba63e011202ac0d704e63572022c04500d2015402b82470026006c1228def1bb6016c4a587f9045a0a647178e450a761c043ec903f13723e6c885405b80aa011402b80130492006c0108335067e25e44b080371346018c03f898b0816016c0a38a4680ff105c1ff82cb19be0d4c3dd8887216226fa031c9610026008403188fe808b01a430a805500ae0fd403f833f065e011445f8083128a104c8d587830e56072c0bb88f0810701fc19f8055048a376c1238def0026006c3fc822d053238bc72287010fb240fc7268e21071e384a022c2451bb6091c6f78ce107ea1854009801b1da21034789840f0866269c40586df0f56011406980830ff208b414b8091016a38bc0a0853b021e26a48c188b08107253c41780828123091c6f78273045a1e444bf407f80aa01fc7e1834e8107043448d407f80ae00dc02a82450026008403f88bf020635c447c841111c2072a03fc33500ae00dc02a8069048e37bc66f8ce107ea185403f8083012225d44c4841305963c5c1c488888123004c124801b04960914010840b14d20df420793368107256420991ab0e5e25aa03fc33500ae00dc02a824500d2376c30a83a906d604044bb406980d2015c4e2807f00d22714048805680ab01a402b8055138a020c048c33f12aa01e41dd899c810701a402a8057138a01fe03c80370e79015602b805500fe00dc001873c80ff015c30a870f0e1619d43378667048e004c00d8679048a0cfc197800300fe345c05a82d91f223fb49358313116101fe4a281b102010156387870b00ae015419f894b0c2a199c1238679048a000c39c898b0e623c8473a88910a761e4c4dc8ed10129015630a870f0e0a015c3338679048a2584001873913161cc4790888711223b643c9917d11fe01544bc807f1bad01568a18b69137224b426f862900aa147203fc0130492006c0108335085a252c523824f131501be204817280d301a4036819880d301a4036c55100d7189c3fe406980d601a402b806f00da23fc46c86670026009433c87391316065c0bc8daa80df23fc069891480db23fc124824500da035c06c896113721024377830480db199c33c87371ad901a602b866f0cce004c00d8679049609140108069229e066447f806b0aa201b42f585e70e6e11ac4d9848106fa1024081896101ae35d46bc84851aed01b6034914f033201ac47f84011dde22443c98487033223fc02b91df137101ae39789be80d308a433386790e721ddc72a40638206230a02bc0570692227c03183c11145018e02b84030cb50176203820903a1016e205819103fa44aa02bc05711420cd444f83c711510166205865a80af22a420982cd116501562a3910b09be082c012867910e21424043857480a3091c6f38d93061a391a022c249048a103418240418c2a269a01fcd170e161fe201ec3f50c2a17847dc403984b60ca2017d1490edd00b62f2864e8057059402f877e802b0054708868b1c8600ac24184890936128c24f8e1f1c5a344c71c802d1c02014425d813a805b1a2c72180151c2200ac2518d13093638b42448e1f005a376425d8e00805b00ac24180151c221a2c72184891c3e11a424f8e390946344c01681f303ea36fc6d684b90fa61f7c82f8ded00a23802016c02b09060054708868b1c86126c71684891c3e11a42518d1300e2127c71c8e0100a2055c6f68ff5016e36b400884b90fa61f7c82f8dbf0b52149c442402b802a38443458e430056344c70080391c5a00b43cc8f3112660112016c68b002a00ac016803909ae38b47008e111a2600cc0178e430d06015c4358d991b7e00f402d8ded048e1b0c18c92b30552393c6ec86a9142e13d43638d6f10ce01247a684b91b5900f6345802d002a00ac01c84d709b6344c7088e4310d636fc2d48033005e38b402b8d99012221bc0ee81e91ade074c4ee40398a9a00b2015ce01005e0054708868b1c861a0c01c8e4b13e238b427984690d8e0de4720886710ca00ac01e803f1ade3cc43ef8dad1bb2054417a845722b60ad4729806d0af236fc71c881503ea41046f640399c9e005470891d31bb200fc017802d0d16390c34186a91e461b1c274886710ca)) (q (ReplayFast.packedGroup 6 0x110c224822911b617ac057872f2142223441d858902ee16040fc85c5047107f62a5824503f907b63118443089207b2122c54b048a091c4808443089216fc2f589c111b618740f6424783c6152c122892f0c4e3f7c01685bf0bd6222c7ed89c31382236c3f4898d08164844024908e848b078c2218449088a1dec3b88741048a449c32a860f0c4e242c2df85e511da24449d981a30b3e210439788370b0108fe0f188c7080216fc49d823f21a24c4a122c7710e821dec0f191270caa18942df85e5048a068c7ed893b127208fc428883e848b11242228245047e277c4f3859f10861efc65642458892111441b883f10821f1c2cf8cad13c508fe311844308921cbc2c041ed8e5e07b4903423d8c46110c22490a10e5e3dfa11cc1bd138508b64688eff11ad074631882050892111c2e38c4b03a108a699489c083a3210c0e842218e5e46aa0f1c1e30437158c0fec7770ca907ce47385c511c507c63ff935083df081422484470ffe221c3af928283db427c3e041e988861124397861b1efe35620f1c2050b7e17942f581e311ce238c0f0c6310c3607820f1c5e503c620e40f485bf0c62074442387d10c0e07b430781f11382187c0f789de83e308142248447189507be2ab912683db18c4102817883d316fc221844913ce0796397861b0b01078e2f285bf1086078c2fa81d10c36279a0f1c5e50b7e110c22481e30c62279c3978581107622346ac89c30ef6108c850911b1221078e42185bf040a07444f381e188861124223872f03a7427c40041d1889211140d3859a8397161c2fb858a83630cfc12d86cf058d012e16783db06ba0bfc3eb804b003506be11e8956833326dc58041979e5624220bcc44708921faa0b8c425203d05be2eb90b10dd622442fe882d064d05a61d983b9075a2b320a8c07710fd053e0a692d68087048419040138026010a024c0130091027e009809e828f004c550414180262dc209fc01316d504f6009889481d3004c074413b80260c6a09cc0130a5104ce009846c824f004c2d2410b802628ca083c01310ed040e0098a308203004c51740ed8026260a071c01301d903860098a2a81ab004c51440c18026285205dc013140d02e600989ec816f004c4f040958026276a048c01313a9016600987e680af004c35d4029802619f200dc0290027004c00d8cc8807f087c1ec82388077189c46e40138cce004c33c80590e72006c1d540378ab6058a012c627216d004e00d8559007e024401d803700ae004c0128095032e1a8c00d82450b42371a04ac3f30036091421988090db20fcc21988091dbe006c099872b1ddd024602b88d911fe4ca44df405780ae066447f803b080202440698c330f8e224c85289be8123006c122809107ca086c3e792871151024600d86670cf21f244c5405780ae00ec04888ff138a24b431789c50036091c12282bd043602cc45489b30a7a17748bc864112c21b6442b409180ae00dc01d801b048e091415f821b0fc2371c70187090dfa17246fe8df51bf61b8c2cb405b87e6185c2e593de80af19bc33c86891dda1d3c91b403780ae00dc00d855900b607c448140378036156401b8091115217244bc841b279a24b2048c01b0122172405b409188263bb402d83c9119d016e00d85c880af024400d840f0cde199c33c824b1982011c3e486a28077006c048894b007623bc06084130b92251201dc0911296025444f803b081e104402b80ba807702444a5803b128602e4768805a807702444a583f50866201c00d8cbf0076004c124802505ba03543dd82cb128a10ac09340d5812a227c01b89490036091c1c48ddc812b02444a5803b00360924122831d012a251420980d511de23f44a182cb1e6a32fc4048edf221a253c3d880f708161f3c1b3894681ab02444a5803b00360c744a2841301830844048894b003609143118199017225544a18f351b8e010440482e30cf502d6001810c812b006c124824507e20fcc4a188fd11dd00ee48d801b012a255430a80b5040a006c1238245082a0fd405c8943007623bc6e38ddd134e10cc60187cf05c2201c404894f0f0e3b6407b8ec5113e0e4c05dc037129100ee20a80b912860fd420a862f003609146e391ab0866140c3c182df1042078401d816706dd02e61fa801b048a269c21986df1012144436c840d11dd025600d8095016b15644a54095812a0f2446440958332006c3338679229e0cc2048c01b0ab1020e2f0850280d3102c3d8406381ee18a40918ad880bb17548cd40518a9203dc983403f917e23fa010ce45053237ba00dc01b048e0914034803f004205443fc402180ba006c2aa815b007e0084028805d003615541a5806280ff0f047db40638cde199c29891b10e21014600d83450cea199c3794021804201a402e801b0aaa199c26f80f70c52478428c80631ef614c2010c05d22de008400d83450026042c041833b00fe01444794083807e35c203fc01b068a0cec028895901be25fa028c03f00fe006a01fc03f00d2017400d8555069a0d141a5833b048e0914382870b202a020c0a88c43129a23d4936926b0122025405a80b70172014418684f71b8a0b8c4b440b992b23c2c4bf40b78826105449040b580360cec48388f309ee014204ac96111fe037c4dc409180260094112822107b2102c42f8247049607bc1ce80d481071c2c4538068807f) (ReplayFast.packedGroup 6 0x22920f6c62d037e110c22381ed137614ec31c8ddf10ae258c414840d228e13f20f6c62d08921114306885510ae210476f88ad0eaa005a0f0c785004a07844f541d3865e1c520c7c191004a0ab40c781bf0886112422284470c5a195c6668cc32102331a0dfc0250c2a187c4f240e5836a06fc09e403f827e0abc0f6803f0c1e17d42fd86151dee074a01fc03f0312063c0bb8443089203942c188371082064401282390556267a11cc1910312063c0bb84451362068c15a82b7046d039649d82b7111500fe0128449088a03944f5893b13be18b411c821f007e10340d1896d0b36211488640e5804a0af44f28941059203bc07282c70576271a164c02508861124895821f133e103439a89730b02220488742c7804a110c22380d301de039407a810112e6303c37089870a021fcc8af42bd8c5a112422282392256087c20682bd1086166c0d1803f0556249215ec443089220e476f85810e6a264c886895c8473034c07780e501ea08e40808c128473110c223891f047224e215dc101276507b6157813f0c62081401284430892111c15d8ef7225647f430780d30ffe209c0e8897303da279215dc631040a0ac40e9c02513d6074c4cf42b7823a045c00d42b5889224ec3758924855f0abc09f42b1840a0ac2157c2af0c5a0ad415d893b207a03f44cb83fb057a0adc4e042bd8c2a1124223865707a6140a15dc2af056a18b4768903d01fa0aec155898d056e249215dc6150892111c30681e30cae21844ae83d3179d0ade2108064856b0ad4157429d8892111414e42b5840a18b4158c4470892185432b42af804a40f4156c99f13d60aae30d81e283a7110c22484470c361cd40e9413f827e009447482ab0c22238a155c02511d2111422482ab0e8222b43c7885908f10aae2c6929f11ae0aac91b81d485570094474862d08921114156859b03560aaa156c449088e210c3f5820505573f6c46342a9823a45fa0e8c449088e081432b413f83a2069c0d1813f1fb624ea147c61511963c820f6c6e10a0107460e88445089218b42cd878f10b218320e8c13f004a27aa09fc1d1004a07b409f894084ef0d3479b41ed8c3616340128449088e078c2f781ed199a08f6316865683db00944cf802500f24f3445d413f8c5a04fc55841e1804a07a44e3413f84ee215a03ec5f10ca900963c2813f03da236c1478025088a07841018205120224bc8a7807d131a1cd439d8cf483c304fc0f088df125d0786147823d027e270c01289b50b8607820f6c13f047a270c1548901051e00944da85c303d90aa6155828f047a04fc4e18025136a170c2218449088a0aa4497842f1fb6068c30d8583106e2104974859e8557189c147813f02ee05f4908898c85530a3c11e813f03a2270a147c13f0f6a270213dc449088a0a3a13bc83903cb110c22481e4847b1ed413b85e70b7e04fc0128443089226d44e088db04f6186c39785811076223411e88ab0a7207b44dd89011da21abc4b1423d827e09dc4e0861b0b7e1124221872f0b0220ec446883f0f8e09ec2f388db047a26ec8878963219a24040bd84012762086211ec13f04ee270430d85bf0892110c397858110762234154823d12010aa63d883ed214909ee3bb813f04ee179c46d89c10b7e04fc01289b50886112430d872f0b0220f441f88250f8e09ec90388ab224a240213bc77d21a604fc01289b50c4e24044e085d90479092e2248445049504fe88f813f04ee277c2ec81e8854b40f44714277804a04fc4e68487004a16fc13b42a389be15143128fc322de47640078f3f1f9e11aa14ec1ab244211042cd42998c36269a14bc0fd05b104fe09f877721f10a563bb876f0aa247d43268f9b0d7e42ca0f1c443089242c439a8f7e827f1ddc0f184e9004a04fa147c179210909ee2218445011212b213bc1e913a508fe3bb876f045b348c79941e38bce09dc2df81e8827f110c2228e211c2601ae2338465001a1492012c06b0aca04fc0f1822d127607a42e285db127a091c012422da79a01ae2a5806a83e71ccc322406b83e616fc116813f03d201ac485422d8bd6237c11f41fd8eee1dca0f9c13f03e607f41168fdf04f310bc8c088c11216176c0f4422d83c63f7c47641fd827e07f40f981e3048e082c2179181045a09de1e488e2845b356439793952652224c99188d5119a203c78b83b30459091e49d93952652249446383b3264a24aa0f9c13f03c609e413b813f048e279c0f4932903e63bb41d989ac848f04fc0fe820b1f3a091c9138b730f7e1f1c40488931e2e0ecc6ac8f0d135625b44c08eff132d091e12389de804b23b401288c684ef04fc7ef827684f324f4123893a84ef244448582478b8a07a2114c47724f507f645a81e3113a07f409f81e90bb6171444b88b70c9e06f4301931483fb04fc2df81e9116904fe114824703fa09dc09f88b5047a17142ed88b72412225a13bc247279208a2125c1791086166a124c9e3221e25c2123c13f03c6188c0fe889d0886112449d872f214208f444685bf0bb620ec4638589015e05dc10042459efe1daa09fc1e3045207f42218447027e22744768627219a3c94793891f01a624e430f8239a21a1b84447882b0a0104fe11481fd027e10848f68898845307f42218449115615944e0822912023f7c86685bf12c6186c1ff872f1efe4292114c1fd1156078c49789c10c3a))) (q (q (ReplayFast.packedGroup 6 0x4b9218ec62f0f2a2da215ec19103f50aae18e823d057a1ddc3b9842907662b72015c41505550016002802a80170014005431d87920af218dc41508262e4215ec2bd0f0a2b9a18cc1511d850c5e165880486273b2c61942bd857a1ed411e41cb88a6072a171c42903f90af615e823c858f1cbc64942bd8eee1dcc21483b918e908f61638785047a0b8c573842f05790b8e1e482e286230cbc1ea4307859e0cbc215820b010a49441f58f1f0e4e0e5c3a742f5882230ba171c23d0f0a10bc1b683c318b10b861ff82ac85bf139c96e42d9885e18544048edf06da0952164c4131e690b1e57c8179194e17bc2ed872f00f20ac639d8e36854b20d4290423d82f21e1411e8af9192e01e41de8c6c847b1e1411e82a5056210b401e82bd86da0aee1df8ad2856b18bc04142b182f21e1411e82a515ce0ac4605862f085a0ad429d8c8f06da3b4462c90ad16a10ad619782cf21da043c31786150c7e215476c8231079a0aba158c3ff055f18bc156c1d119250a9621682a517650aae2088ba8854b0db414ec3bf173d092e087916e847b0a940bc829d047a0fd4022862f049508f630a823d18710a965d983c9153106b636f8179170608ac90f84df161618a42a381ac853b2b9c563827b87ea011213cc023131d09de2eb8c4484ab3c8459f424b83a23112124c2d71225091e2f08750847b044420d85e1233508e60e88af483f33c8461141efa47e44ac0638100809702e4025417982f228940f788df14f107be3c28a6502f22894217836d077e294a0e8d0a51e522f320bcc1d114ca05e43178a790eee1dcc21483b314b507460bc862f03de29e20bcc1d114f207e40bc913b14c907be3bd81ee83f3284420091551492106c3c28a6525824554524841b0eee08c40878551202a3f120f6c10f03f107460f68a6503a20efc0018a5283db1de40e8c1d103d907e611881e59db207a20e8c61503a207e453281e51da229c41fa841b040a3c5c052809300823ee440484eb0fd615dc53a41f983ca108c1a18f3683a307b4508840103de29940e88f1683df0794202930283db3f0c52441e5947e1e1453283f1082a07942fa862f14f21ddc8aa8773149210a41658f1714b6269c40389910dc2043c8b78a7083cb07b453c878514ca28fc8aa8a491e2e079440493dd14e107b63c28a65082a02943978a7483d32154443860d0ebe005a0f2c4151e2e201c76c81e1a3e245ba0e8c82114e905e61df8a53229e0f2450040258e5e1d5a004c13d27810016004802503ca0012004c025000a05e42178008800b05e42178785004a1dd4002862d03a2270c3a689a506da0eb44c641d182f210bc01283bf03d20db44cb4005800a009430b82030892111c32b417982f200940f6800502f21e1449781d1048e24f20e8c005004a185c1018449088e08f20bcc005004a185c0e880250c5e001430b82030892111c20086010ff605e43e3889110ae3bbc21f81e10f0a27020f0c005004a185c31781ee80134604004413f8246259a053c4290e8e1dd201fc41325c1009601289eb000a100401284430e5e00fc474931321a24caa01fc72f000a10043118025088611247af9395214a05dc4cf888d00f220ec45d85810b7e17642bd89d8800b009400280a7000a009401f89eb0b8a04fc4f7418f88ee137c2a1852a814f1e144e3409d814e4e1404e801a830302dc11a4005800a00fc2ea890a800b00fc00280098bc2063a002c239007e09240c8840b000a0784274800920fe0e0c1f0836c801300fc221875f1c1d001601f8239049244ac069819106c6078427481dd0886002400286590e5607e46618da303021e243ed824b002e443c4e0896d04aa108c6e482f51da9092e30a84430892111c443888f0ffe20ac31a84fc84931cec30a8449088e265c0f28f210e621a244488cd7127618bc3fd42398baa00fa0fcc04d1f3107860f2868903c218bc0f6c5d51275078634481dd0c2a112422385d513be0a944cb893b03c23c820f2c5cb0baa279a0f1cca31fd5078610290de837f06440a4912b027a070404b81f8831f175447140e3917a18f201fc18f007e038a09fc02507660efc1e489af133e4c9447440e3804a04fc4f7861503c2270c21181bf127a49bc4f381e50e5e078c41d899b111a038c2bf824883c307a44f3413f83c206fc09f41cf88461de413b413f83c2073c09f8785125d04fe0f682ab027e1de44e0413f888a04fa0f6c44503da04fe09f8fda83db1de4001898c839f07a41df83b3079226ac3a68429039e41b44928eed11a9073e0e781c3118d07462248447040a18bc32b418f804a245c0c788ed037f18bc158418f807e24440c782791201063e01f8911088a3f6c3bc813fa3ca16ac2d98eac807f00942248445007e245c316813f031e24040e888ed08423f6c0d1859b037e210c1e78edf0ece1cc421d88f683a300fc0c789010846081409f8025122e18b42248447037e068c0d588fb04f61ffc3a0888720da3c8447b41bf807e04fc01289170c5a092a0c7c03f004a245c31681bf053a23ec09f8429082a112422280cd0c7a068c42a8841115a1d040c741bf807e23b401f813f004a245c217862d0892111431e8855108222b42cd874103460e4447d818fa0da0efc47b413f807e009448b8611121500fe09f82af007e06fc0c7878503c218b40f688ab03a222740868003077e) (ReplayFast.packedGroup 6 0x4be4768841f04ba1d143a481390172013c7a180191c75013e0b5842f016e0354086836d009e1cec180870b0d4d097691b876f1e860066001801882d305a43a9825c851715347cd425d82d21814010861505ea068c206828b0b6614cc7cd810f0a6a097432088571dbe0bfc05b821e851718cc2f981690c06008430a82f5034602143ba85b5081e10bc21480cd267a3ce471a8a191b1e0c346f14169881a088a070c62f23c5035606a80e080c305a41b34021881a0dac2df80210d1200e403092f9047e177443d423f8a9a11dc11f4061881a0e2c010c02106d62ae497c816880430dac55c840d016a3bf401c85dd0c5e105497c836d00061dbc65a8e5107c20f8c1c28745051602e409c8def0cfe098c5f792171bb61c4472280d3004214d4030844c86eb175461b436b881a0dac1ba80391da218541c692f907160e44317863d06df215c76f836f25050e461c886410a760e4e1df8b9a8723215c4308edf101e3c5c1c1438d8c2a103497c838b071a0e3c320863d0a7618bc5d7438f90aa215c76c8edf16d20e221c6cc27075a30721c5c00306da06443b783e105ad0e267908b9686eb0dac206861500720e2497c82a702d305a41ba42a7a5f218cc2c6800306da38ec1538385081e3f3429a876504fd0e26768861525f20d9c97c86330b1a000c1b682a7070a103c29d827f2336044461a42a79c7638bc2f984cd0986133c25b84831c8a384c68a8e210d060a9c3558fd508e50e1619f876f196a1d1405c81390d9e1c4a1c1cd59171d0de612b833f1da50dae217868906d602d40b487750e9a0dd61e483bf15950dc6790872f18c50dbe790872f076631321b5c689085e02d43ba874d06cf05a456b83c318910d76398872f18ad0d4e3978ae486530ee45eb431b875e27e216cc2d901790c4e50e83a914350c2e53190b114990bfe5118d59143d0bd62ea85e113fd05f637886e9005103ae3978584803b45ac3cf801d1d1d02de07580b682df05f40b740fb8ba6190205bc0fb016d02ae29e80aa81a3181406842df8df616f216cc0fb04b20c0212ac1c104a90abe0e88ad0855717545d842a38e6a2ef2139c5370fb900e619782cf085a021497c87450e9249e405c8039027109560db801a847f3ec40e0927a81ab03540e680b70f660b7a114c54d0451067620d811100b9006600c800d033908ae09492a915f1085e00c848083f304a415c41e387e625f20d6ce2f0e0e380a0a1c5d5182904c67b9869081b31ddc2a88fc50e3240547cd86d102a101961cb872726bd00be1fc82168047008c3da802322aa008c155806501b2237c18d877702f204c42f582a3005d04c618d8179090e00be31192e1005d0366032802300da07f4214806f87662d1a032c023223e01945a8840102f20aac0118c390eee323c65680d90f7a15440fe88df0ede10a45d98c75022226441898539191217ac8fb8c93047e4c648f7872f1afa0c2c6b9406580da008a017d1ab0e5e3282015c7310e5e31a2011c179055e01940f182af02f200bc098802b035a18541fa843310123b7c0118fc300060952011c3f5086620243df86150f8a30cc0118b8280570b3c1978cc11bfa050c20a802b00de0a720a1c2dd02f218541fa830900820294219868710120d241948feb247621b2098c1e3055e05e40178209028604c40d6c4150359078e11d802e835b3f0c001829c8263010436f80851f86000c97781ad0a7e18a48b784df0a8e1d2c060910b026214ac22f8480835b0fd4115882f058d050e21682cf065e103478f814300560e5c0424143859e0cbc876810f085a3c7c40f840d07ea05e402084330dbe202c3eb82ff0f56034c07d8143209a486a04ec6cf066a02748c9402f82f20abc017806580f201161df8c6c805f0abc155817900ca06b41fa831b086620243df8041014a1a1c0fc804505ba0db400184291c06394419f86d7005e37bc35982730dea2dcc0f141f987ea0c6c21988071db2203441680a51da20d9c417853b06a62f0c3208191000615f46d7406582f2019477682f506ba02d414b81f9244e0b1a0fccc0107522fe2032c3f5085e3f6c77682f5008210cc36f88090f7e07e416c80b516e630cc06982c700ca151c99784610a350bd620982f486d310bc0fcc065081a4f0a0d6c17907ea0c6c21988071db220243df8041035a20bc31781e106cd01161fa831b0866202476f861503f2011414e4367977e2da4620435d87ea10cc1ae88091dbe18543e28d5918290d761fa82d908650d4e5cf873517850b1e1df8c64855f0b1c9c582ae86230ce42038ff8855f0b1c0bc8c970622302c1ff82af06a6491c647431182f20b1c64b8353191e0c445a88401248e0abe1578bb286a714ec1a98c0b068618bc11d8bb286a714ec30a8f41176618bc31f88571dbe3c8462c8349885a0db21a1c615177218fa163c785058d0c863df85b0858f05e464b8c39058e2ecc3178b691db221545e68c92858f0c8415581790686302c14b8b51058e4c8a1a1ced116a2325c217836d18b24e5464943319fc645f2139cb33168e09cc58b432185561e14190432b87fe0742194c7bf1dbe32b412a432182f2325c61c8c8f0c2a14ec190831d17650c860bc8c9718720c845a88cad0f8e224c7868c5912460432190d143181614ec30a87210c82215c42d8edf0f563c8462c912b247e034c07581430202)) (q (ReplayFast.packedGroup 6 0x18543a88c7083bf185c317841503ce18f40ef80cc8137026c0b0402980524e349c5839687470fc441743a18a760d0a0f5c4251f19079e0f587bd03ce2d520f5c1eb1d8d0e669c48b1c872f10b41b6806086d7074453740298f0a00a2132c0db04c9033e2f080ce8643153c296428b88020a2a153c09902c10a2e1fd8b008147028c0ae40cf8baa2b12014c0cf0792033c0148321152a18bc1fa81d115e1077e0ef892680130044004402989d200a209ac6ed026906be20490f2835b17045bc4195886206ba0c1c019004502362128cb2810f104c20a8b8c805300a41e480ce805300a429b80cf0642021c549862f07ea07445754087805214d4067853b0c260c840ca847725f2060c0438ec3021e0e8441885bf1fde050436684d909a605340464195803227cc02089f4810718541fa8082819f033c1908195175e2b8c64285df0c2a1d4497c8c70832b0c8401480cf0c2a14dc5d6853715c217843a892f918dd033e19081ad08ee00a429a92f906d60a2c0c18087019e2ae40878615005214d41cb8baf0a76287c0ca82a686d70c8430a80290a6a2b04548841b0306043c55c919a835b06b430a8029064214d497c8183021e2ae41b583978ea20e648cd436b96064ca45d84321a5f20e5c08641ad80522b8c540853b13f62b0429a88af0f960c84548862f0836061e0c38230805306b4014836b079218bc23d863f10ae3b7c56183f506861d9c556872b077e0ecc1e38abd157e485454e436b8c2a06b4014862f06d618fa014c1ad00520f241d14041882601021d1d2f907430ecc5474293901e0b220d6c0290c2a06b45608b8b0c5e18fc42a8ed91e764be461341ad8c2a00a4149801927da18bc18e81ad14c10a4e97c861507460e8408782930aaa0d1474090d50b9d0a4e31786150c7e215476c83ab10ae3b7c1498f3b076b44345fe43ab95c63cec63843a380522a441dc8ba2869f153c0c14321885e048c2aa89a10ee90a4e5718343156500a69e692f900510106370804084a710241904251955a182c53e41ad868628ea0d0d145166d06568b3813a8063102c0ca821e80530e5c00c876f196a1d1403083631c5e15347288e03035a0d3c38681a11c9a0a4c72280290dae1aa4340825f0dea376c43a8f4d04a2094c6b8803121fe4c3468a40d19dc60f8c0688ad887430384a0587ac8733106c6134397800601821c7c3fb1f8105be643816f18a5012e167804a86cf0d9c51143219dbe0c821c6c40103a100662bf80188643431c190436794364dcc502435f9eb61992143c2552779012e142890d06be0a1c025431b8d264dea0bac3e702ea1eca189c4051ff107263358f4480a7072402942f5a7020c0a0ecc1d919fa07ac68542638f963b643df8edf10aa20620cec257252e3c2206ad0e11ecd00e6255849f1a71006601c80d514c6175400c8a0d0626287c3178ab122a2215a06ac38f1f860e3c06a819d0626137c2a386ef070a47641c6419d8072185418982630a76323461a819d175d098e00c8313071e00e4717854d23ba190442a8ed904c62da4597830d186d098e581830d176101ce1938f2b240d00e603980d50072000c098c76f00cf169c0b4403981aa01cc1c780390bd20d9c709836305ba16343b785a70e8a1d242d58e511c4204e46e086b104c6019c23a81311bb500e61c7803925f20e1418d4073871e38ec17a803914d61a24039431b8cc20c6c2b942f580720bd471d838f800603521b9c40924450d9e23286a106e500e606a840900720c4c1b3827907e60354204838f004e2e3c1d983c717122d8c1ab8257206e0dec39581771d8e1f043df883b10ae444c1c8c5fd17990e3e18983670c2e09e406a88090f7e3b7c5b9851301a60e0c209836f0dde4bd41c6c0030a8e05a428d8fe90e210dbe1108bbc86cf00641b3836f01a90e2e2ea8b0916d22cc21b7c4090072000c1c2836b078e2c421b5d2d110c10d9e30a836b031e0d9a1b5c01906260dac29d8b070f9a2d621b5c63f0c8218bc34c436780320d9c3088b570a7a04bc3204367803204bc320863d0a7a18bc5828313816a0352186d0a10baa205a182c74d0745096e2ee8bb683a7185c3088b4e82d3137c2a3852a829f0cbc79e4135867e1b3c38a40d581aa063c09a80d50032151c37784df25f245bc295847d08fe3d840e991d9001e4eec28d819f20ee05a418083d9067e053c3ba85b303ee01820e9c995010a10b4197814124f21b3c80b413581aa063c99980d5a5f20c3409a80d50b7e01cc535413580320c3497c825b00e617a403040738a9a021c273860908ee3b0c2988fc724f61d143a4814100e602e436681d30269096e97c873b0c2a096c182835d23ba02ac3208857071e3b7c7778b2e860b185443d85dd0a7a0dbc320425ba5f20b3c042842d065e1d143a49279027202e412d86cf06090c3697c868900c10c2e29d831c860b0c0484186a6854f2e5c5d8816f152109761df8a0a847f08349524169a0ee43841824019a5f20062010c2cf12b5006600c86890042103401c823f0716035630a80d50c5e05a431e423f8b7e08fc53541698c2a215c76f830b1f124a0a06ac313143d013e368833f0e29006601082f50c2a4be400c82a700c100667ed8169003216ac97c825c803305a40b5801908ee4be42a6804f0a6202de0398f42809f10bc06a819500c100660b4802105ea) (q (ReplayFast.packedGroup 6 0x34f21f6cd4b0192124c6a043eb8d6a35221f2c34b07830f941e0818518b50f965ef83bf17a90a26144839c86ef07741bb42d98aaa0b621ebc1fb03ee02bc2f643d584aa16f21e9c6d10e290f3e38f8138877302bc8d3439b868243da002c0050f410a060fb80ad05010e2619d889a823304648c443858aaa1c621bcc10f06e10d1e1a390f686ef17441154373824a259a0c2c3bf03090b461bc825706e64564168820685b3047c0ae42c785b2028416343718dca1104362412d815e04b21aac117015a0d4e10381f6866f0ccc84a4321823e006a18bc10f02b10c5609282ef8a9e113a16cd1ed18260f8c0d981b90202024487442d3824a153c8b2423d824a08f2163cc13024606cc0dc809102b1078e31081e282ab052c0aa9014854f0b4c36e42519076191c64a4243812e006a120c3571f4d026e2a7809a847b02b41998158840f062c0c9801a83e30b4487441d58bd20c820e2cc0d01be2d4a0cec56d0b8a07ca0c2c3c717a9059612082430f7500b62a5802c81d715b4075410d8ada07c206cc76f202a3e6c38c811f10c502f6370910d244a223a016c3150059026608f82a6807f1e1401f408d82a214ba01fc08d22aa00fa045c10d13960de201fc03f15862b8c0e28f16807f023404c803f0eee022c19f80d8811707f42148ad7076e2a8a01fc08d013206140ce803f03aa067401f861f0826088446f8a96807f059420a861f040e1ddc110808b007e2a1a045c6270aa20fd430f84150442480c318864d004617945538aeb017a14e40458d4c840f105411089fe83ab237c545419d8eee0cfc7014185811a02641a282ee82cf059c1aa87890309043612b8f09033a1ca410340d9870a036204cc08d22aa0262060d1c701021c6a04cc08d018202645718ab5158627f408688df152904361f882cb0eee04440868807059104364c8877308522b6a04cc09915822ab491389f481331ddc04c8ab313f60ffc16583170fda04340fe8a91085204444c88ad6838b075440440c1811a237c0608ae3010e00ec0e240c18076094404c8ab315021b8406f83532531026630f82b70826088455b408d8f0a2ba4579808d140601e411e408d8132023457483bf080e2b52046c09906762ba455d860b19822a241d98adf084a0efc56a8aab081602341ab827d1fc2030412f86cf057d08f61df8ad481332b241638abb018a2ba41df8ad501322a2457483450826155405d823c81330264555423d87e637ec6fa843309ee20243df823c858f2ba456482b78826187c5f1423d8c42144a0f3ce991d5e12846a5416595820f1c54e407f80fe255a005c1650015071654286230389075676f83f5214a2bc2010c209081a00820e2c22115e106a602b81c506e218cc01481d5047a1e142e6862d0c1a215476c80b50b9a079c0d48ec507622e920eac3b900ae07140ea83c918e107569e486150052015c0e282b703aa0ee40d48615174a0eac61583370ef2370a15bcc7f0bc21d4416c41a98352069c5d241e783ce2eba0e2c2c7016a0dc2018cfdb0552222c0e2813d00620ada1b8c0290c6617bc02b85e10c2a1cec71b802b0342215c76f8370858f0cf402b80290f0a0b1c30a81a110aa3b641bb828f0c0e3152163c2c7191d0dde1478b9a863710643a1850485b34f245df42b98f7a210478042b1980a46545a54213849e356a0d0c62d1755015e1e4805682f302ec05387750e2a1d2c18d8138829f0cec0a7416f8de648c2041c62d0105053e042812100860e6c11b40898006380a02bc089029e015c09b80290f0a008c2f0853b0c82215c76f862d016a45141e940898f0a015c0a780290a7605e405a8061016a04dc0c185cd0c6602ec1ae85ef0e763ac44a9854d02de02246a882d9248505e605a8613026e060c2e6853b0c5a18ec42b8edf0f7e32b40d0414f829e015c3c28613026e05e42e6853b0c5a18ec42b8edf042610a41b6828f07a5053e02b8785005204dc0a7817883af14ec2778bb0829f18cc30985cd0a7618b431d88571dbe215476c814f0572000c1c4414f987e4314207810f06da053c1e741798052008a02bc05700521e140bc87850562015c01481d70b9a184c316863d10ae3b7c19e82138c26084a0fcc63303f105e60bc86130c5a173431e88571dbe4f342d74179a79a05e2109c3b5221a1d445bd41d79766302c3178bc880af184c01483e5056215fc10980570046295c31685cd0c7a215442081a90e863c045314057881200a407a83771fb6222c0eb8057043d0dde01483770c260fb4203862d07d60f5c31e81a910aa210433b421387ca0ac42bf861300520f540118a0d0c5a17345b7885510ae1efc41c821287ab02d401490ef07a9101e196842d245e0b3c20490ed103e04646608091234a29a21eac613068a0fb431685cd07aa18f41fcc25310ad0fb63098c75048e2eca1f5cc2707562e8a1f2c33d0561084e1098a6287af2ec41d58c3687ab2cbc1d58b02867b10a41b642b180521e1419e85cd0c660d742f782b0879f18b42e6863d10ae3b7c1c483ab051e307219ec17918b20cf49e68bb2867b178430980e38c5e038a109c2030ada084c0bd83ce85073b7c1ae8eee83d70b540f5410b86ae095c1bd9163206d026607a833d04ae3c2410382d10216026414190e687a7377c5f843cf89e2160a04dc11f01350eae20d8c3e872f104420a8ba483cf) (ReplayFast.packedGroup 6 0xab4014814904c60ace309830b07ea3ee415b90748563040c0df80670c5e0fd401e920306d6106c15981e50462043c1a782b08567106c31782f2856317542ee8c9885531004317919b019a18f4795800a837f019c01e8103037e1854317802905520a0c15885d5169e182c60442b18c5e0c2c116841b2336033431e810f0346215c0ea87bf1dbe0ac4886853716420c3460442a9991a0e345a642838552060a0dfc615005206fc1858283055b47f40c14283832218bc0a4822d225604f404b81c103ed08b651d832b14c506fe30a862f191a17540e8864307fe29848fe8c068207013c01e8067037e0a0c30a822d02060aa61a2855500061dbc65a87170e8a02e2081c1030552010457e825b17010aa6209836e850700a40a4822d04c73bdc895813d0aaa047c23f9010845b185420980191e2e20244068edf105a0bfc1b780410a7609dc32041bf809e019c5d78029007a08b40df8b03175e2ec4155825ba142223441d872f0802184c18681d10e7e42a20dfc1bf23fa44ac2f48bb116f6034c5d6853708aa13fa116c01927ca287a067c40104c5019e033803d045a033c033803d0836324c39086110496466a06ac2cb22450146314805101ee0352067c067007a033c116c41b0c5e07e60f6916e83cb18bc0f240cf807a019c20d916f031e043c30a91dd2335019e01e804f00cd00de2b080f9068a00dc161406780ce2ecc2098bc30c220882033c1f908261854116806702920aa414182770592201c8d58ed9055a5024067812f127e15f412d42ad9d9e0e2a154c54703060b0c067c5e9019d0a0e001842684ef17545c0422da07a019e77e80668263000c3b78131045a3aea0fcc1f91606100430a8bb105561cbc18690a103a214d444688910bfa20ec3c9858100061dbc65a8c3308a61d1404a937083f340f454885e100cd033e2a480ce83d303e418041df96a21004156415983522b9a067c477015e32ac26a811f0236033a081c5d517022c240828bbc81eb152489f40d185c2302a02ec0f9077100f6027805f170e18bc01e8b2d0802110a01ec05f0c2a013c5c380d103be040c01e84050736306c20c834101ea01640ac8c21021e01720efc05f009e2e1c31781f91839040e02f81df17d5034602f8a4303d22fac0c18103165a185c38e88571dbe0342081c05f1da230840818c1e83f30fd422141e980be077e0278b870c5e0ffc2214037815e00da072c3570816064489580e50501033e230801a816b1de4159405f8f0a013c01e805f0c5e02d41fa81d103be172c6229325019d077e1fa862f082a07a476c8ec50462074430a8205007a077431e885707661efc76f89d70016005c39582a9081606448718c2c816b0dd4027803d00be18bc30a863d10ae3b7c21b8191050630dc8fe9201030629140818c3480bf2e2c1fa8b8f03a218b45c883b30169002e02f800b0429072e19f82d0819f0ecc61640b5a64a2e2201ec785016a2af40278b87007a307205ac785009e07e405a80cf005206a45638a8b158609dc309887c819f02d41aa80cf03be033c57f9329171d033e205822702ee033c01e8b8f070618541fa872f111a074441d9102816b2e2c56080b50bc21bfc42b88391dbe072c21bcb2f214230da0e5c5610816089c0bb8c3705061cbc37781cb20b1077e31781df07ea0aa21aaca8b158a18bc1fa81d085072e2c317835483f3013c1418019000607e2141c0cf0505109e0988e3a85070a0c033c0030ede07e40338e3a876b185443e4355986e20cc0e84283816a06a454589f5155a0e8c56142778b1a09da068d0a1184102d656080571869013e3c2804f01a202d460e404fa79a0d542bf80b506aa013c1b4818301a22cdc30b871d0506215a1aac355016a03443c28a4c86ab02d41aa80d10f0a2fc459b835d26450d5602780b501a21e145f89143052e3152027c0b501a20ed43c28355016a03440d483cb17a63f6c3778547009e4cba1aac0b506aa109c4fb843b1415109e05a80d1076a0d5406880b50f0a2fc459b85e122f618b462c918500c10ed63c28acc86ab02d406887851f8210dc011862d037b074462b41b9911610bc91e8ec9246d048e1da8c70820714ec27740d1a79a06f2004c12323da304c1ec81b3037204f400480d102050b0e07c86ef23ce0b0a154c1d1166109de15485cd04ed0aa656285c1158d06ee2138357230606ec83382a906a9078e1f9861703c6269c27b85f88843158417641bd837a02d42108beb03060fd4316844383a23082210c1bd016a290c9138c1f07922af421093230e5e30820dec0b5037a110a222c1d114a1110e2098f89014910ee9948a50837b10ec05a84311f82009c403880d108220b40de842f0d123f6c3ba802303461d0431685cb0b3a1c720dec0b5037a10c47e08027101a20b42258023086f00a40c7862910e106f605a844308623f04013880d105a06f4320853d0a76111459c8b3b0c2a063c21b44458c8214ec29e86171d9e47e45f98bf50453063c01141bd8b7e172c2ee8023037a08a459c890f17e5110e05a83c914fe243c55744418b96008a21fc5cb126910ee0c18413086b18543168434886f1c74011443587ea108e2e5850288430a5c59642e787f63b7c173415b8a9243a4190815a87d700e41f5407580ea14c2203c011001a076a1f2c34d07c900e6203803903cd101e24c84a5094e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae58e88b916490636583818d0a7635c46af870f1ac5065e0c3805f04b9044e004805f143604c45114005822600120c3c197030e06ac5a78c0903aa182c64641d58b96324c0ea8cab190d075624191dc835717540c3c197033e18bc0e9805f0c7a215c3df81ab169e30244b381868357065c0cf862f03a618f442b8edf0f7e017c8b781ab0d3e2d320cfc00900be067a0d5c1870429066659081ab166d065e0cc8197041e0efc02f81d517ed083e1df819700be45bc0ea860b18c507562ea8cf6832f18540ea823900be065c58e41d5877e45bc20a862f00be2cf40ea81a3045e3b6410741d580be2cf459d862f041a09cc0d68b3903aa2cfa107c8551799083620a8be0833300248b78199041e08320ccc0090d3245bc0048b071612017c0cc8641035a14dc585834f160908569b98bf0830f46540c38c8d02fe3152107c1311702182c5de419990ae3b7c0cc420d80be07ce5bb8b9b0c162c020d5c7251625067e5818b9702622ec20cbc3ef1f71048e0cf820d200d03460cb863e819b491c027400981a21a24776829702460024011862d019a06ac3c29145112220b430a84410c7214ec52c83a914c506ae1d68c7c82473f6c0d1842f0d12002401187750e82465c3c788590359002600480d180be4f34068823b009e048c0d581f324122d3c604937522f907ce9e6823b0286013a0d5ca5114c648240a1c28f00450346068823b009e04c69b987bf10ae17541c881f281a30344904805f02462cdc97c83ad1685048e11d83bf009d034611d804f279a008c26081ac819b08ec02740bf908a1b92045ced90fea0d443dd405f86c60d2402b862d0b1a013c02f808b064a185431e8861101e4c8478b820e81170d8c1a480570c2a172c045814306c60d2402f841b017e015c31681c7233618f4066810f10ae21840d58edf101e048c31680d08247064433680e502460b2413140d182620b2434f916f01a104c65938d591641022e1b1834900ae163430a844106c6071c1a4805f00ae050c0988357017e18b4321808b045a430c39588d282870d8c1a480570b96050c1b181c70c2a0d2402f841b017e015c316858d0c66466c31e80cd021e215c0d181ab10720f5c0bb8191042a18cc1b180570b1a100c48984e1068e40cc678809703fe17b42a78530842b03ac5a2414386c618541a4805702861634220414386c6071c1a4805f083602fc02b862d0b1a18cc8cd8643019a043c04581a303223bdc81e884f057a43fc13285ed016612fc4019010826318b40988611028604a452c893718e5050e0948bfe8263106c31680cd0c7a190c13f81ab10c20a4c52b40bf86c60d2402b862d0b1a013c02f8143064a47e442b88611dbe203c10a82c9041e0d8c1a480570b1a013c0a1832523f2215c3df86171dbe085428b81770262071c319840307ae02fc1ab841d0d1a0d1c16b8f5b25660e7a05fc63306c6071c1a480570b1a04c40278143064a47e442b87bf0c2e3b7c10a851702ee0f5c2038779017d08568508b8082870d8c1a480570b96050c1b1834900be106c098861700ae16340e3863323f2033442b81a30f7e145c0bb83d682870d8c1a4805f0836185c10880570b1a050c11a80cd10ae06ac76f833d042904c610883630692015c316858d009e0924192813107fa45ec0e88a2282630d8c1a480570b1a013c19281308493185c1b1834900ae18b42c6805f08360a7c1ab82ad056211048fc80cd10ae21840d187bf101e145c1648177045a100c12442b186624b8a156c617042216340a182350c86215c8a88a3c853f106c30b858d053e11048fc80cd10ae06ac76f90a114b10aa62e58242853f185c141c5cb0c8509fe20d858d0286190c06681ab147107962058357270a0794739927d0035099610081f70b7e0baa131cd5917fd050e2e5814284b7081c9a542438c5e18f442b8205080207444eb82a882632e0457e840103a20c34397825b0c5a14d45bf81310045077e0ef8279047317545934235a3f206b4593421597fe428458f420f97620cac5bd41eb97624284581418d84ca06345bf41e5841e07aa0f1c5d51919077e2ea8c08839b39c4699829f1d19071e1b18349010506062a4921900a1057e2488eaa81d304842158235039a071c0c080e902bd06fe1ca905a830f0ff430b821481470ccc051415f85aa138a041c785010504a691081ab1db22154857871d0bee18dc18d4083809e015c041815f030e163409483b4830f2a5c0d6926110ad057e01e8083009e2a4402b841b0c2a172c06681ab067a2b5a041c057007a013c0af84130105057e09781a902aa2ec431680731da22c0a0aacb7b07fe18b40e88bb0825f18541d540578f0a015a082c16102be025c074408b8116283a068cb2506562d6204ac14904c5002e005822e81170cac504406f89be151c0b491d908fa02548f040678142090a024c04903fd015e081802300ce00f4027810501a2015c045812f06da10a4037862f0826078a097cef72256000c0aa8e028117008c0208b83068a47f4585836d07c610a4045827e80af015c54c862f07ea08e2068c103020a013c5d98067025e18bc0ef802323fa0342097c05715cd04160818067009e2efc647862f07ea07446504103820606fc01e806705620ab414182b30c260fd47dc8555083618bc08281e5030d04162ee85d5025e041460842ad8052) (ReplayFast.packedGroup 6 0xf2065c42900020d140018617005e034c2aa81788187000c30b85dd03ba10541df8242800f032c00385370725001e1f985dd0c82215c76f8007214a2e72044c001068a000c052888b1fb6047408b81b30202024405081630a6a001c320400380020d14001803780b24faa001c001068a00dc2b380af02c618542bf80f101ce03fc084813d058e0bbc087800316062cbc5a8841b08b9000e08793c700022c2c1478b012576000c0618afb0e2e0bec69a403780020d142bf93cd006e056c0ac8b4b077e022459c415b960e118c1da8b4c82b300042aa83450a6e37d20aac207035d023e05683451232222c7ed842f1dda047408b81b302023ad4048825922ba023c160413d8aaa0d14167812522ae0bb42129134822702ac19041098ae20a1a07fc3b901360242028c54900a103f6014815881d7186c07540d5882e035207dc561058500e62df803881cb47f407240f5823e03d2071c9310375035e30a803e81a300f461240cf83ba071a041c3630105015e1b180568157039c0f840a983ba06a2009cffd002501961f38064814b246402740938a7645dc65640018f0a0002043c3390b2901de20381f6809302b48ae82ed00920802037c41b0485002631e80079e32215a000c00100be001c5f88c0900122dec31783fb03a1001e03b800100de002400382ab0c5e078c2ea83a114c501de00385bf0002002402f872123ba0aac03b80af0c5e1cec1ae8e550dc20d0c72485350dfa4e62020c615175e038c62a40078002002402f861500ee1cec1ae8e37000e17a4020862f178d01060208bac800f000403b86150012001c5e34077800201bc004805f175e3154646862f07ee0742020d10d111e20ac448882d0dc2029429b8ddf0c5e2ec200bc7332755001e316862f176500060038001077e017c1fa862f03a22fda003c1870003017c0438001000e18bc1d183bf07e21112003c001010e002402f83bf012500060438c0300ee04dc04380170b1a00240ee805f015644340208891105a0eec1d480cf0e7603440568001171e2e9c092833680031cbc0548dbd1a2200043cd800681a32d8c9c68b66819f06dc0e181c116ce2e2409e823c81570f1c88686e100822d944478891007a20ac05582d3173102ae41680a5173902a629b80fa814b14dc309845504e617fc27d408780be00240378017010e18bc1f883bf03a2318a043cb9b177a1cd40528087271a0e5a049d2271435005e1f8805f002e18bc04983bf03a231a2049c615002e0fc42e58fb8802f002402f829d00be002403783250c2a18b431e88571dbe443400b82a3173501be05480770c520824004806f012602a42258022812702a403b862904120024049806f9ffe4be42b7853f00dd024e42a88411db2024c05480770c520824011862d01563ffc8b781690ad6043c2378231081e1dd43a087210b3102ae049800902a9024e04980a9001202ac06880cf01a22e040d6802304ee190429e818f16f9034642a8ed901a218bc20a81e081a3215c76f805f16ee42c45c040cf8c5e0efc08440ab812602a406b4093815618bc20a80cf2712201c76c8231021e203441680a900be183405280930b9614f40118cab2169033e05580a900be08343178bcd077e2942055c3f1015201dc31482090012017c7ff85470156008c97c856f259e01ba055c0ab051e2e72055c1ad26a6215a054c077013f1ec41ee866d031203f407b854921d2056c04f805080ef01dc055800900be02a4065862f00be0e3c30b822d06ba433c42b863d2646077a054c077015602a4068862f024a185c087805f071e033c1ae9395186e1d9c20d928481a302ac0cf40cf8c5e315c01e80cf2515032e5cb9395176102ce01e9373186d01de055800900be2cdc5908b030c5e02cc50683a1169a01dc29e8b4b031e050a03bc0a9001202ac0598b030c5e283459083a1169a05a403b854703a6043c02f80e103320c7420c8b2f168648d464f40b3801202ac581862f0152043c0928b2f083608c476c8855179a2d3a055c0cb0156034413c80b301af017c0cb40cb81a218bc054810f01950346055800900be035c06880b30012035c055861700be044c07f40d781ae061e004805f077e2dda06bc0b30156185c004805f01ae044e0c3880881af002405980ab0c2e02a4087805f01ae044c3e3937c8227185c08941878f7e044e8b6836681af0fcc30b8a1b01ae45b479a87a90f860f4420886730fe20b945ca853d05422e6491a8b64816702a4059862f021e10541188ed9100e049407f83bf1db22154317810980be2f345fb40ff85920efc01e40b3815602cc1df86170012017c01e841304422e72068cb7716ea104c0d540b3824a02a2055c0a9021e017c059862f082a08c476c8807015502ce004805f077e2c02055c3bf073102a6004805f030e044c0c6861722de02a45bd8a3b180e2fc4317853b01a102a60048187022606348b7810900be075431781f301ae45e46ab80ab0a7603fc62a80b301522f6c133821283e7182c53041d58c162eba0c6c1130012061c5068b21160618bc8b783a11699044e0c6811322de09e4004805f077e07ca0d5c93f02fe2e02089c18700be044c0cbc3bf146d044e0c3916f022610540c6805f032e182c52741979e1624fc0bf8a6e822706340c38112831b00240c3805f22de04240cb818d03560fc441783bf1675)) (q (ReplayFast.packedGroup 6 0xf6c1ce40198b8a186c2b682cb0e620fec3f7883905ce4ea46258f030b021b7c1b284dd08a6147c172401780023254000840d1da232440038223043e181400085c50c364764858854d111a322c41d8016800f05dc2b685c50dd50016318920280071034095832f084a012c0414001806a000402f81c70812000c00c8005060e013a002c001069200d401e80050826000402f81c7000610d40c140058002001c3c2805f038e000c76881d3006a00f40c1871d10aa215c76c8edf000a2da40f540058002017c3c281c70006001c76884e905ba287c0028a0c800f18540038035007a000402f8785038e000c0c185cb0052190c0eb8bae8053287c0948a56800f0cf4000c0350002013c0428041000e00a4017856100b6053c090833b008608dc7a3805500e603a202acc4f07622b4a014c0350002013c9238615000e010401a8001009e02a40148acf13ee008c913862d155e024c183840d14fd010601a87850002013c00380a31599001e01a80010166013a000c001005e0dcc01a8001007a015400180070792010202ac041000218bc20981f9005d0106000805b000600d43c28b97159a316430a85e1006a1e143a892f91891000601a804100022a341e480548083015402080010f0a018420a862f006a1e1402b8fc10c2a108a02bc4150c5e0b3c19781ed21d901560208001006a1e145cb8acd0c2a015462c938d048e312202ac0a9034e173412581148083000401a8785007a010402a8fc100ae01940138807101a3b644168b69000e18543b181a104522e62032c0350f0a01547e0803d0082104c00089f71436185415a4055806a00f402084130002060c316806500aa185413d828b034a001a032c08913ed015e05480a48083000401a8785172e2b3405d862f1db221541938c56800300d400081830c5a01041978f3d021e030c02b83f503a22e72010c209081a019401040c3808200041978f3d021e060c31680350f0a18545cb85cb23360f340de4055806a0152020c035007a00040c180c3082618b40ee80cb008209ec21f8b008083286c0208a0a819700d401e80010306030c06580559da2104c13d80551735032e0008035007a060c0618f8911a5030e01a8785149a18541418b96817700d43c28a4d16d22e5a059cf410001028e92380a8805300a400c8000806b0f0c01a80b301463b4401740b381660efc3c28a81272a2b92032c42d0106019404240b38006028e051803480c3008c9c68060806b1e14000836300c21e1400080b3006a4be41df8ae681674be40a140a580be00045578acf151a1e344fb40a38032050a044c12f1435020e1978f1e80e703cc051406f871204942d64063867615541c481250a620bbc441405b8c5a016c2e6828f00c6033c30a863d10ae3b7c03781cf00e62e5c61f83cd06ba1d9a039c05b051e018c2e6862d0c2a18f442b8edf10aa3b6406783f50c0e428c5ce406f80de016c14780630b9a18b430a863d10ae3b7c067802f0ac201cc61f83ab079a00f43b3876906761b7c38b877906b901ce3c28b9680df016c14780630b9a18b430a863d10aa3b640678607160201cc5ce4063805e0a3c066405b8f0a00d600181c7005e0a3c566803500c62a3412580578c2a172c418403580060a3c0e38acd0c5a29fc1f982ae805f1e1400180a9038e00bc566828f01f900be00181c7005e00a405483bf15a600d40948aca806b00d400183bf038e02a4017802915a6035c20a85cb2336043c8b48194806b000c0e3802901520aec00180a9038e00d41df8ace806b00bc00181c701520efc01e82b7155e15541a281291596065405d80a7026a0f3a017c003279a02a40e38a8d00520a3c54c40078106013c5464005880218bc101885510ae3b643df80b31df630cc20d803502ca08bc0028230800700040038003065a0c52004c01f02a9000e00380af00060004017803d0012106c02b834105de043c02d4057805e00f4004841b0006185c0ee806f0552015a037c009005e00041a280070a9e18bc0018001011201bc20081bc80df18bc1f983b303a2313202dc62f0c2e08c407087cb0a6a1efc94d81628083185c1544009800215fc017803d00020294001861700822e5c02b871d10ae218476f880f0011010601e8001014a104c0208057059a2e72020c41300b6000a017c041000e00bc20d8001068a001c2a780030c5e02bc30b806f1e19022605d82a70e2a1b34076402f8a9e000400180af0c2e0efc044834102c6034c9ba802e8113000c0988c3680df221c4488ed90f2608c4324802e808300042bf93cd000604c41df8bb0800f000487780010afe0104001800703ba030c03780890b1a040c43d406f8006001c000857f00dd030e31781dd00de0224992838d18b9022601e841b0c2e090c2e5805718bd01be09883bf190d0106000857f00020d1400380030c2e01040528b9900ae0fe438e4041800e01043448275011101061df8bac800f000487780010afe001a004c00106c60294001821103d61144001400780020d14003805700060e9c42b82530001001e00385dd0006185c0ee80410186002401e8c49082e090a004c6170c5e0022020c5dd0112001c001800100de2e5c786889101f620b435c804080df0efc1d98b94800f10a41b685dd01120004001806f01f6001a037c5dd0006185c0ee862f0c7a215c3df80cb00de) (ReplayFast.packedGroup 6 0x1d417880331a05004e05780ad012e02ac0298059000a01b4093840901422a0c1bf934b0aaa019c2f68f5b03f6120436981b50a82045c1d9818e800b02ac032812d000a028403381490ae2070c009847d0e920f52002c0ab00ca01740fb8345006e18ac2aa813d02c2058c08f80f10122081c660857102da06e439d8e5502460b7c89784e50e8a1d247d08141017206c40024065868a02ac12a80a101e24302029c3410625011607083b301b5004e05580670142095405680132282014c1ed83e1087206ea009c0ab00ce028412a805d00b218ac022813d03a2025c056801302da019438b80058e2a00141ec84050105001600283e30872020e1ce81ba80cb1bb404140458156019c2b880a104aa01140fa85b70a4608fa022c1530ae2028404b914102ea0f6c022830280bb02ac02e8065012e0284056806701f2198c338836102ba09548a08141002505761a2815d013e0c4c03640f980ba0d140be8065014202b40ae865f04da0d1407c809f0a92137c0c5806d080a0bf41f18438831711f42954065868a01920bec54902fa03e40e9851a80bb0d1402e415d868a03e42a481630a92402405580f9068a447408f80af00ce0524240866b0a9205740508a83081225ea0aec0ab0326062c033811302b90756311861b0185074e83b81e8832b06541d780a883a3025c056828c838f155438b400180024aaa0e2c001272d06160008184838700041f2403f800200fa0e0c001038906f60008a34837700049b741b980024e8a0dbc0012769031600080c48367000455541af8002499a0d6c00113d106ae0008a9a8353000452e41a58002292a0d1c001159106860008a66833f00045394199800230c20cbc001169106560008c80831f000463d418d800231da0c4c0011939061e0008bc48307000457b41798002320a0b8c0011831056e0008b5e82b3000465241558002325a0a1c001177504c60008b0c825f00045e0412b80022e82094c001176904860008ae8823b000464841178002322a08ac00117f504360008c668213000456a4103800231b2080c00118b503f60008a8881f7000457740f380022902076c001170903ae0008c0c81d300045e840e780022f2a070c00117b1036e0008bde81af000459540cf80022d4a066c00116b5032e0008b40818700045ae40c18002284a05dc00117d102ce0008b18815300045f340a580022f92051c001140502760008b348127000461d408f800229b2044c7771ea1021e126821881071b9c0a0407987d20c8a03ace6f053634c2038c071090101ce19f8409272609845c986cb06b602e2036c001004a2d4c64b800118b63c34128888c80cb03e43814045815a054c9bf4025800201940228065004a01b41df860b223e3192036c3bf167d01960128065279a0efc0008ba1168210549d7860b1db2319c125922c80cb01943bb93ac80570ecc58f4025877e00040128bf918da0d142b48777154a013c39d8c6900560304632875718bd0096000802500ca2fec0368ba11dda023c62883b717a901b620a80550aaa457417680d3021e30cc7f1922c80cb1ddc39d83b31caa1cbc1718c4c804b00045a08b1d068a15a43bb8aa5009e030439d8b3d1676009459c406183860c1202fc0010006008c97c938680730fac01c805f03ce127474e405f8952145202dc00118b61ccc64a4057800230349db8c5a80ab00041e040178002322c1df8c60800f3ce403a8f44800b1bf417a4003800a08ec0008003229e01e4001914f000e001400b81e50481005e1b180170081013e2f58b14800700148aa8002806b18c4102861b0219000e0018005062200a60009386800700040148005010e316c0008029000a08ec5d0863114aa000c5fd9389100e3b64915810f22de489c633400380060012014c02906220012014c3bf00024e7c000873114ce00140038c0d00422f7c12780290e76375a014c001181a09a484c8fbb00524afc64840298dc2036c6bd4021885a0cd413e8171043a0c7c3a582d5013a0fa2003c0050b1a0082002c0290f6a001c0148005229e307446f8b87082a0b34610400580521ed401488df00aa00a48a78007009e00148a78b97189204441b88c56800b00d488f83f5000a2e6c8a18b76806b0fd4313914f081a088c0bb8005173a171401a8d5880ab0b8c014404f8052453c0038a4d009e447c527404f8052453c00383f5009e28dc30f80bd221a034c44687a5107605dc7c48f0314a1013e014914f000e189c2068ed10446293c7c48a5102ee187c3b3804b8b8a00d644080ea80530004003802901a2010c5254029805210bc4458fdb0b1a082401a840b207a44ac0f78fa303721dd41528f5b268100d60008029000e29541b48bfb22860a5c63340298002001c0148035264231aa01ac0010069010e0008078806b00d403c8041800229da01ec001192900d60008c5b00020fd452a8005174100be0008c6a805300a40038019005e1de49e2402f800230345338c5b05961cbc9384029800e005c0008429005200642bf8c5a8053103495c401988260b3200bc017000201e451387a714b9005e0008c510f4e2e82003c00711be000400383631dda1e149c34007877e01b43c28001176a005c64a800114ce1cc461d8c0d05963ecc648862908360444318820506e231dc21480190f961fdc119830f034609c400386290446))) (q (q (ReplayFast.packedGroup 6 0x1e140678025077a03f2045c7850766033a03ac41b0115017e39d805f033636c2034cd4d014e3aa2025ce2501b2381a00bc017018a024469340179a56005c73d402781be009a021c553202a42e2010c021030e10f45d8818705c60ecc5d340219702061c01d8b0905ba01d488f8bbc8033039c021801900421b841a583c70151008602180210386012c071833b00020a6405d404b808610c400940438386008400c8345069a0cec08e80eb00b21b84886888f0fe2037407280128043039c01082cb06120d3400c81c3068a0d2c1ff8043023a063406d86e1221a221c44787f50fe2035406e82e9021e102c0698555202a0892021c2b7032900861a6834b067603a404983af0331006605d834d0042006409080430f8e01a490380ce808702ec1a2834d00b2436200cc34d01760d2c19d8021003203a404983c5034500861a6833b0696008404983c701d1008605d801900420d3402181550386158407a820702363fb2021c34d01760d1402c802102ee012c852402183860d141a6834b0176039c010804301c6038400c812881c30d5c1658059214a221c8b78429021e4dda021c18d078e0382010c0e7068a0d3402c8561069602ec0e1802101b6429444387f501aa043c7f64021a07a00841e380b28043158430d8417059601644d3843323561b7c404872b0042010a073c345069a0d2c07583c701cd03ce1b9809280d301a40e140bb869602ec1a683c7007903b6075817101da00ac1fa800a81e3016488686e1111e224c3f8880f1e6a0376049805d2221009e0bd8026802f128400b40d98946005a06bc49d002d032624d8016818b129c00b40c1892e005a05cc491002d02ae2478016814f122c00b40a5890a005a051c4a9002d026e08f809a808302c4020402588620092037c55500dd02862a683d2813700340c040998aaa036204bc7770edd024624c8016810f08040ec803e807300e426d80168107025c40e40758c162e02027c04f07960f1c1db8ad6809f013c17c405589b2015400b401d89ae007400b407388aa005a021c7ef0f7e021a00bc785002e010c03a807315c101d63c280170106297c03a8c89022e179c86b4075802e1e1408b82e300e9020e3c28017026e020a03ac0750f0a005c0488bad0f4e321a048c785002e237c08b408f85724c4a041c08f022d010e0218083011f005c32881fc810700ec021c0170f0a045a00bc3b300ea0b8c00b400b8866201c10181650c460efc40487bf1db20f2400592d4802f020c04780430862005a041c083076601d2041c08302861054166818881074f441e480fa80bf017c07e810902fe060a02fc1c500be032a03ac0750f0a31ba03ac18f22aa30a41668c7880e72d2c9948c8680cb1e14001405d8382047202dc3c7019d01661fa83ff01d5015602a805b00b201746a140618aa23e6c7e2405f82f600ba02ec05b091e353a02dc05500b212942468d4480b312a4253815e80a345d4028405587da032425584951d4d013e1e48328803b013c00e879f10b9014e2d193fc809f0074027849d090a3512027cd3d09223a4a023c6050ca50116302864e806f1024085400b8c62002a015c0d70f6a2c8401583c914f500ae01b8afd1dda00aa01bc0d7006e1dec5908415059a2c9a01bc047008a29ec01b8b2701ae011453d85e7217628242ae8b25164614e42ec85511d65011e594804514f6035c0238a090ad2013c5918785164238bc1e38b0f05da02b468a8491095238840a88e44808f18c43c28b2101ae455458d83f5240501161e48785164100de06b80318bd6086a013c3fd22320ba2011c5c5030500861c080d326c9004e00180090242031400981ab082a0082009c01300430b340c140138826053c0d140038012000c02381208007014c1c380090062008c1b180430006080c1f983c70c4606f401081a50826004c07982cb275e0b2416691ab0f76202439687bf18663bec06e81668047014c018818500be008401b804507e6009c40483bf1dbe35640174003a64a010c0118003018100c60298eed00a600c402f80cf020201540d0812900b201843a6805b007a09f400a937301261d643de841b0222191476c85fd04610166018805f019e04040aa819d0079014e014803100520ecc02181a8808f028c1df8043021101161df80d0806f0efc065401386ae10240e58257257640dc37790350e56004a018c043034100261e483c30202010c01b83c903ba03141e1810106ae00240a780310366082c2149237014e1d2c022804700a604fc08e405381d6182c067400983ba031497c83c903ba03140d9842902aa15543ba874100b2221c02980eb026a002202cc129034e18c442091050079014e99c803c808b0d5c86e834b0d9e097c14882be80831b441a582c4806f0f240d040338816089a009c19102ee010c02080c1033e023c30e8619080220fc41d87c7111a08643b580d30dbe4bd2004c4290eea1d2c3a38138800b014c0028345006e01b41a280130066155403981610132002408940338aaa00cc204834500260014029805d015605840b18125023e03c40488207150607dc1bd81b51e9e44dc02c804507be30f432e848510fe12746944059822e02941d7818e806710241a2801300a6017405581370906153c177809b01fe0ee40928207002200241ac81f706fe0dec0da8f9905f6011489b83df0cba) (ReplayFast.packedGroup 6 0x7740018007000a05a4040800b0049001e0018007007e00246658ca90146012c66840078006007c0a880030036001a006c00300360074011800d202601c43d7835e801b00740148047002d001600d80048017010405c80a31c31002600580090a1e43840248011001a014a012ce15004a3892025c4df011a05a2024c507238d001e80a8006808334340558d0680130024020804d08d6198c32f82170ae900fe01f802300d5011e2649046808b008c00180318036004a000c0310001010e04b80008083400c000403d80c2000201dc26b000100e60238000806f0b8c000403580fa0002019c295000100be46f8000805b4554000402b91ba0002014c8490001009e88f80008047179c00040218bca000200ec5eb0001006e3bb800080271954000400b8c4a0002004cf750001001e3298000800b00e401040038aa20006032801b0aaa00040428775085200140018669153e3b0c003811f00821202001c00500361e142aa801900061c5436885ed0092004a002c0010eea10a40d68022800700043ba8429004606b4000876f0dfa1b7c0158785000a00743ba842907b20f8404285550032000c004864b12ca004c0bb80d3015a25ec16c81c90589000e00c80030162002c7f6809f01ee00cc8ba809b023602dc099400b8de6051412f803680070064028896f0de50006002801d0aaa006400d802700520004104840b0016000c38a400b8aaa178c36882a500de00bc18c8a9e800300a400287850aaa006c00093612492002c1b9816f00dd002e002801b0f0a000492493610052009c3b985550032004c056800b0dfa1bcc16291ef1fd9002e014801d0f0a004c056801b00022db4957855500321c543688fb50bda002a014c0230f0a00a400c8555005a1c5434a80270bc6001400e801b0412102c15283e7037d00b6002801d00461e142aa801900363304014840b000700b40b980030db600be16d923d1e2900b69b092490de6137c0b48629020d00a600081ac804f001401185550032006c214876d26c2492401481c70de63fb40b481510da206b2011c7850036055401e802b0252155400e80270046004a013c7850012000485080bf0319008e0728ef7031a0de480a401d800a006400d802b0046073c02c803b0aaa018c04f802f007a05540758027023a186c2e2915d0dc200b4077801d04de0282017c059008600bc1df8114805f1cec0dc83bf025600bc068810d006a02f42768e8280870efc081403b8046073c0094023803600ec0dc85ef0046017a01dc01b016a01b201bc007058100a600c8384800b15fc002402386ee008c1154005800a004a00dc0290f0a006c0048065012a004a00dc0370f0a00a4015801300360844000818d035e0b3200dc3b3042201942aa9167000a052400c800101d6428444388910fea1e4c619805d06e645bc0b480f3021e046c79c80d500364ee406d40378f0a0844000803d076605e2014c78525f200a2015d3cd00c9009e06d810100ae371c8499099208a42440e68735007900860348e9a803b006405891d4803300741e58018803f007c0108d0501923432010c0a31c16035c0254019804200740ee834d00320d2c027802701122f72010c021004f0f2400e4021805600dc2df8021067600741a68345003200ec0d386310086106c9e587cb0f7e1ddc3b787412636009a021cb2f17da30dc1fe808f0eee44ca013cb4f181246546464021a79a0d341a28b7b06762e2c16580190ad21ddc01d8b0300324f341a6834516f600743298aa50c1e2ebc01086e1004d007600e803789be00642af88490e0a3dd40a5852e803b00dc00e40398072029405c8d3e8073351c06b8e94806f0b8c00c402d8ada01cc39782448057435c00c401d807e00ac00e8157029a14c400c80af074a025a00ed3cd007e0064015802d0bd6010c2b48037003a1ddc01c404388ce107c03b4039803215a41a286530e2240540a290b2806f006401f802d0bd600ac385803702a2010a01bc0190e160182016c02b003200fc9e681ff010e05ac0ed807b0ad242ec3858054805700fc00c85e70ad242ec385802b010e00e4016841e805700642f38045225100960608d08803f012c68440179c2638bc0528e208017005c73e8e7f01ae34b2001c555084a04941c49189050a405409d40018056004c0018019000a4be4012800106e6007a000c013000600ac97c802508521dd43a58747000a3bb400c800106ae04947399157023201e41ee825a800300041668009000203b41f98f0b025e002c0ac402b80ca00ac00992f900d900ae0158013264a018a015c013003200ac002801e8057004c77681290126047420d800501e203aa004c0090056019400280fd006e1e1406783b1032d00de032800900560014033805b026203f497c8065001200ac3c280cf02b6024430380cb0f9620e406181d5006d016e3c2805b0165019e9e78064803f15240418067003e046c0824067840e01d40da814700ce058a03ac35703ee0a0405683d9051100263c280cf00120f2407e40098116065c0328009013a4e340314009801204c40db80190f0a033c165808b032e10a405380cb06ae0fc41e38013016644bc056815b0c6202a4066910d017a221c069831700e902a605685610842457495b80c7028e0d4a004c0a70196022c0cb878501c6002407e40a78f0a0efc067409186c6)) (q (ReplayFast.packedGroup 2 0x10c9b080070036002400692a7067e003e01386f2801b00140108043000e006c3b983d907c20024016854d007200f42978f33097a003c1be82f70e31002e00d80050032026401540098036002487886d100021e1402740098036472a002c54d006100060008045000a00ca003c037249100160068023003a) (q (ReplayFast.packedGroup 1 0x6c01d80090016010c00d90f1000a0cfc9b0800680170014368801b241d001600080050f0a01fa002c02f0009001e924800e800b002c01b80050042) (ReplayFast.packedGroup 0 0x3644cc0018001003600140098035002a169c01e40058a9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31806 : (runProg 6 (evenMask 217) (s31806,get4 s31806 0) p31806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h28 h60 h62 h64 h80 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z617 u80 80) u92 92),Z4745,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5448,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z146,Z3861,Z146,Z146⟩,⟨Z969,Z4910,Z969,Z969⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R (R Z7663 u24 24) u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z4147,Z293,Z293⟩,⟨Z1144,Z5060,Z1144,Z1144⟩,⟨Z1949,(R (R Z6780 u16 16) u80 80),Z1949,Z1949⟩,(R u120 Z2879 120)⟩,⟨⟨Z481,(R Z4395 u106 106),Z481,Z481⟩,⟨(R Z1357 u92 92),(R Z5215 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2157,(R (R Z7053 u16 16) u80 80),Z2157,Z2157⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4775,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5514 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z178,Z3994,Z178,Z178⟩,⟨(R u28 Z1003 28),Z4940,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1833,(R Z5796 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z7753 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨(R Z1197 u119 119),Z5091,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1976,Z6811,Z1976,Z1976⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z511 u106 106),Z4452,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1409 u92 92),Z5242,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2214,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2214,Z2214⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4808,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5553,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7476 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z4051,Z194,Z194⟩,⟨Z1038,Z4968,Z1038,Z1038⟩,⟨Z1854,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R Z7852 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4235,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1241,Z5122,Z1241,Z1241⟩,⟨(R (R Z2053 u39 39) u56 56),Z6848,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z2999⟩,⟨⟨Z547,(R Z4527 u106 106),Z547,Z547⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5280,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2243,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2243,Z2243⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,Z4850,Z926,Z926⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z269,(R Z4094 u106 106),Z269,Z269⟩,⟨Z1102,Z5002,Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2754 62)⟩,⟨⟨(R Z404 u80 80),Z4326,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1299 93),Z5193,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2072 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z569,(R Z4596 u106 106),Z569,Z569⟩,⟨(R u93 Z1489 93),Z5373,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2261 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4753,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5457 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z159,Z3874,Z159,Z159⟩,⟨Z983,Z4916,Z983,Z983⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R Z7670 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,(R Z4162 u106 106),Z297,Z297⟩,⟨Z1148,(R Z5066 u106 106),Z1148,Z1148⟩,⟨Z1957,(R (R Z6785 u16 16) u80 80),Z1957,Z1957⟩,(R u120 Z2883 120)⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨(R u28 Z1362 28),Z5223,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2161,(R (R Z7072 u16 16) u80 80),Z2161,Z2161⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z724,Z4784,Z724,Z724⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5522,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2364 109),(R (R (R Z7464 u16 16) u80 80) u119 119),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z182,Z4006,Z182,Z182⟩,⟨Z1016,Z4946,Z1016,Z1016⟩,⟨Z1837,(R (R Z5970 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z7775 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4206,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1228,Z5096,Z1228,Z1228⟩,⟨(R u103 Z2016 103),(R Z6820 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z522,Z4478,Z522,Z522⟩,⟨(R u28 Z1414 28),Z5252,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2224,(R (R Z7197 u16 16) u80 80),Z2224,Z2224⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4820,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,(R (R Z7480 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z4974,Z1042,Z1042⟩,⟨Z1859,(R (R Z6314 u16 16) u80 80),Z1859,Z1859⟩,(R u120 Z2660 120)⟩,⟨⟨Z380,Z4266,Z380,Z380⟩,⟨(R u120 Z1245 120),Z5133,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u103 Z2060 103),Z6856,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u127 Z3042 127)⟩,⟨⟨Z554,Z4536,Z554,Z554⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5318,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z2247,(R (R Z7401 u16 16) u80 80),Z2247,Z2247⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z931,Z4859,Z931,Z931⟩,⟨Z1761,(R Z5632 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2511 113),(R Z7570 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z4103,Z277,Z277⟩,⟨(R Z1119 u24 24),Z5007,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,Z2770⟩,⟨⟨Z429,Z4334,Z429,Z429⟩,⟨(R u28 Z1321 28),Z5197,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u120 Z2076 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u28 Z579 28),(R Z4654 u106 106),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1496 93),(R Z5398 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2277,(R (R (R Z7419 u16 16) u80 80) u119 119),Z2277,Z2277⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,Z4762,Z671,Z671⟩,⟨(R u29 Z1554 29),(R Z5466 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z165,Z3878,Z165,Z165⟩,⟨Z988,Z4926,Z988,Z988⟩,⟨Z1825,Z5720,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z7734,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z4167,Z308,Z308⟩,⟨(R Z1172 u24 24),Z5074,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,(R (R Z6790 u16 16) u80 80),Z1968,Z1968⟩,(R u120 (R Z2887 u119 119) 120)⟩,⟨⟨Z497,Z4434,Z497,Z497⟩,⟨(R u28 Z1370 28),Z5229,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2197,(R (R Z7076 u16 16) u80 80),Z2197,Z2197⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4790,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R (R Z7468 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z186,Z4014,Z186,Z186⟩,⟨Z1022,Z4954,Z1022,Z1022⟩,⟨Z1846,(R (R Z6042 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z7800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4212,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1232,(R Z5108 u106 106),Z1232,Z1232⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),(R Z6824 u24 24),(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z537,Z4496,Z537,Z537⟩,⟨(R u28 Z1419 28),(R Z5261 u106 106),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2231,Z7275,Z2231,Z2231⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,(R Z4831 u106 106),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5593,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z244,Z4067,Z244,Z244⟩,⟨(R u93 Z1076 93),(R Z4984 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R (R Z6326 u16 16) u80 80),Z1863,Z1863⟩,(R u120 Z2673 120)⟩,⟨⟨Z391,(R Z4286 u106 106),Z391,Z391⟩,⟨Z1254,Z5142,Z1254,Z1254⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6866,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z559,(R Z4562 u106 106),Z559,Z559⟩,⟨(R u29 Z1474 29),Z5335,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2252 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4870,Z936,Z936⟩,⟨(R Z1788 u39 39),Z5654,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),(R Z7575 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z4130,Z285,Z285⟩,⟨Z1128,(R Z5022 u106 106),Z1128,Z1128⟩,⟨Z1931,Z6574,Z1931,Z1931⟩,Z2779⟩,⟨⟨(R u65 Z446 65),Z4347,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5202,Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z595,Z4735,Z595,Z595⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z696,Z4770,Z696,Z696⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z173,Z3979,Z173,Z173⟩,⟨Z993,Z4931,Z993,Z993⟩,⟨Z1829,(R Z5754 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z7742,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z4172,Z329,Z329⟩,⟨Z1180,Z5083,Z1180,Z1180⟩,⟨Z1972,Z6799,Z1972,Z1972⟩,(R u120 (R Z2891 u119 119) 120)⟩,⟨⟨(R Z507 u106 106),Z4446,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1404,Z5237,Z1404,Z1404⟩,⟨Z2210,(R (R Z7080 u16 16) u80 80),Z2210,Z2210⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4801,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5536,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R Z2456 u64 64),(R (R Z7472 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z190,Z4030,Z190,Z190⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨Z1850,(R (R Z6174 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z7822 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z4219,Z354,Z354⟩,⟨(R u120 Z1236 120),Z5117,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2043,Z6840,Z2043,Z2043⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z543,Z4518,Z543,Z543⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5271,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R Z2238 u111 111),(R (R Z7300 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z921,(R Z4842 u106 106),Z921,Z921⟩,⟨Z1735,Z5602,Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z7494,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z262,Z4078,Z262,Z262⟩,⟨(R u93 Z1088 93),Z4992,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1869,(R (R Z6338 u16 16) u80 80),Z1869,Z1869⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z400 u80 80),Z4314,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),(R Z5158 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2068 120),Z6929,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z563,Z4571,Z563,Z563⟩,⟨(R u93 Z1484 93),Z5358,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2256 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,Z4889,Z960,Z960⟩,⟨(R u103 Z1797 103),(R Z5665 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),(R Z7622 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z289,Z4142,Z289,Z289⟩,⟨Z1135,Z5042,Z1135,Z1135⟩,⟨Z1943,(R (R Z6716 u16 16) u80 80),Z1943,Z1943⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨Z2150,Z7013,Z2150,Z2150⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R Z613 u80 80),Z4739,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),Z5437,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4746,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z147,Z3866,Z147,Z147⟩,⟨Z970,Z4911,Z970,Z970⟩,⟨Z1818,(R Z5688 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R Z7664 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z4150,Z294,Z294⟩,⟨Z1145,Z5062,Z1145,Z1145⟩,⟨Z1950,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1950,Z1950⟩,(R u120 Z2880 120)⟩,⟨⟨Z482,Z4398,Z482,Z482⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2158,(R (R Z7068 u16 16) u80 80),Z2158,Z2158⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R Z4777 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5515,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7461 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z179,Z3998,Z179,Z179⟩,⟨(R u28 Z1004 28),Z4941,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1834,(R Z5797 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z7767 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4202,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1198 u119 119),Z5092,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u103 Z2004 103),Z6812,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R Z1410 u92 92),Z5247,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2217,(R (R Z7192 u16 16) u80 80),Z2217,Z2217⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4813,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7477 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4052,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1039 u92 92),Z4970,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1855,(R (R Z6309 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4254,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u120 Z1242 120),Z5127,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2057 103),Z6849,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z548,Z4531,Z548,Z548⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5292 u106 106),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z2244,(R (R Z7342 u24 24) u64 64),Z2244,Z2244⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,(R Z4852 u106 106),Z927,Z927⟩,⟨Z1754,(R Z5618 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z7546,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,(R Z4095 u106 106),Z270,Z270⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6350,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z405 u80 80),Z4327,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1307,Z5194,Z1307,Z1307⟩,⟨(R u120 Z2073 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u28 Z573 28),Z4599,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1490 93),Z5376,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2262 60),(R (R Z7416 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4755,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5458,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z160,Z3875,Z160,Z160⟩,⟨Z984,Z4923,Z984,Z984⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R Z7671 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,(R Z4163 u106 106),Z298,Z298⟩,⟨Z1161,Z5067,Z1161,Z1161⟩,⟨Z1962,(R (R Z6786 u16 16) u80 80),Z1962,Z1962⟩,(R u120 Z2884 120)⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨(R u28 Z1365 28),Z5224,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2162,(R (R Z7073 u16 16) u80 80),Z2162,Z2162⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R Z745 u16 16),Z4785,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5523,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7465 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z183,Z4007,Z183,Z183⟩,⟨Z1018,Z4947,Z1018,Z1018⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z7776,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4207,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1229,Z5097,Z1229,Z1229⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R Z6821 u24 24),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,Z2946⟩,⟨⟨Z531,(R Z4487 u106 106),Z531,Z531⟩,⟨(R u28 Z1415 28),Z5253,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2225,(R (R Z7199 u16 16) u80 80),Z2225,Z2225⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2478,(R (R Z7481 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4979,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z6318 u16 16) u80 80),Z1860,Z1860⟩,(R u120 Z2661 120)⟩,⟨⟨Z382,Z4270,Z382,Z382⟩,⟨(R u120 Z1246 120),Z5138,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u103 Z2061 103),Z6857,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u127 Z3043 127)⟩,⟨⟨Z555,Z4554,Z555,Z555⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5322,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u60 Z2248 60),(R (R Z7402 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,(R Z4861 u106 106),Z932,Z932⟩,⟨(R Z1762 u106 106),(R Z5633 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2512 113),(R Z7571 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z4122,Z281,Z281⟩,⟨Z1122,(R Z5014 u106 106),Z1122,Z1122⟩,⟨Z1927,Z6538,Z1927,Z1927⟩,(R u120 Z2772 120)⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1322 28),Z5198,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2083,(R (R (R Z6942 u16 16) u80 80) u119 119),Z2083,Z2083⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u28 Z581 28),(R Z4655 u106 106),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5418,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2286,(R (R Z7420 u16 16) u80 80),Z2286,Z2286⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4763,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5474 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z166,Z3879,Z166,Z166⟩,⟨Z989,Z4927,Z989,Z989⟩,⟨Z1826,(R Z5732 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z7735,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z4168,Z314,Z314⟩,⟨Z1175,Z5077,Z1175,Z1175⟩,⟨Z1969,(R (R Z6791 u16 16) u80 80),Z1969,Z1969⟩,(R u120 (R Z2888 u119 119) 120)⟩,⟨⟨Z499,Z4435,Z499,Z499⟩,⟨Z1374,Z5230,Z1374,Z1374⟩,⟨Z2198,(R (R Z7077 u16 16) u80 80),Z2198,Z2198⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z750,(R Z4792 u106 106),Z750,Z750⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5532,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R (R Z7469 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z187,(R Z4022 u106 106),Z187,Z187⟩,⟨Z1025,Z4955,Z1025,Z1025⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z7802 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4214,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1233,Z5109,Z1233,Z1233⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R Z6826 u24 24),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,(R u60 Z2962 60)⟩,⟨⟨Z539,Z4514,Z539,Z539⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5262,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z2235,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2235,Z2235⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4832,Z907,Z907⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7486 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,⟨(R u93 Z1077 93),Z4985,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,(R (R Z6330 u16 16) u80 80),Z1865,Z1865⟩,(R Z2678 u124 124)⟩,⟨⟨Z392,Z4290,Z392,Z392⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2065 103),(R Z6868 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u60 Z3055 60)⟩,⟨⟨Z560,(R Z4563 u106 106),Z560,Z560⟩,⟨(R u29 Z1475 29),Z5341,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,(R (R Z7406 u16 16) u80 80),Z2253,Z2253⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z941,Z4871,Z941,Z941⟩,⟨Z1789,(R Z5656 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z4134,Z286,Z286⟩,⟨Z1131,Z5024,Z1131,Z1131⟩,⟨Z1936,Z6578,Z1936,Z1936⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z447 65),Z4351,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5203,Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z6968,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z600,Z4736,Z600,Z600⟩,⟨(R u29 Z1503 29),Z5433,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,Z4771,Z714,Z714⟩,⟨(R u29 Z1567 29),Z5509,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7456 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z174,Z3980,Z174,Z174⟩,⟨(R u28 Z997 28),Z4932,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1830,(R Z5768 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R Z7747 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4190,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1186,Z5088,Z1186,Z1186⟩,⟨Z1973,Z6800,Z1973,Z1973⟩,(R u120 Z2892 120)⟩,⟨⟨(R Z508 u106 106),Z4447,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1406,Z5238,Z1406,Z1406⟩,⟨Z2211,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2211,Z2211⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4802,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5537,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2457 u16 16),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z191,Z4031,Z191,Z191⟩,⟨Z1034,Z4961,Z1034,Z1034⟩,⟨Z1851,(R (R Z6294 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z7831 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,(R Z4227 u106 106),Z357,Z357⟩,⟨(R u120 Z1237 120),Z5118,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2045,Z6841,Z2045,Z2045⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z544,Z4519,Z544,Z544⟩,⟨(R u28 Z1424 28),Z5272,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R Z2240 u111 111),(R (R Z7301 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z4843,Z922,Z922⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u49 Z2495 49),Z7495,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z263,Z4079,Z263,Z263⟩,⟨Z1091,Z4993,Z1091,Z1091⟩,⟨Z1870,(R (R Z6341 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z401 u80 80),Z4318,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),Z5160,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,(R (R Z6932 u16 16) u80 80),Z2069,Z2069⟩,(R u60 Z3066 60)⟩,⟨⟨Z564,Z4572,Z564,Z564⟩,⟨(R u93 Z1485 93),Z5364,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2258 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z962,Z4906,Z962,Z962⟩,⟨(R u103 Z1798 103),Z5667,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2520 113),(R Z7644 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z290,Z4143,Z290,Z290⟩,⟨Z1140,Z5057,Z1140,Z1140⟩,⟨Z1945,(R (R Z6733 u16 16) u80 80),Z1945,Z1945⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z472,Z4380,Z472,Z472⟩,⟨(R Z1354 u92 92),Z5211,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2151,Z7028,Z2151,Z2151⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4740,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5438,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2301 45),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4751,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z148,Z3868,Z148,Z148⟩,⟨Z979,Z4912,Z979,Z979⟩,⟨Z1819,Z5708,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R Z7667 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z295,Z4152,Z295,Z295⟩,⟨Z1146,Z5063,Z1146,Z1146⟩,⟨Z1954,(R (R Z6783 u16 16) u80 80),Z1954,Z1954⟩,(R u120 Z2881 120)⟩,⟨⟨Z483,Z4402,Z483,Z483⟩,⟨(R Z1359 u92 92),Z5217,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2159,(R (R Z7069 u16 16) u80 80),Z2159,Z2159⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4778,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z180,Z3999,Z180,Z180⟩,⟨Z1005,Z4942,Z1005,Z1005⟩,⟨Z1835,Z5802,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z7769,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4203,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1199 u119 119),Z5093,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u103 Z2007 103),(R Z6817 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z518,Z4471,Z518,Z518⟩,⟨(R Z1411 u92 92),Z5249,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2218,(R (R Z7195 u16 16) u80 80),Z2218,Z2218⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4815,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1040 u92 92),(R Z4972 u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1856,(R (R Z6310 u16 16) u80 80),Z1856,Z1856⟩,(R u60 Z2648 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4258,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u120 Z1243 120),(R Z5131 u106 106),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2058 103),Z6850,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u127 Z3037 127)⟩,⟨⟨Z550,Z4534,Z550,Z550⟩,⟨(R u28 Z1430 28),(R Z5293 u106 106),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u60 Z2245 60),(R (R Z7398 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z929,Z4853,Z929,Z929⟩,⟨(R Z1759 u106 106),Z5619,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2509 113),(R Z7556 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z275,(R Z4096 u106 106),Z275,Z275⟩,⟨(R Z1116 u24 24),(R Z5005 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6378,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 Z2763 120)⟩,⟨⟨(R u1 Z408 1),Z4328,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1315,Z5195,Z1315,Z1315⟩,⟨Z2074,(R (R Z6939 u16 16) u80 80),Z2074,Z2074⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z574,Z4603,Z574,Z574⟩,⟨(R u93 Z1491 93),Z5377,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,(R (R Z7417 u16 16) u80 80),Z2273,Z2273⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4757,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7448 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z163,Z3876,Z163,Z163⟩,⟨Z985,Z4924,Z985,Z985⟩,⟨Z1823,(R Z5718 u106 106),Z1823,Z1823⟩,⟨(R u49 Z2530 49),(R Z7675 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,(R Z4164 u106 106),Z299,Z299⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z1963,(R (R Z6787 u16 16) u80 80),Z1963,Z1963⟩,(R u120 Z2885 120)⟩,⟨⟨Z491,Z4427,Z491,Z491⟩,⟨(R u28 Z1368 28),Z5226,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2189,(R (R Z7074 u16 16) u80 80),Z2189,Z2189⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4787,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5525 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2383 45),(R (R Z7466 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z184,Z4008,Z184,Z184⟩,⟨Z1019,Z4952,Z1019,Z1019⟩,⟨Z1840,Z5978,Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z7781 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z4210,Z343,Z343⟩,⟨Z1230,Z5102,Z1230,Z1230⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6822 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z535,Z4491,Z535,Z535⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5258,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2229,(R (R Z7200 u16 16) u80 80),Z2229,Z2229⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4827,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u111 111),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z4980,Z1065,Z1065⟩,⟨Z1861,(R (R Z6321 u16 16) u80 80),Z1861,Z1861⟩,(R u120 Z2666 120)⟩,⟨⟨Z385,Z4274,Z385,Z385⟩,⟨(R u120 Z1247 120),Z5139,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6862 u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u127 Z3044 127)⟩,⟨⟨Z556,Z4555,Z556,Z556⟩,⟨(R u29 Z1468 29),Z5329,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,(R (R Z7403 u16 16) u80 80),Z2249,Z2249⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,Z4863,Z933,Z933⟩,⟨(R Z1763 u106 106),Z5638,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2513 113),(R Z7572 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z4123,Z282,Z282⟩,⟨Z1124,Z5015,Z1124,Z1124⟩,⟨Z1928,Z6542,Z1928,Z1928⟩,(R u120 Z2773 120)⟩,⟨⟨(R u65 Z440 65),(R Z4343 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1323 28),Z5199,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2084 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u28 Z585 28),(R Z4656 u106 106),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7421 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4768,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5488 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7453 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z167,Z3881,Z167,Z167⟩,⟨(R u28 Z991 28),Z4928,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1827,(R Z5733 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R Z7740 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4170,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1177,Z5079,Z1177,Z1177⟩,⟨Z1970,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1970,Z1970⟩,(R u120 (R Z2889 u119 119) 120)⟩,⟨⟨Z502,(R Z4442 u106 106),Z502,Z502⟩,⟨Z1380,Z5235,Z1380,Z1380⟩,⟨Z2199,(R (R (R Z7078 u16 16) u80 80) u119 119),Z2199,Z2199⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z4794,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1641,Z5533,Z1641,Z1641⟩,⟨Z2440,(R (R (R Z7470 u16 16) u80 80) u119 119),Z2440,Z2440⟩⟩,⟨⟨Z188,(R Z4023 u106 106),Z188,Z188⟩,⟨Z1027,Z4957,Z1027,Z1027⟩,⟨Z1848,Z6070,Z1848,Z1848⟩,⟨(R u49 Z2590 49),Z7805,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z347,Z4216,Z347,Z347⟩,⟨(R u120 Z1234 120),Z5110,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2030,(R (R Z6828 u24 24) u64 64),Z2030,Z2030⟩,(R u62 Z2965 62)⟩,⟨⟨Z541,Z4515,Z541,Z541⟩,⟨(R u28 Z1421 28),Z5263,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R Z2236 u111 111),(R (R Z7298 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z908,Z4833,Z908,Z908⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z259,Z4071,Z259,Z259⟩,⟨(R u93 Z1082 93),Z4986,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,(R (R (R Z6334 u16 16) u80 80) u119 119),Z1866,Z1866⟩,Z2681⟩,⟨⟨Z395,Z4294,Z395,Z395⟩,⟨Z1278,Z5148,Z1278,Z1278⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6873 u64 64),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z561,(R Z4564 u106 106),Z561,Z561⟩,⟨(R u29 Z1477 29),Z5347,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2254 60),(R (R (R Z7407 u16 16) u80 80) u119 119),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z957,(R Z4883 u106 106),Z957,Z957⟩,⟨(R Z1791 u39 39),Z5657,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z7609,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z4138,Z287,Z287⟩,⟨Z1133,(R Z5036 u106 106),Z1133,Z1133⟩,⟨Z1937,Z6589,Z1937,Z1937⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z455,Z4370,Z455,Z455⟩,⟨Z1351,Z5208,Z1351,Z1351⟩,⟨(R Z2133 u106 106),Z6998,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z606,Z4737,Z606,Z606⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5434,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2297 45),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z715,Z4772,Z715,Z715⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z175,Z3983,Z175,Z175⟩,⟨(R u28 Z998 28),Z4938,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1831,(R Z5769 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z7748,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z4194,Z331,Z331⟩,⟨Z1195,Z5089,Z1195,Z1195⟩,⟨Z1974,(R Z6805 u64 64),Z1974,Z1974⟩,Z2893⟩,⟨⟨(R Z509 u106 106),Z4450,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1407 u92 92),(R Z5240 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2212,(R (R Z7173 u16 16) u80 80),Z2212,Z2212⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),Z5542,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z192,Z4032,Z192,Z192⟩,⟨(R Z1036 u92 92),Z4966,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1852,(R (R Z6298 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R Z7841 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z4231,Z360,Z360⟩,⟨Z1239,(R Z5120 u106 106),Z1239,Z1239⟩,⟨Z2048,Z6842,Z2048,Z2048⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z545,Z4520,Z545,Z545⟩,⟨(R u28 Z1425 28),(R Z5278 u106 106),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R Z2241 u111 111),(R (R Z7304 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,Z4844,Z923,Z923⟩,⟨Z1737,(R Z5610 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R Z7500 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z264,Z4084,Z264,Z264⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨Z1871,(R (R Z6342 u16 16) u80 80),Z1871,Z1871⟩,(R (R Z2731 u119 119) u125 125)⟩,⟨⟨Z402,Z4319,Z402,Z402⟩,⟨(R u93 Z1292 93),(R Z5173 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2070 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z565,(R Z4594 u106 106),Z565,Z565⟩,⟨(R u93 Z1486 93),Z5367,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,Z4907,Z967,Z967⟩,⟨(R u103 Z1808 103),(R Z5673 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),(R Z7645 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z4144,Z291,Z291⟩,⟨Z1142,Z5058,Z1142,Z1142⟩,⟨Z1946,(R (R Z6749 u16 16) u80 80),Z1946,Z1946⟩,(R u120 Z2877 120)⟩,⟨⟨Z475,Z4384,Z475,Z475⟩,⟨(R Z1355 u92 92),Z5212,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2152,(R Z7031 u119 119),Z2152,Z2152⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z615 u92 92),Z4742,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1508 29),Z5443,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u119 119),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4752,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),Z5455,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z158,Z3873,Z158,Z158⟩,⟨Z980,(R Z4914 u106 106),Z980,Z980⟩,⟨Z1820,(R Z5710 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R Z7668 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,Z4154,Z296,Z296⟩,⟨Z1147,Z5064,Z1147,Z1147⟩,⟨Z1956,(R (R Z6784 u16 16) u80 80),Z1956,Z1956⟩,(R u120 Z2882 120)⟩,⟨⟨Z485,Z4403,Z485,Z485⟩,⟨Z1360,Z5222,Z1360,Z1360⟩,⟨Z2160,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2160,Z2160⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z722,Z4779,Z722,Z722⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z181,Z4002,Z181,Z181⟩,⟨(R u28 Z1009 28),(R Z4945 u106 106),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1836,(R Z5838 u106 106),Z1836,Z1836⟩,⟨Z2574,Z7770,Z2574,Z2574⟩⟩,⟨⟨Z340,Z4204,Z340,Z340⟩,⟨(R Z1200 u119 119),(R Z5095 u106 106),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u103 Z2010 103),(R Z6819 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z519,Z4472,Z519,Z519⟩,⟨Z1412,(R Z5251 u106 106),Z1412,Z1412⟩,⟨Z2223,(R (R Z7196 u16 16) u80 80),Z2223,Z2223⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4817,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5572,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,(R (R (R Z7479 u16 16) u80 80) u119 119),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z221 65),Z4055,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u92 92),Z4973,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1858,(R (R Z6313 u16 16) u80 80),Z1858,Z1858⟩,(R Z2651 u56 56)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4262,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1244,Z5132,Z1244,Z1244⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6855 u64 64),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u127 Z3038 127)⟩,⟨⟨Z551,Z4535,Z551,Z551⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5316,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨Z2246,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2246,Z2246⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z930,Z4854,Z930,Z930⟩,⟨(R Z1760 u106 106),Z5620,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2510 113),(R Z7568 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z4099,Z276,Z276⟩,⟨(R Z1117 u24 24),Z5006,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6426,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z2764 120)⟩,⟨⟨(R u1 Z414 1),Z4330,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,Z5196,Z1316,Z1316⟩,⟨(R u120 Z2075 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u28 Z575 28),(R Z4651 u106 106),(R u28 Z575 28),(R u28 Z575 28)⟩,⟨(R u93 Z1493 93),Z5385,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,(R (R Z7418 u16 16) u80 80),Z2275,Z2275⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4761 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5464,Z1553,Z1553⟩,⟨Z2329,(R (R Z7450 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z164,Z3877,Z164,Z164⟩,⟨Z986,Z4925,Z986,Z986⟩,⟨Z1824,Z5719,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z7733,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z4166,Z300,Z300⟩,⟨(R Z1169 u24 24),Z5073,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1967,(R (R Z6788 u16 16) u80 80),Z1967,Z1967⟩,(R u120 Z2886 120)⟩,⟨⟨Z496,Z4428,Z496,Z496⟩,⟨(R u28 Z1369 28),(R Z5228 u106 106),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2191,(R (R Z7075 u16 16) u80 80),Z2191,Z2191⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4788,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5526,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2386 45),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z185,Z4012,Z185,Z185⟩,⟨Z1021,Z4953,Z1021,Z1021⟩,⟨Z1845,Z6006,Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z7797,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4211,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u120 Z1231 120),Z5104,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z6823 u24 24),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z536,Z4495,Z536,Z536⟩,⟨(R u28 Z1418 28),Z5259,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2230,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,Z4829,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7484 u16 16) u80 80) u119 119),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z4982,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,(R (R Z6322 u16 16) u80 80),Z1862,Z1862⟩,(R u120 Z2667 120)⟩,⟨⟨Z389,Z4278,Z389,Z389⟩,⟨Z1248,(R Z5141 u106 106),Z1248,Z1248⟩,⟨(R u103 Z2063 103),Z6863,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z557,Z4556,Z557,Z557⟩,⟨(R u29 Z1471 29),Z5330,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2250 60),(R (R Z7404 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R Z4869 u106 106),Z934,Z934⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R Z7573 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,⟨Z1127,Z5016,Z1127,Z1127⟩,⟨Z1930,Z6546,Z1930,Z1930⟩,(R u120 Z2776 120)⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,(R Z5201 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z593,Z4675,Z593,Z593⟩,⟨(R u29 Z1501 29),Z5426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),Z4769,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5489 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3975,Z172,Z172⟩,⟨Z992,(R Z4930 u106 106),Z992,Z992⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z7741,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z4171,Z328,Z328⟩,⟨Z1179,Z5082,Z1179,Z1179⟩,⟨Z1971,Z6793,Z1971,Z1971⟩,(R u120 (R Z2890 u119 119) 120)⟩,⟨⟨Z506,(R Z4443 u106 106),Z506,Z506⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨Z2205,(R (R Z7079 u16 16) u80 80),Z2205,Z2205⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4800,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1647,(R Z5535 u106 106),Z1647,Z1647⟩,⟨Z2446,(R (R Z7471 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z189,Z4027,Z189,Z189⟩,⟨Z1028,(R Z4959 u106 106),Z1028,Z1028⟩,⟨Z1849,(R (R Z6110 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R Z7811 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z4218,Z353,Z353⟩,⟨Z1235,Z5116,Z1235,Z1235⟩,⟨Z2041,Z6839,Z2041,Z2041⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z542,Z4516,Z542,Z542⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5270 u106 106),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R Z2237 u111 111),(R (R Z7299 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z4838,Z920,Z920⟩,⟨Z1733,(R Z5601 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2490 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z4075,Z261,Z261⟩,⟨(R u93 Z1083 93),Z4991,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R (R Z6337 u16 16) u80 80),Z1867,Z1867⟩,(R u49 Z2682 49)⟩,⟨⟨Z398,Z4296,Z398,Z398⟩,⟨(R u93 Z1281 93),(R Z5150 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R (R Z6886 u16 16) u80 80),Z2067,Z2067⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z562,Z4568,Z562,Z562⟩,⟨(R (R u29 Z1483 29) u61 61),Z5352,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2255,(R (R Z7408 u16 16) u80 80),Z2255,Z2255⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z959,(R Z4884 u106 106),Z959,Z959⟩,⟨(R u103 Z1796 103),Z5658,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z7612,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z288,Z4139,Z288,Z288⟩,⟨Z1134,(R Z5037 u106 106),Z1134,Z1134⟩,⟨Z1940,Z6630,Z1940,Z1940⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨Z2139,Z7006,Z2139,Z2139⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4738,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1505 29),(R Z5436 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2298 45),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4773,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7459 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z176,Z3986,Z176,Z176⟩,⟨Z999,Z4939,Z999,Z999⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z7752,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4195,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1196 u119 119),Z5090,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1975,(R Z6806 u24 24),Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z510 u106 106),Z4451,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1408 u92 92),Z5241,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2213,(R (R Z7188 u16 16) u80 80),Z2213,Z2213⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4807,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5552 u106 106),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7475 u16 16) u80 80) u119 119),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z4050,Z193,Z193⟩,⟨(R Z1037 u92 92),Z4967,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1853,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R Z7842 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨(R u120 Z1240 120),Z5121,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6847 u64 64),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z546,(R Z4526 u106 106),Z546,Z546⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5279,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z2242,(R (R Z7305 u16 16) u80 80),Z2242,Z2242⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z4849,Z924,Z924⟩,⟨Z1750,Z5611,Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R Z7505 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z4086,Z267,Z267⟩,⟨Z1101,Z4997,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2734⟩,⟨⟨(R Z403 u80 80),Z4322,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1293 93),Z5178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2071,Z2071⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R u28 Z568 28),(R Z4595 u106 106),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1487 93),Z5368,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,(R (R Z7414 u16 16) u80 80),Z2260,Z2260⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z968,Z4908,Z968,Z968⟩,⟨(R u103 Z1809 103),Z5674,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,(R Z7660 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z292,Z4146,Z292,Z292⟩,⟨Z1143,Z5059,Z1143,Z1143⟩,⟨Z1947,(R (R Z6779 u16 16) u80 80),Z1947,Z1947⟩,(R u120 Z2878 120)⟩,⟨⟨Z478,Z4386,Z478,Z478⟩,⟨(R Z1356 u92 92),Z5213,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2156,(R (R Z7038 u16 16) u80 80),Z2156,Z2156⟩,Z3317⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4744 u106 106),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5447 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2303 45),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31806 ok31806)
