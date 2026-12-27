import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 1098992666072973368) (lf 57349)) (node (lf 57727112241161) (lf 1144037463741677664) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 9298059832039456702516) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 8560027915313891016712) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 40134926016521) (lf 3178857) (lf 17181884534) (lf 40134926016521)) (node (lf 11142328842320922066958) (lf 1008885488885170192) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040730827) (lf 9372081006510169096264) (lf 16040730827) (lf 16040730827)) (node (lf 62129856913489) (lf 1062946278478807052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851336) (lf 11678277678) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 846776247694688404) (lf 116561118134336) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856248672326) (lf 936833944174329870) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775538391) (lf 8707908119275567382548) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 19059081228) (lf 94568939651116) (lf 19059081228) (lf 19059081228)) (node (lf 2056363) (lf 9371846801737359360040) (lf 2056363) (lf 2056363)) (node (lf 942183) (lf 17181925552) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 1044926379994841126) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3391797) (lf 1153030369411907652) (lf 1597579)) (node (lf 128104984289417) (lf 117657408552976) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 1044931879700856840) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454313395251101828) (lf 3277175) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7010555477762724118670) (lf 123156577386536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074081079438) (lf 1117015860944175200) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 114910844559501) (lf 14228414548) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730988573316399126) (lf 14227996756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007711) (lf 16845553686) (lf 1007711) (lf 1007711)) (node (lf 9372063017957968363702) (lf 114359276273686) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88253503491431971867082756) (lf 864790095440904244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980123837) (lf 7379508371979579588652) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1130531062973005892) (lf 1925283) (lf 1925283)) (node (lf 141304359002361) (lf 1153051258119880742) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 8707800060372300988486) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 7379472327789397770256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 9371954895824997842998) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 1153030365385375752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020038157) (lf 3506557) (lf 3020038157) (lf 3020038157)) (node (lf 864788446912544936) (lf 139649520484396) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027399313) (lf 1130494775062216712) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320661) (lf 108861181181966) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3556941829) (lf 16912449571) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558569) (lf 138555109113976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 140748495478820) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 11812503588) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412490009117514285188) (lf 100066497790006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 9371954890327439704108) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 15570526312) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 1098987172541661254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 9003074071839315427408) (lf 4764852231)) (node (lf 103915728511117) (lf 9297969740255699828752) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 9371909865326282195008) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 810737552788455440) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 117659824472116) (lf 64324987412501) (lf 64324987412501)) (node (lf 1531287650685304852) (lf 140754333794312) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9298276040563618513076) (lf 96766955814932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256777044238822162438) (lf 954855490918711336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007679) (lf 7822230227550390878248) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 140748629696550) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 130852890460196) (lf 2056427) (lf 2056427))) (node (node (lf 127005875314855) (lf 109964249923656) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 9150593962542034059310) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719)) (node (lf 3162383) (lf 140753059053672) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 16375513144) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 139651063988336) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 9150548929844295155764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 747672308692598792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9740205152083120300038) (lf 3359083) (lf 1153056760107286632) (lf 9740205152083120300038)) (node (lf 131403519221931) (lf 1143993478645940240) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027382927) (lf 9371954912317672259668) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 9395699724) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97316511015053) (lf 12080144436) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857884217955877012) (lf 136352327729216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1130493676355878932) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672183) (lf 7305658333195195957270) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581201) (lf 1144008874291871788) (lf 1581201) (lf 1581201)) (node (lf 4362575925) (lf 9298113868637915480104) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 127553751547960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 107763280150566) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3424567) (lf 127556503011396) (lf 1089541)) (node (lf 1044928033423917192) (lf 138548129792016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 9150485880549023481910) (lf 15503777927) (lf 15503777927)) (node (lf 1117020816129425576) (lf 1107982274484158472) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 139649252048936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 9372063005305799114848) (lf 1712209) (lf 1712209)) (node (lf 66528306159669) (lf 1153055654421626892) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14027202705) (lf 14362001475) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 140754333909014) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 134150485868566) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413531813) (lf 1008913530995081268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 127555160834104) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 134153707094086) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 9150359758868735950864) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389533805) (lf 8781587002582412951560) (lf 8389533805) (lf 8389533805))) (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446778294416) (lf 109962840309806) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 129751902421006) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925139) (lf 17046683683) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023605) (lf 6715389554328785485864) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353237) (lf 91269867438118) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284712) (lf 1107982276363206692) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30239724216359) (lf 1135007172595253302) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 7084369475098456277038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 15973179502) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 1071971072335528016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 1153055658985029712) (lf 9597689991)) (node (lf 130303739076749) (lf 9150404794865009737744) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9371954901322555981888) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574767) (lf 738667308461096972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745239183) (lf 900827137522073616) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 882790748511567884) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 936830091722686484) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429642887) (lf 92369916395560) (lf 14429642887) (lf 14429642887)) (node (lf 1548467) (lf 9297969753449839362088) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 138001864065092) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065756220) (lf 8707908128071660404772) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 127005875298439) (lf 1008922877850550356) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 9298276001523035996206) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 792710509358055432) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1108016362028974190) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1071984262045827128) (lf 1335429)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 9371954894725486215220) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807456308923179341512744) (lf 8560036922513145774088) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 131404458762415) (lf 94569274638376) (lf 131404458762415) (lf 131404458762415)) (node (lf 13624729743) (lf 9298276022413756923988) (lf 13624729743) (lf 13624729743)) (node (lf 1990771) (lf 8707745985290935238668) (lf 1990771) (lf 1990771))) (node (node (lf 11879456911) (lf 13087719478) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 117661166649416) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951430) (lf 1130537656821645332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 11812388886) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 963877534318641198) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 9150593959243499175976) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 138005219033144) (lf 1876163) (lf 1876163)) (node (lf 141304358953183) (lf 8560226090190170095654) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 135253084520516) (lf 4630585349)) (node (lf 3154485291) (lf 7084306408210998558736) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 954863184077553718) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020815994978472) (lf 1044909887320424456) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 97318524526737) (lf 105564659515436) (lf 97318524526737) (lf 97318524526737)) (node (lf 7584096337) (lf 1144052852273938544) (lf 7584096337) (lf 7584096337)) (node (lf 66528306044981) (lf 96766553161742) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 139652339056726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 90170355810340) (lf 1827027) (lf 1827027)) (node (lf 66528440295481) (lf 747687701855387684) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229469349) (lf 1144021519816441908) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 8265006130714777223212) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 16845946950) (lf 7047258149) (lf 7047258149)) (node (lf 141304224555201) (lf 135251742343224) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 129756331606096) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 783705507516235792) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 17180983304) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94567664820362) (lf 3539327) (lf 94567664820362) (lf 94567664820362)) (node (lf 12148170899) (lf 11677859886) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 16845438984) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205973) (lf 1153051256509267982) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408773) (lf 774711505823563816) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 9150359772062875484200) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523620447) (lf 11141341222) (lf 8523620447) (lf 8523620447)) (node (lf 140754200461544) (lf 1062939679261130788) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 88859811120685952419553314) (lf 1008911880586788928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223011896) (lf 9150404811357684154414) (lf 175926223011896) (lf 175926223011896)) (node (lf 15369543845) (lf 2097307) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 15839133804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 135255500439656) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 9150449830861283524624) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436383245) (lf 954873079682203720) (lf 5436383245) (lf 5436383245)) (node (lf 16040943791) (lf 792724803277864972) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 116560447045686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990909030104334484) (lf 1130517865075179532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827109511255) (lf 108861583835156) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237141) (lf 783720904101576748) (lf 1237141) (lf 1237141)) (node (lf 1564851) (lf 7379562412976084877352) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 2056368) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719037) (lf 936845490657034278) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8486322021408760414342) (lf 117660831318102) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1152999579059339272) (lf 16577847527) (lf 16577847527)) (node (lf 3162391) (lf 936856480001851448) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 140753461166136) (lf 1335431)) (node (lf 128104447402121) (lf 100065222246416) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504384708614) (lf 9372062981116543303732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 882802293115224072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11342585993) (lf 3359091) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971407) (lf 105564391079976) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 9371954913417183887446) (lf 16040648847) (lf 16040648847)) (node (lf 16443662547) (lf 8707800028486463782924) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316510998665) (lf 13087801408) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 138551887888456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 138000521674774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323383) (lf 10066788374) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 1144006672785473576) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 936856485035114564) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106302) (lf 129753513033766) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 1153052359644790852) (lf 4630683653)) (node (lf 15772000427) (lf 9297915697060171284496) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9371909859828724056118) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 107761266884616) (lf 15906726091) (lf 15906726091))) (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 106114751766697) (lf 123156845821996) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 1130485978969063432) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187077582258228) (lf 1107982274886811662) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7748434236364146507923) (lf 1597552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 139653010145376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 1044925283906158628) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583224) (lf 8560036937906308562980) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 125905692565637) (lf 963870386754863158) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 954857686519414828) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 1157564759124213952) (lf 13154779204) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 17181573200) (lf 2617319431)) (node (lf 130303739125925) (lf 7822230214356251344912) (lf 130303739125925) (lf 130303739125925)) (node (lf 936859236700815496) (lf 9298113881832055013440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307833233580) (lf 1153052355618258952) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25839664226315) (lf 13087408144) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308920467) (lf 100067638165556) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 90169885884436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 8264925063722461151272) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 1130533259983028262) (lf 17114603743) (lf 17114603743)) (node (lf 1007723) (lf 108862657576996) (lf 1007723) (lf 1007723))) (node (node (lf 100617059377319) (lf 1144019869408149568) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559217) (lf 9371810776238875213870) (lf 12953559217) (lf 12953559217)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 2097328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 17181802604) (lf 13355901063)) (node (lf 25841409253391) (lf 954842293356625936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1495239061718728716) (lf 1135017065582559304) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17114718383) (lf 96766418944012) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 11275624488) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 136351656640566) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1130533258238197772) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 129752305074196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10067542152) (lf 900827139401121836) (lf 10067542152) (lf 10067542152)) (node (lf 1466539) (lf 7822320299542938452008) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 130853696135278) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345131228) (lf 1107982276497424422) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 22542605918217) (lf 1144031966183538774) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704818693) (lf 9298023803242437673012) (lf 5704818693) (lf 5704818693)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 13959299128) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 140751447654456) (lf 155653)) (node (lf 31338833158153) (lf 136347495825443) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377182341) (lf 954862084565925940) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 8707601867903835865096) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9740061023700435124228) (lf 3211625) (lf 8781713156148537688168) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 9298167898639304491024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027415695) (lf 963886876006727764) (lf 14027415695) (lf 14027415695)) (node (lf 62129722695761) (lf 1071953477733564428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250834952) (lf 11677491246) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098981675319574692) (lf 117660629778496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12617996332616565440534) (lf 16845488142) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775538359) (lf 1153055654958497812) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 19059408916) (lf 107213927350316) (lf 19059408916) (lf 19059408916)) (node (lf 2056347) (lf 8265096200508301541416) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 138001997414456) (lf 843843) (lf 843843)) (node (lf 2089087) (lf 1062940778772758566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3424565) (lf 114362363281476) (lf 1335443)) (node (lf 792726454291169416) (lf 123154966773776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118210990497927) (lf 9371810780636921724982) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108474212521) (lf 1062946278210371592) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3309943) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 11275206696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159822) (lf 1135030259722092640) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 17181016076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879456905) (lf 14227767363) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1130531059885998102) (lf 680011) (lf 680011)) (node (lf 9372063017957968232630) (lf 127553416003606) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88255274378863047984037892) (lf 900827139937992756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 7822230229749414133804) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1130533261996294212) (lf 1990851) (lf 1990851)) (node (lf 141304359002337) (lf 1153056755678101542) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 127556637229126) (lf 13221568645)) (node (lf 1417261) (lf 7822194185559232315408) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1116992771199991862) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613))) (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (node (lf 797232803100295312) (lf 98967723868206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101206673) (lf 96767426232328) (lf 15101206673) (lf 15101206673)) (node (lf 136905641320629) (lf 114358739402766) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704425477) (lf 16912769148) (lf 5704425477) (lf 5704425477)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956932425629850) (lf 140754334023716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 1044931881579905060) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526037914533249156) (lf 100063074869302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019871287656622) (lf 1135001672419770412) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638241477) (lf 16846225512) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 13960085584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 1153051260938453072) (lf 2617434119)) (node (lf 130304007577741) (lf 9371756716550672252944) (lf 130304007577741) (lf 130304007577741)) (node (lf 876619) (lf 1008911877164236864) (lf 876619) (lf 876619)) (node (lf 69826572574827) (lf 8707529812508821061644) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731956875) (lf 878300893047848976) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531287650685190164) (lf 698136016963354636) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 9298276040563618382004) (lf 11812372500) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282159251) (lf 1008898686447255592) (lf 12282159251) (lf 12282159251)) (node (lf 417835) (lf 8264952085320225423400) (lf 417835) (lf 417835)) (node (lf 193520556818512) (lf 140754334040102) (lf 193520556818512) (lf 193520556818512)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 1135017070347386952) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 9298167915131978907694) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663)) (node (lf 3244303) (lf 1071986465498316908) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 16509747256) (lf 1106053)) (node (lf 10920940896786378440740) (lf 1135043456478969976) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412670170696942895236) (lf 9371909858729212428340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 7305658325498614562824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740205152083120300036) (lf 3211631) (lf 1153055660864077932) (lf 9740205152083120300036)) (node (lf 105015240155303) (lf 9298275985030361579536) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1117009263874408532) (lf 16040845521) (lf 16040845521)) (node (lf 1657386792662171728) (lf 1062926485121597452) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956873) (lf 13087703092) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675319459988) (lf 138551351017536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164759) (lf 85222083723284) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 7674593214670058078230) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843345) (lf 878300895061114926) (lf 1843345) (lf 1843345)) (node (lf 4362575917) (lf 8265105207707556298792) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 138004279394360) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 1153029267886997542) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 872488965) (lf 3506487) (lf 129755526299716) (lf 872488965)) (node (lf 1044931881915957384) (lf 139647641436176) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486466154191170060422) (lf 9298059833138968330294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 140749300629512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 9372081019704308629600) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 1153003977508569102) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7674638247921714299016) (lf 14362894422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135802505322663) (lf 14362214486) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 747687708499165220) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 135249997512726) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552453) (lf 98966986162228) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 140750642962500) (lf 7315726437) (lf 7315726437)) (node (lf 141304358772929) (lf 129754184122424) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 135253218738246) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 9297933711458680799248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614601) (lf 900825486107148352) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 1153035862943596552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1130512367248523272) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028069) (lf 17181032462) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408787) (lf 17046986878) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119913) (lf 7379472340983537303592) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553499295956) (lf 137999849816102) (lf 138553499295956) (lf 138553499295956)) (node (lf 140754200477940) (lf 140749300858916) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 30239724199943) (lf 1144014371850010678) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 7379517380278345973806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 16846274670) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 1098992670099800144) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 129757942218856) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 9297978747454954586128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7315480645) (lf 1135012667536048192) (lf 7315480645) (lf 7315480645)) (node (lf 13503521126143666995246) (lf 90169349013516) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222795) (lf 954870333050617872) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 139650057355316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1130511268005314572) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 9932570644) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 92366493474856) (lf 14429905047) (lf 14429905047)) (node (lf 1548459) (lf 7379517376979811090472) (lf 1548459) (lf 1548459)) (node (lf 23623114832) (lf 138001998282822) (lf 23623114832) (lf 23623114832)) (node (lf 1711436586065690684) (lf 1153049058962374692) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6715398561535624495238) (lf 116561319690324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 7379517383576880857140) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7674476113383164837896) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 140753461706862) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 140753058463800) (lf 1597573)) (node (lf 128104447402149) (lf 94567664025616) (lf 128104447402149) (lf 128104447402149)) (node (lf 47833655336967) (lf 1116991671688364084) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751456828358694338600) (lf 8707610875103090622472) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (node (lf 131403519221903) (lf 95668786282536) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040681615) (lf 9372062998708729348180) (lf 16040681615) (lf 16040681615)) (node (lf 7986913395) (lf 1153029266142167052) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 12885426211) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 123158724870216) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1130538756333289492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421687) (lf 1071953478404653078) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 1008901984982138926) (lf 319523) (lf 319523)) (node (lf 499765) (lf 9371954888128416448552) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 17181139000) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 8707800042780114944038) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 17181474884) (lf 1409392645)) (node (lf 7181033515) (lf 7379454313390888255504) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 9298113876334496874550) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1062924286098341896) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751783081) (lf 109962706092076) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510223377) (lf 698134917183275016) (lf 6510223377) (lf 6510223377)) (node (lf 66528305913909) (lf 936845489046421518) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 15033303136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 137999715598372) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 7231871364596804927524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125905424130181) (lf 864791194952532022) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341879) (lf 864785693971841068) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 1130531063107223622) (lf 7852630117) (lf 7852630117)) (node (lf 1157564759124410592) (lf 17181311032) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1105927) (lf 3391821) (lf 130855843250256) (lf 1105927)) (node (lf 97318390292621) (lf 9150368766067990708240) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 8265096213702441074752) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 8707908112678497615880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94567463469188) (lf 13087146019) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308936883) (lf 136351119769646) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 1153056754067488782) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295670933) (lf 783718705078321192) (lf 14295670933) (lf 14295670933)) (node (lf 11511308769138242404392) (lf 9297933724652820332584) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8523604055) (lf 16845684774) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 140748494667812) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 105564055928896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575601) (lf 9371765740242601426990) (lf 12953575601) (lf 12953575601)) (node (lf 9003074085041038983332) (lf 2097275) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 15973351534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 17181769832) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 900799097828081680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315529741) (lf 963880278936961096) (lf 7315529741) (lf 7315529741)) (node (lf 17114718439) (lf 747674507715854348) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 107212048302096) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 10403020812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511223) (lf 114359142055956) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10134659209) (lf 810742501865848876) (lf 10134659209) (lf 10134659209)) (node (lf 1564843) (lf 8265006128515753967656) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 127555161251944) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653533) (lf 11812519974) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486322024707295297670) (lf 1117010366271782998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704851525) (lf 7822284277342989189172) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 6124994647185017716744) (lf 16040911047) (lf 16040911047)) (node (lf 3211543) (lf 13153894456) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 140753863868472) (lf 1597575)) (node (lf 97318121808009) (lf 105562780467216) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430052551) (lf 7379562420672666271798) (lf 14430052551) (lf 14430052551)) (node (lf 136904835915945) (lf 891809492369981448) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13490069641) (lf 3195253) (lf 13490069641) (lf 13490069641)) (node (lf 105015105872015) (lf 109962437656616) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845455) (lf 1117010363386036310) (lf 16040845455) (lf 16040845455)) (node (lf 16443662515) (lf 8781587004781436207116) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 13423108168) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 139651399532616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1130511268676403222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 7674728322658879438870) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 1135014320159031342) (lf 1466531) (lf 1466531)) (node (lf 1024061) (lf 9298275998224501112872) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 1130517868833275972) (lf 1892515) (lf 1892515)) (node (lf 9445881521099733975230) (lf 17181229094) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 1153055658179723332) (lf 4630814725)) (node (lf 11745452171) (lf 9371702673355143708688) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1008906379606097974) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 8707745983091911983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957189) (lf 3416479) (lf 1140957189) (lf 1140957189)) (node (lf 97318390276241) (lf 11543642156) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843385361) (lf 738675560167014408) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434528969722038816768052) (lf 140749300678670) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 16643981424) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130531060825522212) (lf 2056403) (lf 2056403)) (node (lf 1693419988264484920) (lf 8707610890496253411364) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 125906229436549) (lf 963877534855512118) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 1008900882047959084) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 13959913552) (lf 7852564517) (lf 7852564517)) (node (lf 1157564758855778496) (lf 1044942877501489220) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 8707908152260916215888) (lf 4764803079)) (node (lf 130303739125901) (lf 8264952072126085890064) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 9371900858127027437632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 138554371817644) (lf 1153055654153191432) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 25839664226311) (lf 756694357259911184) (lf 25839664226311) (lf 25839664226311)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130538755527983112) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 8707601874500905631764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832446984211) (lf 864783498371137576) (lf 47832446984211) (lf 47832446984211)) (node (lf 499755) (lf 6715425583125804515368) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 1130534359494672422) (lf 1827031) (lf 1827031)) (node (lf 2072827) (lf 114360215797796) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 954873085252239432) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559293) (lf 8265096203806836424750) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 1062977067220303976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 17181818990) (lf 13356032135)) (node (lf 61026049810471) (lf 9150539902853831098384) (lf 61026049810471) (lf 61026049810471)) (node (lf 1495254455284219916) (lf 1144024264971518024) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1144045712696983726) (lf 936845488912203788) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1224988445433233416) (lf 13087604776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460773) (lf 138550679928886) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 1130537656284774412) (lf 65426781003847) (lf 65426781003847)) (node (lf 113039213253971786519593014) (lf 130851816718356) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1269907) (lf 963864889196724268) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 7896107275837910876200) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 138005085290612) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131196) (lf 140749300875302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241189) (lf 123156241973344) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 9371810779537410097204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 792723703497785352) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 1044949469739221048) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 15570108472) (lf 548871)) (node (lf 57728185999397) (lf 138551552344176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276696404162) (lf 9298113875234985246772) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642313) (lf 1153011673687425032) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 9003074085033454960744) (lf 79791760605864921497911300)) (node (lf 97318524510375) (lf 1116971880479064080) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988999) (lf 1008922872280514644) (lf 14966988999) (lf 14966988999)) (node (lf 13577312605488510992464) (lf 140749300662284) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79724190736521) (lf 13087653934) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574676) (lf 123158187999296) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104422856248672278) (lf 1130533258372415502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204444672231) (lf 90170020102166) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 19059408908) (lf 1135001675037114412) (lf 19059408908) (lf 19059408908)) (node (lf 9224227824150015983770) (lf 954855487496159272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843811) (lf 1269816) (lf 843811) (lf 843811)) (node (lf 14093884496544902529118) (lf 140748628885542) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3359031) (lf 8707800059272789360708) (lf 1597587)) (node (lf 1044931881915957412) (lf 9664593936) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503909063) (lf 7896107283534492270646) (lf 15503909063) (lf 15503909063)) (node (lf 136904835670185) (lf 1071953477465128968) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1006739467) (lf 3342711) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 136350717116456) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065127054) (lf 1144037459111051360) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007157) (lf 1153049057351761932) (lf 2007157) (lf 2007157))) (node (node (lf 14026940553) (lf 14228676692) (lf 14026940553) (lf 14026940553)) (node (lf 135801968418983) (lf 138552693194836) (lf 135801968418983) (lf 135801968418983)) (node (lf 1558312547588390986) (lf 1130537656955863062) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 9150697582724241866934) (lf 129752439291926) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414891845003001860) (lf 963869287243235380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1130534361507938372) (lf 1990819) (lf 1990819)) (node (lf 141304359002305) (lf 114361021104184) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 129755660517446) (lf 10000375941)) (node (lf 59926403915789) (lf 8264916043329066860560) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1135007169977909302) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 8560226073697495678984) (lf 7584194667) (lf 7584194667))) (node (node (lf 368653) (lf 3359103) (lf 368653) (lf 368653)) (node (lf 864788446912544912) (lf 100067235512366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329702032) (lf 138000521560072) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576213) (lf 1153035863346249742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 16912449603) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136297) (lf 139654889193596) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305045) (lf 96768164585510) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283625) (lf 1062946280089419812) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526040113556504708) (lf 1116992774085738550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 15838961772) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 1044949474571255888) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 9003083079038570184784) (lf 4764917767)) (node (lf 103915460010125) (lf 7822239221555506102288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925323) (lf 9150593972437638709312) (lf 1925323) (lf 1925323)) (node (lf 62129856929839) (lf 1153003977374351372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96216999387271) (lf 819744752043212816) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 12080513076) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 138000521592844) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 140749300727828) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751533025017898) (lf 810740299420041256) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556818512) (lf 11812429880) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065756268) (lf 135250937036836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 9371954891426951331886) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1130538762775740532) (lf 7986798631) (lf 7986798631)) (node (lf 3293455) (lf 1099008063262589036) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 2097208) (lf 1138821)) (node (lf 10920940896786378440712) (lf 1144050657881211000) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026937276495052932) (lf 1008905280094470196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820872) (lf 7674593206973476683784) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731907719) (lf 3285391) (lf 1153056760509939822) (lf 9731907719)) (node (lf 97318524477583) (lf 9372062961325334003728) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 1135023662652325972) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792662138960) (lf 140746884055052) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 137998641856532) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 91269531746326) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843393) (lf 864786796906020910) (lf 1843393) (lf 1843393)) (node (lf 532541) (lf 963862686750916648) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 138004547862584) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 108862791794726) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 130855037943876) (lf 1409359877)) (node (lf 1044931881915941000) (lf 6420223621556246741008) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 936823494652919816) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526761) (lf 98967589650476) (lf 97318524526761) (lf 97318524526761)) (node (lf 7583965257) (lf 1135043453861691504) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 90169483231246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 136353804124246) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056413) (lf 1130494776941264932) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 17181098006) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125905692598437) (lf 1116991674574110772) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 7379562415175108132908) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349)) (node (lf 141304224751841) (lf 130853695766584) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 17181491270) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 7379481334988652527632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 9150485886046581620800) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194605) (lf 127552476479496) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174300680324) (lf 3473791) (lf 79174300680324) (lf 79174300680324)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 936833943771676680) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028053) (lf 8707908115977032499214) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283283) (lf 17046683715) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023593) (lf 8264916056523206393896) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 136905708437736) (lf 11006312484) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 56628540203047) (lf 1144021519950659638) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 7896026214343152943150) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547845) (lf 16846323828) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 140751448440912) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 130857453863016) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 9371765723749927010320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5033730061) (lf 1144019866925006912) (lf 5033730061) (lf 5033730061)) (node (lf 17114718443) (lf 8707601870102859120652) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 105565330604086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1130512367516958732) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440377431) (lf 7674728321559367811092) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 118209782145171) (lf 1134999476013858856) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 8264961092519480180776) (lf 1548443) (lf 1548443)) (node (lf 141302345490641) (lf 138002669371472) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719085) (lf 1153051257985663012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707362447522) (lf 1144030866671910996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 8264961099116549947444) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1152998479547695112) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 140753864360052) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1071986461069115448) (lf 1138823)) (node (lf 97318121824393) (lf 95667175669776) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736542807803314182) (lf 1135006070466281524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487591464) (lf 1153012773199069192) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11342520453) (lf 3457393) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 98967321215016) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845511) (lf 1008923971792142422) (lf 16040845511) (lf 16040845511)) (node (lf 111830139851395719213236274) (lf 108861046964236) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114910844559503) (lf 12886237248) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 13422690376) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 140747891441684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 1107982275423682582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 95668451278894) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 1116985074618597416) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 17181925432) (lf 1925351) (lf 1925351)) (node (lf 141304358756543) (lf 1153035864956862502) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 1153049061109858372) (lf 2483134469)) (node (lf 11745468587) (lf 756683909751963664) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 140746615619592) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 97318524493969) (lf 116559775957036) (lf 97318524493969) (lf 97318524493969)) (node (lf 7583965201) (lf 1130480481410842632) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 11812323342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 1335408) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 136354475212896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 11007123492) (lf 2056415) (lf 2056415)) (node (lf 1693419988264583272) (lf 7305658340891777351716) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99517413499013) (lf 900827140072210486) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 900814490990870572) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1130534361642156102) (lf 7315693637) (lf 7315693637)) (node (lf 1157564759124410560) (lf 891820490170613828) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 134154378182736) (lf 1006706695)) (node (lf 130304007577771) (lf 9297942718657935556624) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 954868681635692608) (lf 128107132035209) (lf 128107132035209)) (node (lf 138554371817700) (lf 1153049057083326472) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 94567664820356) (lf 10939924496) (lf 94567664820356) (lf 94567664820356)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 136905641074869) (lf 82473304375316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283269) (lf 878297596123529256) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308769138242388008) (lf 9371720700947792756776) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 107763145932836) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 1116998271643877440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744817) (lf 8265006131814288850990) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 2097403) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 16376004724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 130857722298476) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 9371846788543219826704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315431437) (lf 9150548940839411433544) (lf 7315431437) (lf 7315431437)) (node (lf 140203773452463) (lf 7674593209172499939340) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898509) (lf 1134996725959720976) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 123157516910646) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 16845471756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440148023) (lf 9002947938064399990804) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237129) (lf 819749701120606252) (lf 1237129) (lf 1237129)) (node (lf 1564827) (lf 864783494948585512) (lf 1564827) (lf 1564827)) (node (lf 15101305041) (lf 138004279984232) (lf 15101305041) (lf 15101305041)) (node (lf 141304224653501) (lf 1044931881714122790) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 46734143692805) (lf 8265006135112823734324) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 7305586267904576503816) (lf 16040911015) (lf 16040911015)) (node (lf 3277079) (lf 140750642249784) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 140753998102584) (lf 1204363)) (node (lf 128104984289445) (lf 109960827043856) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 7896071254737473241142) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 936845488643768328) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261177481) (lf 3277173) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746023) (lf 116559507521576) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065159878) (lf 1135024762163953750) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880275) (lf 1153035863212032012) (lf 16577880275) (lf 16577880275))) (node (node (lf 11879456909) (lf 13422362691) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 117661971955796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1130512368188047382) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 107762206408726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 13154607172) (lf 1990891) (lf 1990891)) (node (lf 9445881521099197104318) (lf 8707908129171172032550) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 1153056757691367492) (lf 9463472261)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9150593966940080570422) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1153029265873731592) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020038157) (lf 3441021) (lf 3020038157) (lf 3020038157)) (node (lf 106114751766673) (lf 136350985551916) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 1130493675550572552) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187076642734132) (lf 140747018272782) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3556941843) (lf 16643981379) (lf 3556941843) (lf 3556941843)) (node (lf 31339772813353) (lf 16912449648) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1098968477287219236) (lf 1728667) (lf 1728667)) (node (lf 1693419988130267192) (lf 1153012775078117412) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 6641602578041397330052) (lf 1008906383028650038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 9150593961442522431532) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 16846028880) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344150720) (lf 13288996934) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 9003056057440805912656) (lf 1543626759)) (node (lf 97318390243469) (lf 810727105280507920) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747592) (lf 8265105220901695832128) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 792711609138135052) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1215980696489771014) (lf 774708755769425936) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 140747891343368) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 134705544077493) (lf 747678905762365460) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832446984199) (lf 900812295390167080) (lf 47832446984199) (lf 47832446984199)) (node (lf 1007677) (lf 7084360464600666636328) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 127554355527716) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 963880284506996808) (lf 127005338443943) (lf 127005338443943)) (node (lf 17248559281) (lf 8265105211006091182126) (lf 17248559281) (lf 17248559281)) (node (lf 7047274535) (lf 140753058881640) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1071984266475061352) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 135256305746036) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 9298113855443775946768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495254455284170764) (lf 9298276015816687157320) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 62129856946281) (lf 11812306956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389073414974177288) (lf 11544059948) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460757) (lf 139650191573046) (lf 134702859460757) (lf 134702859460757)) (node (lf 65427317907479) (lf 1130538755796418572) (lf 65427317907479) (lf 65427317907479)) (node (lf 113038991888536552793096246) (lf 134150351650836) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 900812291967615016) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 135251742646390) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 936839987327336486) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338833174537) (lf 123158389456992) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 900818889037381684) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 738665109437841416) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 1062963868517138488) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286739) (lf 3195173) (lf 15972810808) (lf 286739)) (node (lf 57727112224777) (lf 139648916504688) (lf 57727112224777) (lf 57727112224777)) (node (lf 954873085387358340) (lf 963869283820683316) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642281) (lf 792724803009429512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9740205152082650513412) (lf 3342697) (lf 1153055660595642472) (lf 9740205152082650513412)) (node (lf 97318524510351) (lf 1134986279256981520) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730823) (lf 9150593983432754987092) (lf 16040730823) (lf 16040730823)) (node (lf 1657386792662171752) (lf 882782497342423052) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 12080930868) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 12885819456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 140747891392526) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672215) (lf 792724803948953622) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 156134677839884) (lf 1135014320024813612) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548349) (lf 9150539916047970631720) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 2056248) (lf 942147) (lf 942147)) (node (lf 14093884496544902529086) (lf 7674728331454972461094) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 1153035866970128452) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 136349106503696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430036103) (lf 900819988549009462) (lf 14430036103) (lf 14430036103)) (node (lf 1117020816129425608) (lf 1098975075229401096) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 138549740404776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 9298276029010826690656) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 66528306159701) (lf 1153051256375050252) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114910844559497) (lf 14362632278) (lf 114910844559497) (lf 114910844559497)) (node (lf 135801968418967) (lf 139652204838996) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1130538756467507222) (lf 1827037) (lf 1827037)) (node (lf 9372063017957162926262) (lf 130851950936086) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414894044026257412) (lf 963877534721294388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 810742498443296812) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1130537660042870852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358969569) (lf 1441848) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 130855172161606) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 774698308261478416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 1144014369366868022) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 8707800026287440527368) (lf 7584194661) (lf 7584194661))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 864788446912512144) (lf 105564793733166) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1728595) (lf 85221278416904) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 127552879132686) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 16913031292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 6641602578033813061672) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 138000521805862) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284712) (lf 1098975077108449316) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1368103) (lf 1116999922186387510) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 9150395804158429397038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 16846258284) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 1062963873080770640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 9076897076931306881104) (lf 4765048839)) (node (lf 130304812884133) (lf 819734304535265296) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 9298167925027583557696) (lf 1663115) (lf 1663115)) (node (lf 62129856897071) (lf 792723703766220812) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 136351522422836) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 137998104985612) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 882786895388934164) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159239) (lf 92366493253667) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 9150395800859894513704) (lf 1564861) (lf 1564861)) (node (lf 23623114846) (lf 16845766712) (lf 23623114846) (lf 23623114846)) (node (lf 14020088513050675347516) (lf 17181212708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005338427527) (lf 963886881576763476) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 1135002771931398190) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 140754334695542) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 140753327489132) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1062977062656868408) (lf 1204357)) (node (lf 97318121824421) (lf 1144052856904466556) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 91268592222216) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11342520455) (lf 3342703) (lf 1153056760912593012) (lf 11342520455)) (node (lf 131403519221927) (lf 9372080975723843518480) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681671) (lf 1144030862041284692) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792527921232) (lf 107761535320076) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 116561655005256) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 16845537300) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 96767090032662) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15033958544) (lf 954870335063883822) (lf 15033958544) (lf 15033958544)) (node (lf 8389140541) (lf 1008898683024703528) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 138005084799032) (lf 1990885) (lf 1990885)) (node (lf 141304358953199) (lf 114360350015526) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 134153572876356) (lf 2483101701)) (node (lf 1400875) (lf 6715371526736136437776) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129196200) (lf 9127264264) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436416017) (lf 1144050653250650224) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 792724803412082702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 15033720928) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 138552827412566) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 138000521789476) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 792724804888477732) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517145063557) (lf 1135006073083625524) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 7822284272944942678060) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 13288824902) (lf 7047258181) (lf 7047258181)) (node (lf 141304224751809) (lf 134152230699064) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 127557308317776) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 7822203192758487072784) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 9298059838636526469184) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389500973) (lf 129751499767816) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 123156980039726) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 10402988040) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028021) (lf 1153049057485979662) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925125) (lf 17047249022) (lf 12147925125) (lf 12147925125)) (node (lf 11511308769138242404404) (lf 774711502401011752) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 140754200477928) (lf 1044925280483213348) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028280) (lf 8264961095818015064110) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 16846340214) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 15570698344) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 134155988795496) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 7822284257551779889168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7315529797) (lf 9372062987713613070400) (lf 7315529797) (lf 7315529797)) (node (lf 140203773485231) (lf 1153011673955860492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783705509597364358) (lf 1008895936393117712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 109963377180726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 936833944040112140) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440377399) (lf 107762072190996) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 963870385950048390) (lf 1135014319756378152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 819747498674798632) (lf 2056381) (lf 2056381)) (node (lf 15101321425) (lf 1441947) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719069) (lf 96768163774502) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8486285992611741450374) (lf 1008923977362178134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 819754095744565300) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 792711608869699592) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 140753998577782) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 140753326932024) (lf 1204359)) (node (lf 128104984289447) (lf 98965710602256) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217821732469624815622) (lf 1144013269855240244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 96766150508552) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971431) (lf 100066832859176) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966907023) (lf 9150593984532266614870) (lf 14966907023) (lf 14966907023)) (node (lf 16577896691) (lf 114358605185036) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 12885450816) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508503) (lf 136352864600136) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 1130494776001740822) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 140749300744214) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 107214061568046) (lf 1368227) (lf 1368227)) (node (lf 499757) (lf 1134999473396514856) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 1130512371275055172) (lf 1990887) (lf 1990887)) (node (lf 9445881521099734106334) (lf 127554489745446) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1153051260133146692) (lf 2483200005)) (node (lf 11611234443) (lf 9150341744470226436112) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 963870383332311094) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957195) (lf 3375485) (lf 1140957195) (lf 1140957195)) (node (lf 106114751783057) (lf 117659287601196) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192777) (lf 698136016694919176) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389300) (lf 1044931880103510030) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 917571) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 138553498501216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 16845668388) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 91270471270436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229502117) (lf 954870335600754742) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 8265096202707324796972) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 936856486444400708) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 135253889826896) (lf 1543577607)) (node (lf 95119232770189) (lf 7084360451406527102992) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249747652) (lf 9150539929242110165056) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930598572) (lf 1153051256106614792) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 9664225296) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 139649654702126) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1130533257969762312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 738671706507608084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087049461892) (lf 810740302842593320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 7379481348182792060968) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 1130531060959739942) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 1153029267752779812) (lf 1007731) (lf 1007731))) (node (node (lf 88859811120685952352403462) (lf 1135012670153392192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559295) (lf 864786793483468846) (lf 17248559295) (lf 17248559295)) (node (lf 7449944167) (lf 1130533264412213352) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 16510222454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 134156257230956) (lf 11208417415)) (node (lf 1433647) (lf 8265096187314162008080) (lf 1433647) (lf 1433647)) (node (lf 1495254455284219972) (lf 9298122893429356281928) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16040911023) (lf 1153012773467504652) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 1135014318145765392) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 12214730806) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 1130531059214909452) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260759) (lf 127553281785876) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220745) (lf 864785697394393132) (lf 1220745) (lf 1220745)) (node (lf 2056383) (lf 9150449844055423057960) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 138004548419692) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527069) (lf 1098975077242667046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833174565) (lf 1135024764781297750) (lf 31338833174565) (lf 31338833174565)) (node (lf 6778691653) (lf 864790092018352180) (lf 6778691653) (lf 6778691653)) (node (lf 16577781959) (lf 1153003977105915912) (lf 16577781959) (lf 16577781959)) (node (lf 3293463) (lf 13288128568) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 108864805060676) (lf 1335435)) (node (lf 128104447385737) (lf 116557896908816) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 11812274184) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 131403384938639) (lf 117659019165736) (lf 131403384938639) (lf 131403384938639)) (node (lf 999913480043151502) (lf 1144031961552912470) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940557) (lf 13423370312) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 123159530176596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 10403102742) (lf 778315) (lf 778315)) (node (lf 9372063017957968363734) (lf 108861718052886) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29140078370853) (lf 819754099167117364) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 16845930564) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 1153049059096592422) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 114362497499206) (lf 10000343173)) (node (lf 15771984011) (lf 7084324422609508073488) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 9298167919530025418806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787))) (node (node (lf 139277) (lf 3473789) (lf 139277) (lf 139277)) (node (lf 106114751733905) (lf 138550008840236) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101206729) (lf 747682759421771784) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028083) (lf 107761669537806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704425491) (lf 16644595832) (lf 5704425491) (lf 5704425491)) (node (lf 66524279136309) (lf 17046683760) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 141303956300021) (lf 96768029556772) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412526040113757855906) (lf 1008913531129298998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 9298167914032467279916) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 1044943977013116998) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 1153049061915164752) (lf 2617368583)) (node (lf 130304007577765) (lf 9150395787665754980368) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249731208) (lf 9150548936441364922432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 138554371768492) (lf 666609714423037964) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9961448974183116652550) (lf 878296495001272336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531270608053633044) (lf 140746616168456) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9298276040563618513108) (lf 91269397528596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1252030384766599174) (lf 900827139132686376) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 516139) (lf 7379508369780556333096) (lf 516139) (lf 516139)) (node (lf 2089183) (lf 1130538757541249062) (lf 2089183) (lf 2089183)) (node (lf 2056435) (lf 129753378816036) (lf 2056435) (lf 2056435))) (node (node (lf 100616656707719) (lf 109962102440008) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151792) (lf 1008901981559586862) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927751) (lf 140754334580840) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 1108013063494090856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3342691) (lf 17181868148) (lf 1122313)) (node (lf 11142328850567594852390) (lf 9371900831738748370960) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027415751) (lf 9372062992111659581512) (lf 14027415751) (lf 14027415751)) (node (lf 62129856946257) (lf 1044931879969292300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851340) (lf 13087637548) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322458773) (lf 109964048269376) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 140747891376140) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 17181081620) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 156134677839884) (lf 1008913530458210348) (lf 156134677839884) (lf 156134677839884)) (node (lf 1400987) (lf 9298059825442386935848) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 138005219508342) (lf 942181) (lf 942181)) (node (lf 9445872513899808129212) (lf 11140530214) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57728185999399) (lf 1144037461594194016) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 9150485879449511854132) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 1071971067906097208) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p36938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48163b687b4916b0c941958384914b20dc452487b916a21ec2c441f1832e07c2901c4450b8648062f6862aa3ff0074069519383260164045c5e52325022631b865880030224000808aa3fb111431351d9a3b219528fdc23d070947e60c985e5063207528fbc2170c5147d60c985e703a947ce18684f90e4947c6147913ca3df01340bc51ed8b9a1022443c8871029227e189873305ce203444f45198a32021a8f5c8b30fb2021a8f4c26104a60e128f3c8691025468e2f8878f234647962ce867aa3c716ac30951e18c26477e20a91dda2e222028edc65723b3167436f45198fbe20dc42884148a2f145c2988518a3af132c28a51d58d2e17342d351cda39a0582858c3e92161474e02b81610006021a8e8c031010d473e022919c910f20dc443860ea39b0c2c42651cb8bc613fc20b516ba382016c44280870fbb21a43ee43398bee01bc2154337866e0dc419c5147832245aa44fc193228d1f8e44f87e2a393064c0fe81d32306021a8a3c5dd00c607523fac193025a0c4c0ea816110220c2e44687f482ab06bc0aa830786160da418350fd8ab6106c28850f380f643ca374c3c121f91b8e3849146837b065402381bc8cbf1ba42c786e28cb7197c2c6865aa38f1d4c06091630c9e471612688bf103b225c40e51c3894a127405780eea383176c30951bf8ba207128dec4e70a8546ee34b85cd0dc146e60608e98a36f0ef419851b5a35a413a8d9c58b1fff163433d4ffb9ff63ffc33e8ffca363414c827867d20a146be41b88868347064401a8245034546b682a87331ff146ae05380eea353029c06751a7a1a60e1434f82da8e4f1a5c37247238e46165c3934fc99f8e3f2433e8fc4a34b065c0f9c5f903e5456e1dc915a881b0fa42a2840c9197232c414c8ad1051468e2f8878f0e4146861368275046e03328cfc7210e3e0cbc289519d814e03328cdc17d0199466626686a2913722d444d514fa29e3f3a8cbc199046e009a8cac78f0cf5464e18a81d4a32300642d3518f8bce10561f184148f270a443c9867aa0fb41f4399900aa31b0f8c0338416a317202444ec88d113946261678384a30f1cbc8025185832e17d42d3518390f21f628c0c557093d45fe0349168a2fb45f453086ad14b145f635786b314f9201e40388b50fb545ee43c8880a2f308d41504d119b1e0b8c6885177917a217e456885ea2eb19e4077849ea2e7169c3af869d0a8522e62f4862891570eb41e447cf91721f3c43685668fa31f444555171916621228b7c19103451d9e3a987668ecb1d4c3b2516d8ebe1a642a1516b85c616c401b81a4901b0d4440688b3105945a611a80ad01dd035636d877c81a3034400680d4a2bf457c2b351678eba157438d879aa2670eb489951658dae1b142d351638732193c3b551618ad2457e1e6915d90e621d4420515b846a0abc15351598eb615243668780a1571924855515787761e728aac4650ec2157c336879d06e619023bfc75b0efa1dfc34b85c70b4d1f1602684068f8700243e287c2a2a715a43c59151a14a21aa8a7cfa70e623f5a8a6c3c10f3d452e2e282130c5545262d881a2a28f0efc3cc514587ba0b1a8a1c3350a2a0b3c2658156a28313942748542a27f15840c7513d832e17bc10b81ee852b02b414a80eea2770b5c1c251398daa1d3289bc3eb089217b42155135859e0cca899c38f079944c688c882ea25f0e941d381c48f3f1d743cf4831911a20c2896c3e9081944ae1f48195009e009a894c2f505f60e12893c5c3080944962e48404a247172420647ed916a1fb2890c39d031d447e23f84850a12150a88ed1191105446e2e8804f0811446645a8806a22f04c41c251158aea1312059c17d0165444e078818e85170a2c1428384a21f065c88751118356009a885c4892215443e0f885ef0bf6116a886c01d02dd442e24382a6a2131d740f985f50bf21e7a883c5f903e144160cb81f2a20708d415682a6a203052c0a88026a1ff43bc2b450fd8eba157c33c879ca1f7065c2fd81f28fdf22343f750f98d2e1b7a87bc547074a43d63ad877e908f22d442350f38bf607c2431c8c710c543c63fd886c903722ec40d50efa14e21b2876c2b307bd43ae1cf90d0a1d3189422f50e7904622b43fe50e58c4a1d3a3ccc75d0f312246448868aa1c708d415150e18bd6189a86fc1ad04d918c62e086e10b2e189a317c62f0b1618c286ec7d51181436e05a90d98c86434286bc5f10e41231645c864b0f9e2256449868e9123231446388908fa71f4c44a50bf872e42fa86ad0a5116d43361c990cca1a706640cd8384a1a308d413850cf8c0e1a323b4c7530ed143363a986af0ed142ce1d590b2a19720ec3fdc8bb0ff5432685c83c8a18f06a41d1826aa18b20ec410c8bb1041430e1f683ef0a8543062648504a15342a434750bf8c961daa85ec2cf217708d41d18384a173429c41d50b784e206a416350b5875a0eac5e550b3859a0c7a858c5cd08152346402887991662032421c8d107921f5e3eb88428f831f0443c8588903f231c40f50af899613ca856c1af045142ae345876b2153224c853c8bb1171429646388c4a1470e8c13650a1879a427e46288c7107142761d6909b871a0f3405e8801908206143eac7d51001426607f90978ff622ec3f343d1818a02fc52443cf87a20d5c1e75095871a060a849c64106fe150a848c4650939) (ReplayFast.packedGroup 6 0x2134185805f02ea05dc7a68f051db20c4c951c12d02bd4a862e085eb0e8218a294fc3bf07094a762a38778a537204c0eb522380c6488a94cc54509e14a5e34b873f24994a564409293a2e2463a932c5af21663d942ee81d524a21cac39988791ec63d9c440869724ca49343408f60a477053409c51cb8b5a1ccc30945b98b720fea3e3c7c701bd46f616783028c2f3ab48de91cb247605dc30b8117007a4a147ac806125263b647a68f37025a0c4c8c7884d0616057a949c1751e0948ee91d806d0c2e00f408b80a1042a3d0291dd1cb237a05d47a68f051e6e4a2c189923b1eb14a46189923aa39701bc91f91bd0c2e00f408b91cb0aae4a3e25191d5815603328e5ca1d1eb62c4c25e8b14a37b3d6c8de91cb23a94a1610c806d014148be2f58741245d47567ad91d50b8612844508f40a397185c01e806f250939ae16a81388fc7472c79f47c78fc61f1a30bcf5b0c2e3d542388e6aa50f085403691c8a37b46f403791871eaa10ec7ae4617a50e010c0bb916b23ee185620484070b9a13ca2bec6170afa1852946c8810c194a2e7a68f5d03fe3cda944c4ed21614a1e0378043250b10ac2c58408a50701bc8c352818b86102293fd27f068a0cf4573527f95f20d2c56c527d88ce128a932c5af0c2148fe2f9842aa477463c91cd1e7237d48de3a886970e9d48362e48408a3ef14c429c849ea3db0ef419951d59eb210d47ae51cb9e8607fc79751c9851e471e2fa81eea37b3d642178f54a2d7149c8b5519f8bf610aa8c3c5ed085545ae295849ea2c70fa491f51498bf2467a884c44723d943ce02c91c8a17f10e48b550ab8ea642aa859c5dd24c9424e2f891bc918f016491b48bb8732471a459c197221122b63b09092914317a491d46fd862a1bf244cc0592471225e2df91f6911b0fa48ea488987c6472a43fc06721e521f6396918690eb06448a448738ea6458a06ac75b01a921a60949144834f06440d341a1832206820d2c1910349219e19d90b283af064c0eb41cf8326073a20bc3e3082d074e0c981d283a3064c0e847878eaa1e1a3c6c7550f191e263aa87888f0b1d543c248458ea642fa20cc3e308311dae3a9876a8f171d543c54803908a200a3f5c8450fd5216643a8872906f21d442c47cd906e1f323e5c8690f95213e434884e8fef21a43fb47e590d21f9242bc89710ad205e44b88168fd3225c3f44823915a208a3e4c8bb0f910d9645d836490a722ec4294695918e1a5231ac8c70c6914964638524904b231c4124865911a22823dfc8b30f7d1a5644c86948c6b222431a458990fe162241ac87d0b11149643285248f93219c2924365906a0d92004c7c900111f1e3e380088f7f1efc00447cb8f9600223e6c7cd0011476e3b685c723b547d6030920ca37f019c8fa433987d60ce28ccc195237d16de3af9198834716dc0d1518f80ce463a8a3c205228d1f161f487c4a2af1d748ab512f832a44ba892c3e92249448e1f49122a24f0fa4893514b8bde452a14ac073052904e60bd81388d471d7c3514241833209023cbc75d0f2d1e6e3ae879a8f3b1d743ce41ef832e07ba0f6c19703d907160ca81c4838706540e141bf832a06fa0e0c195038107ae0cb81ea880f0fa420346418ec219023bec75b0ef91dee3ad877a8ef31d6c3bc442b87d610aa16dc19b05b5135e1f784d68f031d6c3c0527b87361da2204c3e9081110161f48404a20f01dc883514d8abe4532921c5f72485484e0399212a2cf0efc8b350fb80f643ea88dc3e9223549e61bc8373066549de013859903dd49d62658510a4c71eec36687b883ab17740c9926303a949ce17b838484eb01b40cb8215051a07ba137c26f06d609d2938c52b094547b602183eb23d949be33e860ca4db18dc32a526b8b92487a934c2c721760b2285ec3bd2179205641b8814a44707fc911524d8be24932933c6372121227e0ff889ea4cb07fc398808b24c745ec3095107832e0cbc88352618a72146a92fc4dd24bb21b442ec8bb10b9496e86583c6a4b300740ab52578266150a8ded1e50e3d13ae27591bca4ab064c13e81d287f70f841fd5253891e150a928c19303a9488e0c985dd2445493e1d28384a49b1e3c38f41f380ee065c19781f2a497176c20a524981d6009a923c0ab0a85477e2ed91dea41f18e42a151af8b8e18dc3b686548fbf46bc3ef514d8cf24532286c50d241d491640a8589106e21fa24bc4970a85490e1f580790a1e10aa3fac0630fe949060b58336a47f013420446fd83fa01642f2872f0df9454e2a89152a47b0edc19a523b844218aa91cc2e70e5e48da252c3e90b86010c20444a1894214cc252523783fa48d618a880d01151f8645987e0911f19ac40a8837111d20ce463883306c947f62f691fca467047413952318aae15ea917c6970e3d02262df8088a45b0b9c26d8146a1e70c4c8fa48a5832e43ca37ec08b0d261bf4452881489ef1c3c19b44f589ea14a427b522b873e09aa914c70f0a2d102e1f4840aa44f14e429985108fe322cc3f85225808a055a911c31303a9488629c8510a43f0fa40248408a43b09dc335521b8bde18a290cd1e901a1022e0c9808aa42f170c3145215825a0582909c28d227948462cc859b004d479e8f3884ea3fb170c8fe520f8a0e150a8f5c55b0a8521268c791eb109148362ef8414a417011406652098dfe169a903c55f0f3d)) (q (ReplayFast.packedGroup 6 0xa9aa0cc6c70db2169aa0bc551282b4ceca09d1510acd1bbe37786a70e714cee1d9933aa823501ca07d0f10acd5036a03940ba1e215a2a04c56b01fe1fae3f58876849f14e429985148497093c1ad824aa4c3156c93084a6a80f0e5c05e8184a80b15445865403887a10ec72a5035a04e38f42209034a80317fc113537786d60d9c0ed9376a7ff380c7b482011e754ff62e781c4a7f7076c11153f983be088a9fbc67905490aa6383855d0f350a96154837305494fd62ad93f382ca14529f8c70722994fbe0ec8336a7db1bac19953d38e364f4a5ffd3ed17fe0d0c5f553ed86920cec61453eb83b249e415153e98de243029f3c5590f4e0f043ce53c78d5e0e643258767117a22fc411881d278d4f9684f8788a7c719840e383b905454f862fc81ec917708c445d53df89a604e29eec19f0696181c7a753db874243d29ecc5290a294f5e03981eaa7ab229425053b1a76222f29e9c16b06694f4623380b2a77f172c0e0536182764d820c3c397030e1ad440188c3277d4c5687a85c7262a19628f2c59723c94f3e3678302a79b157c8ab53cb8b9606fa9e4c7090f354f1e0cf824906c60bb29e2c6690f0d4f0e0df85cf0b961e0299dc55126754f06118824ca77f193c3b353bd83b6009a9ddc42909414ee63d693b78d9e1df29dac6610f154ece28e84e0a763217c270450582b214129d7c46701c602ca9d6c1e3236d4eae3e58834a6eb154c9ba53a98d4a49ea9d3c3af0f114e962e38654a6a3181c9a853a391864d02849c331066605ac8495351861a07241a28f8126fe4042449c3950d6a1da2448c8910d16147c9a88892a743158c42c88aea73f06a41688300a73b190c139539581924e529cdc235056203a433c83c1054d4e660d48300a72f19a43c55395818e009a9c9c2bb272306a4111538f859e0c129c6c6cd271143268648768a7170f2485cd0b90ed54e261d387ad270f151c3be4837906e11da465c8cb0f114e160a984f2a707181c39d53818b9a10229bfc5f503d94df6852878aa6f7133c09c537983f23dd29bbc0e505412186401886091631f5c45853758de21e229b9c26b0b96070a9b8c6070d1d4dbe1cd86430ed54db60d4936926d71db4136536983520c0a9b3c7d30d194d962658512a6c710942d353618d4a0c129afc1c906394d761a28fa8a6b701cc01353598cd222429abc42702d2145a9aac58f1e114d4e42c8562912322443c5535190a611ea9a7c0b50c8609c264dc6f30df2326a9a6c51d09b94d2e1bc826ca693132c277534786e609b29a2c64308ed4d0e3568768a6831ab493d533f87720a9a99ec6f90f114cee3798788a6730b344195333a66611e20c3c391018a05140c353378bde07b299ac47b2667215c3ff4837906e2302998c5cf037d4cbe3569076a65b09ac995c2390ca94ca6279932789de4c96026920ca647171c3708f098b3a1952705c1d9054137d62e281be9be73c246fa806700ca37ca6facf091c16018c6fa4f0980ae016402d8f08a643171498fc04103814a0e22692828fdf4bcc17287eea637170498d531d8bce074a927c6e50dbe0b3c927413182620b6a954c07325514c6e2f493198e8a18a298bc5590f3516e626d85b8a253003405691290385471e03991c6a62b167437251638b86458a989c04703814bf62e892fca623002c0e1530f8d360b6a986c5d1009e4afa985c1c303de42f40f853098fba020a983c04b0b9e0bfc0e153058092101a981c5d1009e44b2120c63f04814c062ce858d0dc945160889144a5ff02fc00052fd809e102a0a3c14703494bee13e92b2a5f313ac89652f78b86113c90f5289809a4a22960c21325814b962e192e4892f124424b52f385ca4bca97ac5c10e8a189a974c5e1005603cc97452f38b760692978c43308294bbe0a98304a2630b3c19a47efa2620d420a3c7ef028d4bb60249280a5d709dc87952e984fa02148c181d2a5cf048416452e5888a1022971c5fb03dd4b8601c82e303494b7e031831324a14b76218806523c14b6e2e781c2a5b300ec21881a5223a470296bc2cf077a0cd296ac5270a294b4e1d190d0a5a3054c85752cf82ca04e2966c21f008201b496052cb8b8a0702964c4cb23d54a4e9498804a58f0b8c8a392c5a2620d52961c5e90c4d4b062f785c5257f07c40f781c3217a070295ec5d103854aee2e881c0a57309740e052b78ab6144295ac06f089a02823f7c7ef10114ace2ee820103a54aa614f85f52209471e14f91c69d5b0f740c7415f82be3ab2953c3b707bd49962b387c910d9057e7a0815f081e49940368215239212827b2c2cf06013d8e2fc81ee9ec30b5c2db415f82be3d023f8c23d0b4d185e29885390945057e0af872b24ca01b410a81772392065c30b92a91eb23d341f585fb114a1cc4399809702ea3d947b18f67064a1a5c38f8791094614e42338139004d057e932806d042a05dc30b842d1eb64a9c9548f591ec23b642d788a50bae1a040ba860d061a3c14440805d025a1fc40af52b18daa1b4c89652af8a6e150424f4f619e8247247b052ad89da44b28f0c5db0b5e4782955c5950ca94aa67ac844d1eb94a963a18f4aa51717a42df8628a4cb3ab479b861724ca113421692a51eb1499630b8f5b085a05d479b926525163d349488f04a4cb05d4216805f25163d347ae8f05254e0c4c93252a79eb2111c7aa52a5a31e) (q (ReplayFast.packedGroup 6 0x1fc686987f10709547e1d58af4aa3b01cc0f8551b845e09caa8cc2d30709545e2c7858b0e495456a6f8308aa270e1486982390b4d51561f694549f2701dc4594ce399c63e4a8fac88122e247d2a88c69d0b4d543e2af8796aa1b02d4081550b80da07aaa84c36304fd541e33a85a6aa0b1c4c2d35503a26620ec8539501871e53aaa7fc4cd09dd53f604f845ea9f71c248a654f9a4f653de09d86a509e953d605a94cca9e71f5c1e652b9808e4ae2a78c83b29df1feca4754ed8c9212d485494eb8c921daaa74c15309e9539e46087d5291d53963fd9406a9c7211486e9406a9c3169c38681e50665537e1bc8272a9bb1aac43d54db8276060aa6cc26f04e608d4163470d8e061c342d354d7835208b2a6ac55b0945534e20d8516a25305f489454d1876a4d62a3ec42f23bd454e3aa9152a61b08449864d018bba34029c5c38f271550ee02c943aa5b316f496c52e980be4ba28f0c43123c14e5e1da9396a183153c860526f8bae49ba9fcc5bb28f94bc602d92f0a7a70efc9e953f589a64fd29e3c08f27f14da61a593c6a5f70e8c9b44759808a47523abc05925f51a563ab86948c6b1d6431a54cf872e50ba99ec3b32679529e1d294a6a99b0e6c0c247058abe1c12a41c06f290536262f88d88a8ef085ca3b531d80ce4c729bbc2b526ed16e601c85b8912f17bc44b488980ca222283ed07d0e5a1cc480454858b965212956c5cd255951361f5944ca577013c95d5321843e4c82252c4530949467e03d919ea333013c8cc54cb896215a2a64c3cb219650baa63d11b24d609aaa62c57909894d861cd87fb214e060c9b0927aa9870e940a986db060953060ec91b6a67b154c99e54bf8ab20efc3cd54bd87160f1aa5dc5f70a0e10aaa5cc5510acd52de36a84f2a96b0b449ad54b3a7e252c63de86e8a95f153c2b34cf399ea33cc2a154ad86e60d9c15d826ca9570d041e754a98ace45468a887889c170ef470553858daa4e12a53c6cf0ef552961bc8369035209b29adc2a3054e029c9ad54a387464d2c18154a1874606a49a59368a93f0e3c9a147058ce61c143cb549d8b8a09caa4dc0bf29330e6ca4bc1851006230c3b554958e0e1d2aa49c07323495236a4684a2a92319b42d3548f817e0612a46d1ab00ea1272a45c6c30b4d48263829208a91301b410a80a0a90f010410d93bea90b011c13481c4a39f041c8e751ff808a47fc91252b380b24acaa41c44b28d54ab602692aca4df16ac93754818bf207c2a3fc44d09494c3603685f9261947662e391d8a8fb0ba40d2547986260752a36c6cd0ef95196038816ea5c336bc6ce842f1b7546460ba8514a2df00ec2de916e9beb006c8c84dc98b7a4b826c4c6372329355638d851a9aa343fc3b54115822a35ba695cd7304123592677cd4503fa35920dfc0471aa104566e28cef022a06fc69a8cba837f04540fa93bf009634ac2df825f037e34e62ca8658837f16fc12f81bf0c521b3c32d4115822a07d46e485ef23920a3c00d807728ca07b208ac5370cc207d4a3b81150a8234e46a4c449094534e60fa81150a8214dc33084a69a63013c9df4d2b9a6a07d41b6837b19760c1412f8df499df34ac6e2411599de01cc08a4cd380e651b208ac11528d9331e6638d391b11331e663947919a534ae69a8ccf1b8208246c24cbf9a62334c65f81ff198d32ee6958cbb197e07dc6634d319aaa51f2695cd31040607f46954d319a9207e46984d899b12081c6984d39841234e2a3ecd89040235226aac20903fa3552a3cc205041232ea69cccd3040634e2a3bc5ef28c551b60be828d01dd35462e58269038134d6a3c8d8528fa113469a8d6f00da51b269ac1f51aa207dc6b794771a6951f60fa947d28fe0284034806f1ade16fc2a0853711432284253547f824635baa3ec1f528fe51f46c2547f8b7e17bc04b862aa8fb010469a81f71aa151e66e094791add51ee22b80a0a8f307d4a3b8d35040a3612a3bc041277d51660bd817d28b151d60bd817d0b3e168401353bf84be4efa0a3c5bb05d2051aa39c5c5043a18aaa38c0bd12e128f60628a3ca8df0dfc1b6817d019a0344023826ca8db150429b921323e2129aa35c11b007a0282a34c2211add51360bd817d032e01ec0134cef851a01cc8e48cee810b07e404252e382f605f4a264d018b5608043084cef8a8214dc65b849c99c707ec7ad4ccd87361daa65bc07b25c532ce65b8cb301e603d46664cb3996603dc6774cb7996e338c07c8d00a8cf0f140c754658c6e0dd41bd85bf251646143818334a8c716fc31554618e0e1442a2fc5e7083151762f387f4a8b736746e084311b5d51662c88593004d515e2e4804308a21022a2ac3eb0939514e0b594518e1e0cd2a27c7a10ef929060628a40a89b06540208026a8971afc351544982d605e2a23cdaf08663672a0ec04b283951163ed8082a88718dc8c2544187d20fac22d543f836a09aaa1ec203010d50ee0fe8086a87316fc32c521182f605f490854378b2a1972a1ac31516b500062168000a6134c2440554338bde07ba447c88f03a533a6a19847308de33a2a19ccef08ea366206ac549074a0352a18c5fb00f64c32a17c0c5030950b60ec822aa857054c0bc542987de0fac28954278b92171c277431b87560c6ca12c3cb105320a441e54238ec2508631e8542a83f06640cb82a0a83b0bfc9fe541b8476) (ReplayFast.packedGroup 6 0x3ec227ec7a915ea0ec45998b3924c24ea43348b29214a3c4c7f484fd0f1557b6a85806d059e585207acdef1bd203d470e55d78dbe0c0aab0c53f094d35161d1879907be3514894c1a9044644a4112549783520e8c1cd949725f60c04352813b2ac1525e1cd8379294a431c3219496a25306a41d195ec9a8b2b3caeb87991a893596b128d669a8b03c4167833102ea0ccc1d183df02ce05c40b5816306020c1494b8aa11a8a359c7b78fad04fa35926a2c1b701e2589489496311a8a24ccaba563183fa37bc13e8e24a25344a407756259a8e07f46625537859e0e8c39f9536a7530e6c1d187f9116e060ca6693a90ed604ec05a83050c860de4138561f917218a4b0dc5eb0f3d58468b491ab04e1575eaeb8aceac0f362428b55d78f32575ab02c1c9068a3dbaaebcaa12c363dcaadac41b227b156c24e4d63abae38524f7c55b2b691e66b03961113de065c3cc82cf15420f7489e83350bf207bc00d807300da0b3c1d18d632c0a18a4b0ec1b70b820c0ab02cd63059e0e8cb0587412b020c0c12e8d07ac3a341a6b1c2cf0746358cac0960b2c0a0e145998b3504a2181c72a901304063daab05c2cf2c15358e663825d1ac6587666e80f319fd44f6b0883dd2c0e27bc3cc8aa1059e01dc89e81ef02ea58726a1cd951bbe08146a1561d874605c418081b504a248441c296059b2a377c1048ce09d9f17e403981ee8f33581c4f78cb726fe4f840f593d700ee58943cc8ebd959e2bd45998b3924c219a459486f92119358e6f88ecf04123af24f7d6112c0e2cdcb0f961d13de0f74167833106660e8c0b3816302d605d40b8830506021a5c0db81b504a2358c3ae962d197e0e126b1c71f0b324844aba8d631b2927be56782cf06661c3cabf96050dd60cc41d1817502e20c141808741032a32fcac089ef0e1958be0e48f84ac5b18a445c85eb0f3158ae2f58720ac53586c7c2834516694e8e1cd818310064e8ab13c06901420034077562587ba5842b11c4d70a85587eb0883dd2c3e5872b10c6612799587e567961b1f355876b038aa0a923157c38294910f39586e0e48af49ac70e8c6b1838504a20c0cb06922f03fe07f472a4d6399c207f46b15609876a4dd24f7ca0113de0ed42a99608ac33163c314561785e60e12b0ac1ef0bf205d419a5613847254cab08d60701e20b1ab07c13b02f158367c28e1504063cf2b05d57f0e1958263c493611191581e07882b9031d581616796038e120ccaaf2c5ff2bc958063128228abff17c48f28720a16f0e6c85b55fd807a09aa758cd6f217935966b295fd1d6155d61d183852aea053c8cb55fd870a57ee0389168abf306d432a826cabef4dfc9f08798abeb01b47b155f380da07c2af8c5e90cf557be0bb8300abdb05dc04f83070602170497a92ab294957ae2168612abd308b4112806d2349579e1e29112ab770f04add55e58c861a3aaf1c553272d57861bc8300abb34dfcaec55df88e61daa946c7c1251957768fb8512abb74f8487d81eb00ee145aaecd0fb27ae1282aebce0503f63952aeac38f0ed1574e38d879eaba3071c15255cf8556083c15355cd842205e2ae5d557107557263c387310d1922ae86588aaa78b1bcc9e2427b84f61e1aae3c38d030957162ad919eab871b54aa555c18daa56fe0a98306a91755cca458306a9bf0e8ca6f8300ab070e34ac155bd81121d42addc6750cde54b2adcc41d08b14eee33b802724924eeaadbc301070a06741178246847b08f4a9955b5aa52144aad9c4650cda1902ad8c5f7094d56be20d8458ab3b0e34ace45058dd61412ad6d0c30efd56ae3c095a98d4a1cdaad3d14d2a4e17e415155a5835e0c02ad1c1af060d426605f9098ab431db4183559f86e609caacec3ad29e153261a1838d2991566e0a78300ab330e34a785597871a523aacad11b09e9564e375874aab232ae4a718b32ab1f18943a8558d88361282211c1690846145aa5ac37106f252d2ac5c4a1114a0aaaac4c247033a0c1aa97c19b2a5d525e05a9496ab0f429c3fd94cd0ed602d4ac2c64325a542de85387fb07464d840c194cd24f61dac1bc813b016a1a9485b5583875e53c2ac0c76104720e12abfc3a3036e1b4c181557d80d20282abdc7092a7d42de32190b6aaf3553c0c1557782ee0c1aabac3a3070a0c040da9196aae706dc3698306aae3157c3ce556fa80e2ae2ab6c1a9044909ee1b1827b063953eea7d94b0a49303b4924556b82f60b4485d55698602559e35295658276558e1cd9561aab2060aaafc499091a115aaaec1b5029e0c1aaadd48f2ab3437493d5551903a1ffa5c8d5592aa22e42aacc34d068230f2aabc7fb0305555603b81eeaaa71b7c182555186862db2aa7d0cb0799553641d83ceaa970c1c95d84f4aa930e8c1bc82f304d553c6a7883ccaa8f501c5dd55458c4a1d32a7ad4f506f24d82a7ad4f504e1550e1679360aa8307241a08f6eaa7f157c3cd50b7a16e0c1aa9ec34315e954ee1bc836b06fe1fc2a9cc37906d60c0aa9bc171060927f616986a292ff0c0c182804b038125f64be897f0b4d27ee4fd89fd0b4d54d63b594f3a9e6230aa99c4650c8154c6a758b32aa5f0b44013552d874642ec86982d30b4d54ae1cc864f0ed623043ea942eaa0b1c64a8255298a721272a93c2a32a3a0a9aa92c37905a20aac03a8026aa470f043ae87190e261fc2a90c04908bd)))) (q (q (ReplayFast.packedGroup 6 0x4294412827b106505360a68304a9cf0e6ca7394db873653aa40cc3970ff22064a6d9588ac530e5c1818305033a58a4a6d5631906658c29f6d3ed22255926a0387ff103a19349e056478c9a3a629d9c7f90ffa429442f93b30f155916302868eac8717dc390564187620ed462053ed9c224fb449789332c7d4fb6b198acf04621b3c0f58e092c820b3c1db8b392ade2ccc3fc8669214a207c13f8787038e4fb2b20cb35167255bc5998af50ff242949e2563f8f4a39fc9e6523d859e48f2b1ec3d31cf158ee2fc8720ac731f544675637859e4f4ab18c3972c6158d63529558ac6707ac55c56318ff2523aaacd559280d58a6aa88246ac4b05c41805591840a3dd23b3c8030ecd38460f59591166d38261da8b389bf338246fc82051c21588629d852d09e158763ff881d0495586e2f4961aac3308d4156826c912312d41da8669112139fe3368e7ea12f425c08155eda356002c8ce5587914a129a9bcd5871e864de47105587ab0e08041038f2e9ceb07e473a53ad80d201b41504e2982ce4eb20f5c1eb222526fe05f8e7c83d707ac1d180f1137e0ae40d48e29077208d41ef936d218e09b416986530eda0c1c8e7920b054e0a8401094429c530e8c0f589bf057206a4078961907be57b416792fb06024db436386d9033208e40b88eb303c238a2af6c1eb137e03c41d182b92c320f7c0d4961d0eda54e4af68306ac3b06a41d194a504da528c18082390d8e1b640bb8223045a17bc6fa9104ac3306a415c83a306e20dcc1db83012bdb431caf6961582ee088a9a3d34707bd4f161d893c4ac1738ac7bd81f91e95561e6fd81fb1c0d33be8969303009209aa4dfcaa103d626fc157875b1d6233ba894c6071ae533be0f589bf046a0abc1d183b907be561c3d7875b2ad603c4aba912903360b4cb0585f503e2005400d8cef28860334969560b855e08d41dc915b2a4e16649245587874606d49b5955ca25308d48719587225156c61d181b52bf9561e1d188b9251606dc1365575846a0e8ca85cd6f07094d46ad8871ea03302fc7464e258bea19ea4dfcaa103d626fc3d28d7907763894497893315ea3a962af879d0f3619b4a824e2583d626fc3d28d7907460eec1ef892f12662b3c59996211c4a58b49a88b349cff19cca0c4d7987461b64329877a937f35e41ee89be9bbb560433d49bf954235e480c83d303d61d6c4df8b3516662bd405f8607059e37749d18629243617ac19949bf9cfe066c16789bf1c4937767528ddd23d140666bc83dd126624bc6bc81eb1c4a2ce45678b330cd22a841868b35068a40649bf96289cff0e8c36794a704be0c0a712c3a30d9e529c329865104be0c0c16987510b4e17ac3a54d7983d61d6c1d180f1125e24cc5678b3915422ccc3348e2515ea0b3c1db83df0f5e2cd43038e7f059e3acc849816702c635e4aba4e2595422b3c1d1830d039238947b78345166a1ebc1ef8371017e561a712c1ed26fe542c2f78e251f5a08247ee558787463dbc7388345166a1b3ca538269060539feb0581ef2b0e00540058303019a06dc05f86291cfd582e2fc85ef229d561e36c83a3283218a46b99580a90317acb0c87209a9302fc0c044fd9a92129a0f5c4fd03d60ee488953a98a2e01b4a4041eb89fa07ac1dd91129d7b0e6c0c141eba22613f41db837306e20e8c07893a92b0e582c27e83b72b0e43ec9bf93e127ae07ac03b83d71d79582e0d490c7060257b69058015220a05dc2f7822cab0f4ea427e83710746561c27e83b72bda2bd2afcc4d10e021b0c4fe55ef8736523aaf6d3a9154213f41eb8f7b03922b3aac3c1a92bde088aa9bc7450f65525e0ba8f16a91705d428b53a987a613f29aec679055513f627e911293ff0e6ca7744fd89fa2cdc4ff82af292d280618385bf02ee08b24ffc4fd140227fc1d182af07be1ecc3ae8eb0a2532ccc57a8b350c0e4d726f7c679229a17e4a9349ff89fa0abc4ff8197140207946f787611d6137be167957f074637bc19a8171060a1b0c714c9330b4d37be499960a940313f415789ff046a280415385f503e203c411a8cef003619c46fa875f1ade54b2500c9ff09fa0abc11a951d140254742f78599032e492416881492ad614ec09c81751e262a82500c5950b160e8cafc49ff89fa0abc1d183df22520e8c27e82af07be438c59b89ff140133be0058015074606dc6f74a018cf21eca4ffc3a3055e0f7c71487a9046a0a8487195ed19de2e4c50089ff1aca55ac92486710cee06d40a7948a9c530b3c19995371d6533be871866115424ea4852893315ea0ecc3c38d650dd638a433886772b0e33bc0b895732a5957b60ba8eb31672561e8718661046a0a849d490a515ea0ecc99e878716521bacaadc4990a2d48461cd95869d670b3c1984e299c2e381c18a8e289cbb45a41c2476791861d9a6f7c0cd04d53516852933c8f3305d411144fda2261e6459b94971a8a1e6427e8b369a5737bc72e80f91d65330e293852b094d13f61d183df2bda13f41679211066a17e40f7801b032e330c69553a387465872695c2cf07362cd469586a52ab534ae182813b02a64e8c58f4cc3859e0e8cb0587432b022a846958cc2a4230b3caf683a300ee05c40b181ef06022a842cc85ef036a465c90883851e2733146b382091ae913f665b937f27c207ac9eb8077159e13f45508b3515ea49841a28b290dea) (ReplayFast.packedGroup 6 0xebcb5ac34907955936b268ab890cf05643758866ac9b593488956b386760d0c60756b1869230f2b57c09f02f15ab61d5942f872e553ca17564d954203c4b2680d1017a0acc73e56ab8d2e1c82b54c64327b543b61dc90ecac9b593455c55d3877e574ab53d6a316095936b268ace8d631aa43588588ad4b17b42d3564d96661934b2656a3875a200640083ccad43132426f569f8d9a1de2b4ec03d008a05e29e0d3c12aa250bab4dc5490dc95a66312822aad2f1ea43cd557b877e55ea862c39b21890a6616a94c084830a641205695843a1d42b49c7a90dd15a4616a8384aa6354c459b568f846a434413680472d1b17140e1568b85ae1b042db568982ee04e2b43c28524f106f60cf8e85037a3d2ab42c04103850a0e5d2834b17790a06141835f05015a0e387816b09ee32dc28b567b8b8218a42cb86e0acbf1e1c2a68b290dd605ac8eb56598b8a09bab2bc16b0ab6475aa12d42510cd58ce2e086e6ac53060c7a995b785d249eaad2c6d10ea1568e1c981450305566e41d9678a1b70e6c3fd90a721b537be1dc8deeaa634ef41ca95309bdf08d46f75531a91e200c46195309bdf37bc33c90e2a1b7533486d876aab17005400580cc83d703c40f555258bd61ca2a83c20720254af602792bca18b1fec853818305ce49ea1e3c3c7218a0bb2a2ac5c10dc1439e1dc82af07bd0bbe87382eea77b01f457153bb8da2169a683cd0707091d9e1cd876729994d46138826d008e4b6a80cc0a102f11af600f801101991ae605e8bb08aff1af42bf86b89d8719bca834e81894e106c262424d87160932708c639094d01f603e9112969b0e94b1487809403013418048199d863a5c0798e4285130c14025830283d7034480c407d9032384403e80fb8f4a1ba203ec0f103d6206470883a501f60ee415983df05121db4ad18a01169a1d6c6b790d300fa0de41688933277901f640c8e11074a03ec1dc82b307be1ebc144876d2b4628043ad8d6f21a60c141c2817102ee052411d8933004e49240ed807d054a08ac2f9841f0c4d2d361598d6f07725964ad2896523525464a2182a0940306c45004289817e0a224b2c0210026032a17bc1af2b350a260f58ab903d603c40688b330c9a3a0207dc0f103d62064708875b074a0ee407d82f7059e0a24b1486d90eda02fc32c8cff23f50a2605f828885ef0b3c989814f02e2032c8db833502fa08ec45a428981e207ac0688e1101f6259440c828907ba39f2144c3a5059e530c1dc875b07be1dec9ed86c70db2149c295852f249e0a2c14482871d660ccc0b5935081f70bdc1ee896510320ee470893bb0eda02fc07881eb1032595c73c8e11074a58a41bc864303d62d34a2a80faa7770bdc1ee896503d603c406880bf1d0239e45a6864d16651f9e1d286db0a921e0207dc1eb10321f9c07d810301ae12a4b2f4b4d97562d341a28bbc85ef25949dd81eb017e03c4068963305ee190c7469455a80e1ffc40e945504950bde0f580f101a202fcb198819077238441d283df27b6149c295852f1d1a07ac05f80f101a20e5ca0387e70ffe207417b822f048e51561018aa085ef38441d2875b21a61dec03f80d5070a0bd417b8e110db21b1c40c958b047a561c06b80eb051a03fc254849d28aa5494a0c8051083a1012ac5c9332cb555be0bb9680a90f00f4a4440fb81f61f9e3f387fb2add4eee0f5896501e2034405f963310320ee470883a507be0e5ca0387ff0fd220749dd877b290e37b29ddce110db21b1c05f80fb01ae040c254881907720e941ef875b2b160de41bf819904760a24adb84a1029e05241f593bb0fe1562e70886d90d8e02fc40c83b9020603ec25480d72b1619dc33880c113f558ce5d58b4d177a0d1474649659c221ebcb4181eb017e03c40688e8910320ee470887af2c6607ac70883a50d9e1df405f967b05a20b3c1bc819b0a56149ca53864310325a1440e824b033a080c1838965029e4924ade9586a90f05dca438306ad0707ac70883a50d9e1df405f96330a56149ca5396832d0b1ffca0356838fd2040c07d84a901ae56f42515681acc201041805587ab0e0aaab3fc64b1bc559f60ff8e14acf725fc18185c50ea1030625a80c1020559e61d583c6acef17142e08306aceb106caeec55b2bb94f569ea82a4ace716742ca8724ace3171c32b566f8bf21c92b36c23b27a159ae0cc8197054559a623292c8accf15743cf56659f563cfc1228e78acc7081c70b5661860259240e053bda4920a849e893bcacbf0a84a27806d01e959762e586568f1b1be43c654e1859e1b4c36194e0a3f71d848fd565b8ce219dc2d35659acb20ee41ce91a92b4a0a9ab2bd6592cad54663af9518acb301140238306ab4b0de411d80cb008a5692a27d44f054d595e8d480cb002a08eca0d944f854217d40f84d2b874a1b3ca274241815a090207ac0f51a5603cc07b8e7aa8030674a0056558c861deab29c4d30a8559461c583ccac9f1bac39a5363894612842329362a62759249898300a7930efc9e456498602173c18256418cc2455ab14c3030b9625fa9f6c225045a01b48824819a22638441d293ed159e593c3d29633072e02f411888192c520b2c167964110661d54b248ca4ac9f07ac5678e11074a4fb43bd8643157259361cb80bd0462501cb25d5510499568e0a795a2ab130ebc1e653ab839a072c9d5427b8762)) (q (ReplayFast.packedGroup 6 0x382aa88c0772209525e1899496aa1312ec82c546581e63a72a12ce5f28c94f2e3418fcc826b0c9c09a4ed19d4e03cc76853bd87565092060c0f10182063a96dd2db0386172c3bd41bd807a467207ec5c52c59030607e81bd077603041cf83dea66315743ce4e5f803a005c0774d35a18654442a140fd81e2063c0de80fd03ea54c469a8e5f00fa4cc45998b350c0e40129b3cdf5004203ba998cb3506962b8a69ac0f11a6a063a76ec55f090e455a69ac0c1073e06f41dd80fd03ea01f43ae95311dba425c69a825f04a2070c9ed877b001e14bc35f925985b60e1269ac1bd077654fc060839f037a0eec07e81f52a62425c1578edd2bee1d7437f8d351976434c0de8933292134d60de86ff01820e7c07e9531212e03c44998d34a12f194c365877a9a6b0e7c1dd875d212e52440cc90d31a6a09ca84bc6bd2d7a0084a484eddaaf606f2739c2250446027c3134e5f87760e84b1685c10b7e1dea09ac1351a1506be0d780950445342e34f82da8d7307241a2950926bd0d8e2a484ee85e3171c373429982c60a62141c6d525dd06f659c81bd27790a06321968e837b06f4889424784023dea0dec0c1073e439c59981bd159e12d407e8669166a0e4ca47860726ce1ffa0f5c0bf212e523a0dec0c1073e54c4599828103d60edc0de41eb966603041cf95310d725bf414080fd15ea5bc419e81ea837b51b435c80fd017e091c0de820303fa082417841bda8da1d6c03e8d931d1a06f414142eb83f63912140c39f01fa01f4078946d2e060f7c1dc86b907263a0c05f82470ff21ffc3fe881f0fa6208c1408ee12c7a011492c920a85030cf410181fd04120a045e741eba8da091c05f80fd07263a0c0f587fd0d4a208c3bd82eb04c607e43a893371ce50bc6a3686b907263a0c12387f90ffe1ff440f87d310462b3c140c669076a09fc140836301ee0bc4aa386888d733a0c05f87ff0fd212d4081428381fa0a0c05f8e5e8507342c03f875b04ba47a476b81f91dba0c8c0bc4247828a2c7a0f5c2ef163d06f68f4804505aa055a060d5e72dfa06f403e8c0d174a193405e94070ffe207412587e916c607ac10180c0837b091cb7e807d01e203f40de96fd279603f403e828303d5091eb7e807d01e203f412381bd85922ec435c81bc848f5bf412396c72a620e84a368bb72b461ffc3f4807d266203f407880bf03d6595425a820302055b1eb7e93cbaa6203f40cf807d07424cc407880bd2ca94cc699893cb0ef559560688e6e848f03f46318bbb033e091ca9855478d4a5952123cbbb017a01f46068393074251b46429547028a1ffc3fe881d1046092c123864306c65b1ab81c3a1076e5afab80c2cd05dd5bfe1d0946cadfb07d407e56ef84fa3dea1e3c3892dde0f1a922c04b04d507460c9924503a15beeb7a86e6adf30e3c3b556f789a2150ab7ac70109a2144209cc4d302720df42a151738bee45cab79c58b0b964fb2740c55b1d025352b78c2cd15e92efeb788bbf0c9a328ab78c6490c9e2eeab77c1c710530b341d5967910520c72b76c3a70d7e1df2b75c3a7070903f607e9112add304dc2a155b7ab6e060aa12c33b284950062e686e4878f0d241e6883d0fa20f1ca008736adcf172c32a42ef87260bbab72c5cd249d546e0ce951a85df0bbcad156e3803e00640774667877e157cb6b866d0f3d180633386010d195b8637a8738adbf19443299504adbb1c1c8eb564d90ca1bea07ec0fd07765934a9887a515425b6e1cf82b907bd5b66321826ea6730ec499c56d78abe169ca8286730f3d5b5638d91d6ad671ea41ef40fd81fa2ce2b58c6a109a60b6a07ecaa101fa444a60fcc1f17ea5acc5f64c1f983e5accb584c1f98ca0cfc60f56d385ae0cca938c52724e15b4615681d92d9f0ef487144d589aa1a8a18dc2cd06355ade88e860e86370cec18d563985b61a7c3a6554d8676553286cc75f05b20e123c6c01d001e033207ec78d2c9a5adc1dc807d01fa2b8c156839315ea2cd41d982cd067e1bcca4787f9214a20943c3831d0cc2071c87140fd81e20e7c1dc82ad046a01f40ec8e0b21c62b8c06b866107262ccc05f84b5291e1ffc3f487d301fa01fca1682230bfe06ac342919d21b105feb1c817ead6f0ee41cf82ad2d7e54c2b4dc69b2d35597e33087848f1b2a843c68b38a7670e24b5b478d959e01f457183930f1a523c5998669166a01f45718e090ff242949e28af52cbe2c7c35981452765597e33496092cbe4e5a3c6c07d0f1a2b8ab53c38d07991e36b269531159e1e341c980bf2d4d1e361d382b90f5e4a9c3c656c78ef61a941784e838726523a3c6c3a728da38241c9807d01e22ccc57a8b1f0cd20b3405f948f096a05143fc87ff0ffa42943f4882301fe040c06b807f0f1a2ca42ad8e830c4a449c26296c716251e362a9878c84f70b3413d56cd88361172b65c75b0a92132c24b8512878f0b3419d83c6ad931fecad150ddab46437444956c787e63eda741c3a72d8e08ac1168651290a389474156c7a8da43d43bd852b0d4a1b2c178819d045243ec24f84a7098a17d4882845b001644b2865c3cd2196568ab62c1ab012a08b2b61c195032e0892b60c70f0e9d51b62a4946cad7f1ebc1ef42ef828a0bbaae4c7f90ffe42943e995c8ad7b00f406656bb8b1619eab5cc2d506690b8645b87f90726060c170927a84f71d54379827aad6f) (q (ReplayFast.packedGroup 6 0x422eabb8e50a0d31d0c3a085bf2f72061c5744f83af722c6272bcf5b1c86080c7fc41879cae061c3a185c32f7d29161f9903a830f1d0c3a0861f0b8a16fc5c781871f06395c9628a4520d255dc35a8bfc948b29143278bb4a0d31d0c3a0861f030e063454084c51e76415272bcb8f0b8a1d0c72b92c4a02f14e429584ee9caf061c72b8b209ffb15549b24fa18a6215ea7c1c7430b7e41e27a8cf5b1ffa080c7234f3b896612ac5394a8181822a0272bc5c30e8238ce0bb84f49c07395c7018e3303ee384a72bce57040607f479d4e579ea207e47c14a7784063d1252dc55122a1061e3248186948b0af48454a419eb641a41729002830f187c0c48187031a13120c3c7430e82171430f85bf0b8618845c793471cae17ac0c4818d1f4255dc0bb84f51fce0abc068818720c63a9c25e84b71481061e0608a7714b6061c5224fa19f4201b40f74fa1a02e3db40fb8fa0a68f3db41019016a58b40347b382031ca12e3e31085c30b7e171430f87410e862e3cac3508b873e4d1a5c7c18d21162df45c784ab20f23d9c83f900d20b2193c17284c5169e5f045b2508b8c920f14395908b202e3db481b82e500764b1497957c1857a528abdfc3f320655ef63249078ab0f1d042df87430c42561abddc64d16a5561ebdc8aa6890b0dac1b386210c3e11fc24484852b0e0aac387919eaf730e843bd57b78a8a42ba907d4270caa1d8490755d5871e52e4a54886d10ee429c3eb95d50e5e0f2abdac2cf25dd52d6169965b296942e61c7864b21725942345c68b0fa621c2bd9c3492e215ec6b858840adff1ebcb7f57af8ce6157c24e57ad87120d2442157ab87125ad29d8c8930d6a4ec2bd4c39303055dee03994329f775dec2504fb59f7610fc21c8fb4a12f0e9c84b54878232521a9fcc03727f15e9e075966c89ab0b6426a423d8ce208f2b35c02f1eb54d6eb35935aa6db0e8c9b6523b87fe48ec01357a5895615aa5e4c3b317915e3e1c6978ea1b305ec86c57a390da52ba9bec55126fa159abd0c3af075a0eac5e9579f9c7210ec726522982d648a2ae1c1532b855e762a88aa8af370d9c19a579995da4cf45865797a2662b5abcac1b506015e4e00a800b01a55e46bb9849ca4ef065c93b578fa4b60612967c149259d387670e81f91ee154a62f59528af1b15442a78b30af17173489657898aa228aabc3c55b094d5e1629a853f09455e0e05a8180af03156c289570f8a625c3abbfc07908555df62fd85a6aef753542155779a20e1442bbbc20703f23e427dfc23f0c813eee7dd84331f7d47d68fa926eaecf3f3c70f82091f4d5c8eb9184069c375d6470d575b8aa25d9a70dce392eb6393270cce211c3210c470d57758b1610aabb9c5390a5613cabb8c38d22c15dbe1d28780a6a74d4c4675151a2a215a2bb6c38d2af14df69be886aaecf0e34bb3576b86e20d9c1815221a442129abb4c5512ecf0ebc8b05711ae2215aa7b1c0731ec55d9629a853f09395d8e1bc82cf2a4d578606681b52bc148ee267923a8b6f0b4c2db5761887e408abafc04909e95d76390851aaeb35d64814843320855d6e2188e3eaeb310e421f901eab130e3cac452cf89a64b3ababc3ad2ca13d8e9eb8f6322615d560b58eb2aa5354a428d57539f4a38740fe8f70aea317042e28302ae9f11c473e574d8b86102a465c3b31195317e37986f918bd232e4658320ae970ebca795749871a457a805cf1920160c647bf5747a80e2b02ba2c3b7077243eab91c04f2e455d0e168816eabc309b402295e0ae830e94a0c8780a9531544a54573fa99e284ab95c1952e555cf620480110b4d5ceea678ab0ae730b3c1df8330a4770b4491d57378b26168432e52cf85a24b3aa1bc58b286d5cd62728496ae671b7418145b78d9216dab98d2bb09e20bfc277572f801a002c077572d87460c120a6c6c90299544e1d1951290030e34400572b832e088ab94c7fb299d5c6e81f904f0872390a674cce91b895c5eb8b971b154a0d0c54b5727877e1c4cb695725ad7a482c0bc529f875a50ba7a7c06f0082028279cd303060d3cc618987ee9c630104abe4e018eba0b3c94f4dfd80c651e26fcce011c6237f40fd82071bf138c6700820903fe37e26fecdfd04023cc2700ce011c6207dc1018df89c633e040fc8e309c033d3c79c81fd1c015c8e1d18049009a54527bac1b70b82528a703d7231ede3dd41048e06ae475c8c71081ff1c2d5c8e10081fd1f515c860a4814f24911d963568764abaf06540cd95d6ae3f07247be571d80e201a40bc54f3871e53ccaea55d78b4a164caeb571b869a0d0457c571995260d04562571795322c241a28aecae2b3dcc1898f10ae272abc1a18abca6bf0ec49af571190ee1f5c1e7570f8a72129ab86c3050d2e554eb249552ae1721642b557098a9e1402b83c5a30b321c92b82c5290d454eee00b800b02ad1b0636093baac8b12b4b2256fd8946150c266965a90870ebc4219374ade3168c2c886e4ad3f1524b4f561d818a1934b0e94ceadc70ebc59c53c1818a19349e053b5a76a4f52b6cc0770a255aa629796a902295b1e2a491650ef93ffe45c85e91ffd5a3e1cd87fb214e53343b580b52db10bbe35982eeacab03040c48a22ac7b076407482a0abcf1bac3308796aa8f059c0f183368e9316fc2e387488dc3173c370553f852a22d29b3d6e326ce169aa98c1d924f2) (ReplayFast.packedGroup 6 0xb942dd8035101a0694186830f06220c4c40288091bee21e4418889d263a0d5413b912708121364026857f2ee60e3c89981291072445441992c904f237c40899424901b20348df4c49842e3f62603ce51209a10dc82c4c03ac1a07f40fb8e0497432e848264c0185c60b947814bf7823217ac216862a97e700bc3f74bc39ca210cc8194ba1a06610bc82c4a4192b2256c19d8956890b07dc7bd4085805e02121fac25d2575061e2f3918c82ff1aec2c092de82331d0c7ec8b65024617ac3108b6502324a0c38795f30c3e490c5208b8f02fe061c2e287410e560b1c16492b5090a00a42568ff91eb641547908f311f1d046608c8743209904663a1900d0e861d045b28fd9024641fc3a185c50c42061c5208b65171e17ac2e19033085e046440288790e563f647b3803b058e09dc3f7931d061a0fd208cc7430e8217142e18a41206604647b3803b1f664bcc7ea411996ca29042df85c51742049c08c8f5b20a2068c74b4ba18e8617142e18621030e290481982c9048645bc7b34b658b861d0c81987431ca21d0c30f8b8f201a290431085c50e8200c4219872b1ece41fc3f7830d17ed29063a185bf16ca29042e2874325892e7e37482c6948329045cf8bc3171e061c2e185c50e8238cc5d08c5917f20fcc7aa82e5205d2f0e5c781870b8617143a090091c662e8462c8bf91e9a0fcc17481771dcd2e7e5cf8baf8e863f625cfcb8f02fe17145cf8baf095a395a5d7c123173e29045c7817f0b8617143a08baf02ee59dc27a8c05068e13d453e84bb176b3d6c8008bb385d23ba25d7c177175d2e7e3a1861f0b8a2e7c9628127201a3d9c0fb8baf007e4a147cd4baf8b861d043a1903320fe2eb626d8efe974317143a09576973f1d0c3a08b9f0e56170c2e285a91741121611a86210b7e1714a418487090a09ca5d1c03b034d2e867b3903320fe403401d82e50afe462c0d34b9f82fe2e3c0c386210b7e17141218b9f059219340918129095a3d425cfc17f0b7e19347e84a41971e05fc0c386210b8616fc2e287410e86529cb4f90970ef2151c5cf8a41018a12b43268ea720c64b9c7f34a41af7e2edc5d184b7068e3ecc520812905912e7e5d08b9f175e0fcc8178ff305ca3d525d0cba117e6067cb0e4ba18c9a0fcc8154b8f82fe061c31085bf0b8a187c3a18b8f1742313c5b894a72d3e425c5f88c49175a05140cf80c50c9a3b6c8ff8e6c97432e3c0bf86210b7e187c3a18ba116fe425c6018b4a97431d0c3a0861f0b8a16fc0bf8b8f0c422ed45d094a7201a2dfc1a08bb30dd61c3c3848bc29743300484b8ba11807193483c4bc3a94e0c1c63b8c810276154c1c693a72aae23225d9cc2b294e2faa5c7c7430b7e2d96bde817e950304ec1d7838f2af129161d7855327ca56220bfc1870c42170c2df85c50c3e1d043a186eb17662a04522830702762ff40bf8b7d18960d04613870f0e1231cc6388c7a82ff1d0c2e1903302fe2ff452287430e82187c2e28621030e17ac5b2870f059e0c0c5c7830306de0db4bb5904d258a10bc7ec9059024e49a25b2cf67258a07dc1fad5f31f3505fe0bf83f517fa1d042e287430c3e18845b28e5108662f0c5b78bf7a09a490c4528bef9e5a0c4c7cd4bc38e560c345dcd07f0fde3d9a5b2c7410b8a55dc522417f8e861d0430f85c50b7e170c310818717662a045228bfd16ca0e3c183813b0dd657045c2834118621c3c38482cf1906323cabf85531772300c83c93a7048a05fa5b2d5c118a929163a187410c3e17142df85c30c42061c5d98a81148a2fdc5b28bc317fa13d409d86eb06822fbc3878709180e305c638c553274e2324622c7fb1d792ff63a1900c978729143a1861f0b862f0c5fe4a458e86187c3108187148a2df45da8c4a971b15449a993a6948b1d0c3a085c50b8629145c684f502ee4b125c6cb8d0e86300c172900c980717147b34b8d8c42061c5ba85c30e86187c2e285bf17662a043758c0306762dbc3878709171a2e642a9927b21aa4e9a601c7430e82406a522c7430e82187c2e285bf0b8618840c38bb31502291462a8b85176b0d1c8064a458d6a29125d9d4a72d3e425c5da8bf71766312c5ba8c5507e6067c7aa4bb598062df45fe8c71176a0d1c0a2819f018a3b5c8ff8e689807300c5b28b85169e051406283f31dde47fc7474c03a01a0d1c5e1d03307e6300a5c7c36706d2490c8cf833095031d0c3a0861f0b8618840c38c6b18f22e5c2e2900d068e305418395c1191a05dc5cb83f31c72080c7aa4187830e1d042df87432f72187c7c18c790b8a170c5c78189150e422c622870f0e12327465885531786323427a95c1031a04ec60a8a81072612e4a05818297873e0c0c387410b7e1d0cbdc861f0b8a170c5c78189211631143848cb10e1e32742a98c79150e328c25c856510da1feca0395a3178630541cf91bc988b31e45438081188a0cf460a95772b8238e41f98c8c99470634651508b830e1d042df87432f72187c7c18c79171e17140c48a87010240247a68e2f2aee305417481771dd541a62a284ee9f074d1c83487430e82187c2df81871f060624bdc818d150612dc8455347a0d21d0c3a085c50b7e2e3c0c381892f723d9c1018e512aee41fc1728a60a0d30634834515183ee3832845c4c5200541a63a187410c3e17142df8187171e06247c180810976422c83484c51481))))) (q (q (q (ReplayFast.packedGroup 6 0x212601590be89db21242769302910f33842ff822b110e337c3ad85ab0b5a33ec6f0825d286d221e0fa83511872354c21c929518e121266a9843900b607d4424802d1a1d0d4666f85d50ba20fa467085ff0456361c0fa87610a7e0e0c29a83770a5a1d741be819506a23304665819322e617cc1998cdb19b21cc418a8c2b17a6311c4e18cd70b5618cc613888310f61bdc2128c3686a30d4467085ff04562f4c6e3435183ea361c67085ff04560d446d88cdf0a6a17440ca83e90a5a1d8429f838322e616ac2ea8dcf1aa61cc4443919286a32f4c1f88ca30cfa371a045cd87179a022c10e8dc281172f341a8808b1aa62f4c33087310bb230e437581f500b2464c40988790fba220461388c705ba22245e58da291132f4c10e81f519be17f48cc825d19f200ac97f8083088203cc6df84891a09022e1a88bcd187207d44448bd3199216ac0458d5899931cc42ec860f110221e46648441232633f46ad4cc99aa6016485948898e6217645e9808b1ab2345c6ad85ab0d06015c67e8613110222148b887dd11122f2c6644cfd887e10e4664ccb91a9d2f4e3b0875b17a5022e02c808b10f2220440987dd0e62176446382dd199242cc04392ff23c616a401481c504be097467c4cc980b2022c40987dd179610e46514cb98be6337c7344ca39b62367c6e585f319bd30e66708cd098571d843ad867d19ae2f4e12f965c9063121c66c4351979a08741be8377066233840fa835119a2354c41885f71b9d2f2e21f91d0906301641f587610ebe1d740ca8cdf0b4e16a42e788311b862f4c5e5872897a7349c6f2873328f12f2e02c875f0a6a1d7429d85150e421caca3c8d209063370c21f8d9e86a32f3410e837d06ee0cc467081f506a2337c7738df30ebe1d745e9883119aa330466d8cc906261c842d7872b03a920c65e98bcb10612f4e3af875d1a46349c68e8d1b19ba1ca439084f90e56105c8ee8c7297970c4c5e5887f244636ca5e5c75f0eba2044409830b0fba474c04384f900621ca46d448318ebe1d746ab8d4f1abe353439085af00621cac85f43519aa617546708df3179a08740fa83510be2376c66d8d271b6e10e4911881310f21f7444092ff010e472c67e802d1bca0974a0e8d1286a317546708df3179a08741be8377066207d43ae85fd06a20c4c65c8d231a3a10e4418872323be2f4a418c5350a76144a1a8c5350a76144c0fa85d524a221e444088111062162c10e8ce10ec21d6c3ae87230e5636c45e58277055a195c1a88c2b19aa336466b8c278b5619f430743518baa33840fa835119aa478c66b43518b1617548798c2706a12f2e3ae872303ea175492888791102204c3ee881110620c2c10e8ce117962f4a615cce103ea10e41a88ca305ba4662613c2dd005207125e9ccb91a4610e48e58d290e7e34925e5cbcb085a4a425e5c75d0e461cac3ad8bcb17a633646ec843923a60d4c6158a4518592f4e3ae8bd317a230b25e9c66917a2309a5e5cbcb17a3370c21c8cd0979b0df41bb833119c207d429a853b032a08ac2e28edb1dd2175430d85e90bda146c6e78df306ee0df41988d671ad60e041bb82a30eba2f4468b8d5b062e13fc5e68c390cd230da5e8c08b1026213c6278d18979b2f445e686f117a53ba60ca837d06ee0cc4670822b0b8a3b6c3b0875f19be3ba42d349bb939a26ec37889c69dd30fac1be837706623b9c77486251b0e354c1f585350a76146c690875d062627344dd89c70de2373a774c5350a760fac28d837d06ee0cc43ae89b513ba279437c8d911abe0c4c6934ee799a236c42198d9e9db71d843af85350eba17ac39494290b4d3b5e6cf843b1b7939b66ca87311bcd39a62438d9a9caf36c42188d9e9c831cc46c34e33888e10226fbc46f1aed338610d8d7099bf1d843af819507d217442d34cdd8bb617746a74cb19b8e515c6de4ca39b6636842198cd4993b3a542188e8e991f01b402082110141320e2e697b6990312c43248d5098ef19343278a8698e716bc21891c098e317743094c4f80ca13fc20c4c4b8bd218aa603c3af2ba92fde334915297870e643258d50975f1d74add4b8f8c5e2e3c2f5862a91370e942a393b890170d0cb3c46bb87765a5a01ac743006a2fdc5d782171f351a465e1904c8b03201c97940358e561d0c3a08bfd17ee00d40fa842d0bd640cc83f831117863944826803124863cb41898fd90fde51cc7b3403597ee1d0c01a817f98923e6a01ac743006a05fc6038bf7062308847ec417f8e861d0483f817f17ee3d9c10e8fd882ff2ff43a1842d24863cb41898bf703ea046439582e50b760c4420584d906a220bc416889b10f205fa2bfc37b06ea0cc2188c0290fdd0c3e0268279808605e201ac42d04f200d4a3f842d248647ba13cc119081100d697b8bf70e8609e41108e8504f22fdc110874318923dec13c8bf7043e08843a1830f006a3d2a187c27917ee08843a1874117fa07d41878fed0e56525c3f7430f97ee087c11092a484f309e43a1872b0e8204645fe8bf703ea31247cd907f07d210b42f591270812446c26c8029009a3d9c3f792f318025dcc2dd830d100a20244058879113a1f7435d85810d225cf4014805903a6020c13b80f1098a155cbdb87290cda5cbc25342798e861d0483f872b02322ff45fb8c4925ee07d421685eb19be338466e8ded1c2a390471594731ece) (ReplayFast.packedGroup 6 0x14fc29a810883ab044c6cf81bf03aa11d46df41d597a635b20dfcd9f0226103c3b0853f0a6a1d7413a81bf0b8a17a460d867b093e0a4c6fb41bf9b3e022c237847103aa375c0df8cf683ab075413a8d9f08e20fda0eac2751b3e11bc0ea8113081e022c29f853517a627c46eb8d5903fe36321fbc113081e14fc29a849f0116471c6728d47008e0754089840f011608046628069020a51ea084c04704ba042424f4275881e044cbb241d584ea1d843ad81d52dce368a0eac11304ea366c450808b07ee36843418b7d07ee07524f8d1c7093d1bde2f4976487ef022c08982750b8a366c2398ceb257235a213ac27508de0fda13ac1130ec21d6c13a96e71b7d09d613a85cf0ec21d6c32a8dc687f3371c0df8cf284eb09d409d96210226103c450808b08e227c426d8b7908ae1bdc1fc4a0387ba1ed213ac08b0a5a14ec687930709de09d2086c10d093d27c60458de1037e33ea13ac27507ef044c6de42759a1e11bc23883f704e90fe62e2808b07f233e21fbc04b011617141fb81bf07f34ae46bb43f7811633e49df8ce484eb11c4237808b260e22840ea8b7907ee0fe40bb827519ce33ec67b8cb50e66016ca3e8c7284eb022c98381bf1b1a375c6f08cd70e6642fa0eac113081e115a089c8a10116044c50189f11b3e361c6e7873303aa08240ff8cd11aa635c42fc8bd3250e09d46e38dcb23ea340a0eacd870e66373c2ed91cb11062204423887922e207545ab8d0f19a230a46a9910725ba34824b3c96729ba2e12614d22318512fc612e80d096af176c97845af811614fc29a852d0a762f4c2d74a038226373c6e685cf17e21cfc6ea45af9b8e4ae45ab41139b3e27c40898dcb0b5e22840458d871c8230ac639888122e230b46a991c7140530b603390b2985707fc6b885b51aa530a60b98d209413355c375837706fa362c19981fd062a2dba501c8a12496018468145b58ec21d741478e2482271bdc4f88e411b3e16bc2f186eb02260f8c4508dc70cfa18cc93788810b6a37343a6869314061f022dacdc71b3e16d42c5808b0ebe0dbc3ad837d260e5884373847519ea4c4c12e8d7093e3044c6e149cd87ba1ee22dac5e30dd6044c20783e3114214d429d8dc31b3e14442d785b50b96173c6e38dcd0cfa18cc349872d0c1a220c43d874d140516d62d788a10ec21d7c3ae81950b4e16d4469cdc70def2f4c6b845b58cfa18cc4698a0913e21bc437b928c822735c45e981131b8e17145f889cd011622e46e58d9f0c66171404586290bd6175490d83e30b6a37346e78d530d26064c43d880f1b0e30960fe919297e3022c3af875b260e588436f411397a6044c2e2808b0ec21d7c0ca86190b4e004c0e0825d0a7e14d4296853b1b8e367c5abc47519e5044e4e688a102262fc45ab8bd3162a1d6c612864916313096a628de296af022c2e28c4b00fe22841c083770eba452c1518d6517022df43348b5697e3022c2e28c4b1b95044e0898bf0939b2734092808b139a11547188bf0939b27345e98cc4939b33442e2840f011614fc29a84552642312c4e68e31094d2fc629a840f011617146259560939b0e041b78bf0914310b44e688a122363b9a60dc7610eb619525ffcdb119a210dc6de4bf18236049c13848a197e20ddc035806d01160df44508d870662354c690831303fe2a5a450cbff1b862fc403489cd085a14fc29a85c511412ffe5f880690a6a273429f8bff1aea17a42534bff97e2006c3b0875f032a169c2e28dc297e3022c020842d0142049421689cd22362f2a5e6cdb11b8610d46584bcb9b3e36c42178dbc939b2734216911b1b3d27966d18bd31ad127364e3843b087e10b4668808b1e9e36f40938d70938f370c4e1c1950b8a0bfa045c08b041e35c24dac7610ebe0facbbe45b98ebe1d742d4c5f90e3d0d463af875d2c85075621885b8811707546e183511b0e14d41bb837d0a76065410e85c505fe022c30d85eb0c3a0ccc2d4851106de0ddc3ae89b507be270c4e38c2d184a1bc46f349c78eba0d0c6288c5f1bcd270e3ae8c2918fe31d437c8de6936b1d6c3ae87b3111306343da46e197fe306c5f8833f189916a60ca85c505fe35ac21b8dd50eb61d743d981878af236f2045c1950b8a0bfc10e83511b0e022c67087610ebe337c2d381871b2e00c477381f50ebe1d7437085a90e8636e2370cd4f1b6e464c40987dd2875061e29a83770eba0df429d8d9f08661b841998d7f030e18944f289b50df214444ee418786fa0ddc19981f50eba354c18a89cd138e1bc40c346e18dc21d0c6ea46e18ebe1d742d4c71f02d61c820c3d239030d0d460ea8ce119aa087466242ff8ec21d7c1f596a483ab075461c4109821246a20eac35119c217fc11581f505fe075402d91e10872176c444843900b6477a0eac2ff06a233842ff822b1b0e022c0fa81950dc235346cb80590bba07548c988791102270c2208d9b090e369461385a893871774444d1e30b532f4c6d141d59b2e1d7c3ae8da91092143c2fb92430b521ca4216830d03a91b860fa82ff087e16bc37087dd110a31c46a946e183ea22246a942ff86a2361c3af875b0e561ccc6e685cf0dbe1b8417f9620911301645e548498ec214fc1c185350a5a36a46cb84ed87d645ca1a8cd8706a230e42768849110f1ccc6e6484999c217fc1158351187213b40fa8887109216ac2d68bd31bc1)) (q (ReplayFast.packedGroup 6 0x189c01a83e907d62de4bac8599085a2f2c4fd904897970fac8258b7907d2407c01885992eb210b40fa8fbd042e51cc7c68f5913ca3092348c3e907d61a425d0c6cd06c52de62168573030e13140948e1e86c70fa41f7836293f74bd434849f187d60fbc95b49e9831213124d4c17109e923c62af8b788def0304478418787d20fac77381870ae615be1f683ef0add15ce1f583e90ae638e471f842f1c8515ce1f583e913520fac1f49023086640fa0c3c3eb07d2511c667409d813a061c37b456d87da0fbc2b685730a85061e1f583e9030e27a44f892e0830f0fac1f48bcb0952061a4f4c3eb07da0fa41f78c2d174215be2ba856f0a85279646892f28def27a404e86f7087610bc21e89e507d638fc82182211f791bde4f489e50dee02741f5903f086610c4721904f13d708847e149e987d21bdc81183eb07d2407c4f2809d086a10dc1f48e39205208847dc49e58dee027421685990b220fac1f489e52046407c21a862b2051279621685990b220fac4f2842f087618ac82149e5885a16642c883eb207e10c4315904e935310f421b901e8def1bdc4994837859e0e8c9cc46f78dee12a41f489a913ca21b45e9883713d52796254856a935312a463a856a8def279437b84a9106e24e237bc9e521ba02742cf85990b22168c61c89a9023e04a409289fb0ec6167c2cc85910b460fa432486550dee3a4463f80c512f91bde2c88599085a0fac1f4862b0ded27961f9809d923e02744f28c2913d243744e18c38985330a462885750aee4162628cc29030e31442ab90c298a336ec4f8c5791ba1061e0c38dd493cb27944f8852718a127c61f483ef13e131fe15d81a904dd314604e8c51123e0fac1f683e90982127c085845896f30fac1f7946093870fac1f48b78813b270c04e8c7590da1fec85394cd08ea333204ecc29123e16642c883eb07d215a46398c750982116422b809d0c5131d646c94e7127131ce2a8854f0a9a0fac1f78c74938730a448f89c318fe1304628883711e657bc05f8c72996302fc9994ca387d60fa4312809f08b531fe61483e9204531d64959461129d31ce3ff87fb10ae21b42b4851f08f120de1cd8c8129d6192428f8836938731cc2bc8575138531ce1f490271b3636646164b7989822de2614cc29123d31c61d783ca9857027c3144c2989520fa41f58c2908b2026c3b1859f0b22004c0108655019a28246288557185531462cf85990b22168c47894e713f530e6478807d135130ae1f484a919d230e423990371b4630aa61cc3e91d2633ac6154c2d8ae230ae2bb90c2985312a45f8c3e907d6116425884b3013623ca5e9c7fb214e53e475e4b8582d6435a5bcc09b08b12d5e1cd87fb214e577ca6649f193e213ba504c47108de52624f2c3e907de15144f289f1aace13c24f2c3e907de41a24e3c643016a52624e1c3e91b5636b42b790c292d700f4a9049679fae13fc78848d38c6e18ec15348a18b1634e2446c0350c4d020e07980829093015c017943c9063443c1de94328def3ed470c45af8db65ed215ec2bd15461814552451989e24e0427944e98e662d9a1fcc7330fdd0af6304860b16750a4e7e282051f4909d62e3840509d213943b6920f0caa196c2b6863b098a157c93182bd073e531a0eac6372d7619520dfc03b07f504362fb888c8213013c02d944d2861016e02d810d1b79022e385851080b7022c0df93071a1e04246c38cdf0baa228488d8451089e110c6688dc31b6200b4104805b0a3106fe08493030116042495e836f06fa4bba089ce411b9d04360458109021a371c6988d70821b06fc0868cc50116042495d864307020dbc08682710952044c0ea810919be14fc29a849f0cee01a408291aa8227044c0eac109088e446a086c4a90212337c08689c30ded043608484a9223614fc29a827503aa043422e41d5821212a4981808b257a0dbc29a852d0eb61d741be81d50af60f7414187b483ab022c08492bd26061d6c3ae81d50daa27343a841d5821209d466f875b0eba1ecc0ea81130be20a4c65084b315090fde2898722852739b46ef42758212022c1fa911b037e111c2398cb4837f01fc254810919be446c13a867f052611742f981be852717a46e54275821212a4045911b04ea337c2e883e9032a0a4c4e185e902250a4e03f87610a7e0e0c29a852d08ba26d48b98a091bb509d603f84a90212337c2ff8275083a117213ad11b021107563418dde837f1a0c33f8dd8822712a4bb24109822627940848471011614fc29a852d0a760fe2090c28d2f09044e6cf846f0213044c08481211b66234c04585c50212365c6b592b908ea33b2090c9c70227042409081131b2e32e46d24113824236f40df8113021236c2089c113106106fe0908109037e36d401888d30b56042445087610eba35ac2da8d4f19ba01646c190b31b6e17c4975867a837f04846de84871b9504866b88dbd024206fc2eb88d30cfa33440ea88d30b56042445081951b0e0824308888110f209d46d385cf136a21246128d4c84eb37342e785ae83ab36f446981210cfa175c0df8cd103aa18cc0458d870b561d6c1048b970d4a14ec29684ef12d6259a0eac5d70cfa18cc2d588a10116220c44586111a0208246a5921d196d048646981091b2e35ac23a8ced02422fc20dfc1091b62044e045844b024a3d3a084c113037e07546788d6d081e) (q (ReplayFast.packedGroup 6 0x2362471c59f0b22195449c893f128e2494324932e905b11642cc859107d60fa46158456893b0e3c8af446d927220b447885bb031231cc662846d09521272236cba111d6159443688710ff61f4cad1846d0d9e238a416cc73097a20b44388564905b12f42dd88f118e62e8466287d308da1b3c492890b0d13502cad1446d87421d44bdc877d0bfe190c29396410d110d3e6398ba10e56159c43688710ff61f4c1a789e711da568c25e89a70d9e529caf28750869f0f142c88025002624942648dd3201a4994236882d069e0b740ab81c31dfe0b8c7b3482d8b32009400d830d03e205bc5f7446d87d6413403080250036004c010882d22e211b41579277231e3e6a236c3e9206625942368ea291e316ec5d089250b76331403088f107d22e7c4ee89cf0a9e159c819886d0ff6568c84a89a309b61b3c83f4b9f998a328c7ec8b9f07d60fa45e94cc58f4216ea65cc859299532d63d0957a993b153c640449d8abe0fac00d83ed004245d424e48f3993a23cc25c89e0993b12f425b88e898ff12c479d4c75a2ba0f2a628d72910d9313e1d390f4985b15741f583ef185930e61a183ce985b05ac6aa4c2980c2273a60dc05b257d2186ad1886109c12fce1678b7897a7048c094845897970e749c748bfa9d6192445f885708f92de636789fb874a0c124f4c7bb018126de1f483ef130715242784967a04e11d474e48c7859e0edc198489d83520c1a44cd4cf21e215aa447c3af295122363758516905f0d1c1e748098352028237bc4b30ad11ade36a94e88d23087c0e1456d86a612fc2ab856d0af6151c2dd456d86a612fc1f583e908b215b42cc85910b761eb461545bb813a251a2b9c5470ab21e8c2bd456f855e43aa2b6c3eb07d20d4c1aac4bf08ad0d4e030891e83a719243278982830f259c7de41278aaa144a092c3b922f1046e1dc90e280c3061c1f481270ae601841a9822106a9043e2aa857a80c3049c0c38061043208842b981f51f4e3dcc087880510f246fc0ba9714821f0fa4093818700c208847dc821f1e8215bc7e881f522de068c1218e7d02362592030c573024e061c1f4856d086201843488f5480c30184121856f07d215cc2b68431205604941f58013004209140678c9c80c315cc1f4810f0ada10c475f80610bb6061c09381f50d6e3d542dd8875100a45c420c857307d210c4093818709f2074c81884ff02ea3c722ddc3e9006e16ea35bc5730862061c09383e90d23086c7dc41d383ea0fa40e986911f11074e402887900c2176c2cc85a307d2074c8df827d061a40b4394878f206515b609283e90ad9178e0ba8f22821f0fa435b8187021e15b62f183eb28b610b4839856d09891ade00d8187021e0084077857308620fa435b848d20591ade13b856f07d215cc218902b0bb6061c09381f50cfa18cc35b8f8900ce223a35bc3e90d2308547dc4125824a061a2ddc1771ddd15be0c38125024e16ec216856e8bc70fac1f48e571b8515be2c88c1b0add16ee0c383eb07d251a4a2d4573830e049c1f585731f1a08547de457387d615cc7ac8127030e3fdc7de8221208605d40bb8f1f1de2488c46891468adf15bc262457387d6049c0c3821b1f79049e009801b085a061c05083eb024e048c7de41278026006c216818701420fa42b98353024e3f3c2188fb88ae710b42c885990c550d567e1842f1f710d4e1a990230862413a1a9c435085e40a20c3c42d0b3216441f583e916f25d6431583e907d62de4bac85910b3210b4313872b111a1a4497a8743030e1e0c1a9821706a913eeb8588c086ab2de41f583e917963ee21a9cb7907d60fa41aa904b20923e343498c25062a17941a94355886640c48178f890bc61a4c612831506a75934408418787d20fac5bc97590b22166421686270d2215cc0c38353174227a43dc435387d20fac5bc97590b22166421686270d221d0c97a888d0dee1cac0fa818706a61ee43b1835509f610cc82590490d2616ec7ac821d1f7913ee1f483eb16f25d64a23857309523b9c00d8013203e40c481786930b763d5496088c71f120b9c18a86fd136e153c27d856324ba137a2ddc02f25e616ec1728809113a1ada1aac3e907d62de4bac85910b3210b431386910e864bd4446872b03ea511c773830d06aa40bc4178bf31ea920be1f4902f0b221664313872b0036004c9608337118e0b9c0b88eee86ab0c341f483eb16f25d642c88599085a189c348874325ea223439581f5288e3b9c00d8013006210cc82590490fde3d6496083371f1a22640b88ef086a70fa41f58b792eb216442cc842d0c4e1a443a192f5111a1cac0fa83c506aa0c341a9882f105a446443c89fb006210cc8259049184a4bcc7c682131eb127ee0fa83eb07d2407c81791bf1f12084c7aa802f25e50d562c883e907d62de4bac8599085a189c34883c50e86223439581f5004a006c00983dd13e205bc4fd817902ae0b741aa882d22e22f4c80f90310bc6313a5e9cb7907d62f2e2198fbc918f40c44638f8893f72de41f583e91e3e10cc78e46f78dee22365bc83eb07d23fdc2198ff28def07d41f483eb16f25d640c3842d0b3227ec219888d20622f4c10b94731f123d54612802f101e4464979902f25ea2f2c37b4bd396f227ec21983e91f7122365bc85910b320fa41f59759085a22325e5c1290ae527ee2c883e907d62de4bac8599085a) (ReplayFast.packedGroup 6 0xef4a8545918776599a2b6c37906d60c02236c62f0bd62d94315434f833e092a030c0130b96510a010c6972da5006e00d80211d2e11bc747402188e611d4811401ba0a23a84238902a8027018443687fb13c615b446c806108da0d5c43687fb030a02d448c85bb00420eac48883ad120a0ea43ae834f0b32164400d8013046a5b441d382b1054609ac6b7930a8adb0184476846c80c30184495856d295e24ca236c0210ada24cc030892b07df153cba443eb86865c42030c9190aba30b42b6893308da00841f583ef00c2144428986eb02b224fc48f8911105a0eac1a184a90ad621ac43b88250fae0c7c1ac83ca929f0d341e749198042253c1d7856d12662464ba4493990ee1f5cb53490ba97221dc3eb83af2d4d0d4e37893a680430d4c4e180211851215642f885486a700841a948fb897a5c42478c6eb2181168e2a8849c8b3f12f42b543ed846a0ac415341c18ab21e5a04ec38d18e100860c488d90382008404e82af13c21ebc2dd409d8ada24cc010846d12320d3c2cf85990b220fac2d1936711e2265c25e809d133615a43d796ff10d621b4661898f214a1fec1b195a307d923c62b68933004211b44784021804224fa1f6c98b136200962a8939680431cac0e0834f00421bac012914d07da5b444f8890a87db070415785990b221cac314914e804b0084375834f0b3e16642c883eb07da168c9b3802511e226743789787132123c62b689331272253c253c4bd02370ed45fb4025869e0eec903402183821664012801b0026008408d84a7220a49dc1db96db11e224142b68933123216642cf85a30b224d9c1a783eb094212a42b4886b214a24e49cb894e894f046c39581c1073e15b41a783b9055e456c11a84a72da25b6c47d914d0f661d6c4b78d7d070925be01280130b460b6c8ce90c691f71cac2cc85a30e4223c63d285ba894f070411a82af07721cac1cf85990b22006c31481f107be129c478875d0f4a22d44c3912912dd23c6883859907d6168c1f797810e3d129e2cc85910e5618a447d89390c0e3f7a08dc34f0382255408d872b0ada167c2cc859107da168c9b384a707ba4f34740871e894f0d3c0e08955120a129c08d4791877623c2253c5990b3e168c2c8834f038225549b3872b07d60fb44fa84a72f0e1c7a253c34f07d60fb43c884a693eb3aecb778fea92ab0ee415790e282371cac0e085990b22046c15c82af0c5227d44aa89970c0e0f7484449f58b3216440e0811b055e0d3c2cf85a326ce0f74769908d04fa3e8a08dc1c1069e167c2cc85910b46046c9b389f913ea3ae24fcc34f0382046c48249f59ef209f47f449e183820e7c953834f0b320ee411a90ed2a4d27762a886f6939f1e948ab49798f5e529a4b3cfab14ee388a4afcd6303f2081c7cf48ff87ba3d0c71082031f5123ce1ee822c91d3539443648df8aa250323f1c209040a38121f4c7e3056f273c0fb959083a70e84b5f41c1831207042b684a9126615ac43687fb03a6501c47f41d3a99e237a0e0c56d1266074c47981d30b3216440e0862b12ce0adc0e083e9042e3f1a1f4c967056e07041f482211f8d0fa64af83e912ce0adc81283eb2082074c1118e47057e10cc474495f92ce0adc0e0821d1f8d0ade2cf85910cb107062cf85910cb2259c0e983eb07d24104812905b086223a47e383eb20820fa481284310b22009400d801300420adc15f92770382338c4af48e992f2004c01080cf237223a24b3c1d300c225e432689e083a7167c2c8865913ba259c0e9905092cf2774416859f0b2219643d7801307d2008483180d312cd27b605f8e7a93cf1544a0849e3a99e23fa4eec56d17e224ca4ddc05b1a6d23de1c088f69217242c4dd8a0d0df227d24edce1d1eb5273e7b781fb1f5123b61ab88ec936f11d4a0447858aa21e12397c3b322a51cb64db872d21121cbc809472d8e5a1ccc80e49b7a036423c3989086930f027450241d383a62814326898692df02744b749a7871a268e1d683cc92cb0ae4a6b49478c862496345856a921726ec37986f513f123de02d826c91d7500c81a448b82765e0a1b1c3a5276d0d4e2b6818e869f15b41a9818f069e0184260891e86a70d3c254856d126601843308353091623dc485856910d621b485287fb06c6060c09d89b713b61304475436386ae0e4c3c589b113da1b6c1b1490b8ada246449948eb8306523c09d89b711d523de04e84a9124a278c2a89153098215a41ab88f711db53bc43648e3872e4f02245c5bb0f4a1d741a981891ba20d3c0098021019a122c75190c3017e152447543538ada24cc2c885a309b20d4c23688ed0dbe238a476c18906a60d3c24586790f4a0eec3cd856d098a12a446c856d126615ac43687fb0f4a0eec47694072db623fa476c7a5077615b4499846d09b216642c883eb004a006c00983ef004249dc314944102ea05dcbc097071d66070cb788f67201a30044854353869e19844a7856d126612a41a984c111d9249604e8a0e923315444a748f187421e941ef434f869e23c2479c18911e523c6030891f105b0fac1f4882c869f19841a7856d126631cc2368939129e24641d7878b119f32e4467434f8312018448f83eb07d2116422b862507d60fbc0ba9781013a24e446c856d126612f4476856d126612f42368a0f0f5e0d3c7e64125855e0492476c55122a615a41ab886d29de)))) (q (q (ReplayFast.packedGroup 6 0x30a609d8c44984f0fcc23b4c158aba1e5a600c4bf24612ffe25f857297ef15642a3879b174e1e72430c14510c12fc6339866d07ed2fbe12c826707092fae18b83131ef12f4e78a83151e0d23be06088ee97a3025c0488026979b47dc87e4baf8db642ba5d4c3a72dda425c87a865107ed2e9e2f890f50c6e14d25d0c709297d1dc61d1877113352e7e31b85f307ed020e8b691410dcd015602a802b01052e062aa927496ff1a5c39f872496f7157c232866d09450bee023826505f64ff25b8c7251c021c7a5b5c5cd0f01004e00994b496cb004cb9e4b5f802648ea5aec0132a252d6e0099740968f004ca974a7780265c82507c0132d8d283600996fc8d83004c3604a0580265b7a501c0132dad199e009866693f3004ca7049f58026596a4f8c0131d85278e0098e7e93c3004c9b149cd802652424e1c0132c7d261e0098ea492df004c924493380262eba495c0132a591fc600987f0923f004ca9d491180265412482c0132a45222e009935a910f004c90448838026510a386c0130e191dfe00992e28dfb004c880469180265062335c0132729184e00991968baf004c8c245a78026459229ac0130efd0fde00985a6804f004c01342758aba1c1c3cb41ef808638ca0dfc20f286106960208690834713249d841218086101a089c113034609d437e805b06de0df469b8d870b6208140908db107ee47044419119228e343c94483031b9a270c9798b5f005e334410a8d708243016c69b8113034609d40cb836f06fa26d42e6830313862b72089c1a304ea065c37e8dd500b634dc6c38d9f037e26d40d287db1106044c9218d2110920482089c05b1a6e361c10285b10226373c2ec8612834b016c69b803b1b0e08142d8875b223245bc0d281ef138506fe02d8d371b0e08142d8875f0eb636c41fb92d923820b744e18883108e44640df916f09b21b9c0f7c5c703de371a1fbc75f0a6a1d7429d872b2292044a0f7c64d0c9e31e20d1c2750dfa37540d18e571b3e10fc090c12119a1068e6ea86fd04ea361c0f786a5110e016c0cb8d37040a068c4da85c91b8e0fdc090c1211ae10fde02d8d37040a24ac6688487005e372c97985d7223a309a0d1c5ff1b62176c5e88bcd034644644418c271b9616d46b841a39b6217fc5e8805b034634da0f7c1ef1b0d04863ad875d130e04820f7c3f719a2065c02d8d371b9a08144828ed71cae17ec4da84870b8e372c6e385d70cfa18cc0f7888b2232068e0d1896f290e35c20f7c06d0cd609dc6b8821503dd2416009805b1a6e08142d881970bfe1d843af85cd251226d48c285a71a1e2f346e585d50bf2451c33e81132d6d0fde0cb8439087e37346d8891f1b3d09d637e85ff1baa016c48883f7045224cc4958d531b0e2414668805b070214fc1c1836f0a6a14b41be853b087e34dc6e68d9f0b9a4a2413a921f0602343c6e3827319e60b8c1228b46920b016c2ff822919a2016c1be836f0d4a0c0c48884391a6e36c401789c325e62414402924310f2488c69049bb8c9635da499c9331ae1221e4438d86926737541ee86fd0bfe016c1fb82290eba24445c0875b16fe37541b7837d0f6a2dc44998b5f06061a94ba549338dfa17fc02d83f7045224444998b6b0676361a499c6fd0bfe016c1fb82290eba24445c0875b16fe0ddc1be83330e1e1bac5228b7a9223016c49989111a6524ce02d820503fe34b230ac5dd0fe90d4629a875d0a760d421fbc6151ae10d461a883f68c2b1bf46ea861502ea24ca4d8c73f0cbe46ec2784933937624443b0875b0eba361c6a98d212446203c88c91471a1e4a246cf916f048659c46e3846f1361185602d8d3702ea1bf448889331baa18546c38d531a42221c6fe46158eb61d744c38ed7008605dc30a4911840a07ec6a546fd9baa370c6b886fd044218bc3a2891102ee265a4e1cd8705ca3732488cdc31baa35c437e82210c5e1d0c3a2891106fa016c1b78303137624161be83770666361c6a989051b9d244602d837d06de0c0c110838106ee1d6c2f794872be651dc139833502e6265c6e389110c9e19245d349119752193460a46fd8dfa3342482c1f728691bf602d8d371b8635c46ea8911042e07d401786fd1386278448289e313e236444e68d5e93e300bc4f0890513c60df41bb833300b60dbc1818d871aa60b9418a8bea93c7363c6ae8de52876460c612490586ee0df49218331120927860178d871b9a36c46a9929325e5273697988072875270e6e18d711baa1d6c3ae874514051bf66b88dd50eb61d744e68dc31ae237543ad875d140617b497a8911042e1d843af87430c4237d48c384f91b0e37346e786fd1aa524463178745138612a44dd891117fe10f49018d9e9223016c1be836f0606361c6e68203122127364c38bfe93871d6c3ae89b1930e36f24cec05b1ace34bc1728d7a93371d14a2a499780b6265c6998d3f05ce34224cbcd1105ca0ba468649918b7e195a4c7c05b1a5e33941228d7693172c6456e90dd161d24163a18904824308549438120930f15e44e6408580b202124b7c53f0a6a14b429d8cf2927f016c10082071a5924ce02d85b10b5a34fa495ccd1088236f2090c121196d1856296853b0c29247e2e689b49233047c068491185ca2d7a482c75f0eba58aa476cb5b16ba0d0c5b348d98b161c7a416c4bd22c116ee009827104da029c8884599846a) (q (ReplayFast.packedGroup 6 0xeac486438b87120e2c4b948e58aa21e2a458ced51e520ba47824391832e166c2c98391032a39ca416c3cb11621cea1c8c91b2d863f643a287432e56067c0cb819502ee05d41838337135625643b3899f136625d447289bd072225b43d089cb075e1544416496d92ea16842c981950cae346c7f28f4505ca3eaa4acc197066e26ac4e042459f661cac0cb81951e2e3dec7a58ee500c60c4c1718037246a1fbc7f787411fd9067e122819f13760d9c0cd819506060c040b886cf0d4a25640cb89ab0e825b0c1f4956512d926ee4ac819f048a0edc1dd83670b3616940cd81950e4258940cb89aa82e705cc4d5c9ab13762f4c78749bb86322fac7b749ab9f622fac78a4959833e09141db8367033606544d58959060205dcb954485832e06547a584851f6526ae4d581951e8126ae4d581f707ae3eca4d5c1971ee526761cc864b096e35420cfc2450772240447e890704620e441db890d033e23e41d482cd0776252c3aa891b2c6223520cfc197032a07240cf8f2e930324ec3578906848b3434122836f0eb616842c983df0cae26744c096c307b626ec4b6499d8b42164c3ad86570b4a266c68e875b133a26ac6bb4d1d933a25ca686c24506de066c0ca8d0d1a3a0f7c3a283029a3b09141b7875b1a2f066c0ca830102a6575a686c24506de1d6c4c096c312da340e0cd81952ad20c0a4ddc9bb12d126060cb81951aea34bc0fd8d46848b06640cd82450742542a122cd03048a2614324898099b31e2c33f856887b7065c0ca8cd8848b09140cc819b2a1509161ed8d0d1a06345c1224d1b9392192c4e042459d0a06541228f4a9a2f004400f8117019534366818d172e56065c0ca8d0d1a33582c4a84d0dae56004400f8d191a1a346c0c480ca9a1b065c0ca82451a1934266848dfa9a37065c0ca8e711bd207e47334d1992da192c4b44d178332066c1ed950a9a2716842c98197032a195c7014d119e8e3ddc0fc8e269a1f1d0c1994d0d9bf63cfc684c1fd1e5d341679f8e1703f23dba681cd6f21a65cdc1ed8fe69a0306640cd839f2a1533f60a2895699f710242784cf78b42164c0cc81950d7a19541394cf5a23e4882675c59b0b26065c0ca83e91e7e3dbc31581f90136385a48dc0992e551d9e0c588d51236250c48d8767027606344838cf519ee06546758ebd12961fec5d0883b121a33e619d83ce99eb33d467bc9d729ce274a67ac7a707122d94a78476792361d9c4a14cf386765a3cacd4767920e062c48d88d5126a16842c98011003e192405f80cd0caa3a2c73182e70ecd33ae1ca958910761fec85390c52c512d961d7894a924f121c28b491b8316235435e89270f5a151c2d0859b0b261694600891b16ca02fc6758e8707e62482675c5a10b2651b4b4f83a70cb1249e48387ad0a8e065c675836728da1df449086a5031a245419d890d19d2249c264886099e3027cb004ceb831a245419d8347121a23e40cd819706660cc40ba8197032a08a46758741271133b619e8347136533ae3d685470b42164c0cb819504521d0432c877899d305ac27b4ce78d9a42ba672cd9521a526be2ae96dc8b330ab42cc49ab935e192c4d54ce38e8618a2670c71b229930561b38330968f02f44a84a838a561902525c7171829291e19d9700931f02540d5822290571b6c968482783b244d2190cc77148e192452540139ade004a179c5370a7a1442009c98f077208d41ce90d321762d1c00983b9073a0f7c1798b4704d20c1c3b682352a32171c4c790bb150615845a98ce12ad6222cad88ce30dbe25540e386a50c860b2c85e86550f66165431c976329ae4bd408380b5229a50ac375967302b256d42548767167a28a457d882b104e21b4190856906ae147c99a818490571fec429948f08f60d5c28f8321299621644154ce38b8e0ee41ce83df0eda1d1432a94d70b2a5d8a670c269235e0c1a5a9c2a711060a82541cb4705e60ee41ce83df15062d4c13495a096a70ee45a3898f217a42ec11a90a3294a011c0c48b5295072d1c1dc898f21760e7486982351506004e85181b7008e004a5a9d19d2b16513a541c2f3168e09a418385c70d4a190c05a83b90caa234c0838a83031a01f2541c18d0ece2a0a5a3c98f217a0ee485d8235073a431c13581b516a62d1c075944e99bf22944aa4cdd8202336e3f5856896a70e7411a826b0772263c96985cb2a32434c4fa915b00e62552179c235131e0e741dc82f32a92542a179c3b9046a2d4c851839d131e0bcc1c281a902fa3ac4af091cf023e0a8445292ae96a7263c6b790bd077208d45a9858b239e0a8466d81f10312562a66dcb530b7e05dca6b48ff91fe336c102966299b737ec1048f3e96a70ee44c78d6f21760e7486980450025263e1ce837d0eb61d8402d8303131e4e9447b498f831a0624068837d073a016c18186a506021d843ad875d07720f7c3d995372ce21b4c4c78b5300b61d843af82252d8607741fb4b5382761d6c5a981771e252d4eab18b5299b308941f489508d6f1adc88d95c099af0844af94cd182a65eda291c4790a46137a665c5c121f1332633c915a998b1fac0804cb9974e1e6a651c7170e220fda63cd375213e0272639c5570a2e145424385290af531c61c79534988b106cbc04c2d8e0e1afc5f88c148acb13242b2925d09c1018611a83ed05620a84868806104d530ae1c695cb0139) (ReplayFast.packedGroup 6 0x3554008801f1ace25c486980cb28e233fa4b8c971133216842c986572cfe26526b3cd55128622ec47e4d65875a357e35794f299cb0f741e983d919c92f0e25e8bc29abb43fc4494d5b8cc256d25a3c951168e192c7534d59a676427c61c4d5587aa2352682c197032a34126a9c1ad2c31100e275840328b13546265855b1a9f10940454d4d83b603b41524d4b914a5de26a3d37f27c21e5a6a1c06d0082173c60d4d3f86520c8c1c24d3b825a01743df47c780ba02943e34d398eda476269bc2d527bd34ce2e285ed089a18aa698c07b1a29212622a946a8b0321241018580828f04b40a34d2f8e060b5c19a4d2d82325692694c74b006a1d42693c26504ae22d22ebc64929310a4e1498f5a80c30ac447b8761077a0fb411a82a10ebe175c2df836f00c2349c08b8f129a4f0ef4158941f06de1d7c030823511ee190c6928e0b016a52645534d25877a08d415081e30eb60e9c692866b02f65a42692c3a70eb60ef411a8d6f22760182691c34913ed346e2ae8d1a9a3b1c3cb2b4829871220a24dcc53313712fbe02d8bee975f15245d741bf80b606fa1a9c55106a529064c08a409a3705acb6a4c73877a31ca68cc05b1a85345e02d930c9a2b016c9604967874a259a087c545021d34362a28c0099cf15246734d03873e439a680c3b7226933f62a293488b5f0e942d74ba38b7a2e8a48fc373123d33ce02d92cc97431e9c5d041a58b8a069247bc36f11ed26d60cb89b4997b016c65e4ced80b634ea1e3c343078d33060c993aa99731d6cad646b987621ae263cc55b2d9520a619d882898ef0e4cadb49f9877a27e24f0c55b13c131d6892972298e70ad4b1e4c2987124ef218dc3890635280e1df8a0297ef16fcb79414d85a605325f5c5bf1ee9261e1df8986923f0e0448f4bd38aba328c3cd4bcd8aba282e1d083bb14152df616b86a2950312e425e8b7c948b132c6224a0b8f4a32e44e74a0787761ea415449f798ea159a4f9c2d502c646da4e5c7a317ed27260cc819b0eba0eec1c249c58eb65baa4e0c3c10709041e083826a937b0e3467949bbab6a14e487e4967833606549e749619a02067a497c38d21951af6372878087ab24bc078875b12ce0e9c1ea90d3031e34041ee82b92d5223e21eac0f112c20f4c35e83d4937314e42478510934b34546a082e31b25259e3ad85a10b26259c4b083dd07420f4c869852f0cb24f6a4cfd4070aa21fec43694ca930b065c0ca8deb1cea3d6a4c0cced13420d044cf497b832e06547338e7103ee39e24b3c19f12c324bc889495788362f32497c92f031a24524a5c4b52132565a497c0f1125e0e9c35e8199032a09ac4a588f9055a1da4acc494b925e0e9c0cc819501e21af413986430eb6066c08a838507525662497c0f1078a252c35e87950b36164c0cb8195125e0b141c88e850c520fa45a3492f92961ba4497494b8f6224543d1892f96ca5662480c9d3131a19a44ec479591361d9a1eac199032a0e84135819e87870d9c0cc8195246604a42d0859b0f26044415882bb07aa048c1e183bf11f21e540c587ba8f2b0ea41ea82bb0562190c2d0859b0f260444250812307860efc2c981950f2a18ac3a2976b0ece106c480892f2f1a24d44a584b126b11e560cb81951bf10f0e1d485a10b36164c0cb83c30f2a128c32a876d0f421e8c3148957131a256c4e989b313a2259c4ea49578b36164c3148197032a0e344ab957902e2254c6fc977319fa25824b3c4b10392181c7c84957871a583cabc4953833606541d1830092430e6c1a083ca91eb0e341d596791302432238fd3d90af50ade38f82b682bf1c7c0af81971a2e0d9c1d19755121a23d450589c92992261247ac19702be1c7c68b83672eaa24340ca838d079a2604a79471f832e057c3b38ce9121a062c47a892107461c7a47ac7a712a51c7e38f8985213623d24a9c5550336065438382a90f2e0d9cb128c729243340c4a1471f832a25ec38f48db8f4e0aa20afc15f056f0adc4a14769875a240215bc2b712760e341e7883b214e4d044908768861319249c542b792760d341a482b70612090c46d895312d20eb485c48db878a166c2c98197032a39cc0c582c4861323f41ed8906856f0adc47e830912ae0f6e1d18d028613166c2c98197032a0ab473942b7856e24d4a7188d4856f23e42cd8593032e065415a8e7282bf0c243d38559128626ec3ce83c50ece00649e4890d0eba065c0088195003e340c1b683a30316032c37480ef058a0e444dc857b22d6259c0af92b5056e0f6c84d88da92cf16842c98657032a269407a8c7712ce236a4ddc76706ce340a4dcc4810ece008c2d281950aea5704b1149a5832e065468c49818d4a20ec614830686130c244a5471f940e42e438f8d0286130c244a18767032a25eeba586a515020c1a38fc3a313110c26184893b0b4a166c38f8197033625ec1a4833306ce345c483497b92960ebc4bd8c7913ed25ee4a583af071a06544bd90c918561a94357813b060e26924bdc3af18f124863528195124256fc4c0430992960e340cd8195075e26e404e8839107642943fd90a713764dd44fb90c91d7a533486686a50276269418483a3018a25ea4dcc9b9141627cc4e286f9148926e61a189c913721bc452249bb93e64cf44e2497583f633024b9c197032a3cfc4d582e902e23b824b6d0ef295d256668d8974921b))) (q (ReplayFast.packedGroup 6 0x44406e836701960d3400883330e8624ea008c195046200640cb83e90b420374065801f074a0e8c4c8801102be026c7018111068225620afc019032e08c40ca83e903ea166c2c9862a8197004400c823103ea33aa008c01900223e9c00fc0dd06ce04441e28019032e08c40ca83e9048a066c1a683471302343c4d6401180220f5408883c50195004608883c50022007c065c15f031d007e0888019046223841a38fa6802303741228111046200640088195003e1dd41d283a711c2032c46e83472cc90376088819901ba05cca334199832a00640cb823107d2166c0fa85930c5105ce12281110032065c118819507d207d42cd8593033618a46758745068e0c0c4834111833e0624088819f0032065c118819507d209140fa859b0b2626840fd874502e6026c3154173846200640cb81951a0a34441728d088223044400c8197046206541f4824503ea166c2c9819b26320c0a088c19f0032065c118819507d207d42cd859306ce0dbc4b0819907460e944bb81730c5a026c0888d1282e70d9c00c836f12c206641d289d7074625dc0cb8231032a0fa4122819b0e861d141998307136605cc689864b13a505ce00c819702e506661b3801906de25840cf8197046206541f4824503ea164c0cc819b134207ec3a18333130226cc682809b18960a8c7b781c9131907ee0cf8019032e08c40ca83e903ea166c2c9862d13aa026c1a58d04833f004400f819f11ce03340fd419f848a00640cf83d71ae225820cfc19f07aa275c1ed83d5033e0b0400c819503320e2c13683670b4a00640cb8231032a0fa412283d5133626840fa859b0b260afa1c5c9c713ad0b061ea82450032065c118819507d207d42cd8593033216940fd826b06ce0e8c3b889a1057f1e4c31483c30e8626044d989731f5d067e11880190022007c0cf89770196239c05e897a848b08c400c8484828f00dc0a34231848a006447c82311236063a15bc80727f1091600c88f90b36164c0cb81952e56027c0ba8177044a39cc089824507ae2582118c8f90032166c2c98197032a39cc00c88f90722065c0ca87672c2a254a0fdc01903320654915819e823b4ffc08e8f9d03f2394a08ec20703f6384a088c64f13ad03763ca82b6810b0dd429b879c80330f6400c82bb056a0afc1c5401987b204a409182310032166c2c98011010a1024315895d206a23ac82f843f1c95021600c823107b204a408e89690582044409180f1032e10b448a896309623e5474e8ec51c96021402f80a50fb21f8406e42c18b2600440ca8f5b1cde12b423884b112ba3d5c4b18d0d225908c61ee801907b22434160801907b21da411882b70f72195c477423187b2256c1cc82b504611da616083d90ac21ee432b838a85830f641608657003224d41c5c38b0ed250bc47e465781d2195a1c5c38b13a50b0600c893507b20b0415a895b12a22d94a1742c1803225c449a891505810e2e4bb88e313190b063dd838b12ce0b021c5c901071a2622160c8ef0b42166c33d82c1003e00440698993130a0e2c1cc498591de16842cd867b0582007c00880d3132626141cc499387b2065c0ca81291d3612c425582290c4a277a4c4c901130b2d941e6883b0ff6533c47e4935926a0f640cc8195074e48ca49ac3d90b42164c32c890d857623e23c9c7b50ece1ee200cc3d9024600621e1c1970336580a00cc3d902520f64088899303ea0f642d0859b0b260f741e182c10cae00641b3879324e2062c3dc87bb121a19643c0490d832e06543a28df88033065c0fa899307b224d41ee83c30582195c0ca818b0f7600646fc859b0b2618ac011c74312ad00663dc89c90eb6434c1d287bb03ea065c00c8023033606546fc8743066605bc5208179130a04ec486942f185626224c2c9d313a20e6425889848787065c0ca83c31bf124560c583d88787264c0fa859b0b2618a4315874312ae0f644c983c305620f740c58915139206640cd89c50ed226624e4c197032a32ea4ccc1970032008c0cd81950f7a0e34abc813b1bf205e43a1833302dd264e0cb819512e225f66018f851ea607e471a497182460f624afc1f71f3d250e8098f8503f63d4a49ac11d07b10e660628976846326344bb89d704620e6432791c510e523be2d0859b0b2616944e8897d253e264a46ac95f1ac63cf41008f6a8caf065c0cc83c126b90f661ec8d5512850f6646a88ef0ac2063c4778ce507b224d44e484bd1aaa25c42d08593032e00440ca801f07ba0abc4cc865701962d1c601807f073607aa4e4c971055a0acc4bb89d90aa22f0a1ecc8d519ca25c41ec82b312290f666728cf711de15840c789711aaa16842c981970022065400f83dd07b2272415789991a82358432b80cb03ee2d1a67bc97113a60f743744ce591de26561e2913e91df23bc1ee818f11de0f746aa82b713a60f746aa82b7132923be4778ce519ee33fc6aa818d0b42164c0ca82b713a6275c32a86491ed933de4b882ad1aaa063467b4cff91de06344b88ce5055a065c0cd819519fe3e14601817502ee46dc4a98a4099ff25c467282ad03ee07e40fd859b0b26404c71a862902ee254c3b34cf7856e256a672cd55031a0adc4bb89d311ce538c4eb499987ba364c672499591ce539c4eb497192e226640c7497192e235544ca499992e2355415b8915132b0f6467b497191aa0b141ec83d307ba) (q (ReplayFast.packedGroup 6 0x25165108a0b031e2c0c5cf8bd10dd225125e8c7a312892e7e5108b9f16052f3623281109753425c0cc490992122cc25d3c8570c9a11ea5c7c12d171d2e7e49b9598971f0584004c30b00112dc63d084dc96cb1bfc1c8469d8d3a04dc26b4b5f8ca619440654b5b8aa2160a323c6030c8e1a3a5a3cc6118be307253bcc9f193630da520c8b50d3e59ba507c393030928368789596941725645974a058e9634a45c787508d43150c35084d6928b2514acc496b92d64672501c9370f2927f64b189dc93bf1feca7a4985841259f24b9c1a904521d14183496393fe21b24accb2b29ce28824a8c5c52c3d25363af913a928b0ebc59847cf8f9e102a002c0051a751f1e00287c683a300140e846b1800a1ac249ec0051981002600280088f9b00143e647bf800a1efa41ac005106921ee002887a8b1300142c447c1800a1f023e5c0050f951f0e00287c2926f0eb456649318c0a1cea494c617099e07ea067c96b019e46a493e4923a0a24494811491d8af240ca48bd51916e1243e1ca8c8092132b342538b2a8b4f0e9c2d342bf8abe0afa481c3ad11af0f341b0c84110b20d82451c5211066546c17648878f42425c15f47cf801e135a126d42f0c9a0314a67835f2aa2093215fc79b0dfe0afa2c3d4eb096213ea2c1c3af21424e5a292c7cf2685140e1d6916089bf0eb4258916089bb1c1431643e7910e56221f2cc5129950f8e157801287c302d4bc74361896215aa002c8d7122e0e34498800512520f844a28361107621043fd90a710b2571caef856a86c3001449483e111ae245c4ef894d12c60d8449e8c39121e0efc38d898486c3001449483e1128a235c48b89df129a4fc4481400591ae245c1c689df129a24c42c3800507ce160c1f183e50a9e52bc932852510d621b443b836110c61fec3eb85032e1242540ac86eb062e243c95183bf22621fdc48488a32d6a1bea1f0c9df129a24c42ae83e10a9213744ac891c89bb0f844ef894d11ae245c498856b10da21dc3fd87d7212a04ec673893d1872346c48743e191ae245c4ef894d12620f841f3892309be24241d289510f4224f449b856b10da21dc3fd885d0fae425426e8c3902761a949c7890e92a3248c26f8909074a24c44b9856b12a22476255891c92e7235c48b89df129a459c48784df12120f841f3886d10ee1fec42e87d7212a137461c813b0d4a24f418283710551235e49889370ad60624436897311ad25461f1895092e7214c4b949fb8b86199a4fcc55d06ce0db43ce94230d8127d62ae84cb0a921d6c3bc90f50dae0d9c1b686c128421e724f8c09902f1278e2e6840493c3157c386498d876626324efc9310aa20f9c1f2875524c9276634b97b893af19b436049d58b765c1433349d385ae512a26fd5a3028a1ff442f84de93a31c2c38080ca939b1b3c3a54713877e1c4c3cf49cb8392082a4ddc4c11375272626889fc938f18e487a42ef859a0cfc17749c3874e1c5c32b81730ca626ce0db9514935b194c3c049a188ca1944456493192c624c24cdc7bd018126162af89849333025414c808f004d264e25585689323093ca6a498d88361e2c3c486610dd625824c4c78f0c95261e2139780920744cc48144df87c20f9c26f49858f7a1e6a1c7c38f101514961f383e50ace2614435835d0a4925b64b690cc930b0f9c1f289f706c24992386c5490e1926062af870c92f7114c821493792c624c4258893692ef1e8c37448558c0a1cd223cc47910aa137a4b9c3e107ca02fc23c4971881233f24b7c407080a002cbba4969880a44942e6877892cf0dd41b685a692c7062c46b896712c612d449b48618d6621824b3c18d122d258e1f083e51962565a008c2b10021258691395b492bb1c1c87e495b8e36145a4acc4cb07c20f8c20d8db126ca36bc80f854302d205941ff8467004d254e04d817892a3106c82645598ab21e9c2bd493b873a462249ad0131caa07f47cf491b859e27ea48ac9dd122343c4741490d877a4faa483c075230d24062a3878091fb0ab470548f98c3606a48518beb294608e436180ca8e4f151c89290f50ef20d9c1d285cd0e4e4c5a477c3b7056653049f781d906f21bacb2f82a291d7154459348e79c5607f47bd43199f360c6479648e1847602ca46ec2cf2e59233e4678e2f03f23d32467c1f703fa37fa025c04b2d190aae11a82aa90d321a48a284a0910f210442c8839214a0ebc2a88cd918e1201e46780248fc31e9c0e047d989625dc23cac64918e11e4e25890a88ee312f4a0647698c6e38423b3c5eb0e86189a008c0111a491c360088a0a8dfb00445e646c180222f4a348c01117a119ae0088b9e8ccf00445f846578022328a325c011174d18b60088ba88b77004461645a78022272a2d2c0110b750436008810c85ff004417f45a180222d7a2cdc01116b5164e0088d348a6b004453b44ed8022283a24dc0111419121600886c087ef004427643db802228121ecc01114050f560088666878700444fc4399802227d21c8c01113e10e2e00889e2858300444f042bf80222732122c011138508c6008898683f700444b7419f802224420cdc011197106660088886832f0044386419580221bf20b9c0110d21057e008866a822300442d340dd802214d2065c01107ed009e0088026803f018c8fc4019802218dc2f8849b1a69004612282310032065c0cd819507d2) (ReplayFast.packedGroup 6 0x31fc6ed96832bb637fe25089910bda05d431585c513b50a4e63f8ddb2d06576c703829300823d3c0508dfd82d25772625d1b3189506f6089913f037a234c6fdc3b907c608d415c87af073e3784ac5919d001e5b144c785a50c42076432a8d6f0b3a0b6c8fd4de1877208d415c839f0ade35bc69a8dcf0caa0e142ce86372da2255416d81311a1308440b2817891a708d447e812507720f8c15c81130f5e0e7c67b8d090c42452c46996189a135b148cd80cd070a0074987963899ef0ee411a839f0ade373c469c8d30ca926a6b978e5f05720e7ca6b822b02ae0a540bc8d6f07ae34241c2497382f6445a0ded13f05721ebc1cf8cf70c4225cc10f89a9037a33ee996826e935333dc4b9821f0c4244fc2b084c50f5e0ae4503839f012a37848d0497399ee18843a187450ac244fc15c81130f5e0e7c67d95ed2e5e156c6b7840907ae37dc4b989a923ad25ceb978e5f0a96055c4b981789bef06a4a9c90c692e7156cb97816b02e257ec6048a4b12e6119c6facdc30a8533ee67b87430e8a158489f84c5057203d467d84cb1bea05e46b18517008a4b942774df599f6158489f84c5057203d467b86210e8a05c490f84f499f7158489f84c5057203d467b87430e8a044c3d78a070a9633ec0bc824f008a482c00e855b0946055c0ea94a099f744fc15c83d701ea0e7c0b58171149625cc111898f1ade095c0668dc3015647aa67bd13f0f5e0ae4089839f19ee57b472f8d6f19f645fc863826b04e2373c108865519d2378e2ce82db07ae560267dc2b91ade397cb62839f29ae08ac14a807307ae37d41c24cf7a27e0ae42b096c5098a37dc67b873f82ee05d467d870f0e7e5654af44cfb89961d346b186d119f533de89f83d70ac244fc2628df7011e0ae41cf817702ea33dc0d4956d06020b3c6f94cf7a27e15842628df705720e7c0ba96c5011e044c3d78a071bc6466cb5e801d046e0e1467b874d1bf6171c86f4de39bc6162c0d68dcf27da0de4a284de39bf6274411c8de29bf71d3412786e70b2e47947dd4df785725b14089839f29ae08b411580f504d251bcac58257019a0f5c1c2801d1beb34240bc81571a3a37ce87d91a50a2d34260b581f31a1137ae4678e0e9bd34394ac786252bd2379e2e789d09bcb373c13887690ca9378e6e782711bc3075432a859d0581377ea11867a9bab1d2c3a785c11ba9376e5548a9302362a8a6ecc4270a2d37562ad874f0a2243f4212862a9ba70f7489f4dcd8e1e37326e7c2710b9609aa6e6c74b0e9e17043738597004255546974dcba2da58ca6e1c53b2d620e126dfc4d12d6256040654dbd93a2342cac04db982da184c69f4db3adf61d32525d0fb0e8617bca88851689bb0aa41b882750e0e13724eac6731495137684b89d509b9353e1b18db30a52149c6a7482b8a9220aa6dbc4b1023536d66bf81fa9b672d7ca5346d38da604643a84c75880a173463a4db1883627ba6d7d58b04e136b6265851100f2475a6d5c3af07562bf26d4c51d0acd369e2f68516938f13ec9a0419b938e066a6d2c71b066d36862ae87a12791367e58095a315b5366e2658549074e1b34673932722b1324e62d95a317f5306660c95a3192532ee1d3852909a21df465d90f49b3317143134d97808e46726cad0a1274d362e6c58a7e9b27010c9064d91874e1524265855b0e221c5c3c78b5f134204443c04d8f875a5eaa6c6d17d14bf29ec52f90dd1515343e6878c450a5218b26c5ca6321ba2a3a543c5611ae129ce52e8a7921ba2a1a527ca7f14f2046c5274a4d949a29d408d8a729b070254a6c4d7f82f6594a4d6c3a70d9626b26beca17143e43745144d7b88b2170c8964d77847209c24e0c75d046a27024fdc41b2b6a56bc4fd845c9aeb560432b4d71898a31fc82c4d6da1f608a41634d6b9c8a392433e8e46983b30745914d6985b6165c0f84d67943e224c50b4d638a524b526b0c641019535562c585eb225a116a6a0cea31d963e6c7288f6720f607e49744d3bad1a4af422d4d35846a0ab41354985930a24d25aec2cf0e3a2d72662ccc50ad5349626890d69a27016cb0b4bc9875e0ed45e44cff8ac2131463f8cfe9a23186430f80ca9a1f109438585169a1b134428a4d09a61e1d323f5c56b0fd6040a682c70116bd33fe72594651d8933de3878d0a99d75c3cbc04ce582d64b5a66cc2ad0352023c9fd4cc189a243f2604c169181132ee32986e49973106c9144cb185aa271263ecc7d07e63242651c34526bd327e9bf93e10b21307635a86ad15cd30260b2802693b309ac13785bf2655242628e93b08e4b004c4a28a210e4a340c4844725928a158400983bb2db6327c5108a0b183a2cac3928a9f0ad621b443887fb0fa63a0c9e682310cc235e4346860718111c965108b2b128a158460e801314160eec9e6855f0cc219cc3cd89250e4a190c4ec4c9f8026282c4a283a121ce288448480131416425c61689448027282c4a287b11652004c505894514421e94595978d097a503455b4013941625143d88a2107ba327c0098b2898171fe4741401380261e943d8978d183a15a443687fb181624545704c0b9d06302a64fc94514161e943d88a2112122ca264ac56d26d60c1a61bc1a9218e09bc3b69538985b0eec15f4c1d896a12cc64a41d38572074a601c1d92da52fc60cb874a97a71acc39e4bd183ca1fc25cfc3a728d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38bc31b867b0f4a19546e7837927a538be1378271035a323c1bc823901965c9c8494e2d87ae0ae41cf91a31c4e388c01e946f02ea03348d08515046e06a46e14e239ade388a713cbf70c6e19543d2867a9c4709bc13881a9035606b43098dbf27e525ce89f82b912e6255cb3a95af03e64c0c1114973a27e0ae407a855b002e25cc25084a3084a1d646cc944921f536661158d99044525ce2ad913f0572005c6098973093e57740f9922692e7005c89f82b91826044c07a83d7073e43ec0b58e2302f2096c6c4804512e6450a711c2b9073e05ac0bc80452416468400e81a902ad304e11582230b8a4b0a5e3cc131832046c5e34e1d8ab6127c70cc4672d7938462f89194936326c42794e0f8a7a37f626986131b8537ae2a580cd2336491a011c55d116643ecb6c4017a27e0e7c01190e7002d365e2b78d9704d9379e04f96988097425c316852b00961afc3bb8d60802f008c00b8fd89b7b387c7d381fd1ee5173e2ad841b2dea173c30f8d1119de119484895af093e075404896108b9f173c3a84d059f4e3f3c0ff8f72950731fc7e6404b8ef634143a540178046012c89f82b9073e15842ad8017098a106cb7a8e11227e008c0258561002e13142ad82b9073e2a0c3a7864b0a5e0f4c6fd45cf88ae173c22e40178046012c89f855b05720e7c1e99683002e36f46fd86190a5e18b26dec70b1c1d005e2ad90970eb62a0c3a787510c962744367852f047236f46fd800f002e05944b9901899bb2744242874a940b1d3c6f38750930b3d6c4c28e2d03f23df24c2c20322a1040e226948a80972614265913f0572040c0118dd50e164a8408c89d108ca08e438795db140e0e7c5fe8db3140a1154227897d09de13d4297804a940b44fc5038dfd0836156c011849f01ae5cbc8ce8a0519b9012e1e98d130095233e4678deb040607f479b48cf919e3dfa385c70b023218aa707c74b1baa170429c862b1b9b10942f4913c940b07f47ca80f91ced261689f80230572040c4c286191b9a187c2ad841b2dea032c2ff8a07073e36cc7078a049b9b576caaa870f076e48f46e64e0fa27e281c6fe8103130a187c2ad841b2dea1864065846500fe115424f80d719bb12cc66e4a059bfa119411c897d1a76097c25495330ad2198443688710ff61f4c05f8e0e930b040c89f82b90046158450285c10e8218ac6ea84250bd214e4262913c92bf14f46df45cf80865e2a081d13f0572008c3a7870f2bb61d4450381031a5a1b546d989352d0a250a081d13f0572008c3a7870f2bb6281c70c8db31286097c128870b246e1d442e780cb2a6624d4981955f0205250e4a1895f03fe081479e4935926a261471a82011f09386689f82b900461d3c38795db140e15842628c7f20063e546d981ff20bd384e17a83849bf7106cb7a8dfb1c2318643168b5f0a521dec3a08dd49bf7425c3a787510e1e1c2c4e886cf2b0236fc09a8c449bcb3e6c80681ff20e534eeada95af03aa44b4981804904e5257e4af8f6a9507425c3a792370e1627445af862d04722a0a0dec07300d208aa045c1ab0449008e89f81bd0116008a67dc2af046a0e7c9b9856e811733ec4ed83b9055e0f8c1cf841b01d648a4045919d2416011c0248d6f2d7a379422d408b8ab65bd411a8d6f1b9e370c1cc808b2a4d33ee4ed86251bf6027c02d88f293b70abc3d78cf72b1604948ad85f507720abc11a855b083619c4b7a922901963444a2781ad013e23ca011c1bd227e1ebc503839f0046035c6e9855b0836276c03f80692c2237f40ea91c3095233724edc1bd0046374c4ed913f0f5e281c1cf8db31bfa57b4b4195db1c0e17fc3a1861f084643f467d961109964c0c32195af095215a44368871214e1f4c3478ccd167923fe70388ff196e3d8c69d4de58e8a1d0c30f8619060e36fc87e40239ba6276c0de913f0f5e281c1cf96831b66576c0818dfd0836156cb7a80231c0e12a42ff87431a2215a487e823910da21c4b878de50ff61f4c33080b51c1f1a34a668b3c99b701242008cfa8047106c011845c8207025c048807f083637f408197812cea134c25486910c2615a443887e92a1a4f42081c55b02ca3024309846727a2127c05a84a919b6040a6fec551167e539c5a24db38966376a4edc1bd227e0ae4312809f13b5337e149822a9503162c95549db845608b4149c55b0836116c98184cb26ca07cc87e41bda27e0e7c2b081bd052608d41f182af0772383c6fe8a8119be276c246855b2a4e022c29e8dc2950308d4387816b27ea05e40fd80452489276e89f81bd052615841cf82af0772383c6fe8cdf1502156c63f96f513b60a7ca8e913d0a72022a4edc2af12aa276c70385c50731337e24c8cde9503158489f8113037a0a4c1cf82af0772383c6fe8a810f5e281cbce856910da0ee415783e3046a0e7c2ad8e1112aa549c452858b0e1635442f78db29c2303ac2ad8235093219dc33896f50196373c708817926ca25cc9124e119812011cb478aa69c1f08d49d680a1008257f26fec4c5024a0ee415780f51bfa1c3c914816b27ea57140bc8045228537f609283b9055e08d4a2788a51bf90a4e0de913f140e1584149972f2c4e384463f84c52d06576c7568e0f1c0e276c6048c4b0b8a119c900913c9c232a046ed4e0f9c0e276c3a185c51c07480428b42938ac2131489f8a07037a374c1498c4b0e86) (ReplayFast.packedGroup 6 0xee46e1855b092e150c24989550d3646740078d0b0a211a6e07680eb0ab60f8c1dc82af046a0e7c135895b03f633ec60490d903ba5d72023d13f00420ee411a82af1ade158400b8b5d0f6627148ad81250bea0e7c1f18dc30ab619c466b958b289e1a6c6a980470196442c34f85108d37156c3ad877316be150c34f89b8808f008489f83b9055e08d46b7839f07c6370c2b0801716ba1ecc2ad8cd72b16513c8ad8671138a04942fa866104da354c0238d150196033434d869f08ce1e041798e2f18fe3e947e2872f0e621ccc833472f8ad621b43fd8c190e5e2be266bc75b22b604942fa82af046a0e7c2b7826b0ee6335c2a1848101e92d7689f80211ad22d726cbcf0905b535a61578d6f073e27043d2875d07c637bc8a680eb1a16003c0668de096bb44fc6648020954b07946df495b801e06ac6b44951855e08d41cf8d9691ff1acc59247658eca2a92179c75b05e51af6aed9261226247248d993108a97156c28b851319d60c942fc853d1bb90bce2a492c8820332dcaed816b12b500866ed913f07ba152c16c80170ac20bcc3d980210996291487e817102ea07cc4c1844f1c0d008689f82d905e6152c20d8ddb07ae0f742548021002e0e7c2b588710fd21af406b972f2bda040403f895102d6145c47f871d1c95254600b856b10e21fa406b810100fe57b4aed89511cba381a35ec5610f661d6c20d8e4502d6311467585170a5214f42688d8923662d7435e4e45abb639144a8c1751b790bce010854b05b20bccaed913f1bb60f5c1ee84a9002e254406b8dbd00fe3312739d4e7164925462ad95db1c8a05d4467c8cf12a2381a6edc54b0952008489f8e730f4a376a739caa329ce2a9a737cb5f04e1398e6c486132366493c3c0476589f62a8c54e8aa70c921d924c1c4cb130539762108e4b8c5239262df9658884310842f585169c231574ae94dd388ba11642e188b88a9744fc16c8dd307ba106c2ad839f0a9601a40ba91c32c0e58426e9ce111ba644fc1ee82d90836008425997532ef61172708ce11004236ca708d13f07ae0b6401080170836156c22e95af2c36485a66dd30319b6448c8d04dd385b2152e20d897285b3531416c42f382d6249a16ccc7f1ba63f0a010d13f0572005c1cf856107ae00842a58069013e05d472f917f2c2246ac0898d6f218e09ac10882f3129a0cdc16c871d16be1eca179cdc305e537d65af8dbf8e3a0cda2a5c021227e005c2b0854b09960ae41cf8dbf02d6346cb2b89870f661c5438e8b5f2c2136feb9784cb07ae0ae41cf8dbf188a43f40388c092bf658448d58e4902fa431c09a8bee9b7f53140de4d9982f2145c0ab94932721355626887208a97008489f82b9002e1584708972f1cbe57b46b78d990ab657b4b9783d705720e7c6aa80712bf63924b0890c700b637d43b9854a9aab106c6228517292635541158dbf04453846010913f0572005c2b08e109beb3024afd80af1be93846af68e5f2e5e13140de8d9982d605e416c8157186e1eca0dec55b178e38440398071037a304ca948d989c232f1c70891c30bea304a278c1a90ada431a179c55b0a2a261c6858e5c85b3156cae9871b2ab50086179809f05b20bcc01080170ac2132c68d809502ee1ecc2a484f109e61b5c20442d9a27e158400b802105b20bca716d20d25121e0201fc043007e13c216cc55b05b13866035806f26c90b6604f817523ae13148d182d91c323a0216cc3d705720e7c4b9806f084a106c71682d885e7008489f80170ac20bcc26582b91c9605ac6224e4b898a03d468d87b30a92392c8cd8549022647549644e4b8996012402284f085e7008489f80170ac20bcc15c84cb0836337c87e89730c3a188c22791a31d02119480b8657022254da179d13f0572005c2b084c505e603d2493c55b2ba61c6c4934021804244fc00b85611c96398ca628e6d82d60f5c15c839f0836311466f85170a5214ec29e84d12e1e188c38d8b5d0dca36243c087b29cd30de411c83350e2a032a733c67b01963a0438a92269983156cae9871b1982199a66fccdf11e5143e268850e9c9700847258e63813e5312725d13f002e392c72bc3d705720e7c722816902ca392402d81a9035635bc30983851b8604d487e4e4ba98a0082724c8f3044618748824dbf8c4606a46df4e458836145c62291a32e1d39060d48c94978f43ec5e34e33866e0cd4109934a85e7562c08983d7057238442cb84251c6617ac2f485ef05e616444c7822327221ecc0668257138a007416d4e3387ae0ae41cf96c511e6535c8cd80cd04ae007492c45d3835a174a717c41b22d5388e22c845d009234de311912c82db05b469b4e11a20a36625e3cd990bda08aa010c973083600824b9c55b0942127c91384651c2100864b9855b227e0f5c15c8017073e15842128bc724e2185c25184672d7a0b64ae987b3186e008469c8b5f0a1f1c545be402184de1e040d68c8f00421b9216cc617084e109487d850f0117156c25184670a822fdc31382c1044a022c5f782d9004d143e21384250ab6388c13782710a1e06ac1bc96890c252f1e213842518fe044c4b9855b227e0f5c15c81f5002e0e7c1e28e2d1c5e02d401e919b02ee033411b893b129a2f1c7ad826d1a7219ac2df91b5209e3fe49638ef2978f06940d6924f0cce46d42b5886d0ff606141c98bc69c5f44fc15c8017073e)) (q (ReplayFast.packedGroup 6 0x1cc14a9611235626948828d6f218e165c16d83d717dd0086010809f227e0ae401a917f00d246ac863839f134a03bc057961117ee35bc2ad8e5f002e15842628293037a470c2cb97af0cc20b6c5f783a926fa28aa149c0ef015e44fc1cf89a51ade584472f84250d3e378c32a4021806a5cbc89f82b9073e1584111822b035a06a4010969908361874149848309421ecc34f8071130e0f5c4af469f80b6156cb088d6f16be1dccb7b44a1873e0eec4af84a0852700d420d855b227e06f4038971d148a4eea0dec2b9073e584471391c2804306a40d680350ab65cbc89f82b9073e15842628767037a1ebc6b780210a2e14441eb80711bf9008672f839f00ea58441eb8020806b0a4c01a822580da05d46f940358526027c01a408ba236531c13640358ac213144b9913f07ae156c63f8561098a0a4c15c8017073e109c212817502ee02541128a4d006a1ecc720808b1c1e1452045d1a32d5649c40458780806b05d404a82b9073e1ebc34f821f006a468471389908d3f025439f956d1af9089604a855b05720e7c5038b7b044a087c3138bf723410896112956d035a257c32b85148943157428885130cae05a4a3a81351ae9113e20d855b2b1a38bc8fb8dde8527113c89f84a11cae292c14988f2894344fc22782b92d32395a227d13f0ac213142ad83d7089e43ec957916b23ee1284a118e251f261a7a227c3d7022613142ad82b9073e088c11581ad035606a488d8767089e1ebc3a2861b12e6257c213851502e213d49fa8c090c2637ac9e8444f9826113a46ac4b1151121262f78b5e8043365c5f740178042005c681913e8ecb3ad407b8e1e81fb459c64f893501fa25f230ac1ff0c291c360b489868d8331e417980af1811108e740853908ce113c20d8c45244e108c604444f898a2f1c25040178042005c7ec442383e6263a0b2cd550a2d01463ad82b9073e097c128870d27b61dec1c281b9036a5a6a00bc16501ae005c03f855b00a201a489f82b92c4e106c8e184a91989005e89f801705721b04317841b02ca484c06b805100424f342ad8db312fa097c2e286290bd6108c8e184a9089e40cc4db90788e1b1d6c12f825110924b6a360d13f02ca014401093cd05720e7c6d9972f126a34649eb807319a632dca9f8db90a2d14fe210862882cb44fc02880210ab60ae400b839f0ac23a0429c852b02ca18bc20d84a10952115422797810a2207cc95085eb09de1df431485c512fa1d92129cc091889059602885611d0214e40b280210ac205d46228d7082cb44fc02885611d0214fc2a08021279a0ae41cf816504ba36cc3608cb704a5059602885611d02119c29f85410a5614e4010855b0e1a131423f842d188a33d422d816902ca07cc8958d408e1b014401084a1083633fa129c25d04a62354aed88b502d64982246c7e31ca901460288021002e44fc1cf848d09321c34b97868b1506589c034917f235658446e7928b08ae44b40ba8a44950744fc00b802100a21c343458499091a374c541468b873e4a9c954972f09320f7c1b983bb233a09c44eb822b02ea1a2a4ebc6372be126968b491ab04d51c360288499091a008400b913f073e0ae4b978e5f0e1a589c034917f2356269445c928b293926962ad8457134a46cc8f2912d099629145c28510934b0ae42ad839f07761e6c28d89a50ba22d72424ce130ef51c3689f80170572014424684991ba631fc010905880a300840288fd88beb17d44418daf22091a2e28b8d252f01146e1dd89d6857b1c5415e4323876e253215ec16b0a35014689f82b9002e01448d988b9057a0974ac591c9227e0ae401086c0857b1a2c00b913f0572014415e8021073e36cc02d93d1236622e48f283d30e1a4a1c1918d068e1b24d40ba804103864b3cbaa802721ae3762345c017227e0ae402891b31172479415e8661073e09cc3218883227e0ae4010894309665e74551868b0ad101462ad913f057a0ae40108017073e0eec8b3879b193e19b432b805104ba562c3c689a516ba1c34317897d0836212470e4b5da2ce327c4a1870c934b459c1dd875d073e1bf46bc852f234d1c36259855b07761e6c3ae8bb30eca05c438686dd060d1c3609a8a95134a0e12028d13f07760ae40108017073e014407e85bf04e501469e88021227e0ae41cf8051037206dc60492db002e44fc010916705722ecc93f900c80a34f4489f839f04e6194c00b913f0042459c15c8c9f00a21c3235ed41716dd0c8eaed8cb7064a0c8c35e42bda27e0ae40108017047209445ae82bd236622e4360c9431b650af689f802106e608e415c8b5d04a20954129823706f2005c1cf86c1057a35e418093a302e21c364a18bb2857b008436080210ab61e6c89f855b0572008400b839f0ac2014460c84b317661c343bd8cbb254231142628a9b057a417a60cc97d128605dc31793df0d212ece2ad84b30eca2ecc9b2405182e205d46048051080233fa5d9cedd20b12d76aed91671c49256e1728bb2808f156c2498db4804344fc01083b9055e08d400b839f0ac235bc023816b129a2a944ad895116be33843d9495b804244fc1578047046a382c092816b154a35bc1cf83b9129a0f8c00b856119921ecc3ad872f96be22d49a88d630f011a7e2ae878f0a35011e89f8021008e25445ae82af1ade0ee411a80170ac21ecc3ad89c50ee61a6e1cf83e3046a) (q (ReplayFast.packedGroup 6 0x2912076c01701da094209ac75b07720abc11a89510ee635bc34d89c481db005c0e140eb8ab644fc098802107c60ee41578235002e0e7c3d780fd0996354409a895101d635bc1c2852d241d03ae07680eb032a25441f182bd0f1a4674987975e857b0f8c1dc82af046a0e7c6e7826b0caa167433882db12aa3424a9341358f5e0ee4157823519ee276cac588d3289d03f6bc48a7301fa532a098d13f00420f8c1578235073e19e48a68def12aa1c446b789c105b604c409a878d2b9a09aa07ec86d214e03f2057d0a7015d09465468a7f14c60bbc53641d58bda14420e1ca27282e2862081d4d7035255b40bb8301059e089207ecd67145101ce83e906e8097192453e4021809600842ad8073196e576c0b5936480e7040c07e804b004201cc0ea8251148a13dc0ba893480e7040c00b913f01fa5e2402584cb00420e7cb418d511baa1bac69681d519ba2a1c522815902ea05c4211893507a61d04857852f00e6560416584b10a35040e07e8021227e0e7c1eb81c30206576a0e1c1d50ac23ab407e804b03860b6452284f702ea381a0e1c1d50ac23ab402584cb0386291487e81750e86381a0e1c04b1aa244fc0ea85611d5a156c07e8021073e070c63f84c50e86312ca318dad2c2237fa0eac0170042284207ec1d5227e281c00b804b004204041dd8a1104a229140ba80fc84a315843178c7f098a417c7ca81ff2005075689f8a0700961574010810107760e7c2b08ead03aa070e00b8a1107d2381c02081751c322914050407187363202025c021009601c41ea913f073e576c1db810382d6576c65b854b1d9e145a038c04b0206094400b8021227e01c415e841b09ee24d44a18175012e311428b84a1236657fc46381c2857b18bc6f24251a27e005c081804b00420e7c03882512d522a1c15e83d3084605d4687442391ce3eca128d13f0096040c1cf842304a20f7c1b985f50952173a2fac01700e5094621180170096040cbc4825102ea534c62286eb0942198403985f511a909462ad841b2dea005c010913f00e20e7c49a897d0c3e3444128846500e612a469d45f5a8261e1228dca5114ce2a240e488ca8847012c5434103a27e012c1dd855d0f3a146c8b38a070042005c1cf8a87142203f4048817502ee025ca2c8c451bfa06dcb3b8942809744fc1eb8021073e040c65b95db02d6108c0258c450a96471c250404b802e008489f81032bb6108c038856102d60f5c75695db196e0e7c02596270a95108e0108101020744fc1eb85611d5a005c010839f0206108c3d9875b00e20b6420d84f71c0e0fa40488175012e1dfc62285170a52134426984a11cc6468a27bc41b0ab600847ff84a1188a14440b594808943005c29c95b5095201ca211c1030ab644fc1eb85611d5a008400b82d91422233c20d875d227e0f5c00b839f012205d404b8c450a2e14e429e84d30dd61e3c38d86132b6a0e1425482cb0ad621ac4128a271432328c50a410385b2106c89f87af0ac23ab41cf8cdb084612a422b95af0e86040a211d13f002e281c03943d58aba459c6a342bd8ab637ea149c0432259084e77b81ff1dbd07562ae862f2c3618a42e28e490b7e0ff42e0826d09ea08dc90540afa6de277a038ca35145a36dc51d404babb65d9cbbd943300ee152a01ac4b70235008601a8021227e0ae41cf972f2db60dcc1ba83bb009601c4af6868b04e21b04265855b002e483c039852b042501c6025913f00425b6c1dd8017006a397cb97855b073e0ae49538073095202bc20d809f1b321174038961113ae470a057c0af096e2872025d13f00425b6c1dd8373002e00d415c839f009657b41388dcf03aa19542328073042712a4ada8c7e809757b4138826b0ca2281430d89d7009502be5338a89282e2a1201ac213015e44fc1cf82b900424a9c00b8561013e5b6c211837307520eec33091b323ca57fc2fa90fd12ae4e442658cbb095200d2109c0af227e0e7c15c8021254e15843128de9246e163411c84651d0217d46f341ad8ec259a2057c021150d01ce5128a15023628aa01ad1531b15008689f82b9073e158401083b7015e5cbc01a81ad00e626946b7805b2a7e36e4a6941ad813e088c1159699035a187415e87b32bda0a4a01ac0af227e0ae41cf8021076e1584089803503c201cc14a9611235626946b78dcf129a22d44418b5f0422084c2c887b32cae26a201ac0af227e0ae41cf8021076e158401a806922fe05d492091ab1b9e13dc38e871b05261eca01ad13f05720084111822b035a00d2057c0af013e44fc2b08c7f098a0ae47e142bd8ab6574cb938666815f44fc01080af07aa0e7c1db841b0942188c15e816b0a95113e20d92af089d0af62ad95d30cce134415e44a18572337a1eac561098a008405781e1227e0ae41cf83b707aa4bd4250869f0ece189c3d7816b1c6607544c8469f8c4216fc8d987b324e21e02250c2b9073e0edc503871b0c4e16fc0b58e3287ab044c63f8021015e077c0f0913f05720e7c1db801711e6535c0d681ab1ade36e47348323116a0f54bc485692cae21b452787fb05e7568c50b40afa27e0ae40108561044608ac0d680af00690a4e0de871501962d7c6bb41bdada649e473740af857208ac30e9699044606b41cf855b083633043d98e67047211943b4827128de0bcc73640358ece4902010d13f05720e7c01a8e5f0042) (ReplayFast.packedGroup 6 0x2d8cad18b82837b181c60141b98e360efc1d382bb037a4f4c0ef82d703710d3e1a78da109e332941268bc0869f0e343dd8d1b19c258dc5ef8ba5177a2edc5ce834902bb22acad14115822a0d3c582863502ba2ce415ed097074e1c1439f8b7106e20af48aa86bf0ef50af6294865116be1ddc44186a282bb18d40ae8c35192e32641a1855f0dd22f7415e83c785763eca15ecb8b1a8e58ba0aecb390dd22ccc567815d1669073615d84f082bb0e34a8f83cd107220ec41e882508c61fec3e895c7212a02d406180b915ea0d0c37a815d15c65b8441686a50c0e0af4550415d8dea24b41668c29105204f4651815d039a2a843e686b1057602641e34635aa3e0f6ea178ab8869f04541a7957b16710d3e08a834f18ca318c62e8c690dd208c45ea858b0b1a238c5d883a71af213b45fa83db18a50d3e08a834f002219945ee8635193119961a780110cca32a45f086358c6a08c2332c0110cca2f941d386e90462162c2c68d7909da2f141ed8bda8ccb18d41188b388c6b0e9c2c5858d1af213b4662434f869e11c61268ab8869f2eec65286e917bd045608a87a11671045608a8b04823f0e9c15d8470822b04541a783a70f764e6ca8f86352f1e307c5c881a90576026464a822d044630dc0a98beb21f617bc08f8e230c4d18d659a8acf0c6a2ca2322c3070eda537a31ac0b9018602d41c6951f16662bd461c83430dea20e441d87fb212a118c31a8aa10c0e20b231ac92d0576026431a8c3715c518d637a8c29105204f41e3815d039a1f34358446388c6199432282330c690d3e58287bb193e32c48a6867901d20f04a8f978f183e2e441d282b527ee0a9ca0d8d4d03ba0de45bf82f7060a052401341158f7604549cd834f0ede31942a588008edf1eec582939b0ede0e34ae387fb107624ec1a689a316b11dbe9cd82bb0ede0e34ae387fb107624ec4f8c34915c524ee1e583ad159d1dbe52882cf04724db21a7c7bb022a0d3c58243db899221821a7cb3327362b3c1ed8b3527360e3456783ad079a20f43e8883f0fa605c41df855f12762a841a68607069e1dbc662493b875a0e341e6883b0ff60e9c15d847115c60d247d3476f8a9224ea1a7c3bf0abe246c1c5876f069e1e7a1edc38d016a4e6c1df855f075a0f3441d883f107a1fec3e987d1212a04ec4f883db198a152459a8ae315420d245414cc5871a0eb41e6883b0ff632ea643cc0f028a321a1edc3a7077e0b3cb9c91312c9232dc3c783db033e21a46bb49f1827627c265dcb1f2b462b8a541c60712770d3c3cf866118050d3e1d386eb07b656aa08ac7bb193e32c45418ab91666533c3ff881d072e1d6c326824d16e604541a7893b17ea08bc1d2895e99632f7c5d88b9d071a5a8a5efccb117aa09345ef4cb191c64a7c6314c9f818a2ae263dc113097e5e1263cc1b5004d31ce1a683c898bf241c251456d8352431c6fb95670ad9312ead1834724b5122e117934e88e330dc2458e4082533ecc094847098430ad47054c199ba656d2601c68708e6433a5fbc4bf2b5d2f3626881b8978f11fc2864bb38eb62f348a04ba9874e194c2e08780970b123c24d4b7b874e194c6a94b6f8eda53fc5af4b5d846a0ef465844719fea3a34238900296af1abc1a58fae9513038c01347e18e0e1f824efc3a313bd1b5e6d5959889430eac25043d98d8a1b5c1ec4a878476009a542c3bf074e0b3cac08a50950703a415a81d927ed06ce0d9839094e706a45084a51859e0efc97d81730e32078489a4a4f8ca61db432883db1ec20f62526c23b12bd28fe560975715ad28161bc836b060927de09d8bf293bf06a469a49db846a31ca4e9c1a91bee122c18349c598be1bc461049b7a67a2b14b048af8935312dc2b544dd89ba202a1b1c7af06c523a6474856a934b1524a1389f493233544242497b847a032a4b9c1d90451257e1de918892a30ebc5a1494d81c20394013401181d200424a1c4b10966294249dd4cf018a592a490c4bd11fb13ec422408381061d32439cb3d10e62aea479c4c12ce91afe35f80ca8373057c5af827104de08e430981b90195239e25584b118f5235629493da91a7533c56048cf809a38b2465c4cb197504e60bd8138918f016c6934887807248b22b2c54f0ac903ae8f280ea8e171c2c31742f985f2344a441c7a11751209e1de8c028eff0e8c9cf4773888e25ea39fc55f110d0ede1db893a8b0300bc2c042118422350a392c0170e491cbe38189d28d8308d447e469f8e82332a34dd44d1a611a2e1de88268beb087c69943c787560f1a041c5cd0105173e1d5892087f308141fc44238f42108a2ddc38d0b05113eac6844f0be2255a2a5c3ad15a5146e1d683af15ad13de1d68ad089bb427c99d44a1871a27da234cb571075108e36585ba87d31304ac643d38f42137216dd7b107990b660628a3e857b0aec6fb413582e61dea098c15f218d049626095b481db11a47df40eba36619aa010d53302e5005e89f839f00420abc1dc83df01d644fc01083b9073e08d41578d6f129a03b40b58aa50ac2156c00b87b316be2544010823511fa44fc092875b055e05ac55283e307720e7c4a6872e81fb0bcc50f401781da44fc01080eb02d60f8c00b87af0e1e475c07e40ed80423384075d13f026200841f1839f0ac203ac3d9813522b619dc33880ed0996152408884ef09e61e04992825182e2)))) (q (q (ReplayFast.packedGroup 6 0x56043ce879b0be2032a1b9c75b05623ac2042c52f0a6e17f404241dd83ba03a41cc82a483d30dcc0b592cf2eaa39a40f4861285ab0da460a414b85aa052c9bd4505859e5d44314921b0bd6340200ec18900390efe1a2938284ff0efc40f886304fe071cb9c8505226908c63be90f50b8e08c2316c4ad184d17f64c4879a8b370dc41bc82d316a514fe3fd8ebd02760e8cab987072bf24d843a680cb06e2586a00ec01d160900860738026803b00841d7801d166e1e5459943db84ea05243bf41bd914a5c3c2ad8d4b19d5007600e8b0482bb452cbb5401d804200740de8b33075e0e341268ab915420e9c11a82b1079a20e441d8011214a1fec57a85fd2b8e425499e80b502762ca46e790d104d6194429f8ce713a22c7c9fa83db02ba2b8a29fc7830f763eca238c53f0c5d06f623881bd16650fa63678bf087b70e3462541bd875e2b3c5508669071a0f342c18839107620fc2a990a50ff61f4c59487872b8e42540de86eb02762cd49fa8ce72d062c7c2fe95a315c61b3caae808c803b00842cd83db13b60fa400e8ae315ea33e419d88391856429409d8145267a2c7c6738b28803b1b3c66c8275003a22721f4c9db046a0ad41d78b3515ea0fa43798c392f1e20e405a90a5218e1e1c5718661105203a4ae8401d803a0e2a1edc3af07b5166e010859b08e22ccc56783af071a160c1e6855310762ca43fd95c7212a02d409d81cd19ce32ea2cdc7830f7611c415d83af166a0e341e6883b0ff6571c84a80b5027607344f88fb2836f0e9c11a826d21a20f043ae956b036e222c33a866f126614bc2cd42bd8f420af21ecc5490f020f6411cc2392b6503763d080dc89e30aec04c84f08bfb2a841a08af489e323e4a6b41b38e12551c04c82b52a62076414c8223104e243407081b3004d0fa6a9e8b3484eb0ac411a827487ab130404d841b07aa374c38b864a87ab130404d841b244e3062094c41b2b5e11746e985c302510f4e3e19444871705240a7802685531e84a5386cf0ca2220c3a5427599b204c208ac4cb134903769e487090dc614c429386750cde1cbc06586cb0e921de2010cb050042037408a8cab194a5b8c3ca4115822a2cca0aec1b50119040e1d182bb0132040c5259390822b4e6c567838d075a0f3441d90a72a022cda06ec0dd18ce54ac5d840dd88e203746558ca52dc642e45e040dda9f618d2010cb05022a0374a8f82a9004231040ae8275182235e41c583c7abf2353a1c5cca519520d0c61c978f107620f405a87fb0fa2425409d81cd1726181c39d86eb071618bc45c89ba871732945c98607202509d61d38275212e2e7c6448a470d4a1dec32889d10e9509d61d3855b19520bbc61c8c891072152441290f50ca213b4212927510ce4d920aec7bb02ba304496795f90d9e5574046834117260aec04c81a9294208b44249392811b0e34bc783cb016a20ec33287fb1812009c84a808d2c1d057667c883b0ff64254ad1813b19ce3222010c55b27360f4c01089d504ea0f1c0ae8c85194230ec1778c0d1af20e2c3cb87110cae2d7c8aa43c7874e307c5c88d7903520aec04c82230206441431380e700ee23ca0aec55b2a3e4e6c1e989d504ea05741f4838d2f1e0f2c05a883b0ff6425409d83c707aa13c46bc85fd071719b41c586670cae27222fec9d50ab6192c3cb44f1978a58bc5b143e9871a30f45f683cd107620fc41e87fb0fa61f44ae39095016a04ec1f481cd17210fa61e38b6d0c0e06f4af3873a82bb547c16e8c1f02ba0fa41778b1e87d30e34643925b212905761c68bcf02ba30ba13ac3a713ea1944276402196660f4c9cd838d2a3e13c413a862d2bb62e44bc783cb107620fc3fd87d3212a04ec01086730e2e10942fe862f09822582010c0b507a64e6c1d380210cc2468c1f4838b13922d7c4d9866687d3303c0de8b6280430f4c9cd83e90c9600821f4c3e91789199611b93ae8c971c444e18b5f2c250fa6aed8c0f16c6181c0e496051f0245141f4862e8c5b0e341e6883b0ff6047c571427589e233e441d87fb212a568c09d8275163d13c61e9939b074e0e34a8f855b187a0f3441d883f107a1fec3e987d12b8e425409d8275185e568c5f6811f16da576c5c88607037a1cec33086eb0f3e0dcc010858b084a17f4434862f19de130404d95ae8043156c010879e84eb156c2a484cb1b22260c27992750b9a1db436284250cce09d406542a9822a0374a8f82a909e250bc5e044f18dd211c65ef8ab8855313c4154951f0f4211c45dd94c919410d3e17b802680430e941b88373060a1db401042a9987609345d5427588ca22b20dcc2a90e0e09d421183670e8e02243bd4129ab6a424432b922681bb03746318c6922ce1e8468d8ce11c2258dc6328c5317be19cc5fa8bb12b461ff43e8812916e6181c1a58bd282531c6c0b593d3066e0b540ef815f037103760b5834f22ce5b8ca178bc101ba48a438784251ac618b206ec34f22ce5b8ca178bc1074e0e3465483cd10761fecae39095016a04ec06e8c1110560b3c18081a926062e4c1a6812881bb0e9c8b3855b05ba568c4658c892cae152438e864b134203721a7c16b0ab60d3c1d380110cca33a4914870f2d06077c212851527ea0aec5e6466580221eec7088673159e2ccc70886612c6e346c1c683ad079a20ec41f87fb0fa6571c84a80b50276321c0b681b9037a) (q (ReplayFast.packedGroup 6 0x62427dc72511c62ada227d40f299d0fa6a9594111451008e04682490312005c1f48023089e13ec55d94e7157d13ee45d88e316790fa61f4844f9426238c51243e987d22aec2538ac087d312cca0688e307d1008eb1b855d0776005c37e87910f4a273c29482c30f361c5c3888667048a19b409a81b128720c1c0bb802304510f1e4628844806b2cf45a2803516310d065a08b45282e2bea154c86d0ad50836490955916761ab45904131967a28a439f8abe823f15446db8a2528222aea081cb3d1452129c5a240e79f4a0f7480140e3a68222f442f86ad0736271c2928a09269902360468b2b011a047c1248b03075a083425883ad11c65dc455b82a92f19023608f824901c62c1c04683ad253e2aec59e855b093a269ca798c710aa220ec3528643167e08e429f408da53e2aec07392cf075a1b3c09883c72aba2bdc046834102062a8a1f4c551167d039e00b8a25213a2aea071c11f0492038c073425382861ada071c0e3227e0eb41c6976d079a04ec41c883b108242948538859004a094c1ead5011689094e853855b2bf21c1c14483e9074655cc333879f06e24d844d48b1881c71b3c1ea882b075a094c071844e84a7005c2788252889f5a9c41c8841214a216401289a916350fa64d48ab3108a2c62129ca2b213a2b02073c11f04a60922071c41b0982113c04d845901ce038c981838b060d0a264ae84c10a720a221eac7a12929094e1298361961612c427d94da84a712c4471811b15620aa45864135874a455409a41438996156c20d84c1013611641ff825308ce038c24f40c38186050c0c0411f8492047c5958361160508363ca8b2e823f09242b0811f0f7a08341d6836116762cf46038b3f22ce2bdc1a18c3927165e3c420885908e615aa106cb0b0736161c583420b87e256ba08fc249227e082c1d6820d06c2047c1f48b3e823f2cecb1b8af7068630e4bc7883b108202d43fd8859023e42542b5813b09560f5458a44f1871a2d6a235cb2711d616ea1b0c3ad071a235a106c20d253e2aea106cdb706c228fcb1b820c87d31544ba4420daeae5c4c1e7420b849244fc4158b0912262c1c5808db7161a58dc57683e9048612c42b5886b10da21c443784630ff6205c3e987d1023e2a64b8b860703921bbc105820d0c8e18043e0802f100a069a1f4cb0711c62ac2124cac3015f0144057824915ae0fa423581890aa20e7439289430ad221ac43690a5267a550c56243e988d62b5c2a88ad515a21ebc4bc9097078e1944a658acd07d221ac6a28ac488d72aac56b855107ca2b42124c0af00a20eec3d48189049213c4392854f128615a443687fb1d7a04ec23544f180a209241548ad488d755cc15f4249815e01440c48a0715562b343718a14815f0924057846b0a36168c56b446ba80a01c45eb424980a202bc1248ac7074611ac56694af10da21dc85387d72df2190c85b84f11526550c2e78ac488d758dc3838ac5002e4b3c235816902be15b43329719181206d447a446b958a4b3c28b90fb084e402c0af856d2e3109260578249158e2aac28d90b915a10d7e0f9942a84932b1c5558ad1108a42e446083ab10b22b14a579637159902be02880af04922b52144c09b13f509265638ad1071a12c4154976915ad04c636783a5059e48a43878ce905120c0c34d874c815f2b1c555824d15a1014656980510262062450a839d15a2538c5558725295e21b443787d1015e4d8415c82cf15262b140efc6070dea0d1439d413180a22b1c5698ad1180e2b5c1268aab074604c456282cf2c6e2b349b097a282630d0c1d5830880a301440984125873a1e941dd80850eb60edc1678791247a5ce438c81df041e3d94181838b047e05ca028cad5024a2b342a78ad3295e21ac43690a510c61fec0288ad70dee26dc1d483570b5e060c565813b27d22f2c0ac86c7247a16a4759405195a20494566854f15a60e741dd87a50f2202140c48a151286504455582b91af20144549962d017e181c8098f6b04061faa092cad3073a2b442358ad70aa2505c2b38ac510d621b4437816b214a1fec40d87d1247a1bac38e87890f0a0d7c1ab8661030604ec5e58f650d4a05cc0ce873510aa119433e8ac9024a092400b8aaa88d72b441dd87a5266206243308943002e24943268aaa826304c429b435d8ff611d4235818506ba1f2229bcac715a62b4456a8acd0a6e52bc43688770ff61f5c84a95c7129e04ec05a8a93039a093455545378a9e2b4450a894311f60d0c1a68ac515260b3c2d78acb0aca504455542f782d607a638e83370bf6145a08fc099023e0aec4e9939329ae14dc363884882634b3c27c8561158e2b4c5688ad5074a12c42b588770fae253c5498c39158a0b3cb1b82f70f76146cb288aab0e4a35e415d81a903d24f1c098474981aa054c1d187491c811de60d897328eef27145a3476f8dea29b23a4c6db0fce097cadf47478de21be4534473f897a23a2358c3a30d610fae25883ea8e634204806873120e51cbe15d89d28adb0aec2b64709875a5d2237bc6f129511b8ea0387fb10da153c37b46cb897a1b161c685028d7f1c0cb4546b18daa0a0cbda87510e960b4ca92456583520e8c18092fb02761a942b246a382c65ae2337c00f001605ba325c1c9063518d6bcf8e428bfb393c83582011f3114de6bc82bb03520e9c87a877b294a52b4293852f0d8e) (ReplayFast.packedGroup 6 0x2bea07dcab11616286c5838bc30a9e03ec4ac41bb859e53020b2c24b03be2b0455a816515760a1c55e828b15620aa455b94af10d621dc43187d71872253c55781bb15210aa6b1b83eb155d077e12581651576077c1bf8aaf07661b3ca5486eb0e961ebc4858ab083bf15441258ab502ca0e943ad8abd0ace505c435886f155e429443187d104824e3c35281df156e0d4c0dd8ab1031201da0efc3bd03be339429f8a9084970594154828706fe092c6d5942e8a0b533c12687fb167e21b4a5c424b82ca0aa4143824b160e50141f2424b82ca0aa414386cf031225e43d780d10c862734694875117fa141405e94071d521ffc40e824b033a0c1c0b881771cca16046f64505af120f94512448d87ce2c1c0c48a2485530aa41e28165074a1d6c2b0848d0f76141429a82cf077a09049c7882d1eca592436385950b5207946e887f08b530b3c71483bd066627cc375922f004e223c02090ad126a2aa22cac3a50eb6090416796491eca0ef40ef816b263e05e229ac90b15f91416186824d0b211236154848d0a0a58dc62894af0ad612c45954505849a2bda246c44f049a2cea227c3ab29910aa60b2848d0552154422742a9967e2c340c4878114561fec25e82a8891b0a2c210cb0707cf12c444c437f874a1d6c1208bf285fb34443a642f5877a077a145c7a50312173c03b428787821e843678d2b0ef2149cade879c82cb05941438a1303122ac455f8abb05160f9c560428b9576284c0c48abf0ac201c42a794b3156d0a1ea958165167a28a40c4824d16150836254898c83fb06242e781fc82e7281c0c7416581e205cc89f813102ca5044a7185512d262cfa0f3d4e71575077e0ec975481c72ad455f80e31579070e2d48ac083770b3c3458785298101de0dd807703fa1d6c1d281e703be28445138a1903860d1451587a52019077e0dd807703fa1d6c1d281e71426286cb568a18837706ec967807700fe077c47484b9097a083458a41df957612f405f87ea837701dc03f81bb0dc62cac05e84bd0fd506ee55b8a91157a52bc43788770fa21f5c4a78ab103762aec0ef8aae850b54ac514420d8f921a420ddc39d037601da0fec1fd145254ac50941fd826205cc0a981652c6a552a0b2c9ff10da05942b541e7859e0904b40417382e604c20ddc2cf2add05ce1068abd156a271c0b2c4bd157505265809341161103eea028561296501de2b0912103fa1d6c0b98077029e063c1dc80fb07be5aa4377828505f20bf424688970ef503ee2b08077031e07f43ad9121048205c40b980fb07ba05240b28e070c5e1084314858f0db216fc3908d632edd0596452866d03ce145c0b2963b2d56149c1698b4c8293158403b818f07ba0ee40fe875b224209040b8814f029205cc07d8723002614d438c9767030e107c317407782f205cc0fe85612242063c1dc828706fe0f7cb54807702d20a2c377897d126a06ec31786290bd6165487e943911a90a2e3ad81f10bde0a2c24682f511421dea1bfc561031e05cc1ee97672cee486c6de428787721d6c167938f0a0a5924363828707ba5aa440d42879c0e35bc5e8417383fa1d6c2b0912101f605cc120867482e707f407d979d0cea1d6c2b09121077a0b3c2d7938f1eca592436392bb031e14141bf828702e61fc411e91db1ba10a1e0f285f71a0107f62b0912101f644fc1dc87b307be1ae40fe814f0dde0a149628dd105f107f6143856101f61ecc35c8179224201dc0b481fc80ef19bcb3086ef05a201dc0b746b9850e03ec33a466d914a1af40f8448d8cda123471a466d8cda541c7a9466d84061f8c7b541fd83fa4032143c56122420b3c89f828702e2090496b91b70a76044c62285b8850f0ef42b080fb0f660f7c167938f1eca592402d82872e1a44d46e8828a850f016c16783bd0d921ae433683b70fe25a1c143881e8cdb14f4297973086ff386c22d882884830b3c714882d071503ee2b0824101f6063a120c7970ac244841e085a9048205240a781710dd219e48a685351d5a4cfc38c82a506f2079c4528ceb2a2e2dfc4bf42418b521e5c2b09121078205e43748679229a3ab4883866d05460de41bf96492cc2090433747978ac20b3c71491210eba20b41c596490dd245347568d6f120919d6bce85670cea21ac43690a50ff6209c3cb877116aa4cec5a44827904e2d42416c17d149920a651994111695207e2fb881e904f501c51b42fd85fa49ca40fd70f19865cc240dc28b126908262c3874c83fb39440fe820903e217bc83947c981a25e9a3e0c09f0c4a43a43a6858722591ef6a5784c924bd1e5e51d933b145d1e160ac88f08f035d1c5154717914a4ea235ec5f90a2d19d65cc86bd1729164659f8af7282e2cea289c6750e2e1642120c39d07821d7428991fb070a195c12085908efb0b3c4af805b06051de63d094a68ed710dc82147658eca3f0a123ce2b048e3f820fecf9b03fa394238cca87289d1c4679084ff207d1bf61bc8779123d1bbe49a92cb12f9187630e862301951ae636e86c9073119b68a6910727ed144e1bc82d307220a8a0b2c1650a25173e1ce90ec8b770ac411a83a3287d16a62b094b08b47181c2a786f5068a1cec45388a9115e207c41290a710b21ae49af85630cfe0d643b545878b1e162c394456d8f4a03522b2c625045914fe303964e8a6f2c1c6db8b0c8047092404680231656))) (q (ReplayFast.packedGroup 6 0x538c57241a39452289450b8a2726d2051450881a3082a0a2c04f8a210952082a179c20d0712037403b82f308420fac23c8a070dc6282a23cd0dd02062b521f5c07701ba0e2410682f308420fac86e8b3d08d61dc21f5d69301b90bce51490dd142d0836179820d00ee0fac23c80fb167511e639f82f287d71cfc57242f3841a0e2403b83ea841b0e2416180dd05e611e4a0387f90ff6429443694af1656281c20d8b3f2452154457b820d281911e606e87af07121dc42a6854f08d6281c8ab84fb0cf22b32235c5510a3e12f43c080bd089f2e9c3ff442195ca1dc42a8854f15d6281c57042f381ba01dc51282f30ff621b4a578a21140e5e24a65441592123572161c3890586287425988e885870e2420a8077142e03140a282c2882b12e447443eb942e03ec51343e99636267c58a43e7933a28a21dcca1713ce2baa1ced0dd02610e5ea5796c910d90e467c4902924463c721c4c18901b90dfe58d8db715910d8e62b83f318990c162a78b0285a305ac52242898aba106cb7a828885970d1c19d8a96858712ac1f982c310da158c28f851d08f10b0e429885d0a450ad62a78d2285530eb456a428b8d6a224c8bb84e2850f2cfc4228b448507316c07d8c6e83bb2b6c58090dd1615076e0b58db08297058c0a541c38ff64314ad18b2483730f3c1e683490a9500965728aeb004a092206ec56101ba063a075c61701d647da06ec0dd03b906ce2a484f281bb03740d98abb09ee50ba0d9c07703860e241268903155503760d980770386037455d8505299e1fec41d886d19f252bc57b8d1b1655037603b81c3049a12c42b5886d10ee1fec85387d72a0233e455f8aaf1216234c06e97b3157906ce0ee81db050606cca57856b03722c841268ab48373568c86e80fb0ff6038441d8cf9050e32d43d081b915e50a1e59d83e715790a0e4858b3f07ce2b02122c51b2eda0514590846b159508ce28d976d028a2c9a107c3ad125d07762108ab083b701dc0e1cae5049a2ab20d9c86d10ee1fec3eb95a319f22bc455a882f2eae0f3c54e8acb069206cc59141af82ae05ec92b41999b565dc20b2cef305d241520aacfe71d0a02fc1904125897a048e488856882170cfc37a893081f7568c3fd886d1b522182070c4b1167903563379793221a034a05dc2b50c4e165c0ee40b7a9b619243c940898ee228aa03bc2dd011202dc03b80230a9e02bc2b3886d10ee1fec3eb810a8113062416e8077004613e406a8089016e153c1f440b785ba01dc05780b703122ac41d683ef004502de2b0818f05ba01dc50980d5004613e41ce80fb15821ea41dd96b301122afc16e807707361d4c06a80230a9e02bc2b3886d0ff6429c93d93612a86533475e8ccd0d4a16cc1658aaf017602dc09d83b1060e0d94119812301c22ad4355813f127a3e6a091c20f2bed03ee03b80af094e2aea070d6952b8502261b1852f0a4e1ebc4bc86cf0eb61d2c3a881190112273c45086590b3a18ec1db872881ab035416e8077004602bca57886d10ee1fec3eb97572e76062416e8077004652bc43687fb01aa153c07040d581aa0b7403b8abf004652bc43690a729b62aea06ac0d505ba01dc011854f015e159c43688770ff61f5c07d810baeae5cea06ac2dd01aa16bc03b802309f20a1c0ed40fb85ba01dc06a85af0046153c2b3886b214a26dc43687fb0ada06243c040d585ba01dc01194af10da1fec06a94cf05ba01dc011854f015e06243848ab081cb218c2a784c90a0212c406184630f861f3442586470c02162420a86a701c70fcc3de40d585ba01dc011854f01aa038c1cb9411144e287c2928a2881ab0b7403b80230a9e02bc06a811f295e21b43fd878101c20b7403b80230a9e02bc5098abb01ca1b2c55840e581ca09140b8891a81cb1e4409282c281ab0b7403b80230a9e02bc08f94af10da1fec3c080d501c35044b9f40d5874a0b7403b802309f2284c1438abb156212f41dd87a52ae2091433089470ef501de0b280772b8657040d881530daa5dcc502856101aa03840c486b70c4a563c89c87b90cb6066437f83910c8103862b094670ac2059403b80d52b86055407d40d5ab86054c2d7882b05162de412580e52e8501de06a81230552059414181c30216038409180d500ee54ac59781af154d070e09180d503860aa6a958b408387048c06a8077089e54ac57d412381aa01dc1e28abf157a301c0e140d580ee05942d7882b0fce035436d8549078a054c2b08122850f2adcb898aaf0a9e1282141c99500ef01dc0c48ab101e2123203bc077050e282c2a783e900ee0a1c5058abf142607f64b194ae83b716bc55e8ab1155e15b4a0b8ac080ef059441580770ac203ec0fe82a90f65039615a81530daa281407281db26ee0a841b8828282170bd4085424b813250aa0d7c94f22ba52ba091c7bb078213d427985c90a6213341c8879f2ce61962085d2cf02a60b3c1de8e2902d63394552954b02f21c5436e81170126048c085891f0196009c153863d0165038615a82cf03b20a6471481af004e038411d8c2082ab57040d881530daa28140aa839d07720a0c16982d104950aa632d8153073a144c154837f2b7e0c14bb981b105a60e446b0437f8dba1b244bd42a98dfa1b24502428badfe063a143c1650db6054c03b8155298656fc502837105a60b440d8824b873207ecae741df8756) (q (ReplayFast.packedGroup 6 0x11742e1978f1abe20e441d883f10825db42ff8cc1016a2c9441087d310b22bc41d382cd021612c4a658f5b0d1e0ba41a041418046023407d80bb00a20b44260808902860bcc58181e706922bcc2588fa505762a7caec971e817703ec0468393011202eca57886b10da21bc43b88250ff61f443eb8a0f2f52050409e8285056a2c1c58081e70172118c576833f059a1bd41d8873b0e720c7430186a912790a161428ac68683190c45142b5875a0ad2179cacd160635945974283959a346c56540bba95e25b405d8b0a811b0624046414989622b42046c28304920b6c04681490a360ed458642db95ca2b6c2788aea82930a0c1f7814885070a0c28d8b0d076a2b1a141c0fb00460a0c02882b31b6e0b46590814316550ace5988143164d0a0e1c986f7056a2c320e6cae9180e2baa0a4c249161a2b6c1da86f70335042e98195af1639014656581431599008e0448023273606240288b1700a2042c1248add15fe0eb41f7808c8217014408580fb05ba0144011808902921b8457f8089074e03ec1c990b507965e3c15a88391076210405a87fb1042214c42c97a902762c545878aef1622152426582cd130613cc1f886a50962532c28f9345114505260f38b0e82172bfc5648d6516310146011808927360624028810b05ba02342a78b090a965d22085c051161201440118089071a2cec5698ae70a9612dc28183cd2eda147c290854f107220ec09d8145165a1fec42990a702162c8c5078af9016a0b34a808833168208bc1d3898307e2446c9ce847682172cb468d8b2280a3042c16e808d00a252bc43688770ff6429c3eb8283023702241d1811b134e0524a66927b160e054c05a86a5039a5ed454c85a315d90a0ea5788770fae21bc3e8886d0ff602244d38b070c0a0a0c57686f512621cd4b8b86a50e5d0a0e04494af10ee1f5c4d38b070c0a008c2d78b0118ea0fcc6ce9029150a18ba085c10b050615ac25b8b07167a13dc6af8ae4850721b4853828315b64334585428390ee1f5c05d824922662ba2085c28301120e9cbd2886d10de21dc3fd87d10fae0acc56d8b071b3e2bb4302833f02161cf458186a5099600d2159cc3915b20a161c681b885070224011828315b603ec0f38b0085070e34141824915ca0eb425b82da8507008c04480fb03ce2c8456584b72f62363a08dcb0b071a4254ae38285027602d40e68aa6817721dc3eb886d214e433415497aa804706240118b1b00462c5c011808901760e7400883888177008c1bf8b148047062405d8b430176008c59f84b701122c342b588770fae253c61c8aa913b62bf205dc18901762cec25b80e3aeb62c2205dc5510112008c15880e3096e18142b1886b10da21dc85290a70fae02ec1798341011102ee2b087bb011241cc3178b7b0175038e0718b07180e2cf2071c5510112159c43b87d7160e16449d9837315c9008e0c48022806b152427988cf09dd008e0118b430046038c58682d10a36357c01a40e380462d0c04485610f76008c47383a70ad621b443888770ff61f4c3eb811b18da591432190f50ef615243528c9318b60a0c071808c82370e3428d83cc8047008c25582b30492046c59d42b38aa20e4c59d8b090b062b4a011c5510ace21dc3eb886b214a0ee41598353004600921dccb071b6e2b1a1cecaff1ab22bba1c4caff180e2c62168caeb05a2153c0cd4379968a4844575434186822c2c9088ada86830d4c5c68c07165e1bac5748ce506810bce8668b4527662c2a168cb0d168a0b0e28d849c8567146cbd5428b87161dfa010c0c7004108c6124950315d1079e1d385490462293c1d383d8836f1d7415883c103ce55ac0db894d0ca6166caba42878f061dda142c3ad18e5082e27c89c4826314cc098411f8b72047a0f3c0c90b7502161b68084834705ec5ae419b85ba008a063c0c70cc904c6295819a823f0de452040dd8f461c9a044c0890712037455f81e71425037604480dd034615244c0838900ee2ab4560891514250226044813101120e2408f851f050a02f4a0384bd089d047e3b88284811302241c480dd03465bfc2a4811f144a2ceca0387f90ff62604852886d167e4ceca578af705a22caa08fc1a30a9203744c0838907ca11acbc440898112047c098d52b1679047e0448389023e2c64a718a1c823f0e2425b88fd0261022604480dd13c2068a044c389073a0bcc25b8089023e0f1ca0383e6823f1fec401886d118615a42a88286811303740d18389073a0bcc14584b72dfe0b0c2b5886b10da42943fd83c701124cec9cb820b023e0ee415981d90f3223ba08fc0dd03460e241ce82f3096e5bfc161856b10da1fec1e3886b214a022499d820b051601dc8cc811f05660764477817102ea05ac27a942d182648bc48643c78aa21e0208fc389073a0bcc044811f07731dc450a42f3944a2cfc25c88de85170e241ce82f3051612dc30483c7168a267c514439d87d22872179c38901ba068c03b96ff0742152431793c307720b0c9ee8a112f3a5042161cb430aa21dc45134035806a2b52145d79d154e267454d420b8ee22862085c4b70a9e4e8408541a38346082c55a420d897a502a105c1a31576068c03b8aad01ba0e2450984bd2b4603ec3fd8abd10da52bc2b48ab70aa2281c56041a383460e2450f94070ff621b42cf8b2083470834161838900ee0bcc0d1839d15d2) (ReplayFast.packedGroup 6 0x201c58640218112004415882bb00460e3401082bd00c2022c1d683cd107620fc420881710b200d427c82892d06066c09e898b011a43744d48ae4811b429c3fd8adf16422a7457881c318ee18244e5408b81722b52030c08900460af40308035806a05240708469226501860448023057a094cb4189af02b204a416583cf1076429c030808b2a022bec3258aa681172a8c3258af680c32b44a808ad4806b0e3401a83ad09ee24dc64e8ad4806b0e341e697711076153c8538b2f2a022caa010c38d01120044158851b079a210442c8061002202241588021006a046c0a1801101120ac4010803501c25e341614035871a146c1e6883b214e5da41ea8b3e804300441c680890562146c1e6884110b25db409d8023006a12a408d802100c3091403094af033500861d391590d9a152427a84f307fe133c01080ea806b004404482b10a365db409d838d00465dc4bb4854f2f1a066c673823300c10046044809327360234a028b0d160e03a401a809b098204ac05a94cb10d621b485287fb299a283c0c28b0b15b60d5c00883db276900d6046808901264e6ca028b0d160e03a457f8035132621ac43690a50ff6429ca6d8b0b00222bb4bcc83b316061e2c3c486610dd60a949fa8d9f04ea06f201ac08d0112008c0498b072736501407480c70d6e2b6c01a890f161500d611a83a701f61b345cf854922b2022c0ca803516de10a433b970e811b024c07480892736031c04e809b098204ac06480bb011a5e3205dc09b01d2130409580b5281e571a04ec09d0112024c9cd80bb0a3e15444758b3f16365e9443687fb10a6571cad1862d016a561457540bb8112008c049811b013a03a49cd82350ac215a443687fb2b8e02d405d87b902160de41d7915314b6198437582a507da0d9c135914b0e9d02ee044811b273600440cc409d8112024c9cd802309b202742a785512f1a0acc68e8d9b04a62bf45a28aeb01c6553204ec5610112008c04980e92736041c04d84c1028604ac05a95c70ff6200c41d886d118615a405d87b901c249ec352958f013a1ac40a0d4cb15c902762588b3f15460d1c04e40bb813603a4260812b016a571c3fc90a501124e6c01183a7002202ec8ac8dab04d257042b293d5059619844728aea820f022411a80230d6e046c2b4886d10ee1fec07187d7212a04ec07d8106827b2b54592820f15d102e612490dd1595024e0498ac7160e0d840448023057a14da049c0930ec602e409e854f0336050486e812882832c84a818aca8173024c01184d90172050c0a0854f14060b420a0c093027b0e3409e83ad093904f66408ad081731d8c07186b7023620ec43685690a9e1544bcb80b919f204a61188ae48173136489982831589024e04980b915aa038459e8b25075a1b142a7976d0336051411840b98126022401182bd0172153c0cd824500c102e60448023057a02e42b3411b895612c458a40b98a3624e2049c089018e008c078811b15aa03844a08b3d075a1b146db854f2eda20045a2819b165e00cc05c82311a3a26bc09e8afb02b2302419d831b0126072c0e483d31c2d046e011838d01120af436685490a36046caa784c10136571c84a80b5027604ac27a84f307fe133c010411b8112008c15e851b071a1adc6cd80612f1a046c2b488e7029212ac2c18b14823702241d391590d9a0e34435886d10ee1fec3eb9095079604ec17182df05ce03ec11782591a7a20ca085c8770fae21b40e183ce820f041c57440e381121fec853968f01c64252083c08919f22bec4ed882f154d03ee1d386cd011613d2071d27b223653da030c2db049101465e48bd90762308a011c189011201449cd802316862cec01184b101c5008e044805127360224028802300c22c2c07d8adb07460ac42b087b7161a041c576933b21b62322083c2b11b023ac2030c08900a203ec0118adb036e0dcca028b0d282a2bb2011c08900a24e6c01180fb0112014415881cd0746042c1d1823505623ac402d810700c1008e044805127360e3407d808900a2008c04d80110236031c05d971719b20a2c13a411b95d6137456c410b821630e457e8c0715f5042e41c883b214a436c1bc933b15f503ee08580fb05ba077408580fb1616008c4b68143160503ee04480512736042c08d80fb1601046e044805102162c34a02823505620e9c011809b0ac215243dd8b0721ea194c32884ed299621ac852933b15da0ef44ed81e515320a8c45c824682170144044939b021603ec0448051046a0ac4011809b023604a41de814b098203a409582a103c6057a094c3931b56357c5a284dd15f5046e5938c071649042e04480512736022402883490046026c05dc2b1098203a4008812b1b560f82028c18900a22b4c584838d0176066c2a784df167502ee028802315a62c241d6838d15ce06e4bb68841028a21645918143295e2cb2046cc0911e501460c4808d0abe008c26080510492022404d810b057602ec0cd812915c102ee044854f295e02ec436887110de21dc56d8b0715321fec42e90a70fa61f443eb83a30c0e046c25893710c861f9c58084c906ba1ef4b5086a502764e3c57697170dea1cea085c023098201440a0810b160d050626082490176066c572810b89623f0a05dc3ad07dd01460c48393011a008c04d8089098203ec05d82d100a2050458e8b01083656bc1a483ad1b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x49b42df8095044d042e360810b04ca0ab40ec8223020b029c08296bc82170ab4b6886c103b208d407480a72b161e348ce96bd0b4a06ac93685bf044d041e00a84670805040e2df926c81ff408c9828e9681fb151c3d6857a81f71d7c3b080ca81df187c3d380fd057e0eec077818b143503be07d80ff0c4a187c3d384bf057e0eec1d4857301fa2e8430c80ef03da062c163954114d61e5453340fb8316187c3d382bf077612fc2b980fd0c4a28d451c80fb146103fe30f80fd01de062c50a40fd81fa187c07787a701fe30b456340ff81fa187c07f87a7185a2c1a07fc0ff01fa03c45d086190c4a187c07781ed0f4e12fc15f83bb058e2a640e484b51ee103fe07e8ba10f4e187c15f83bb15d903f61e280f10c3e03bc31282c70f4e3f6207dc61f01de1894a6d88c30fae44cc0c58a2c81df1e9c07783c1262d03be5b293e681cb01bc21540e38b8a087c31540e1895a42aa06dc01116522ce4af18ace81b3004459940c9aa564a7c5f4401d80220072063c5bf2585030e008818b003902ee0d68990816f1e3c0768656815f02bc56f86ad15d102be35788fe80e701cc352887d20fa41c2049c6350126413c21e902881271104bb0408d811a2e243578b60811b1ab43598b68811730745a040898022266a043c70316f901f61d7937480ef004403e4061867e09ea012c42d010d005e3a38060802300940088077002e0f8c89f402d8eb6068c04d4025802200b40468025002e0224045839f055e153c86d886d02810236012802d0116022400b82af011a02bca57402d812600b4045854f004a295c52e83af0fb100b6045854f004a00b45318c17041a02da049c08b0a9e00940498ada816f00b4531959717f502be43590a5267a21b43fd8a1715d22b64a47970306ae4dd4573408d805a0094575408582223d82012c011227e005c012808901160abc1cf8393295e21b43fd90db010a24545144085805a523c5474025810a009404594af10d6429499e89151431009600b8085004a022404583a7046a52bc43687fb141e02d404689150112022ca57886d0ff65ea409d83a70a92158405786cd22b226b427a865109e6065c266874d16be0bf42f7861b094a31fc262911b130a2842057c08b14365eb4513408d855e15bc6b78dcf0ca20c8c06581e50cee2552042c08b295e21b43fd8e830119009601285510ace21b43fd891501f900960458085004902360168a2a811700440464025805a0e5c53f4017802200940168b3f017602bc0458025002e2cac0168b3f017612cc56883b514b61be457b85af122a2b92045c025005a2cfc05d808b015f27f459e408b802e0094590802d167e2b441da8b2b0dee2cec05d84b314b61be457b89dd10da1fec2a886891a9227dc572402581160094046408b805a005cbc680bb015e2b5c04594cb10e221dc3e987d70186022425e802d0b5e1d243f38afd1552190ca559371161a5bfc5a140af894e02da045c02d024a2baa012c02d002e5e3405d94cb10d621b485287fb004a02bc04580c3a9ce040a045c02d0176005cbc694cb10d6429443687fb004a02bc2538b27129201dc1d188710fa61fa425e959d017e352429b80ff0276036c06c808b16862de436787af12f20dc4183825f07bd022e3fd80c30c8e18040454025805a3a0c01240bb805a28ac5128db7142902e60be80ee816f2454124409d8cf20f04ad3409b874620b412082cf1eca38a463c4093941a0502045c4630ff604fc3e580e50dda20d2016c011005a44fa00bc0170111021648894ae805b00440168089002e0abc1cf9693229a19e44aa8d6f023e2702016c0110126022c1dd802d0f4a0224b6d8725002e4f343308085295e21c43e9809b142e2b9c54a84b3219d026e0458ae4810b1e941dd855f0f364f343398085074204d448b82550f21024e01682bd0111022e008808b011b1c94044408b8a9e0e4c016808b13021524a65886d0ff6568ca478a1e8117153c01689810a92159c43687fb141e568c05f8a78805b022c01680110112005c0fe8a0a811700b404580110112005c1cd8011193a282a045c011144900b60088089002e282c2a7802d049229540928be6805b022459e809301362ba40458011002e282c2a78b3d097a15a443887e910da1fec435882501362ba44a0855f073e090c5a0808d164a132405f8185030203fc3f5835b06ae0d6409d813f005a036406d807f0f7e201404e8afb0dea328c55381a1057206a44b28f490d3e274a04ec2cf04fe554c3308712811b004400b8a0b0a9e2cf425e856910e21fa443687fb10d6209404d8ae90abe0e7c1dd948f06b202fc07f87eb01ae01fc0468afb0dea328c55382b903524e444b288b32b162762046c153073e0eec3ae8f65029602340da8613004e05f41db408d859e059c19a808d0661026e25e8011002e282c2a7812281270044514408b8f52022a046c2cf0abe0c04b2481a9033e32dc3b4823881170eec2af82bf0da61aea038c5ef066d01863b78a8c806b1c1c3a7402386d25e6a010c20b18de1bd461140118312008c0448011056200845838035057a2c2c0308b0100e213e4144819b15fe2b6c25b8145082901c60108089004600d415e8b0b160e0c140384061804202240118035057a2c2c1cd801105762a6458380b70c122bfc0a18305190100d601094050112004458382b1158e) (ReplayFast.packedGroup 6 0x1a6c0a08557029a09a4067414d819259b403b81410aae1744027840d00b651340df80c9034244b408481d90bf601ec01384cf0a8618e406581b506ce5d141e0814d032a13cc5d98485034506d688182a723320dac0a641a180b61744027869b289a06fc88d8077034207bc0dc81d3081a155c0da81790446123c0d74223a89a07bc0bc8557091e13aa0dac05b0ba2013c34d944d037e446c084807703b206840e9840d00f606d20e9c077030106e602d85d1009e51340f78109223601dc34d81bf019207640d0829d052e110ca6b82f902f206e4095841b01a906e6a26807b028210340dac41b092a123cb74816e8347286c5138a17145236ac6af41a188860a94074cfc9036a0a22064d30300b6013ca2681b9034217440f7817900b61744027944d0bf6446c0dc8077088601ec34d80e90282125c14a84cd0996139426780cb093205bca998929031a0cbc69f82670e9a01cc8978a49019229c2074c04f00f6068c07490fa837301dc2a2814101d2013c03b8545028201ec87d81a382962a2203bc05b009e513488d84430ba207bc0df80f1034603d48968077037201dc03d804f0ba244b402d944d0bf607bc88d844301e206fc0d180f503a643ec0a58613099a139c065849902f254cc1338d3e83a7513414f89290373125c2a28011031d01de2e8804f225a016ca2681ef2236110c0df81a301ea1a6c8cc942b00ee10342ab857b031a06e414f973502a624a427941b9837243ec0f985af227212643cf87b483730a6c19490fa8347013c0d180f1233906d67e486810d063f8a0d5ceb71c4203dc7e241a3809e51340df85d103de446c22187648343139c24b419f824a14448708e1a8127024c22f8124833b04943178092833312b4092418999fa1db40874061850e151c0304181818605020b3c44928e5005e00b8a208293117411181248287386c092413f87e6049209ec0c300c104a6321949a824b04a40928afe825306340c041258302062c092959d143904965648125163606040c58129162a287409e94e3163104f64bb818082532acc0c0813d0782169c0948b1529ce2c6209ec125163504a609281810252062c53a4129943a4e6c5594111af6e10940884125824a0ebcacc8a1c824b062c0c041238e96372c3a7409baad6026a08fc5291f41039e2aa871e81b702fc51e409d8812320c20340118312039c04e801102820ac40dc409d81ce036c0b38189028206e41cf87a90f4a03647568149013a048c0d0811f01b207d43038fa9266e59ecb028b570331048e09281a3033a067a04ec1f5046a027208fc34b0279039e0c481b901ce1e9406c822f0245039e0dc816701ce06240a080db1d5a07d41cf8149055e3a0c3d787ff0516050c06c87d30c0e12d47d482810d1d039e0dc81891d5a036c0b3839f0292036407387af027d039e0d5811f01b219a40fa828b02863eb43038fff1f51036e1358129023e0acc0dc818902820f5c15c8167055e074c06c81ab036a19a40a481431d0612d400887f92b9242940738fad01b61e1c243816b11190ace15c82350566382c14c81d9131e07ea159c1b90312050400882b182861ebc157c0d929ce048a135c1b90f4a048c06c8189045f539c0a041a1a9ce06820cec6af072a1d4c19f82cd219a22dc45e88c110461f541768a0f033a02d4135822f267206aa0b3c18900c301dc0a0401182ce050403b8149023e0e4c395801118161bcc1d98755067e0b34852882500c220cc3c3831d0356077411793e285432b941508cad0d6a322a058c0b107090a960618a24846300740c74223ae36088c1188e3e850b32bc64d8c42811b02341428b9a8547163c46c42a18d5e1acc646428b82520d2c0a142899fb619fc7ee42878a8e0072142c763011a2e1c35a8b6685070a0c32497ba85072d3c3278b9684ff130c00e427b8222097a13cc25f12e109d62f0925484bf33f402697b684b310148928b6a84ab151496441e183c22d7c2d24253814255f4213849e84931f1413c8406848f155c07e42458d0e11cc34642418b8a18a4adc862e84733fec11c90150d06404211ccffb04721a0480742398cfe3fea119c3a305a61b0c1814231886a3932113cf5b2eee0bac706422388821daa107c3672b3d08362a38ba884171d2c236875083fb4bf45008406839b12b432481cc83db01cc6fc8b76810b021406541eb831628920f3d5f90fc21c1c3a7874b0b82199a0f2cfe727963f820f1cf89205a09f475f4021850e0084630419b82d6534a09ec19b067a04f20eec3dd037107368548ccc839712d40f541c9967619245a040af815e022a0e1c3dd018106161be805b060104fe09183950ea606ac0da90dd032e347406d88c9214a1fec85382e1030a33342458364826b04fc0648134838311fc2a141bd88a6010c20541158996151c3ad855512ce27d408a85430c7227e432b84ed038217cc93a4011802227a20dcc0112ca9030600880c0836f00445df41b5802238220d5c011159d068e0088be283430044653419f80222f3a0cdc011187906660088c3e832f004458f418180222c4a0b3c01115e905260088ae28287004459a41418022288a09fc01118c904f60088c0e826b00445de412980222a82092c01117c1048e0088b36823f004459c40bb817642ba08dc74d0f69042e08586c1053207ea085d6d102160ab40ec81ab04de)) (q (ReplayFast.packedGroup 6 0x224182805304ea08845f581171b1a3f2a08bc2750442045c72442758186188c2e085c3054a41542e28f5b03ea3fe402986210b7e083403d80890f560c146c683072942085c13a8e3702e20cbc1a040538c42188c2e085bf0b861714152820d00f602247ad81f519fa151427a84ef1ff2415400d91cf23ee4a0c8c38e4300a60d02044c7ab060a03c4044902304ea33f427a801b008a473c9058015053909d682a8ff91b760c8c150813f074609d462a8c8b068630c2191cf5b1ff2415417290511b76192409f8c5918fa30141a183a304ea30ca044c0f101a2006a03dc20d0c4600740a08089031e1e9403d4089803a050410680890f4a063a044c62100220222106c323031a083415285bf0c421eec2bc9050841b0c8c2bc8621064622242e18323054a08340c580d1204611d474b4323854a188c31087bb003a0504191801101a202fc74b43478282004406889ec868300bc98492f2807738d472c8e5b1c7a3814095803b13c90cf6728891d036b06d4826433180ce517a197c05900ae3c2a194d0231c8606d481f42bd857a3ef2191c01d09890c763da8fd8860b1e8c94e42a5860a188c0e982a48637071472743058c460662181c16705b60bf6893906a85f714443a1814885f336ec0b38dc085e715e4049407d968a01f45a042ed9c9e06e482242eb8f5a5a7a174c17d004d0b9e22c8d3702910b8681581e720d50b7e9818445045102c6058854285b707148154285850a29da169d07302ce416209ed03320b207147284061827a062c294816b0a4e04f428a870f0a8a092403082cf031a15d416980930d3e0b6c0ce94c125f60b1216dc13d0a8a05ac2ba824905a63ee47e181c51c3d0b5e90994d485a704f42bb80610a8a05ac29485270a2a1c3c0c682cf02ee5c341b397550a5e14b4169809524d23f62169d4891fb10b463878d62859704ec41b42c7829201dc04942c3829215e4728904d037a41ca15fc69728010af670f81b51f710aee7e78fb903463ef20d9c5c90caa06cc14942b58c6621ea012c7df00490ace388905685630b8c77a406980d20522157cebf1d82068c763429f9d3e3a3c0d18e94853b155c145923f251d0a2e8ea9180850b0a1414586f1188d0a5e08f812680334934249858f00310a2e37a8284851306340a04197832e0a5c5804275aa7238020cbc29d164a0a240cb8b2105162c9c1268275156a0ea42d3429d8512287cacb880311865404590429b852e2c041c682891642287c0e58a9d052e2c041458b2705122c8450f80811ce62ffc0cb4297831a065a14ac64d050d0a2e1d782750513062c0cb409b877a026a143c199029a1a3a140c199029a413a13ad599143d09ae0be817b0d2109a61d38b5f29b1099e092814d146d0996021809c84af010c11f84068497412482a81a1205d08fe2a28518845f10b43064223885a18420f9c42d07f507be216841683d710b42be41258c1204920f3c43f02490206040812483a712bc09241cd897604920e2c43d024906fe21d8124837b10e409241b9886e04920dbc435024906d62198124834710c409241a1885e04920c2c413024905ce208812482cf1104092415f8c1604920a6c605024904563d181148263150409841358bda059a095c05f04e90146bd080508247142c34e410986de0612077c5c3037903a6030976e81c3226c09e40d581f6164a067c0fb125500d650380cf01aa236c1ba875d0e0e1f844dc82550212108c07481230f4e198401a85ff01de049407081cd17f103861c980e11615048e62a8ae521ba31aa074c1090846035446d83a901d256640f5410981aa1e9ca4a40e981aa062c35280d511b60dd43ae87070fc226e412a87a707522e84067855d006a048c0778575024a53cca848a6114fa291c53540d5803a05ca067c0cf0279034e06182c6819f1e9c0f340c181820502064c7011a1902162f58ce280f7049405f80f101a2196c0db84c5095e3a6203bc04f0ba201eca2681bf223607bc22180c9019e43ec03b812b225a02140a5815e810b021402d804f289a446c22181bf019217440f780770256033c87d919901aa0edc11f80d281ab033c87d9199059e1744027912d010a032402d944d2236110c0f781bf00ee04ac084807b0d36052c12585af0316009c19481f3047e0e1489c82fb00e604d2042c04f289a446c22181bf019217442fd81ef00ee04ac06790fb0196013c2e8912d010a46641af85b6810b1744027912d099a016c12b88c704ca2df469f92ad12a501de06790fb019201dc027944d2236110c0df85fb00f61a6c2e881410aae021489680b3094614e431c80cb05ae119c01380d503e60cac2d08bef0389035616b85d1009e44b45be85b7255a0714735832917dd02ce0748a24810b01dc0a085570ba2013c206805b289a446c221857b019e43ec06481090bf601ec34d912d010a035431f863d284645042678027016602d40d0814d225e24020d0c8c701a10536512954500e6175c54540d58196133492940858c6e19ac6c48085099a483a067c0c900ee016c027944d2236110c08485d103de06fc0ec81a1225a033c31b80d5028210342ab8b8481ab1744027912d02565214134824b02a619745d780d4819f1744027944d037e446c22180c9034204240f780cf02565214134841b088607bc095912d03b20354a1540cf809e446c22180770342) (q (ReplayFast.packedGroup 6 0xa2e14580108313062400841118222004208fc11f002109ee13d801084bf097c008409d813a004213cc27900210d4e8c0801084ab095400840e781ce00421a5d38d0021045608a801081fb03f4008434798f600421a0cbf700210cf62d38010865f25dc0084323923a004218ec96700210bce480801081bb037400842f18ab20042087c10f00210b5e668801085ab2e8400842d197020042161ccfd00210a4e2b9801084eb5edc0084271881a0042134c5550021093e2ab80108497151400842478f4600420c6c18d002108c63d88010841b1eb400841fd8f4e00420f4c57b002107862bc801083bb15dc00841c38aea00420cec5710021062e2a3801083033ee40f38e1e824b0494008415f9582538c5a2415d8022106c1aa415586ee442a0a5c4bf0021050e3248b068283068c82641319aa625ea093c2ad045504962bc83228203116c0a140f598020042078ccbd12ea3352075c2c300210366317803b0c4d032608c85c10e9502ce8c3800b250100460c091130386444c00880f101a226fa053ccb900c101c62e4829280d31d841c0838306de0f0c3be403f89a6049a00ec16b003a03640c6803f03d2008c49394c50aea0184089807100d2029c059831d01a609241918177042a025441b83370cbe050448e907303460c82059d4c51232196c1628154814f06342ba94c50ab625a4041808d874e4e1c87a8b5f0d2e3432041c11312320b1415d847f1ade14348a783d11cf901a60b5801d00460184038818d022615d406c94c503d200fc034896901062464bd3808d05924fbc0ec89990afe0b540988142811b008c00e80830aea00fc06c94c500d225a41de816b00c201c408982bb08fe442c6b7850d06d6339498a9386810701a400e802300c2044c2ba80d9298a05ac0f4855b01360e9c46590f50a2a1c545af406982d60074011806100e20364a62803f031a01a448c865b2f4e020c1648e851fce0f447f0815f0505020e4cc8249064501a6089809b0216008c01f80d9298a01840b580710cbe41fc04682a1024a41ca030c02301b253140b581e919d21c3cb60874b0b823124315402382d601a4b4e80b3003a156c0b580610e1e145429e853b0046093c034830f05a2091c0648ce9001607a401f818d01b2029c041914b13b247c416b40838e9a024c1088082816705ac030870f004600740738069001600341c5827481071d3404182f11b05029e0b5801d00c2091c034830f0cb6006a045c19903a62892030c069005205ac00e81e9007e063406c808b012a010c020803d00c2029c07587b5061a02cc1d394d904d234e428740b3859202cc3b6801a81d705ac38d8da5229a0402059cfa71faa3d041fc8fce80c3007401f80d90ab60182045c06902d6029c04540ad81ea02ca053c16b00e1022e187809280d305ac0459357084e1c3c4f795dd00f601a2045c01d0296047c01f816b01160b3c0538ce90e1e514c011827503fa05dc179874502b9029eb1b801d023e06340b580710f6a029c1d2817704e9029e167801d023e00fc0b5814905e6141c01181fc811700740a5811f007e036404587ad014e0284203819c814f05ac00e814b023e022c3d680710a5200fc29d85390ab606bc269802709a2063406c817901d6029c056840703160e9c0ee827103c237d20eec3a72912086c19b82730e3a2d7a0c5c1fb058a0832075c01d023e1e8c3d68539007e156c0b595dd0946141c9f78337004603ac71293011201022e0a58529007e14ec29c855b035e007426880d902d6022c5d0922919d21c3c0bc948901424a149f7874d22121b9c8d9820d29a9022e0b58071007e197c0a580d9080e022c6c6824b0a0e01cc52f408b807e197c0c5871b03a601cc045905483170074444811e829705ac4c3818b0296063e0be817b004d062e00e855b02d61454387803f01b201862bd80610ab615ec2a3865f20fe36340e99058829700742ad816b0a2a1c3c0938987007e15dc089850d080e119c013816d02ee0c14179403f803a05ac0a584cb130e044c01f802702fa119c12a403f803a15140b584cb02a200fc0bc414188fe1434a26857e81b3062c00ec01d031e077400e8231028203640e684c5068d01c6317803b00e10c8e728891d03ce41ca038c30500e2189a190cff72092410c399808a860b18bc01d90e085f34e0404942a585f2333a098c1310a1909d6167811304ea07f417b855502d651249c78f652c92062c2bc8c8f1d660cdc1ba871501964bd4020806108ca094c286821b057509d6030855502d6054c26584f326ca51248849298844304fc81d4217873256d2106cfb91f9e0aec0df84891f85020e0418092822f154c1d78d94818344b4049407b8c5e00ec9614053a05641ac0d190448077014c7ec811700f6014c2e285c30b82188c31081f50186088410b803b1c7a40ec7c58f57005e4bcc402887922e2309481e80c1204212242439243041a40e2060c58b0b1e46fc8f98330807703042e1833d0b8217142e18489090e00ec018907b091217042e28ecb1f3604ac7b3880f22324bcc83f403b9be200ec70a420d8bc204ac96f8eaa822f014c806407b80a60a947e682210b86014c311813c80a701ec2bc80528113447cbbf4053841a01ec2e085bf060a0a942e285c30c461884044805320a2030c19040538c42188c2e085bf0b861714152820d00f6) (ReplayFast.packedGroup 6 0x30415d808f012a012c05780270476030c06081e100a2014c3a7815500e502be0ba81070021020e04f801d044a012c0f08053012a05dc04e81f502ea13e40418323028240147918ef7208651747cb4083813e012c02881e100a61d3c089807280a7012c0f0831080a3027c0ba836900a6014402581e1013e02540bb809d011e05d40c680c3015e5e0400888cb0106009a057c09f0186012c02981c303c202540bb809d011e05d40c68269020e1094074802680a7014402581e102ee027c04a809d06ee030c32f80530c8603b40578a5f04420d9a076c177013e025404e837700a2197c02581e120fe0a840a6907280e7070c0478095020e11fc174850c80a705dc04f8095013a0ddc028865f00e6014c02581c3013e02540bb809d011e06340618269090e041c013817d01da11fc21281130106150c26885d30195041e0e1817502ee09a423f813880e705dc04f8095013a0ddc028865f0096070c0f0801d011e05d4134807306a2041c013801108fe35fa083c17d06ee197c0399079064604a423a8ea3015614341904051809605dc04f8095013a00740478175031a030c9678027020e0da4028832302fa04240e181e120f211d475180ab0252413428687308253068c8394051813a07841ad8369004e020c0d483a32c320c041b88051090e014e0e4805280a355c40288111944e56645844107811e0254967802702fa05dc084804b0386027c04e837703ea05d40c680c304d213e41b484670a86134404181a9060e171c36f8b5f0baa109428b85f9032e04fc7c48ff31e3a1fd477740838386020a074c08d01070344bd3808281830ab43e4404b82ee027c04a809d0186022c0bb83770096408a054c2690496132c087818d02ee464405694b71361026653d80fd14f9012e060809f003a02640388269027e29940548ff901d20ae45378a25068629ec07e804b20a102a604c80c1013e04fc05480e981a2290c0628e968153026404f801d14ca01c4074826f01525af2074c1a914b23fe419d828914dd02a6054807106ca09b452c839f074e29bc4de8a7c8183027c0e989eb013e04840e980c101d2041c10a8fb6820f027c0e981f509f23e1c2ee8ff102ee05d477687f51e3503a604f813f032d030604f81d3209d00ee01d90ad018100ee0d8803b0451031e2f680d88047031cb3b80c7004602b40388111025217acb558305290203a408341298222030c056807104d2145c288922702ea047c26887b501d204ecada895702524c6cb9782e68253085c09d4111818e02b413482930252145c288817509a21b7c183814f0c5e4bf4088414f84d21444268922713f504a614985eb060a18a4083c09f020e1162088c21d0579041e34f8f38818f02b40a7817702e235ec1b44023815a008c0638177029e35ea063c2f702d659dcb578628816f09d416184cb04d21c3462281950226041c13c40ad899609a4056817702a202dc08980c705f2024c13c870d021b041c0ca40b784a202b608784cb00e209d41aa85cd015a0ffc08692e505a20d642f5816b181202dcb55410d899602b420d8128815b132c1aa8275021e09a4061824b00e2007408980c704ca08fc88d8129054a01248a08497035a123c088810d0f6a45346b680ac824f4af403b8126828b46d41b189228277031c06c85391b9904a6bc081750291031e13480d9060a0752038c145031204a409d853900e244940cf81750a12024c063913c833f05140c48071224a14e409480c304d20da404981770502002c047825280e3134429c8145031204a4134841b2b6a499c0cf817500e2027c1b9815c833f106cb66861d1ba504ee09d802d018609a40cf841b21fa3114933817502d611642e486570dae28aa0cfc1db0e1a05140c4812904d244941408175012616fc06c8425033d0a06892802d0252030c0bc8369045a0dac1498b3f05022d0a1b5c65b015e5574404830683b705140c4812902ee05c4622912506d5062612584cb04ea09449944145825209a42e381450496132c087870d0eda196c9918655241e0e8c0a9947506f65e520a2cd3923b2062c0f4413b805a0634061864314362c34149813a805b190c0c68129005a030c50d8b07161204ec134818b03d21db425a80bf235a46d444885bf158e051457686f30766076c23d847d08c2147c1f887890312233458087d3027e356c34241db960e12d44298894828b008c0ed850f073104eea4d8b0a805b0ebc3218c710186560c5148269031607a43b68129144e00b450b8349185604ec0a28275032d00b60619583145204a43c18a25049a284c3298269031607a43b6838d144e0ebc415955d225a00b450c86f30686202cbc78c2b107a02d409d87d10c8a0efc539402d8046076c01689d702b904a60c6826901fa00d41bf81291616560c5a2412982520dfe13480fd031a030c321803514520de666688c30fae286cac48a2a86ef132c1aa422da0aa41bc0df902e845708ac03b822c86e716fc238436b81260da606c83051b4d0d9ea4d8c9086cb034405490a286c3030c164435fa0da414c0db904686bb3ef47e181a11f7100fe01f9023203e06dc814403f807e40fc0d1904e807f06840df9042802300fc008408d811a00421add0f700210bae175801084cb099400843599ffa004214bc297002108fe11f801084af095c0084355a532004214ec29d0021)))) (q (q (ReplayFast.packedGroup 6 0x3a82051c16720a2371c6e2826922363d7c10380a30496132c0e040a3a2363d7c9828ea109121f1476489e31df2015415b9076813b17fc170405d80ba415a04cd0591ca206e4826408f9f9e06fc7dc408386364142036c58b02320362033ce5120e6079c8194065a06606d47284063849e07a202fcfcf1c3e06f47de403380663fda00ac1811f9d004e0f0807103c200540ce805f00c601ec009804b264a449406c8a810eda5e42031c01503c2017c2df819d041a499c32a4013802a017c2df876703c2030c045801302ea0aca00ac06700ca00543b68063033a07740f082a501264494272920e80cf07840384065802a1db40378a810855005603181e100ca162c2e4809300de0054215406580c606740ee81e100ca024c88d9125264a4834935932904f25dcc00594bb233e10ac91f80c315022284251808b046208343ba80d7044e5cbc69a91b503da28dc4a58b9480cb030c04580c300ca002419c40659b26018c3a681e1236a01bc0ce8643045a063400a817502ee467c215833709ea2a040a28763052636ac0328ef309b6408a032d5990131018e0ce81e10bda16fc06c820d0caa040c31c807118bd017e0f0803f1b2603aa025c329009638e40d08e3e80bb0784840404b865206e40e2901e806740140d18ff28037017c91a401192b60ac2004c0c302ee05d4025800300a60d6428b9781002214ec29e84d10036017400480330d224c0c7ac8f8d0ee63bc438b95f5065600dc186922904760fe4b7290488013000c0bb826509f205dc0ba80030186012c029835901de006c02e80091dbe11440388f991e1a3e5c7c785ab00ca176c341806303de213c442822f068a088a004c05d02ea030c025800300a65e04268853d0a76145c1ac80ef0022010c0bb84f91a2e01b438b95f506560284013830d245208ec05196e5060e019c7918ef71eba0194096800880cf019c76c8efd040a0b9427440678bb6018c7828f29006e0fe2031c065011d017600d800302ea030c025805306b203bc0bb84f900ba3dfc7758f191fee401438b812d00ca176c1868082801348540c880370011017600d81750096007438b8f7e8067000c0bb82648037030c025800300a605d40bb801b00663fda029c04300de111c0504033808609a427c80330142386403780ef21623c7c7789043113e4122019c4470ee63c7c30a8ef08037000c021804b02ea05dc27c840f00ce179c1ac80ef00363c6479181ff006611440f780711e42213c79288850b561a0c11140339e463c642078359031a007497e90b1036e22c41838f2111da07843a8401b800605d4207835901de179c033817709f2006c20c8313038e2134428830b102a0584928812d0425006e0018175081e0d6400885e700ce064c025817709f23bac096801b03de1a4442880a30f9a00cc01b8e891e9a0fd47d3401b81de40140db8ff903c24032001c04b02ea014c00a81e100ba0274057800303463cb418980632009000e0ba800300ba027400d801501820c4c6908d1f012a3c7a060c1750006017404e801b002a361c6c280951fed02be04e805d002a0784029817502ee13e422580110d22028c0578f1f06263fda057c19300ce179c0f7884b015e0c4c79640af9dd63c6401c812d0f85027600a81e100063e6a04ac1c3178d017600a81e100063e6c00a81e102ea3cb4029817706ee012c02e813f053501ce09f8a6480c718bc38580c91c0501760318193002a014c0ba817709f2112c22a80110d22028c02e8eeb1de23bdc2f381ef23ce488a02ec039171d011e3e1880f03ad006e8058313062a3caa00ac01b00e2012c0ba80c31b62005200dc0710096030c00d815d0029006e038804b02ea030c023801b052e039c20d870a80371d0c28b92b5007a006a023c5e9009605d409d8471012e113462294d32cea163414b85290a761e3c023867a802b0054b5e801a8007012c0ba8717003a000c8e39675009605d438b814b0039000e0bb817500961c5c0b6801d0d22028c135830d00a613e40018efb200e3c9c02e844b0a2e411c2fc806500e50176038905308de41d2001c17500961c5c00e841b0005001e8d886810cfe41aa001c17500961c5c0bb816d003a1a44135830d00a60ddc06184f90a2e5e0491486eb2bea17e419583250e2a131c29c853b00ba001c0018ff71dd601942ef808f825a020e8e681ee80bb08ec4709219054d001e1468f10800708ec051800300ba0194760828d1f79000e18680731de2177c0f7884b109a211c88c830b02c2001c001812f01063b642de81f3011e3bf4270924f10b6171c34a82b51df1023e76c86a505ca0c1c0d3824301a2036c730408399e6115c0f08efe80e700e409681610fe60c2c3f687c3109a221c2c2819103de3d64108904880a7012c0ba817709f23fcc78e8eef025a01cc0418717003a023c80f805300ca40b40b085df061621340f740538106012c8e38052811f05d402580830e2e106c00e408382ea012c7f9807302ee3bbc78e812d018613e47c4806302c21fdc1858813109a0e4404180530bea1134b138f5504ee07dc0e7408389f20cc480f40739e3a0c3418987171f11014e02580c300a600f4191807300de106c050407382ea5772029c0530646408a029c4a900e2006a028c38d0395005600680150141012e04f80c30096023c04a80af004e014c0bb809d0106) (q (ReplayFast.packedGroup 6 0x34a4480e280373d9c0a38efe801b3cb47cd90731dfe227c806400b8016026409e800d05a63942006c0b3021e449a005cf2d0016019c7289073001a420483981bd209a374408980a32236093c24384890e5a41fc7b3907b1d9616b434982070036040c8eb8248803717647968f9b0632007c3ab827d1022074443286630df5003672881bd209a37440618113091217dc04a8ecb2236467c21584871ece3e6c83d802f0bba09f402b400b8016103c03292f71e5a030c00680470082420418285eb08da1d045fe872b20fe006c7b394731fb1006e0fa8e511d4600ac3f7831302fd00361ac830f2e99002e00d800b001a030c0898f2d1ba239448268489018e44dc765847f04aa449c02590330e820184806972521020c5c75180f300e5006e0618f2d1ca241342448ecb250240cc018801b233e461c7cd848720f609f42f080578326015c0c689452b163a8c07980a501be1f1c3f2815b2535006e79680c725021cac2448ecb0bda13e4134804b0b821d04315900d210214548eb81f509a631247cd801b0bca0b743fa81571dfd012e063907f009642043858bfd03ea05fc72890330062031c39583131fb21fbc09a8f668097564c0634047831a2512020c4ff1e5900560618014807f17b40444039a2da17342a191410f9d00ce01f81e101b10016080803302ee00fc13f818d128a040415d80831dee410c814818502e601047ae8091100a21e400281f5042a3e5c43f85e2800b21e47ae8191205200e40c681010576034c13b8047290e0a3414f82af014a00142f14047a086017c98e8f96808340a401c8101191e086c0208f9701a60d84718804b032609dc12e82af00d60a7c0528f23025a0c4c023409185c637245d181f504860d82041c083203e00fc0f08140810700fc0d1832280b332fc0fa8df900b242f495e4077841e020a02fc03300be08140ff8f3503463cca02fcf5d03ee3e5a02cc0f1127e33b40fc8d5680a71724335404b8186028201bc0c300a5009622c804a80031cac2ff80c3006e017c02c8091015a024c03b80c51e824de42d8802f0002009404b400180021f6c3ee9119110a027a062d2bd009e4aec2e8930325620e8c138815305ae4e14267938f021a05e204fc5b1005e57ac43a85dd048603140688e7080ef027c01b85ff015a024c061809100be0634452824f00ee0b5407e8f41040e3f0c34184b506f228e204fc0370bfe02b404980c30122016402f8a25013e025c03b8f41040e2a8a04fc0c3144a024402c818d0e5608045ba81eb2b2e0e3444087fb10f220ec4d192b2812f3dc407b80f91d5e25ac7384091806e387a02cc0c30116038a012c5dd00b20094af5408f9f4a07847d9405f806e17fc02f814b029100de061818d006e038c254808f013e09ac04b809100a605d40048945030e3f3c7d38d05040a345c7a0408f81c612a401b808f000e030c0048fcf036e3ef419c919f02ea453c4d583370209025e07180c301aa03bc04b808a81ab2a8c06180530086038c2548037024203541358d73000e073413341218496077489181e481ab00dc0718175031a030c0048945030e05dc7e78fd90d061a040ce8fd11fa6172431b85f1252e035429c81b281df038c2548037024202440774121806e030c050806f057503be03f8aa30186063454c80511421038e7e180ad83c23f6201bc0c3031a04ac0778037015a048201bc0ef09f24a0c0bb81751dc6061c7e185eb060a01b43a080e30e5607d410c8f411f4e5c5401b87ef1f8200dc17187ef101a3dda077c45501de3f0a056c0c30952063405640ef818612a40c68129015b114c07785c328fe001c05690e1128a05d40c3412b80122512094c121089a025c7dc80c309520304ba7412189520d7408ec00925050246049845704d6024404b8fc303ea3e9c7dc8fcf1a0a08142fd8f411836172c2378fd082330904049410d80f205ba083c24700f5041653481cd1885040e0a5919e81d3062c4b44017831a0084074801681db093c203810d081103a6028828480db11542f5806d0c5501ee182807b2a1d039e127854281cb0ebc3248b4481b7030c4a240d9a09a04a481940c1a33a0a2a05dc04b25da0522057c0c32b1610ac8c3858b243e024c082803d053902a60c680ac8023278c3a840078186010c0908d932502446c20486b704960bac2c586d105e202a4072817709e65dcc267808b1eb600445728007236607ec1a94007800e0d7a00fc5d90c1e45ec00f409d88ca032a008c01117690056162801481070b2415580d280ab0154041809d0372414202ac05501060bb4820409d80aa020c1768e468107078483c4055a0f207840418055013a375c6d185c305fd027602a80af017603646e280a322361224243919f12de02cc08e809d018103666e2847f04aa0bf205dc0af03c240da057c0af01760b6c81240bb815e01546e280bb01b20954893830320b502ee02a80bb01b302cc83540c19ed23b348418f9d210a3c0409588d127f102ee232848f092214ac02a84251b8a41ac2e19281224e458c160827b04be02ec34b85b70c6102be02a8dc51c76394c2e184050812458c125800b230e02ec8fe405580aa393a051c9e3049e11fc8a0409d849e11fc2754055813a059c2ff80c320a2028c8cf85fd1f3212242438ec9223641d47af8757101e204c88c802f0fba21d402a824301a2) (ReplayFast.packedGroup 6 0x6c073803709ca1d34196832723d208ac00080b880370dbc3af87610212107401480fb00a619ec2e6813111ee00bc4cb80591529003e0ee8175001a00c422e845f03fa006c086817b026e003c896978b0411006e0ee8175001a117403c81fd02c6009cbd3851b0079003e023809700350036018845d00f2117c0fe8047001e19bc1ff8049009e100401b841d078a036c07d800d003d00de09184d70d32020a00fc0fb003e0274073400d878a0dec1ba836d1ade01ec663800d016601dc2cc83330dd60e3408b8aa8803f011c9aa801b806a00f401f80e51d3100361b0897300190056005803500ce0f1400a801b0062036a00dc067078a000c00a845f061e11740bc805103fa077400584f9003608ac20f801f00760764146828f289a0d1c01b92ad0f8100ee22e845f19e201cca15803a805f0a341478028803f117420f845f045607d4023800d005e33c4056944d061a007c02d836f070226d42da85c9011609ca02dc03701ce02c4099823309ad007e7ad848f255a007c6b582392cd61fbc82e90610cfa419201bc19508ce01a2017c45d083e117c02d85d1058e01b40ca817d08ce017a00dc45f061e05e40fe81dd078a117420f801b01a60d8427c845f008e00dc956801f0e9a08f4375807f014e01ac032809107fa161c017815680ff3d6c11a97a704e60e2c0ca838706de02c408b848f1ad608e41018aa8802b019c005807f002903166d5803c80a3000c005803520b1012e127804a803f093c00f4039849e00e200ac0510029030e061896a8183057c00a40bf83a6005205ec24f05f502e60d58014816b030cb9240b3818602e2058c24f035d02b60618d6c814f030c3c640a590320052051c94b00290286ace8014813f3a0c00a409b8186562a04cd5970029025e127920e812b093c24d4091849e0fda046c24f09f9022e061824f29190206a76801480f732cc00a40778186334a035c0c30eb101a612784ea80cb030c8cd403f817e005201ac4b5002900a612784a2802f030c068401181860332006c0c30589000e0f080670296000c0ba800d002e0044092806500f244da00bc1e10296000c08981c31ba2005c092803f00c9005e1278015018607840a58dd100ce0f1400181130386446c01a801701924bdc94080290cde1afc03480390d9a139424084650906483c7ec8e5101963b4404085ef0c3601dc1414069861a1d2c1058bfd03ea2ee201ad24300d61d2a006c01503c2052c0018175001a029c36b400b80ce002c59d400d83c2052c001803505aa0034337801725020192005c0152b320ebc1d5800a80cf0634583818d049e0054034818b1612038410680fd095201ec1a58067032e02fc6cf86430ffe215c23e80f5027d01ee12780fd041a005455880bd12323a8a034c01529ce2c2a030d4e70029017e12792f8807b566400a4033818600f4060402d80f641ca00ac18d0186286c00a81970186017c0168a250696026a016c0c3005a289a00ac0c300be062c016806100d22a3412380f5018600b4034805f00c22a341978a53048e13641e280e9027e041c1498015006612248cf848703c501a602f818b041a03d409f84d901d240ca030c0c300c20ebca178a1280c3030c030802d075e0f14088404d849e062c07a81e900d2000c0ba8065009a0492030c4d900be062c106806101ea101409f903280bf030c1e28a2514521924045805f18e1022e061802d01160eac51287951451022e0618a1905aa289a016c0c30132025c1e2809500be0234512872b071a024412683091086284c5148945046a0e9c004808b005a02a4868827326060ab408c408b81860f1404a805f0132024404f8a13071a28941e48843107620fc41e8945214e1f4c3e895011452052c1d3814d003a022c50c82f30de656a204fc0c3144a52f441f87d302960a52048c0c3012e0234512834d012228444ef809b849a284a04cc0c3012a28aa04bc0c3078a025402f838d144a0f3441f87d3107242944008a15145619a49e295e30f0e091450c89450dd6066c0a64095818602541238a25049a284c033864305260cf41d4838d079a20fc3e9814b050d02560618a29018628941268a132a02230c3eb894f071e02540618a110216286204ac0c3144a540446187d722662852046c0b5011a2002048c0c30692285a046c0c301a202d41e28a250752017c19e85d7018628a2045c0c3144a190c03884a90d1d005e00b80ea8113093c1be86a08107063408d4037806e0312039c127233101b622382de80470634011406b8886028a034c18b04b1019e0c58c4e80c3083484b405f8186286c1d78a2a80af030c05f82d8809b1124063404b82fa02c2023c24f01f90056127818b0eb6091c18e8115006a0cbc4ea807b0012037400a8101223e0232021c14d0186022c020d04f03c241ca018c14b2d9900be034809a8057069495e80248023449c008401f809a172432a8271225a51d4273920e803700047e2401783c205d4001400d83fa1c14bbf800280172bdc16a8b3e8007006c00f80c3001a002c03f80d9090e000c0818339066e1d3ca8780172101006e005811d001a007c061800b0006011c01783050e8241fc036821f03ea00ac7968323175a006a017d08100824132015c1770015007e061808b20b10036061800b001a05dc08f8256801b002c0bb84a900864a0420485cd20fe))) (q (ReplayFast.packedGroup 5 0x1c405483a705e6001400186970dca0afc2e08092802b00040c6800300162c1c0308b0b0316036c01a801b00c61d6c01f8b0d0aa6007c6dd90571d2e00541d382a30042190c12d920504c6534445a91b5158e5b3c04280190d81006e0a5800100060534020830500b9002e00d96a70002000c4a783a906ae0ebc6d5851b15520f3c14c834900162bac59882cf0d1606ec7148025032e048c01187f910064294461949f00fa062c3ad83a500960d3a012cb3f02a616bc41b80c08047533c0c182cb1581002e1d7851b031a0004586834306920d3457e8aeb05ea2aa2003c023000e00fc0054023817e065c01f813f01fd0086179922f252e46c200fc01700ae3a5a00ac0030029006e41d87fb01310056391802120ad004e021800080231a9405b400f800600b2006c0352c8d002e05f8e97015e00cc05d4007800602a2002c0030012106c011803080071cac000c0010016019c01e824d00c20ea44a88abd067a2d02000c00b006a019c1e2800b000601440008005001a05c43a187450c4a0774007844509ea001c0b58163002214e429e80891f86034c01791ec8023187c30c80fb0c4a021c688846501ce0dec1ba8d6f066600bc069400780ce002c001805100020014006800f00f21d0c3a280070c3e186407d81dd002219bc0b7818f026e135407384651a2100462228340801f019c005800300a20004002800d02e21d0c3a280070c321894012800f245205a405e84cb03e24c0c4c28f5b060e059454a400f80ce002c001805100021d0c3a28005000e009400681710c3e186407d86251c86003c04d80a7002e0124008816f046e2374012804900ca00ac7ad8165152a080c4c2808f04c234fa007c003007e3a5a006c74303fa07741e28035001a0acc28b80da801b001c007800d0189003e1e2800702f2187c30c80fb0c4a029c00b80b5239e011403280ab1f86023406980950ce20a440678156801b107c22294d302f2189419b8831196e34bc19a86a32f4e34441bd819508ca0222003c3c5001205d422680db006a0aca002c05100021d0c0018067078a002c0cc8005001205d494182b301b500160288013001606640008745000601540028025000e02bc48380a4800f019c02881fd003a0312002c199008e446c89391631eb61adc0b2864915d1000602881dd0006002c00081130332004c00280eb0126001c3a6924302f20c3c076807501360292003c093054a06642e6800d243e125c052400583320024003800500de48fc8d8400d8a724a2401c850902f10006028800300ce002c00a81dd02ea05c4006803108ba01e422f81fd008e003c05380170186019400880ab02de) (q (ReplayFast.packedGroup 3 0x1b044a78aa6800f000400280990ff6200c41d88c3000e2bdc050894f15a22a8c33c832f2da221ca003cc39000100160c68001000a001c0a580090de61bc406d801d018a2bb2003c001031a001400486f3000e003406d86eb0016066c5764009831a0022006c001031a0014378800980162c32002c18d00162c3400a8005029606340018001160e0184585801d029a2bb41d9800915b60e9441581e100990026000809f05de0cfc16687f90ffa065c41287d1063e1cdc0ac8010800b06340058b07006a000c0c6800b002a01c482b8009000a1ed4585814320c50026038818d007e2c1c55880170019001600180070012) (ReplayFast.packedGroup 2 0x1031a001c583803f006a000c585839b010222fc2ff8607029a0fc454c814b29f9000e001818d000e2c1c002818b048e03d40838012800f0014003800b00c20022005c0010316091c07a814d001d0026000824d0132028c01e8abf0ff6035c15481df1076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36938 : (runProg 6 (evenMask 217) (s36938,get4 s36938 0) p36938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h38 h44 h64 h76 h79 h80 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7709 u92 92),(R u1 Z3 1)⟩,⟨Z999,Z4708,Z999,Z999⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨Z2633,Z6800,Z2633,Z2633⟩⟩,⟨⟨Z160,Z3793,(R (R (R Z7832 u44 44) u64 64) u108 108),Z160⟩,⟨(R Z1171 u24 24),(R Z4894 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2006 103),Z5788,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2846,(R Z6977 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4198 u15 15) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),(R (R Z5261 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2210 u44 44),Z6138,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3028,Z7278,Z3028,Z3028⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4354 u120 120),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3209,(R Z7582 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7740 u64 64),(R u65 Z30 65)⟩,⟨Z1034,(R (R Z4778 u15 15) u79 79),Z1034,Z1034⟩,⟨Z1799,Z5660,Z1799,Z1799⟩,⟨Z2669,(R Z6823 u24 24),Z2669,Z2669⟩⟩,⟨⟨Z190,Z3855,Z190,Z190⟩,⟨Z1195,(R (R Z5203 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u103 Z2026 103),(R Z5863 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2939 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z395,(R (R Z4226 u15 15) u79 79),Z395,Z395⟩,⟨Z1386,(R (R (R Z5294 u15 15) u79 79) u120 120),Z1386,Z1386⟩,⟨(R u45 Z2304 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3047,(R (R Z7370 u44 44) u108 108),Z3047,Z3047⟩⟩,⟨⟨Z904,Z4426,Z904,Z904⟩,⟨(R u93 Z1530 93),Z5433,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),Z6548,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3291,(R Z7626 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,Z7771,(R u65 Z64 65)⟩,⟨Z1091,Z4803,Z1091,Z1091⟩,⟨Z1837,Z5701,Z1837,Z1837⟩,⟨Z2731,(R Z6855 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u38 Z263 38),Z3878,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1249 u120 120),(R (R Z5221 u15 15) u79 79),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u103 Z2063 103),Z5980,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2975,(R (R Z7138 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4245 u15 15) u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1418,(R (R Z5310 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u109 Z2326 109),(R Z6398 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z932,(R Z4498 u120 120),Z932,Z932⟩,⟨(R u93 Z1594 93),Z5502,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,(R Z7657 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,Z7809,(R u1 Z101 1)⟩,⟨Z1135,Z4836,Z1135,Z1135⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨Z2787,(R (R Z6910 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z329,Z3998,Z329,Z329⟩,⟨Z1317,(R (R Z5241 u15 15) u79 79),Z1317,Z1317⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6028 u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2994,(R (R Z7227 u24 24) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z536 u12 12),Z4286,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1476 29),Z5345,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,(R Z6446 u64 64),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7548 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z971,(R Z4576 u120 120),Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3382,(R (R Z7677 u24 24) u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R (R Z7715 u44 44) u92 92) u108 108),(R u1 Z18 1)⟩,⟨Z1009,(R Z4720 u120 120),Z1009,Z1009⟩,⟨(R Z1761 u102 102),Z5640,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,(R Z6807 u92 92),Z2647,Z2647⟩⟩,⟨⟨(R Z166 u12 12),Z3801,(R Z7842 u64 64),(R Z166 u12 12)⟩,⟨Z1178,(R Z4900 u120 120),Z1178,Z1178⟩,⟨(R u103 Z2010 103),Z5846,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2863 u24 24),(R (R (R Z6985 u44 44) u92 92) u108 108),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z382,(R (R Z4203 u15 15) u79 79),Z382,Z382⟩,⟨Z1358,(R (R Z5265 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2230,Z6180,Z2230,Z2230⟩,⟨Z3032,Z7323,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4366,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1501 29),Z5401,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R Z6510 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R (R Z7590 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R (R Z7748 u44 44) u108 108),Z35⟩,⟨(R Z1039 u92 92),(R (R Z4782 u15 15) u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z1810 103),Z5669,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2676 u120 120),(R Z6827 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,(R (R Z5207 u15 15) u79 79),Z1199,Z1199⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨Z2950,(R Z7035 u64 64),Z2950,Z2950⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4231 u15 15) u79 79),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1403,(R (R Z5298 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z6292 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R (R Z7380 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z920,Z4452,Z920,Z920⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨Z2522,Z6564,Z2522,Z2522⟩,⟨Z3297,(R (R Z7637 u24 24) u92 92),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7779 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),Z4810,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1850,Z5710,Z1850,Z1850⟩,⟨(R u38 Z2748 38),Z6859,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z285,Z3882,Z285,Z285⟩,⟨(R Z1253 u120 120),(R (R Z5225 u15 15) u79 79),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 Z2084 45),Z5992,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R (R Z7153 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4249 u15 15) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1426,Z5315,Z1426,Z1426⟩,⟨(R u109 Z2361 109),(R Z6406 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u92 92),(R Z7510 u24 24),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z941,Z4506,Z941,Z941⟩,⟨(R (R Z1628 u24 24) u64 64),Z5521,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R Z7663 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7816 u64 64),(R u65 Z115 65)⟩,⟨Z1140,Z4846,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5746,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2796,(R Z6948 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z336 103),Z4012,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1327,(R (R Z5245 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨Z2998,(R Z7240 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z547 76),(R Z4298 u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),Z5350,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6456 u24 24),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7552,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z982,Z4656,Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5584,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6719 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R Z7683 u24 24),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7719 u92 92),(R u65 Z22 65)⟩,⟨Z1018,(R (R Z4768 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1773,Z5646,Z1773,Z1773⟩,⟨Z2651,Z6812,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z176 76),Z3826,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1183,(R (R Z5193 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u103 Z2016 103),Z5850,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2893,Z6996,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4208 u15 15) u79 79),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1365,(R (R Z5271 u15 15) u79 79),Z1365,Z1365⟩,⟨(R Z2236 u108 108),Z6224,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,(R (R (R Z7336 u24 24) u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4400,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5409,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6528 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3243,Z7606,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R (R Z7752 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4788,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z5689 u120 120),Z1821,Z1821⟩,⟨(R Z2680 u120 120),(R Z6833 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1230,(R (R Z5211 u15 15) u79 79),Z1230,Z1230⟩,⟨(R u38 Z2044 38),(R Z5871 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2961,(R (R Z7107 u24 24) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4235 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),(R (R Z5302 u15 15) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6358 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3061,(R Z7490 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z924,Z4468,Z924,Z924⟩,⟨(R u29 Z1564 29),Z5459,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3306,(R (R Z7641 u24 24) u92 92),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R (R Z7798 u44 44) u108 108),Z87⟩,⟨Z1122,(R Z4822 u120 120),Z1122,Z1122⟩,⟨Z1857,Z5716,Z1857,Z1857⟩,⟨Z2769,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3886,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1286 93),(R (R (R Z5231 u15 15) u79 79) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2986,(R Z7166 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z500 76),Z4254,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1437 u12 12),Z5324,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2385 45),(R (R Z6422 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7517 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z958,Z4534,Z958,Z958⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5529,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,(R (R (R Z7668 u24 24) u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R (R Z7821 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1145,Z4856,Z1145,Z1145⟩,⟨(R u38 Z1937 38),(R Z5770 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u103 Z2829 103),(R Z6959 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1332,(R (R Z5251 u15 15) u79 79),Z1332,Z1332⟩,⟨(R Z2184 u108 108),Z6072,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3005,(R (R Z7258 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4314,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1489 93),Z5363,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3197,(R Z7570 u24 24),Z3197,Z3197⟩⟩,⟨⟨Z986,(R Z4680 u120 120),Z986,Z986⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R Z6747 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3422,(R Z7689 u92 92),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R (R Z7729 u64 64) u92 92),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4772 u15 15) u79 79),Z1025,Z1025⟩,⟨(R Z1791 u39 39),Z5651,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2662,(R Z6819 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z184 76),Z3833,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1190,(R (R Z5197 u15 15) u79 79),Z1190,Z1190⟩,⟨(R u103 Z2022 103),Z5856,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2927 113),Z7011,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z391,(R (R Z4212 u15 15) u79 79),Z391,Z391⟩,⟨Z1380,(R (R Z5275 u15 15) u79 79),Z1380,Z1380⟩,⟨(R Z2240 u108 108),(R Z6248 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3043,(R (R (R Z7346 u44 44) u92 92) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5414 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3259,(R (R Z7613 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7765 u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4797,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5697,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3874,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1238,(R (R Z5217 u15 15) u79 79),Z1238,Z1238⟩,⟨Z2048,Z5968,Z2048,Z2048⟩,⟨Z2969,(R Z7116 u24 24),Z2969,Z2969⟩⟩,⟨⟨Z455,(R (R (R Z4240 u15 15) u79 79) u120 120),Z455,Z455⟩,⟨(R Z1411 u92 92),(R (R Z5306 u15 15) u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z6378,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7495,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z928,Z4490,Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z5490 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3314 u120 120),(R (R (R Z7645 u24 24) u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u1 Z91 1)⟩,⟨Z1128,Z4831,Z1128,Z1128⟩,⟨(R Z1866 u108 108),Z5736,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6880 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z303,(R (R Z3984 u15 15) u79 79),Z303,Z303⟩,⟨(R u93 Z1299 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨Z2990,(R (R Z7208 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4266,Z512,Z512⟩,⟨(R u29 Z1469 29),Z5335,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z6432,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7532 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z967,Z4550,Z967,Z967⟩,⟨(R u80 Z1646 80),Z5541,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z129 65)⟩,⟨Z1160,(R Z4885 u120 120),Z1160,Z1160⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5784 u120 120),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u103 Z2833 103),(R (R Z6971 u24 24) u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z366,(R (R Z4190 u15 15) u79 79),Z366,Z366⟩,⟨Z1350,(R (R Z5255 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨Z3018,(R (R Z7273 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4332,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1493 93),Z5375,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2481 80),(R Z6478 u24 24),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3205,(R Z7576 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z992,Z4692,Z992,Z992⟩,⟨(R u38 Z1730 38),Z5606,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3451,(R (R (R Z7705 u44 44) u92 92) u108 108),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R (R Z7711 u64 64) u92 92),(R u1 Z5 1)⟩,⟨Z1003,(R Z4709 u120 120),Z1003,Z1003⟩,⟨Z1758,(R Z5634 u120 120),Z1758,Z1758⟩,⟨Z2639,Z6801,Z2639,Z2639⟩⟩,⟨⟨(R Z162 u12 12),Z3794,Z7833,(R Z162 u12 12)⟩,⟨(R Z1173 u24 24),Z4896,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2007 103),(R Z5839 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2852,(R Z6978 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4199 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),(R (R Z5262 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2211 u44 44),(R (R Z6144 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3029,(R Z7291 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4356 u120 120),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1498 93),Z5398,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R Z6500 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3211,(R Z7583 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R (R Z7741 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z1036 u92 92),(R (R Z4779 u15 15) u79 79),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1800,Z5662,Z1800,Z1800⟩,⟨Z2670,(R Z6824 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z194,Z3856,Z194,Z194⟩,⟨Z1196,(R (R (R Z5204 u15 15) u79 79) u120 120),Z1196,Z1196⟩,⟨(R u103 Z2027 103),(R Z5864 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4227 u15 15) u79 79),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1400,(R (R Z5295 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6272,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3048,(R (R Z7377 u44 44) u108 108),Z3048,Z3048⟩⟩,⟨⟨Z906,Z4432,Z906,Z906⟩,⟨(R u93 Z1531 93),Z5436,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6552,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3293,(R Z7632 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R Z7776 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1095,Z4806,Z1095,Z1095⟩,⟨Z1845,(R Z5702 u120 120),Z1845,Z1845⟩,⟨Z2734,(R (R Z6856 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3879,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R Z1250 u120 120),(R (R Z5222 u15 15) u79 79),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u103 Z2065 103),(R Z5982 u24 24),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2976,(R (R Z7145 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4246 u15 15) u79 79),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1420,(R (R Z5311 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u109 Z2328 109),(R Z6400 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,(R Z7506 u24 24),Z3083,Z3083⟩⟩,⟨⟨Z933,(R Z4499 u120 120),Z933,Z933⟩,⟨(R Z1604 u79 79),(R Z5504 u120 120),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2551 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R (R (R Z7660 u24 24) u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z7811 u64 64),(R u1 Z102 1)⟩,⟨Z1137,Z4837,Z1137,Z1137⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5743 u120 120),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2789,Z6912,Z2789,Z2789⟩⟩,⟨⟨(R u103 Z330 103),Z4000,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,(R (R Z5242 u15 15) u79 79),Z1321,Z1321⟩,⟨(R (R Z2162 u44 44) u46 46),Z6030,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2995,(R (R (R Z7231 u24 24) u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z541 76),Z4294,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),Z5347,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6448 u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3158,(R (R Z7549 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z979,Z4584,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5579,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3385,(R Z7678 u24 24),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u65 Z19 65)⟩,⟨(R Z1011 u24 24),Z4722,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1762,Z5642,Z1762,Z1762⟩,⟨Z2648,Z6809,Z2648,Z2648⟩⟩,⟨⟨(R Z167 u12 12),Z3820,(R Z7847 u64 64),(R Z167 u12 12)⟩,⟨Z1179,Z4901,Z1179,Z1179⟩,⟨(R u103 Z2011 103),(R Z5847 u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6987 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4204 u15 15) u79 79),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1359 u92 92),(R (R Z5266 u15 15) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2231,(R Z6190 u92 92),Z2231,Z2231⟩,⟨Z3033,Z7324,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4372,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1502 29),Z5403,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R Z6512 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R Z7596 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R Z7749 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z1040 u92 92),(R (R Z4783 u15 15) u79 79),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨(R Z2677 u120 120),(R (R Z6828 u24 24) u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z5208 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u38 Z2041 38),Z5868,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2952,(R Z7067 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z402,(R (R Z4232 u15 15) u79 79),Z402,Z402⟩,⟨Z1404,(R (R (R Z5299 u15 15) u79 79) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6350,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R (R Z7381 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z921,(R Z4454 u120 120),Z921,Z921⟩,⟨(R u29 Z1554 29),Z5449,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z6566 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3300,(R (R Z7638 u24 24) u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R (R Z7780 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),Z4811,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1851,(R Z5713 u120 120),Z1851,Z1851⟩,⟨Z2749,(R Z6862 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R (R Z5228 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5996,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2983,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4250 u15 15) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1428,Z5317,Z1428,Z1428⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6408 u92 92),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7511 u24 24) u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z953,Z4510,Z953,Z953⟩,⟨(R (R Z1629 u16 16) u64 64),Z5522,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7664 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R (R Z7818 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1142,Z4847,Z1142,Z1142⟩,⟨(R u38 Z1930 38),(R Z5748 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2810 u39 39),(R (R Z6952 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4024,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1328,(R (R Z5246 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2180,Z6064,Z2180,Z2180⟩,⟨Z2999,(R (R (R Z7241 u44 44) u92 92) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z548 76),(R Z4299 u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),Z5353,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6460 u24 24),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7556 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z983,(R Z4660 u120 120),Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z6723,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,(R (R Z7684 u24 24) u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z7722 u64 64) u92 92),(R u65 Z23 65)⟩,⟨Z1019,(R (R Z4769 u15 15) u79 79),Z1019,Z1019⟩,⟨Z1774,(R Z5647 u120 120),Z1774,Z1774⟩,⟨Z2652,Z6813,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z178 76),Z3827,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1184,(R (R Z5194 u15 15) u79 79),Z1184,Z1184⟩,⟨(R u103 Z2019 103),Z5851,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2895 49),(R Z7000 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4209 u15 15) u79 79),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1368,(R (R Z5272 u15 15) u79 79),Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z6228,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3038,(R Z7339 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4402,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5411,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,Z7607,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),Z4789,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,Z5691,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6834 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1232,(R (R Z5212 u15 15) u79 79),Z1232,Z1232⟩,⟨(R u38 Z2045 38),Z5954,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2962,(R Z7110 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4236 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1408 u92 92),(R (R (R Z5303 u15 15) u79 79) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6360 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,Z7491,Z3067,Z3067⟩⟩,⟨⟨Z925,Z4470,Z925,Z925⟩,⟨(R u29 Z1566 29),(R Z5460 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),Z6580,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3311 u120 120),(R (R (R Z7642 u24 24) u64 64) u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z7799 u44 44) u108 108),Z88⟩,⟨Z1124,Z4823,Z1124,Z1124⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨Z2778,Z6869,Z2778,Z2778⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z3958 u120 120),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1287 93),(R (R Z5232 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2987,(R Z7172 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z501 76),Z4258,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1438 u12 12),Z5325,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2394 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7521 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z959,(R Z4538 u120 120),Z959,Z959⟩,⟨(R u80 Z1640 80),Z5531,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2574,(R (R (R Z6651 u44 44) u64 64) u108 108),Z2574,Z2574⟩,⟨Z3335,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z126 65)⟩,⟨Z1146,(R Z4864 u120 120),Z1146,Z1146⟩,⟨(R u38 Z1940 38),(R Z5775 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u103 Z2830 103),(R Z6960 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z354,(R Z4036 u120 120),Z354,Z354⟩,⟨Z1341,(R (R Z5252 u15 15) u79 79),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z6074 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3006,(R (R Z7265 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z593 76),Z4318,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),Z5368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,(R Z6470 u24 24),Z2475,Z2475⟩,⟨Z3198,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z988,Z4682,Z988,Z988⟩,⟨(R u38 Z1723 38),Z5601,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2613 113),Z6766,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3424,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R (R Z7731 u64 64) u92 92),(R u65 Z27 65)⟩,⟨Z1027,(R (R Z4773 u15 15) u79 79),Z1027,Z1027⟩,⟨(R u103 Z1796 103),Z5653,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2663,(R Z6820 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R u76 Z185 76),Z3843,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1191,(R (R Z5198 u15 15) u79 79),Z1191,Z1191⟩,⟨(R u103 Z2023 103),(R Z5857 u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2928 113),Z7012,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,(R (R Z4214 u15 15) u79 79),Z392,Z392⟩,⟨Z1381,(R (R Z5276 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z3044,Z7354,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4416,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5415,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2514 113),Z6540,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3260,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R Z7767 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z4798,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5698 u120 120),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6843,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3875,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1239,(R (R (R Z5218 u15 15) u79 79) u120 120),Z1239,Z1239⟩,⟨Z2049,Z5974,Z2049,Z2049⟩,⟨Z2970,(R (R Z7117 u24 24) u64 64),Z2970,Z2970⟩⟩,⟨⟨Z459,(R (R Z4242 u15 15) u79 79),Z459,Z459⟩,⟨Z1414,(R (R (R Z5307 u15 15) u79 79) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6380,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7496,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z929,Z4492,Z929,Z929⟩,⟨(R u93 Z1583 93),(R Z5499 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3315 u120 120),(R Z7646 u24 24),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,Z7803,(R u1 Z92 1)⟩,⟨Z1131,Z4833,Z1131,Z1131⟩,⟨(R Z1868 u108 108),Z5737,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6882 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z306,Z3986,Z306,Z306⟩,⟨Z1304,(R (R Z5236 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨Z2991,Z7210,Z2991,Z2991⟩⟩,⟨⟨Z528,Z4270,Z528,Z528⟩,⟨(R u29 Z1470 29),Z5340,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6436,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7539 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,Z4564,Z968,Z968⟩,⟨(R u80 Z1648 80),Z5567,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,(R Z7673 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z130 65)⟩,⟨Z1161,Z4886,Z1161,Z1161⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5785 u120 120),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2835 u120 120),(R Z6974 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4192 u15 15) u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1351,(R (R Z5256 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨Z3021,(R (R Z7274 u44 44) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4346,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5376,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u108 108),(R Z6484 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3206,(R (R Z7577 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z993,(R Z4694 u120 120),Z993,Z993⟩,⟨Z1736,Z5607,Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R Z6794 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3452,(R Z7706 u92 92),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u1 Z11 1)⟩,⟨Z1004,(R Z4716 u120 120),Z1004,Z1004⟩,⟨(R Z1759 u102 102),Z5636,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2645,(R Z6805 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z164,Z3799,Z7834,Z164⟩,⟨Z1175,(R Z4898 u120 120),Z1175,Z1175⟩,⟨(R u103 Z2008 103),(R Z5843 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2861 u64 64),(R (R Z6981 u24 24) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z380,(R (R Z4200 u15 15) u79 79),Z380,Z380⟩,⟨(R Z1356 u92 92),(R (R Z5263 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2212 u44 44),Z6152,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3030,(R (R Z7313 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4362,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1499 93),(R Z5399 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3232 u64 64),(R (R Z7587 u64 64) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7743,(R u65 Z32 65)⟩,⟨(R Z1037 u92 92),(R (R (R Z4780 u15 15) u79 79) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 Z1808 103),Z5666,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2674,(R Z6825 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1197,(R (R Z5205 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u103 Z2028 103),(R Z5865 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2946,(R Z7026 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4228 u15 15) u79 79),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1401,(R (R Z5296 u15 15) u79 79),Z1401,Z1401⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6284,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3049,(R (R Z7378 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z907,Z4446,Z907,Z907⟩,⟨(R u93 Z1533 93),Z5438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6556,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3294,(R (R Z7635 u24 24) u92 92),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z7777 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1114,Z4808,Z1114,Z1114⟩,⟨Z1847,(R Z5703 u120 120),Z1847,Z1847⟩,⟨(R u38 Z2737 38),Z6857,(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3880,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1251 u120 120),(R (R Z5223 u15 15) u79 79),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5984 u24 24),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2978,(R Z7151 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4247 u15 15) u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1422,(R (R Z5312 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u109 Z2356 109),(R Z6402 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3089,(R Z7507 u24 24),Z3089,Z3089⟩⟩,⟨⟨Z934,Z4502,Z934,Z934⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R Z7661 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,Z7812,(R u1 Z103 1)⟩,⟨Z1138,Z4842,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5744,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2791,(R Z6931 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z332,Z4002,Z332,Z332⟩,⟨Z1322,(R (R (R Z5243 u15 15) u79 79) u120 120),Z1322,Z1322⟩,⟨Z2170,(R Z6056 u24 24),Z2170,Z2170⟩,⟨Z2996,(R (R Z7237 u24 24) u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z542 76),Z4296,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5348 u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6450 u24 24) u92 92),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7550 u44 44) u108 108),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z980,Z4588,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6704,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3388,(R Z7679 u24 24),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u65 Z20 65)⟩,⟨(R Z1014 u24 24),Z4728,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1763 u102 102),(R Z5643 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2649,Z6810,Z2649,Z2649⟩⟩,⟨⟨(R u76 Z172 76),Z3823,(R Z7851 u64 64),(R u76 Z172 76)⟩,⟨Z1180,Z4902,Z1180,Z1180⟩,⟨(R u103 Z2013 103),(R Z5848 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6991 u64 64) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z385,(R (R Z4206 u15 15) u79 79),Z385,Z385⟩,⟨Z1360,(R (R Z5267 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2232,(R Z6192 u92 92),Z2232,Z2232⟩,⟨Z3034,(R (R Z7325 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4378,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5404 u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2507 113),(R Z6516 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R (R Z7598 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R (R Z7750 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z1041 u92 92),Z4785,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨Z2678,(R Z6831 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1228,(R (R Z5209 u15 15) u79 79),Z1228,Z1228⟩,⟨(R u38 Z2042 38),(R Z5869 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2958,(R (R Z7088 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4233 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1405,(R (R Z5300 u15 15) u79 79),Z1405,Z1405⟩,⟨(R u109 Z2316 109),Z6352,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z922,Z4458,Z922,Z922⟩,⟨(R u29 Z1555 29),Z5454,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3302,(R (R Z7639 u24 24) u92 92),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),Z4816,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z5714,Z1854,Z1854⟩,⟨(R u38 Z2750 38),(R (R Z6863 u44 44) u108 108),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3884,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u29 Z1255 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5998,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2984,Z7158,Z2984,Z2984⟩⟩,⟨⟨Z495,(R (R Z4251 u15 15) u79 79),Z495,Z495⟩,⟨Z1431,Z5322,Z1431,Z1431⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7515 u44 44) u92 92) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z954,Z4512,Z954,Z954⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5526,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R (R Z7666 u24 24) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R (R Z7819 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1143,Z4848,Z1143,Z1143⟩,⟨(R u38 Z1931 38),(R Z5749 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u103 Z2827 103),Z6954,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4028,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,(R (R Z5247 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨Z3002,Z7249,Z3002,Z3002⟩⟩,⟨⟨Z554,Z4306,Z554,Z554⟩,⟨(R u93 Z1487 93),Z5358,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2469,(R Z6464 u24 24),Z2469,Z2469⟩,⟨Z3195,(R Z7560 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z984,Z4672,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5593,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6730 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R (R Z7686 u24 24) u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7723 u92 92),(R u65 Z24 65)⟩,⟨Z1021,(R (R Z4770 u15 15) u79 79),Z1021,Z1021⟩,⟨(R Z1788 u39 39),(R Z5648 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2653,(R Z6817 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u76 Z181 76),Z3829,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1186,(R (R Z5195 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u103 Z2020 103),(R Z5853 u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2916,(R (R Z7002 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z389,(R (R Z4210 u15 15) u79 79),Z389,Z389⟩,⟨Z1369,(R (R (R Z5273 u15 15) u79 79) u120 120),Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6230 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R Z7341 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4406 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5412 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3247,(R Z7611 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7758 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z4795 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨Z2705,(R (R Z6838 u64 64) u92 92),Z2705,Z2705⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1233,(R (R Z5215 u15 15) u79 79),Z1233,Z1233⟩,⟨(R u38 Z2046 38),Z5956,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,(R (R (R Z7111 u24 24) u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4238 u15 15) u79 79) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),(R (R Z5304 u15 15) u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7492,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z926,Z4476,Z926,Z926⟩,⟨(R u29 Z1568 29),(R Z5469 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),Z6588,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3312 u120 120),(R Z7643 u24 24),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R (R Z7800 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1125,Z4824,Z1125,Z1125⟩,⟨Z1863,(R Z5734 u120 120),Z1863,Z1863⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6873 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z3982 u15 15) u79 79),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1292 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2988,(R (R Z7181 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z505,Z4260,Z505,Z505⟩,⟨(R Z1439 u12 12),Z5326,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7524 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z960,Z4542,Z960,Z960⟩,⟨Z1641,Z5537,Z1641,Z1641⟩,⟨Z2575,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2575,Z2575⟩,⟨Z3337,(R (R (R Z7670 u24 24) u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z7823 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1147,Z4867,Z1147,Z1147⟩,⟨(R u38 Z1943 38),Z5776,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2831,Z6963,Z2831,Z2831⟩⟩,⟨⟨Z357,Z4042,Z357,Z357⟩,⟨Z1342,(R (R Z5253 u15 15) u79 79),Z1342,Z1342⟩,⟨(R Z2186 u108 108),(R (R Z6076 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3009,Z7269,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4322,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1491 93),(R Z5369 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2476 80),(R Z6472 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3199,(R Z7572 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z989,Z4684,Z989,Z989⟩,⟨Z1727,Z5603,Z1727,Z1727⟩,⟨(R u113 Z2614 113),Z6770,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3427,(R (R Z7696 u64 64) u92 92),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R (R Z7732 u64 64) u92 92),(R u65 Z28 65)⟩,⟨Z1028,(R (R Z4774 u15 15) u79 79),Z1028,Z1028⟩,⟨(R u103 Z1797 103),Z5657,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2664,(R Z6821 u24 24),Z2664,Z2664⟩⟩,⟨⟨Z186,Z3847,Z186,Z186⟩,⟨Z1192,(R (R Z5201 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u103 Z2024 103),(R Z5858 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2933 113),(R Z7015 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4215 u15 15) u79 79),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1382,(R (R Z5292 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6260,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,(R (R Z7355 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4420,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3261,Z7618,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7768 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5699,Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6847 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3876,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1241,(R (R Z5219 u15 15) u79 79),Z1241,Z1241⟩,⟨Z2050,Z5976,Z2050,Z2050⟩,⟨Z2972,(R (R Z7127 u64 64) u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4243 u15 15) u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1415,(R (R (R Z5308 u15 15) u79 79) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z6391,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7500 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨(R u93 Z1590 93),Z5500,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3316 u120 120),(R (R (R Z7653 u24 24) u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,Z7805,(R u1 Z99 1)⟩,⟨Z1133,(R Z4834 u120 120),Z1133,Z1133⟩,⟨(R Z1869 u108 108),Z5738,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2785 u102 102),(R Z6889 u24 24),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3990,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1307,(R (R Z5237 u15 15) u79 79),Z1307,Z1307⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6026 u64 64),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2992,(R Z7216 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z532,Z4274,Z532,Z532⟩,⟨(R u29 Z1472 29),Z5341,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7546 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,Z4568,Z969,Z969⟩,⟨(R u80 Z1652 80),Z5572,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2579 49),(R Z6670 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,(R Z7674 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R (R Z7830 u44 44) u108 108),Z139⟩,⟨Z1167,Z4887,Z1167,Z1167⟩,⟨(R (R u38 Z1950 38) u46 46),Z5786,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2841,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4194 u15 15) u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1352,(R (R Z5257 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2208,Z6096,Z2208,Z2208⟩,⟨Z3023,(R (R Z7275 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5378 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R Z6486 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3207,(R Z7580 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z997,(R Z4696 u120 120),Z997,Z997⟩,⟨Z1752,(R Z5613 u120 120),Z1752,Z1752⟩,⟨Z2626,(R Z6795 u92 92),Z2626,Z2626⟩,⟨Z3454,(R Z7707 u92 92),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R (R (R Z7714 u44 44) u92 92) u108 108),(R u1 Z15 1)⟩,⟨Z1005,(R Z4718 u120 120),Z1005,Z1005⟩,⟨(R Z1760 u102 102),(R Z5639 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2646,(R Z6806 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R Z165 u12 12),Z3800,(R Z7841 u64 64),(R Z165 u12 12)⟩,⟨Z1177,(R Z4899 u120 120),Z1177,Z1177⟩,⟨(R u103 Z2009 103),Z5844,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6982 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4202 u15 15) u79 79),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1357 u92 92),(R (R (R Z5264 u15 15) u79 79) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2229,(R Z6166 u64 64),Z2229,Z2229⟩,⟨Z3031,(R Z7320 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4364,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1500,Z5400,Z1500,Z1500⟩,⟨(R u49 Z2502 49),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3233 u64 64),Z7589,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7747 u64 64),(R u65 Z34 65)⟩,⟨Z1038,(R (R Z4781 u15 15) u79 79),Z1038,Z1038⟩,⟨(R u103 Z1809 103),(R Z5668 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2675 u120 120),(R Z6826 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,(R (R Z5206 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u103 Z2029 103),Z5866,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2949,(R Z7030 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z398,(R (R Z4230 u15 15) u79 79),Z398,Z398⟩,⟨Z1402,(R (R Z5297 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6288,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3050,(R (R Z7379 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z908,Z4448,Z908,Z908⟩,⟨(R u93 Z1535 93),(R Z5439 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z6560,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3296,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R (R Z7778 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),(R Z4809 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,(R Z5704 u120 120),Z1848,Z1848⟩,⟨(R u38 Z2746 38),Z6858,(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R Z1252 u120 120),(R (R Z5224 u15 15) u79 79),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2083,(R Z5986 u92 92),Z2083,Z2083⟩,⟨Z2979,(R (R Z7152 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4248 u15 15) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,Z5314,Z1424,Z1424⟩,⟨(R u109 Z2358 109),(R Z6404 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u108 108),(R Z7509 u24 24),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z936,Z4504,Z936,Z936⟩,⟨(R (R Z1627 u16 16) u24 24),Z5518,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2553 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3321,(R Z7662 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7815,(R u1 Z104 1)⟩,⟨Z1139,(R Z4845 u120 120),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5745,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2794,(R Z6947 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R u103 Z333 103),Z4006,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1323,(R (R Z5244 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2171,(R Z6060 u92 92),Z2171,Z2171⟩,⟨Z2997,(R Z7238 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z546 76),(R Z4297 u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),Z5349,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6452 u24 24) u92 92),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R Z3180 u64 64),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z981,Z4652,Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5582 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6712 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3393,(R (R Z7681 u24 24) u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7718 u92 92),(R u65 Z21 65)⟩,⟨Z1016,Z4732,Z1016,Z1016⟩,⟨Z1765,Z5644,Z1765,Z1765⟩,⟨Z2650,(R (R Z6811 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨(R u76 Z175 76),Z3825,(R Z7852 u64 64),(R u76 Z175 76)⟩,⟨Z1181,Z4903,Z1181,Z1181⟩,⟨(R u103 Z2015 103),(R Z5849 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6994 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4207 u15 15) u79 79),Z386,Z386⟩,⟨Z1362,(R (R Z5270 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2235,(R (R Z6208 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3035,(R (R Z7332 u24 24) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4396,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u29 Z1504 29),(R Z5408 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z6524 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3242,(R (R Z7605 u44 44) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R (R Z7751 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1042,Z4787,Z1042,Z1042⟩,⟨Z1819,Z5688,Z1819,Z1819⟩,⟨(R Z2679 u120 120),(R (R (R Z6832 u44 44) u92 92) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,(R (R Z5210 u15 15) u79 79),Z1229,Z1229⟩,⟨(R u38 Z2043 38),(R Z5870 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2959,(R Z7095 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4234 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1406,(R (R Z5301 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R Z6356 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,(R Z7489 u24 24),Z3056,Z3056⟩⟩,⟨⟨Z923,Z4462,Z923,Z923⟩,⟨(R u29 Z1557 29),Z5457,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3303,(R (R Z7640 u24 24) u92 92),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R (R Z7797 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z4819,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1856,Z5715,Z1856,Z1856⟩,⟨(R u38 Z2754 38),(R (R Z6864 u44 44) u108 108),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1281 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R Z6002 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2985,(R Z7162 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4252 u15 15) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1436 u12 12),(R Z5323 u120 120),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7516 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z957,Z4516,Z957,Z957⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5527,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,(R (R (R Z7667 u24 24) u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R (R Z7820 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1144,Z4852,Z1144,Z1144⟩,⟨(R u38 Z1936 38),Z5751,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2828,(R Z6958 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z347 u79 79),Z4030,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1330,(R (R Z5248 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z6070,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3003,(R (R Z7250 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R Z564 u79 79),Z4308,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),(R Z5359 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2470 80),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3196,(R (R Z7567 u24 24) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z985,Z4676,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5594 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6736 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R (R Z7687 u24 24) u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R (R Z7726 u64 64) u92 92),(R u65 Z25 65)⟩,⟨Z1022,(R (R Z4771 u15 15) u79 79),Z1022,Z1022⟩,⟨Z1789,(R Z5649 u120 120),Z1789,Z1789⟩,⟨Z2654,(R (R Z6818 u24 24) u92 92),Z2654,Z2654⟩⟩,⟨⟨(R u76 Z182 76),Z3830,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1187,(R (R Z5196 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u103 Z2021 103),Z5854,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2921 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4211 u15 15) u79 79),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1370,(R (R Z5274 u15 15) u79 79),Z1370,Z1370⟩,⟨(R Z2239 u108 108),Z6244,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3042,(R (R Z7342 u24 24) u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4408 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5413 u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3258,(R (R Z7612 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7762 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4796,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R Z5694 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3873,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1235,(R (R Z5216 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2047,Z5958,Z2047,Z2047⟩,⟨Z2968,(R Z7112 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4239 u15 15) u79 79) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1410 u92 92),(R (R Z5305 u15 15) u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),(R (R Z7494 u44 44) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z927,Z4488,Z927,Z927⟩,⟨(R u93 Z1580 93),Z5489,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3313,(R Z7644 u24 24),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R (R Z7801 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1127,Z4827,Z1127,Z1127⟩,⟨(R Z1865 u108 108),Z5735,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2782 u120 120),(R Z6877 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,(R (R Z3983 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1293 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6012,Z2133,Z2133⟩,⟨Z2989,(R Z7204 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R Z510 u78 78),Z4262,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),Z5330,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6428,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7530 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z962,Z4546,Z962,Z962⟩,⟨(R u80 Z1642 80),(R Z5538 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2576 49),Z6656,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7824 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1148,Z4884,Z1148,Z1148⟩,⟨(R (R u38 Z1945 38) u46 46),Z5777,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u103 Z2832 103),(R Z6970 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,Z4044,Z360,Z360⟩,⟨Z1343,(R (R (R Z5254 u15 15) u79 79) u120 120),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6080,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3011,(R (R Z7272 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4326,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1492 93),Z5370,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2477 80),(R Z6476 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3201,(R Z7575 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z991,Z4686,Z991,Z991⟩,⟨(R u38 Z1729 38),(R Z5604 u120 120),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2615 113),(R Z6778 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3428,(R (R (R Z7698 u44 44) u92 92) u108 108),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R (R Z7734 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z4777 u15 15) u79 79),Z1031,Z1031⟩,⟨(R u103 Z1798 103),Z5658,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2668,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z187 76),Z3854,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1193,(R (R Z5202 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u103 Z2025 103),(R Z5859 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2934 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4216 u15 15) u79 79),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1383,(R (R Z5293 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R (R Z6266 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3046,(R (R Z7363 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨Z894,Z4422,Z894,Z894⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R Z7622 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R (R Z7769 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z4802,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3877,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1244,(R (R Z5220 u15 15) u79 79),Z1244,Z1244⟩,⟨(R u103 Z2061 103),Z5978,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2973,(R (R Z7130 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4244 u15 15) u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1417,(R (R (R Z5309 u15 15) u79 79) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3079,(R (R Z7501 u24 24) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z931,Z4496,Z931,Z931⟩,⟨(R u93 Z1592 93),Z5501,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R Z7654 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R Z7807 u64 64),(R u1 Z100 1)⟩,⟨Z1134,Z4835,Z1134,Z1134⟩,⟨(R Z1870 u108 108),Z5740,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6906 u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R Z323 u39 39),Z3992,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1310,(R (R Z5240 u15 15) u79 79),Z1310,Z1310⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6027 u64 64),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2993,(R (R Z7220 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4276,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1474 29),Z5342,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6444,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7547 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z970,(R Z4574 u120 120),Z970,Z970⟩,⟨(R Z1654 u92 92),(R Z5577 u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2587 49),(R Z6672 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3359,(R Z7676 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R (R Z7831 u44 44) u64 64) u108 108),Z141⟩,⟨(R Z1170 u24 24),Z4888,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2004 103),Z5787,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2843,(R Z6976 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4196 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1353,(R (R Z5258 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2209,(R Z6098 u64 64),Z2209,Z2209⟩,⟨Z3026,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4352,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),Z5380,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R Z6488 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3208,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z998,Z4706,Z998,Z998⟩,⟨Z1753,Z5614,Z1753,Z1753⟩,⟨Z2628,(R (R Z6799 u44 44) u108 108),Z2628,Z2628⟩,⟨Z3455,(R Z7708 u92 92),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36938 ok36938)
