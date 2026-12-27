import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s40012 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2089087) (lf 1071986464089030764) (lf 155653)) (node (lf 990895282651873428) (lf 1008905283517022260) (lf 9076689888258703278118) (lf 990895282651873428)) (node (lf 31339772813337) (lf 6715398554930970476572) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 138551887888456) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13624270987) (lf 3391797) (lf 882796790993436680) (lf 13624270987)) (node (lf 3288653861) (lf 6715299469142098378768) (lf 3288653861) (lf 3288653861)) (node (lf 8523341879) (lf 7822239229252087496734) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 747682759690207244) (lf 6510338079) (lf 6510338079))) (node (node (lf 3288473613) (lf 3309933) (lf 8560081960708442816524) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 9371765723749927010320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 882790749182656534) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546408279848181766) (lf 954846689523949592) (lf 8781478923887937257494) (lf 84023517546408279848181766)) (node (lf 31339638579237) (lf 8264925054926368129048) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407022094) (lf 117659824472116) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16309182643) (lf 1062946279485440048) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335443) (lf 3260675) (lf 1044912086343319560) (lf 1335443)) (node (lf 6509813789) (lf 117653516083264) (lf 7674737344151785357360) (lf 6509813789)) (node (lf 516147) (lf 7379517370382741323804) (lf 516147) (lf 516147)) (node (lf 1549291054145634328) (lf 123159530176596) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 95117487743109) (lf 3522881) (lf 1107982273275625480) (lf 95117487743109)) (node (lf 3825606665) (lf 7526974222785304559632) (lf 3825606665) (lf 3825606665)) (node (lf 680003) (lf 8265060166213724373022) (lf 680003) (lf 680003)) (node (lf 794705) (lf 1098963530625744908) (lf 794705) (lf 794705))) (node (node (lf 114361021636748) (lf 3375485) (lf 7674584203072756809742) (lf 114361021636748)) (node (lf 91277957943850287122137102) (lf 9371864802941729341456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127557309112518) (lf 9297978763947629002798) (lf 127557309112518) (lf 127557309112518)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145159) (lf 900809546141335580) (lf 7674638258362913259556) (lf 118209782145159)) (node (lf 103916265447589) (lf 7822239225953552613400) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 109963377180726) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549813) (lf 1062950677531951160) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 747678904554258440) (lf 11074183301)) (node (lf 6510092305) (lf 13691543628) (lf 8781532985775163473976) (lf 6510092305)) (node (lf 1466539) (lf 8265042150715703230492) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 85222083428360) (lf 1826971) (lf 1826971))) (node (node (lf 25840603766799) (lf 3457357) (lf 936857579513495560) (lf 25840603766799)) (node (lf 15771984011) (lf 9371657637358869921808) (lf 15771984011) (lf 15771984011)) (node (lf 117111478853765) (lf 7527055302971760164908) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 734172510832263184) (lf 7674521155976508391444) (lf 46732801187861)) (node (lf 8781505959783715651726) (lf 702645109048705048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 7896161322331974303790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 1130538757407031332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3825410071) (lf 900806791725080606) (lf 8560181053094384680996) (lf 3825410071)) (node (lf 31339772698647) (lf 8265042148516679974936) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 954873077803057216) (lf 7852433477) (lf 7852433477)) (node (lf 17114783927) (lf 1071964473856475204) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 1044917583901540360) (lf 11208417415)) (node (lf 125905692565637) (lf 15033172003) (lf 8707800059272789360708) (lf 125905692565637)) (node (lf 8389107757) (lf 774706001621647390) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 138001997414408) (lf 6241755165) (lf 6241755165))) (node (node (lf 783713206245908614) (lf 3490139) (lf 1108015258624950280) (lf 783713206245908614)) (node (lf 90673421238059478307602444) (lf 9297942718657935556624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575462789314) (lf 918828887084367916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 882790749048438804) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 9664225296) (lf 7305649325995941199894) (lf 117108525670533)) (node (lf 97318457409680) (lf 6420241640352802766872) (lf 97318457409680) (lf 97318457409680)) (node (lf 121509793800333) (lf 9371765743541136310324) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1130533259983028262) (lf 1957999) (lf 1957999))) (node (node (lf 12349284500) (lf 954857684640227372) (lf 8781442903887011250214) (lf 12349284500)) (node (lf 135802102669463) (lf 139648178307096) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 1144030862041055296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1908921) (lf 1130538759688732742) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 1108015261108060268) (lf 1106053)) (node (lf 2080563215) (lf 1144013269854871604) (lf 9076843010646034153510) (lf 2080563215)) (node (lf 4362543157) (lf 7822203199355556839452) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 9298113888429124780108) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 24740957921293) (lf 3408183) (lf 1062940778772611080) (lf 24740957921293)) (node (lf 3825606695) (lf 7822104113566684741648) (lf 3825606695) (lf 3825606695)) (node (lf 12819292335) (lf 9371765731446508404766) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1130504670935449612) (lf 1040479) (lf 1040479))) (node (node (lf 5435957257) (lf 3195253) (lf 7305793435686459179020) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 1008885487811166224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 9371909854331165917228) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1044920335768289302) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301511) (lf 10939990040) (lf 9076861016248450646038) (lf 87421443301511)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 139650057355316) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300533) (lf 1098975076504469552) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 872488965) (lf 3326211) (lf 1107962482066030600) (lf 872488965)) (node (lf 4362330129) (lf 548928) (lf 8560226095687728234544) (lf 4362330129)) (node (lf 417819) (lf 100066027552796) (lf 417819) (lf 417819)) (node (lf 761931) (lf 123159664394326) (lf 761931) (lf 761931))) (node (node (lf 112711552868493) (lf 3227973) (lf 1044936275599491080) (lf 112711552868493)) (node (lf 10920940896786848202788) (lf 9297861653864642740240) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1728707) (lf 7896161313535881281566) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 698139315632504846) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 3473789) (lf 8560036925811680657422) (lf 12013707411)) (node (lf 97318524477583) (lf 9371900831738748370960) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 954858784151830574) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 1130511269615927332) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026202252887867526) (lf 963859940924637212) (lf 9076590807967389319204) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 9297978751853001097240) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 112162400469046) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1098979474550980664) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1105927) (lf 3326231) (lf 936830091722391560) (lf 1105927)) (node (lf 417827) (lf 963886874261880867) (lf 9002902921859335503928) (lf 417827)) (node (lf 2056363) (lf 112160655638556) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 90170355646472) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 3408207) (lf 1098987168514752520) (lf 81604190059559036492267526)) (node (lf 26941055131661) (lf 774698305040252944) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172896167502018) (lf 95669054717996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 810727102260609040) (lf 6494001592850987663380) (lf 86321931657363)) (node (lf 3288719405) (lf 85772107743256) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 9371900848231422787630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 828753601303609382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893641) (lf 963857187447791646) (lf 8781587017975575740452) (lf 1677893641)) (node (lf 65424633159703) (lf 112160387203096) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1135017065582231616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805995245751) (lf 1130538759554515012) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4899020805) (lf 3457321) (lf 792723697592205320) (lf 4899020805)) (node (lf 1026919682161262724) (lf 1144037461594194016) (lf 8707800060372300988486) (lf 1026919682161262724)) (node (lf 16980091061) (lf 9371720695450234617886) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 138004279394312) (lf 16980386013) (lf 16980386013))) (node (node (lf 1140973581) (lf 3162467) (lf 8707502790911056789516) (lf 1140973581)) (node (lf 95119232770189) (lf 7379508356586416799760) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 11543248940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1044920335634071572) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 734173610880778264) (lf 6789149499130388987926) (lf 7822230220957885309074)) (node (lf 11879694480) (lf 7527046284777389129752) (lf 11879694480) (lf 11879694480)) (node (lf 8707800064226900869260) (lf 1008905279020466228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 1130537658029604902) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1286299) (lf 11543273516) (lf 7305739406784581795878) (lf 1286299)) (node (lf 105015642742935) (lf 7379409283991684235292) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667591) (lf 15033172032) (lf 7986667591) (lf 7986667591)) (node (lf 2072827) (lf 1130533262801600592) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597573) (lf 17114833121) (lf 1108016360619688046) (lf 1597573)) (node (lf 855771350710796430) (lf 12215148598) (lf 7674674293757002055728) (lf 855771350710796430)) (node (lf 101717107974297) (lf 9371729701549977747484) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272585) (lf 9371909871923351961676) (lf 6510272585) (lf 6510272585))) (node (node (lf 81000834017453136398098436) (lf 3391803) (lf 828759092217905160) (lf 81000834017453136398098436)) (node (lf 7046897703) (lf 9371630615761105649680) (lf 7046897703) (lf 7046897703)) (node (lf 17114325167) (lf 963857187447767070) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1130512367516958732) (lf 17114603743) (lf 17114603743))) (node (node (lf 114908697059469) (lf 3211639) (lf 9002902897670079692812) (lf 114908697059469)) (node (lf 61026184060943) (lf 7527172381168909221904) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 138550008840236) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1071941933532561430) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879239) (lf 1143997876692082712) (lf 7305658340891777351716) (lf 118207768879239)) (node (lf 93091568025198314593337380) (lf 7896017195049270280216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223377) (lf 954863182198341686) (lf 6510223377) (lf 6510223377)) (node (lf 13724904574675183108148) (lf 882806692436803640) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 828740400519954440) (lf 1409392645)) (node (lf 4362313753) (lf 918844288233209928) (lf 9003056039848619868208) (lf 4362313753)) (node (lf 1548467) (lf 918820090991345692) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 138553498501216) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3162439) (lf 1107986671322202120) (lf 112711552966797)) (node (lf 7181017131) (lf 6641539514444890226704) (lf 7181017131) (lf 7181017131)) (node (lf 97926090784102505085681668) (lf 117658348077086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 792718756098211854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161436819) (lf 3383707) (lf 8560081961807954444302) (lf 14161436819)) (node (lf 131403519221903) (lf 9371954874934276915216) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 1135002771931004974) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130517866685792292) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 10469531676) (lf 8707691955289546227748) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 954846689523925016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9371900852629469298742) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 891820488761327684) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 1107966880112607240) (lf 4764803079)) (node (lf 1466531) (lf 14227767363) (lf 9076843020541638803512) (lf 1466531)) (node (lf 4362575925) (lf 117658213859356) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 96767425511432) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387271) (lf 3178841) (lf 1071971067906097160) (lf 96216999387271)) (node (lf 59926672416805) (lf 94567664025616) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 8264952087519248678956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 698140415546802196) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 900799095143686160) (lf 6789194534027151147028) (lf 117108525670547)) (node (lf 3288719377) (lf 6641539518842936737816) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 123156980039726) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1130511269750145062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 466969) (lf 10603749406) (lf 9003056033251550101540) (lf 466969)) (node (lf 93696104703966975552176150) (lf 116558433779736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 1008918473160097856) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896681) (lf 1130531063107223622) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4899151881) (lf 3440941) (lf 936838887815544840) (lf 4899151881)) (node (lf 88859811120685952352403462) (lf 17046986878) (lf 9076861042636729712710) (lf 88859811120685952352403462)) (node (lf 1135011022027194524) (lf 810734798640676894) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832803997) (lf 138004682096648) (lf 14832803997) (lf 14832803997))) (node (node (lf 26939175854089) (lf 3178857) (lf 7674584201973245181964) (lf 26939175854089)) (node (lf 130304007577765) (lf 98965710602256) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 7822320301741961707564) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1098963531162615828) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 783715955561054232) (lf 6789194535126662774806) (lf 1237015)) (node (lf 12282405043) (lf 9297933715856727310360) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 7822320306140008218676) (lf 7449747527) (lf 7449747527)) (node (lf 139654017630382) (lf 882802294390292528) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1286173) (lf 918829986596020270) (lf 8781478932684030279718) (lf 1286173)) (node (lf 9076653869361651925158) (lf 86871887822876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 17046683712) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 1062977065811017832) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 747674506507681800) (lf 1597575)) (node (lf 8191210140077751713934) (lf 109955995164736) (lf 9076626843361478115376) (lf 8191210140077751713934)) (node (lf 101717040857240) (lf 7896017197248293535772) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510256153) (lf 138552156323916) (lf 6510256153) (lf 6510256153))) (node (node (lf 95118293049483) (lf 3350935) (lf 1044931877552914440) (lf 95118293049483)) (node (lf 7046832165) (lf 6641530507245635469328) (lf 7046832165) (lf 7046832165)) (node (lf 11806208975238779568176) (lf 1144001175226941470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587295) (lf 1130531059214909452) (lf 17114587295) (lf 17114587295))) (node (node (lf 114358941237388) (lf 3342711) (lf 9076861010750892507148) (lf 114358941237388)) (node (lf 91276186993368266130636814) (lf 7822338300747308433424) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044949476249747652) (lf 7822239238048180518958) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 1130494776941264932) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 9002758795676143108132) (lf 118209782145171)) (node (lf 101716973740181) (lf 9371756720948718764056) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1135007169977516086) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 936849887965347896) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 1062927584632881160) (lf 4630814725)) (node (lf 6510092317) (lf 954875276826345507) (lf 9076870037741356564528) (lf 6510092317)) (node (lf 1564851) (lf 10469507100) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 85221546491912) (lf 1810587) (lf 1810587))) (node (node (lf 7527046286980976582794) (lf 3293511) (lf 1062957271447273480) (lf 7527046286980976582794)) (node (lf 11611234443) (lf 7822131135164449013776) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 138549069316126) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1130511268139532302) (lf 1876163) (lf 1876163))) (node (node (lf 46731190509587) (lf 3506559) (lf 7674674275065304383502) (lf 46731190509587)) (node (lf 131404458745999) (lf 5829873772398985314328) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 7822338317239982850094) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1071946881670430756) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410071) (lf 810734798842003486) (lf 7674728330355460833316) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 1134990677303099416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 1044942876092203076) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 828744798566531080) (lf 4765048839)) (node (lf 55528894341157) (lf 14362001475) (lf 8707755023276515573828) (lf 55528894341157)) (node (lf 4094074925) (lf 138548935098396) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 107756703145992) (lf 6241820749) (lf 6241820749))) (node (node (lf 6420178585566483398790) (lf 3342681) (lf 1071984262045827080) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 783705504295010320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023060679) (lf 7896026213243641315372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 792718756500865044) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 954842291477438480) (lf 9076861015148939018260) (lf 99516071190661)) (node (lf 35737416605713) (lf 8264852997332330070040) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 9372080992216517935150) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1130517866820010022) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268885140) (lf 900814488306475052) (lf 7231916401692590342182) (lf 10268885140)) (node (lf 105015777091751) (lf 9371909843336049639448) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 963886874261880896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577798329) (lf 1130534361642156102) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9597722763) (lf 3457327) (lf 1098968476816801800) (lf 9597722763)) (node (lf 1035927981531652258) (lf 5829855753602429288464) (lf 9076870070726705397868) (lf 1035927981531652258)) (node (lf 4362592287) (lf 9297969747952281223198) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 138005219033096) (lf 1826911) (lf 1826911))) (node (node (lf 44533509398543) (lf 3309929) (lf 9076545758776975998988) (lf 44533509398543)) (node (lf 103915460010125) (lf 7379517363785671557136) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028807) (lf 7896125292435443646508) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 792718756635082774) (lf 1892455) (lf 1892455))) (node (node (lf 30238650327047) (lf 900803493190197272) (lf 9076590800270807924758) (lf 30238650327047)) (node (lf 16308953267) (lf 783709902341521432) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 112162266251316) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 936845489918836784) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 819754099167117364) (lf 8560172046994641551398) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 7896161336625625464904) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852565098911132447113276) (lf 1099005862830047336) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 286725) (lf 14093884496544902529086) (lf 1130534364192292972) (lf 286725)) (node (lf 990895282651873420) (lf 12080930868) (lf 8560226090190170095654) (lf 990895282651873420)) (node (lf 4362543159) (lf 783712101364776988) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951382) (lf 139651399532616) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 891803990382395400) (lf 7453250302387237781643)) (node (lf 3825524773) (lf 684626312492679184) (lf 3825524773) (lf 3825524773)) (node (lf 4228243487) (lf 8264961087021922041886) (lf 4228243487) (lf 4228243487)) (node (lf 778327) (lf 1130494775330652172) (lf 778327) (lf 778327))) (node (node (lf 5435957261) (lf 3342701) (lf 9076590794773249785868) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 900799095143661584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1130511268676403222) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301523) (lf 963859940656201752) (lf 9076626829067826954262) (lf 87421443301523)) (node (lf 64325255864371) (lf 95667712540696) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879004368910) (lf 123157382692916) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9224480056519836713138) (lf 1130533260654116912) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1062926485121237000) (lf 1597587)) (node (lf 2080579601) (lf 123156241842240) (lf 8560181059691454447664) (lf 2080579601)) (node (lf 516139) (lf 7527091322972686172188) (lf 516139) (lf 516139)) (node (lf 1549285556453179416) (lf 138552693194836) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 112709673787525) (lf 3547567) (lf 882806686598234120) (lf 112709673787525)) (node (lf 7046897713) (lf 7822122127965194256400) (lf 7046897713) (lf 7046897713)) (node (lf 1614019) (lf 112160789856286) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 1130537656284774412) (lf 15101321425) (lf 15101321425))) (node (node (lf 1204243) (lf 3391869) (lf 8560027918612425900046) (lf 1204243)) (node (lf 97318524510375) (lf 8265096187314162008080) (lf 97318524510375) (lf 97318524510375)) (node (lf 127557309112516) (lf 9371765740242601426990) (lf 127557309112516) (lf 127557309112516)) (node (lf 9076870068535266164902) (lf 1130504672546062372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6715326495144419672198) (lf 918820090991370268) (lf 8560081973902582349860) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 7896026202248525037592) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912656949392) (lf 7822338321638029361206) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443547861) (lf 1130533261190987832) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 792714901499052040) (lf 13221666949)) (node (lf 303139) (lf 13690830915) (lf 9002893914660080746552) (lf 303139)) (node (lf 1466523) (lf 109961632350236) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 137998641561608) (lf 1728715) (lf 1728715))) (node (node (lf 2080514063) (lf 3490125) (lf 1044943972181000200) (lf 2080514063)) (node (lf 8633859947400709554314) (lf 6420241635954756255760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 7822203208151649861676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1062934733740933134) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840616371656237074) (lf 734173610343907344) (lf 6493992585651732906004) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 7379400274593406222360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 8265096203806836424750) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 792724797103849499) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677893641) (lf 918821190502998046) (lf 9076689887159191650340) (lf 1677893641)) (node (lf 65424767508519) (lf 109961363914776) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704818709) (lf 963880277192015936) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 1130534361507938372) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 1062931982679457800) (lf 13355901063)) (node (lf 810742502000967812) (lf 15033720928) (lf 8707908145663846449220) (lf 810742502000967812)) (node (lf 8389107741) (lf 7527046288075924013086) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 114359611817992) (lf 8389369885) (lf 8389369885))) (node (node (lf 783713206178758790) (lf 3539291) (lf 1108019656671526920) (lf 783713206178758790)) (node (lf 97318390292645) (lf 9371729694952907980816) (lf 97318390292645) (lf 97318390292645)) (node (lf 963880284776317062) (lf 954857684640202796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 891797948303196180) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 13087408144) (lf 7674584207470803320854) (lf 117110136348821)) (node (lf 11879694508) (lf 6641602569237720039448) (lf 11879694508) (lf 11879694508)) (node (lf 130305886822541) (lf 918833285130879028) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1071947981182058534) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 963864884028997667) (lf 9002803832771928522790) (lf 1269787)) (node (lf 100617327796375) (lf 9372080980121890029592) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1008923970718318656) (lf 1761367) (lf 1761367)) (node (lf 135256306679992) (lf 1044949473161969744) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1138821) (lf 17114783983) (lf 1130538762238869612) (lf 1138821)) (node (lf 34636696838159) (lf 100066497396790) (lf 9076861025044543668262) (lf 34636696838159)) (node (lf 35737953542169) (lf 7895990175650529263644) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272597) (lf 9371900864724097204300) (lf 6510272597) (lf 6510272597))) (node (node (lf 42334217707533) (lf 3424567) (lf 1071947978161569800) (lf 42334217707533)) (node (lf 3288653833) (lf 8264825971336519286800) (lf 3288653833) (lf 3288653833)) (node (lf 12819292319) (lf 900806791725056030) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 882790748511567884) (lf 778271) (lf 778271))) (node (node (lf 44533509398537) (lf 3277173) (lf 9076680866765797359628) (lf 44533509398537)) (node (lf 1433647) (lf 9664200720) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 123156845821996) (lf 7047094345) (lf 7047094345)) (node (lf 7986798631) (lf 1130531059885998102) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985504407) (lf 10201096216) (lf 6494001601647080685604) (lf 100615985504407)) (node (lf 64325255864341) (lf 810731500105793560) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 9372080995515052818484) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 1130537658700693552) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 738668406630367240) (lf 1409359877)) (node (lf 6509813777) (lf 1597504) (lf 8707800048277673082928) (lf 6509813777)) (node (lf 352283) (lf 9297978754052024352796) (lf 352283) (lf 352283)) (node (lf 761883) (lf 138552827412566) (lf 761883) (lf 761883))) (node (node (lf 95118293049477) (lf 3260741) (lf 1062950674377408520) (lf 95118293049477)) (node (lf 1400875) (lf 9371648630159615164432) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 116558836432926) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 738675560569667598) (lf 942181) (lf 942181))) (node (node (lf 14161191059) (lf 3506557) (lf 6789194530728616263694) (lf 14161191059)) (node (lf 131403519221927) (lf 117657408552976) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 963865983540789294) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 891802896575283236) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900678) (lf 963856087936163868) (lf 7231952429390097743908) (lf 7896026205551489900678)) (node (lf 103915996881045) (lf 9371765728147973521432) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 7896161326730020814902) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 1130537659237564472) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 1044916484389896200) (lf 1006706695)) (node (lf 1351843) (lf 963886881576763476) (lf 9076689898154307928120) (lf 1351843)) (node (lf 2056347) (lf 9371864809538799108124) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 137999715434504) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365067) (lf 3457359) (lf 1107994367903711240) (lf 87420906365067)) (node (lf 59926672416811) (lf 7527046280379342618640) (lf 59926672416811) (lf 59926672416811)) (node (lf 7822338331541218279556) (lf 810742495222071340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1098963530759962638) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190675) (lf 89619861864464) (lf 6789149498030877360148) (lf 99516071190675)) (node (lf 35737416622125) (lf 9297861658262689251352) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 117659421818926) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1130504672680280102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410069) (lf 963877533244899358) (lf 9002947946860493013028) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 9298077831044803428376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 1144024264971190336) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323415) (lf 936857584546742342) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1677860873) (lf 3244331) (lf 828752495148040200) (lf 1677860873)) (node (lf 8412526040113556504708) (lf 16912769148) (lf 9076734941847163109446) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 783713200876404766) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 129752774836232) (lf 15101304989) (lf 15101304989))) (node (node (lf 26939175854093) (lf 3195235) (lf 8781289767206029213708) (lf 26939175854093)) (node (lf 130303739125925) (lf 7527082309176361648144) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 1135001672419377196) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 711652308504789016) (lf 7231871356900223533078) (lf 7822230218758660702340)) (node (lf 11879678096) (lf 7822194189957278826520) (lf 11879678096) (lf 11879678096)) (node (lf 8707854109071898132620) (lf 12080119860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1130538757541249062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302683) (lf 13087637548) (lf 7674674288259443916838) (lf 1302683)) (node (lf 135802505322663) (lf 7822131141761518780444) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839052823) (lf 1135030259721961536) (lf 5839052823) (lf 5839052823)) (node (lf 2089211) (lf 1130534362313244752) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138823) (lf 2089185) (lf 1130538762373087342) (lf 1138823)) (node (lf 999886538786652302) (lf 12214362166) (lf 8560118009296671146032) (lf 999886538786652302)) (node (lf 12416639157) (lf 810733699129049116) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 123158993305676) (lf 6510272537) (lf 6510272537))) (node (node (lf 86321394720907) (lf 3440955) (lf 882802288551657480) (lf 86321394720907)) (node (lf 7046750217) (lf 5829873768000938803216) (lf 7046750217) (lf 7046750217)) (node (lf 17114325151) (lf 1008893184392560670) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 936833944040112140) (lf 15101321375) (lf 15101321375))) (node (node (lf 114910844559503) (lf 3252619) (lf 9002947933666353479692) (lf 114910844559503)) (node (lf 25841409253391) (lf 7822320286348798918672) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1098963531296833558) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782161559) (lf 734173611149213724) (lf 7674593222366639472676) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 963870381587300406) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936101521842143284) (lf 1130511270958104632) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 882783596853706760) (lf 4630618117)) (node (lf 6509797401) (lf 1008916278633300040) (lf 9076843016143592292400) (lf 6509797401)) (node (lf 1548459) (lf 954848888547180572) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 139653010145376) (lf 1810643) (lf 1810643))) (node (node (lf 6346382602072256233604) (lf 3211591) (lf 891820483057057800) (lf 6346382602072256233604)) (node (lf 7181033515) (lf 711647910256951312) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 123155906297886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1130500273023090702) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 8707655914397899292686) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 138548129792016) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 1144009971319963694) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1044925283906158628) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 13087506460) (lf 8781478931584518651940) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 963853888912883736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 117659958689846) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 1130512371275055172) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 738672804676943880) (lf 1543626759)) (node (lf 1351717) (lf 14228676692) (lf 9076861034940148318264) (lf 1351717)) (node (lf 4362575917) (lf 9371909845535072895004) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 138000520839176) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938927759) (lf 3211609) (lf 1098992666072973320) (lf 96217938927759)) (node (lf 59926672416781) (lf 9297933711458680799248) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 738675560972320788) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 900827137522073616) (lf 8781478922788425629716) (lf 86321931657349)) (node (lf 35737416622097) (lf 711652308303462424) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 891803996086911014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410057) (lf 13087522846) (lf 9076843009546522525732) (lf 3825410057)) (node (lf 93696104730989123407757334) (lf 9371900836136794882072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 13690830912) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896633) (lf 1062958374113345606) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 1044925280483049480) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 17046683715) (lf 9076861048134287851600) (lf 100617059360903)) (node (lf 1564735) (lf 7527082316872943042590) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 134150821412872) (lf 16980353229) (lf 16980353229))) (node (node (lf 44531361898505) (lf 3211625) (lf 6494001588452941152268) (lf 44531361898505)) (node (lf 103915728511117) (lf 9297969740255699828752) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416071) (lf 109962706092076) (lf 5436416071) (lf 5436416071)) (node (lf 16443547845) (lf 1107970730417373204) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 819744752580083736) (lf 7305703369191469744150) (lf 47830836387863)) (node (lf 12148170899) (lf 9371720692151699734552) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 109963242962996) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 1130511270421233712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329101) (lf 1008901984982138926) (lf 9002839861568947552294) (lf 1946329101)) (node (lf 9076653869361651925142) (lf 6641602571436743295004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1144052852273938496) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347516) (lf 1130533264412213352) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 792710503452475400) (lf 1204363)) (node (lf 2080612377) (lf 112155286855744) (lf 7305793455477668479024) (lf 2080612377)) (node (lf 499755) (lf 98966515908636) (lf 499755) (lf 499755)) (node (lf 5704851481) (lf 139651667968076) (lf 5704851481) (lf 5704851481))) (node (node (lf 112710479093899) (lf 3375425) (lf 1062946276330831880) (lf 112710479093899)) (node (lf 3825508361) (lf 6715317483540607893520) (lf 3825508361) (lf 3825508361)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1062934733606715404) (lf 1843297) (lf 1843297))) (node (node (lf 936845489248256140) (lf 3449251) (lf 9076897039547911536652) (lf 936845489248256140)) (node (lf 91277957943850287122169894) (lf 8265060158517142978576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114362699792580) (lf 7896026214343152943150) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911015) (lf 792723697592205339) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 819744752848519196) (lf 6789194542823244169252) (lf 100615985488007)) (node (lf 99517816152213) (lf 819738699360550936) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 1144014369366474806) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 1130517868027969592) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 1071934784021839880) (lf 10000375941)) (node (lf 4362280977) (lf 954875276826345539) (lf 7305793459875714990136) (lf 4362280977)) (node (lf 1564843) (lf 1134992876326354972) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 137998104625160) (lf 1827027) (lf 1827027))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 1071964470836232200) (lf 7527046286980775231620)) (node (lf 15772000427) (lf 7895918111459421437968) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 139648580960286) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 891797947900542990) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3539327) (lf 8707908115977032499214) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 6420169582758764707864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 7896125293534955274286) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1130534359360454692) (lf 16040943787) (lf 16040943787))) (node (node (lf 204823) (lf 819741998096760862) (lf 8560172045895129923620) (lf 204823)) (node (lf 9002857885867424645268) (lf 1143997876692058136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 138550679928886) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 1130531062973005892) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 882787994900283400) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 14362894422) (lf 8781541999571487998020) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 139648446742556) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 107762541953032) (lf 8389369941) (lf 8389369941))) (node (node (lf 711647915559436422) (lf 3359067) (lf 1099005860212703240) (lf 711647915559436422)) (node (lf 90673421184014633310388236) (lf 7822203192758487072784) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 828747553519894548) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 963849490866397200) (lf 6125057705276382412822) (lf 117108257235077)) (node (lf 4362477585) (lf 86871619387416) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 819754092523339828) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 1044926383417786406) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101165338640532) (lf 918828887084204067) (lf 7305703377987562766374) (lf 101165338640532)) (node (lf 105015777091735) (lf 123155503644696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 1008922871206674496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007273) (lf 1098987171132375110) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11476770955) (lf 3522863) (lf 1107975676205760520) (lf 11476770955)) (node (lf 1035923583015338118) (lf 6346364587667236257808) (lf 9076897092324469669996) (lf 1035923583015338118)) (node (lf 8523358271) (lf 9371756724247253647390) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 698136016963354636) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140957193) (lf 3178861) (lf 6789194529629104635916) (lf 1140957193)) (node (lf 130304812884133) (lf 7822239221555506102288) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528713) (lf 8265060173910305767468) (lf 4899528713) (lf 4899528713)) (node (lf 7449944167) (lf 1130500273559961622) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447049751) (lf 918823944382414872) (lf 7305739397988488773654) (lf 47832447049751)) (node (lf 16308920467) (lf 7527055291976643887128) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879407054918) (lf 7896161325630509187124) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662515) (lf 1130517867491098672) (lf 16443662515) (lf 16443662515))) (node (node (lf 121508719730837) (lf 98966985769012) (lf 8707745999584586399782) (lf 121508719730837)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 116561655005256) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549869) (lf 1130537662458789992) (lf 16980549869) (lf 16980549869)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544902398014) (lf 1099008061853302892) (lf 155659)) (node (lf 8117414155484147122316) (lf 12080144436) (lf 8707908129171172032550) (lf 8117414155484147122316)) (node (lf 35737953558553) (lf 7379481341585722294300) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 7896161338824648720460) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1155085) (lf 3522869) (lf 936839987327189000) (lf 1155085)) (node (lf 2617548809) (lf 7379382255796850196496) (lf 2617548809) (lf 2617548809)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 792718755963994124) (lf 8523604055) (lf 8523604055))) (node (node (lf 44533509398541) (lf 3285391) (lf 7674674273965792755724) (lf 44533509398541)) (node (lf 8707709976289488486540) (lf 918813493921579024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 9371900847131911159852) (lf 7047028805) (lf 7047028805)) (node (lf 7449927751) (lf 891797948437413910) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834835) (lf 963853888912908312) (lf 8781587010278994346006) (lf 100615582834835)) (node (lf 29140480991253) (lf 9297942723055982067736) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 9371954894725486215220) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1071953478740197424) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 1071933684510195720) (lf 7158066364012550996100)) (node (lf 4362330137) (lf 524323) (lf 8781541988576371720240) (lf 4362330137)) (node (lf 516123) (lf 7896026204447548293148) (lf 516123) (lf 516123)) (node (lf 1549291054145536024) (lf 139652204838996) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 95118293082253) (lf 3178821) (lf 891813885987192840) (lf 95118293082253)) (node (lf 7046832137) (lf 8264843985735028801552) (lf 7046832137) (lf 7046832137)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1107970729880502284) (lf 15101305041) (lf 15101305041))) (node (node (lf 1543675923) (lf 3416479) (lf 6494001589552452780046) (lf 1543675923)) (node (lf 97318524510351) (lf 116557896908816) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 900815587818078254) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 882795691481792539) (lf 1908841) (lf 1908841))) (node (node (lf 7895918115861830975622) (lf 954852741669879836) (lf 8707655926492527198244) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 8264961083723387158552) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734800) (lf 7896125297933001785398) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443547829) (lf 1071957876786708536) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 828743699054886920) (lf 13221798021)) (node (lf 319523) (lf 13691805772) (lf 8560181064089500958776) (lf 319523)) (node (lf 2056371) (lf 7822338307344378200092) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 85222217662472) (lf 2056403) (lf 2056403))) (node (node (lf 3154255887) (lf 3539277) (lf 1062958370958917640) (lf 3154255887)) (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 7895990184446622285868) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1130533258372415502) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 711647910458277904) (lf 7674584206371291693076) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 7822122132363240767512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 116559910174766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 792724804284579878) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825410069) (lf 954849988058832926) (lf 8560226089090658467876) (lf 3825410069)) (node (lf 65424767508503) (lf 7822338305145354944536) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852433429) (lf 1008916274136809536) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 1098986071620747332) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 1071939182068416520) (lf 13356032135)) (node (lf 1026919682631049378) (lf 15033172035) (lf 9076861041537218084932) (lf 1026919682631049378)) (node (lf 12685058221) (lf 7822194193255813709854) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 138002668584968) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187857) (lf 3318163) (lf 6493893502061884063756) (lf 1187857)) (node (lf 97318390292621) (lf 6715425569931664982032) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 963864884029161516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 1143993478645571600) (lf 8560027923010472411158) (lf 6641530511650192507012)) (node (lf 97318457409680) (lf 6715389545532692463640) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898132676) (lf 954862082686713908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 1130534359494672422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 237595) (lf 963864884029186092) (lf 9076590809066900946982) (lf 237595)) (node (lf 135801968418983) (lf 6420178592157042720796) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839151175) (lf 14362001472) (lf 5839151175) (lf 5839151175)) (node (lf 1024123) (lf 1130531063778312272) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204357) (lf 9408965512754617893054) (lf 1099009161364930670) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 918834384642531382) (lf 7231952435987167510576) (lf 86441664369572064459407374)) (node (lf 3825639449) (lf 8264925057125391384604) (lf 3825639449) (lf 3825639449)) (node (lf 5839167561) (lf 8265105227498765598796) (lf 5839167561) (lf 5839167561))) (node (node (lf 42334217805837) (lf 3473719) (lf 1098969576328445960) (lf 42334217805837)) (node (lf 7046832167) (lf 83572547584016) (lf 7046832167) (lf 7046832167)) (node (lf 17114325175) (lf 918821190502973470) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1130511268005314572) (lf 8523603999) (lf 8523603999))) (node (node (lf 5436219409) (lf 3309941) (lf 8560181039900245147660) (lf 5436219409)) (node (lf 26941189316623) (lf 1134986279256588304) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416009) (lf 9298167914032467279916) (lf 5436416009) (lf 5436416009)) (node (lf 6912794663) (lf 1062934734277804054) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 13087473688) (lf 6789149506826970382372) (lf 118208171548823)) (node (lf 64324987297813) (lf 7527082313574408159256) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 900819985864589366) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798484) (lf 1107982275759226928) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 747675606019325960) (lf 2483101701)) (node (lf 6510092319) (lf 139646432993344) (lf 8781587024572645507120) (lf 6510092319)) (node (lf 94905178124558540946620442) (lf 9371765730346996776988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 139652339056726) (lf 778267) (lf 778267))) (node (node (lf 112710479093893) (lf 3293509) (lf 1071957873766367240) (lf 112710479093893)) (node (lf 3154485291) (lf 6346391609265000529936) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 9298113863140357341214) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 747682759824424974) (lf 942183) (lf 942183))) (node (node (lf 12013723795) (lf 3539325) (lf 7305703364793423233038) (lf 12013723795)) (node (lf 105015240155279) (lf 123154966773776) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772246155) (lf 1008901980485582894) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542600) (lf 1130512369127571492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 7674674287159932289060) (lf 7896026205551422750854)) (node (lf 134702859460757) (lf 900803493190172696) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 116560447045686) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 1130538758749208632) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 1062930883167813640) (lf 1543577607)) (node (lf 1368227) (lf 14227767331) (lf 9076734934150581715000) (lf 1368227)) (node (lf 9224227824150015983770) (lf 7896161312436369653788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 91269867290632) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 96216999387275) (lf 3539279) (lf 1044949469739221000) (lf 96216999387275)) (node (lf 59926403964965) (lf 7822194185559232315408) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 7822230229749414133804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1130537656418992142) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235091) (lf 79169334018064) (lf 7231871355800711905300) (lf 117108257235091)) (node (lf 26941189365777) (lf 9371648634557661675544) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323595) (lf 9298122879135705120814) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 882796790993436699) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825410057) (lf 1008895937332641822) (lf 9076734923155465437220) (lf 3825410057)) (node (lf 93696104730989123407855654) (lf 9371864807339775852568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 954875276826345536) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372058511608756486326) (lf 1130517868967493702) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 40133852274697) (lf 3375405) (lf 882795691481792520) (lf 40133852274697)) (node (lf 1368103) (lf 16912449603) (lf 8707908146763358076998) (lf 1368103)) (node (lf 16980091053) (lf 95668115193886) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 138004547862536) (lf 14832804045) (lf 14832804045))) (node (node (lf 44531361898509) (lf 3228003) (lf 7674512144379207122956) (lf 44531361898509)) (node (lf 103915728511141) (lf 7822230214356251344912) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528773) (lf 1144008871808335916) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 1062934734143586324) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 774708756306296856) (lf 7305658333195195957270) (lf 7822230220957683957892)) (node (lf 1466419) (lf 7895981166252251250712) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1135006070465888308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 828759098861748272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 1144008871808360492) (lf 8560118003799113007142) (lf 1269907)) (node (lf 135801968320663) (lf 7895918118056491204636) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1144037459110920256) (lf 7986667543) (lf 7986667543)) (node (lf 2056435) (lf 1130537660848177232) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 2072801) (lf 1108019659154571380) (lf 1204359)) (node (lf 999903581552459926) (lf 13087719478) (lf 8707691961886615994416) (lf 999903581552459926)) (node (lf 12416639129) (lf 7379508363183486566428) (lf 12416639129) (lf 12416639129)) (node (lf 5839069209) (lf 9298167931624653324364) (lf 5839069209) (lf 5839069209))) (node (node (lf 95117487743115) (lf 3473723) (lf 891809487940616200) (lf 95117487743115)) (node (lf 3825606693) (lf 6346382602065745772560) (lf 3825606693) (lf 3825606693)) (node (lf 1144019320927797406) (lf 10603724830) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587351) (lf 1130517865075179532) (lf 17114587351) (lf 17114587351))) (node (node (lf 114910844559501) (lf 3277175) (lf 8707908114877520871436) (lf 114910844559501)) (node (lf 61026049810447) (lf 109960827043856) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 98967723868206) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1107970730551590934) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985488019) (lf 774708756574732316) (lf 8560036937906308562980) (lf 100615985488019)) (node (lf 93091568025198314593222676) (lf 98966247473176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 1008906378532094006) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549875) (lf 891813891691561016) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 936826793187459080) (lf 2483200005)) (node (lf 4362313745) (lf 13422362691) (lf 8781713125362212110384) (lf 4362313745)) (node (lf 1548443) (lf 963856087936139292) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 9372081019704308629600) (lf 1810635) (lf 1810635))) (node (node (lf 7526974222789667537028) (lf 3227975) (lf 936856480001851400) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 7379409277394614468624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 9298167906335885885470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 828747553117241358) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3441023) (lf 8781442890692871716878) (lf 1220629)) (node (lf 131403384971407) (lf 139647641436176) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710733) (lf 7822320302841473335342) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1130531060825522212) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910037) (lf 1144000075715338268) (lf 9002839860469435924516) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 1008889885857677336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9298122883533751631926) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390102) (lf 936856485035114564) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 747680004065902600) (lf 4764852231)) (node (lf 3557138469) (lf 1144030862041055299) (lf 7674737355146901635140) (lf 3557138469)) (node (lf 4362575901) (lf 123155772080156) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 101165472088072) (lf 8389402717) (lf 8389402717))) (node (node (lf 96217938911371) (lf 3277145) (lf 1107999865461932040) (lf 96217938911371)) (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 9297969755648862617644) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 747682760227078164) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 918813493921603600) (lf 8560226080294565445652) (lf 99516339658901)) (node (lf 4362477613) (lf 7379409281792660979736) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 138550143057966) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 1130512369261789222) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715094462613) (lf 1144001175226966046) (lf 9076861023945032040484) (lf 101715094462613)) (node (lf 101717107957927) (lf 117657945423896) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1135019264605519936) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023657) (lf 1130533262130511942) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1138699) (lf 3522861) (lf 1062939679260966920) (lf 1138699)) (node (lf 127005875364007) (lf 17047249022) (lf 8781713156148537688168) (lf 127005875364007)) (node (lf 4362592311) (lf 7822230222052832739358) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 138005084798984) (lf 14832738461) (lf 14832738461))) (node (node (lf 3288473615) (lf 3228009) (lf 7305658327697637818380) (lf 3288473615)) (node (lf 130304812916909) (lf 9371756716550672252944) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874311) (lf 9298059827641410191404) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 89620398735384) (lf 8707655918795945803798) (lf 47832447000599)) (node (lf 16308936883) (lf 6641611576436974796824) (lf 16308936883) (lf 16308936883)) (node (lf 7449747471) (lf 7822338320538517733428) (lf 7449747471) (lf 7449747471)) (node (lf 1990771) (lf 891809493645049904) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663780156267462668) (lf 11678277678) (lf 7305793449980110340134) (lf 85837127663780156267462668)) (node (lf 9076626847213796245654) (lf 6715389547731715719196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 7822338331533634011208) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 1071984265065775208) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 828739301008310280) (lf 1335435)) (node (lf 2080612369) (lf 116553870237760) (lf 7674728336952530599984) (lf 2080612369)) (node (lf 499739) (lf 9371756723147742019612) (lf 499739) (lf 499739)) (node (lf 6510157849) (lf 117661971955796) (lf 6510157849) (lf 6510157849))) (node (node (lf 112711552835723) (lf 3408193) (lf 1071953475719790600) (lf 112711552835723)) (node (lf 7046897701) (lf 702640711002193936) (lf 7046897701) (lf 7046897701)) (node (lf 581699) (lf 109961766567966) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1130533258238197772) (lf 794719) (lf 794719))) (node (node (lf 936845489248256140) (lf 3187075) (lf 6125057700878335901710) (lf 936845489248256140)) (node (lf 91277957880799342247591950) (lf 112159850332176) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747652) (lf 8264961095818015064110) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 792723704772952100) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 89620667170844) (lf 7231916400593078714404) (lf 118208171532423)) (node (lf 134702322573477) (lf 7379517368183718068248) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 7896107283534492270646) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549861) (lf 1044936279022436408) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 675621309442588680) (lf 11074117765)) (node (lf 6509764625) (lf 963882476215304259) (lf 8560172056890246201400) (lf 6509764625)) (node (lf 1564827) (lf 1144000075715313692) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 85221680726024) (lf 1827019) (lf 1827019))) (node (node (lf 7527046286980976582788) (lf 3375437) (lf 1098986069003108360) (lf 7527046286980976582788)) (node (lf 11745452171) (lf 86871082516496) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 9372080983420424912926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1130512367651176462) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 734170311808974864) (lf 9076861011850404134926) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 6641530511643681980440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 8265060175009817395246) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130537657895387172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 89620801388574) (lf 8707745998485074772004) (lf 31337759301641)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 7852433491) (lf 139650191573046) (lf 7852433491) (lf 7852433491)) (node (lf 16577880247) (lf 1062957274601717828) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 891795194289242120) (lf 11208351879)) (node (lf 99517413499013) (lf 1144031961552699427) (lf 9002902928456405270596) (lf 99517413499013)) (node (lf 8389107765) (lf 6420241643651337650206) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 138001863180296) (lf 6241820701) (lf 6241820701))) (node (node (lf 783705509597364358) (lf 3391835) (lf 1108013059601661960) (lf 783705509597364358)) (node (lf 90673421238059478307651596) (lf 8264925050528321617936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007083520135) (lf 100067101294636) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 1130504671472320532) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 1008895936393117712) (lf 6493992586751244533782) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 9297870665461944008728) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323533) (lf 8264961099116549947444) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1130531060959739942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101165338640532) (lf 918828892922937388) (lf 7674638259462424887334) (lf 101165338640532)) (node (lf 101717107859607) (lf 9298167903037351002136) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 14227767360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007225) (lf 1130537660177088582) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13624254603) (lf 3326257) (lf 792724797103849480) (lf 13624254603)) (node (lf 1035927981061849222) (lf 6420151563962208682000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309039) (lf 819741997895434270) (lf 4228309039) (lf 4228309039)) (node (lf 794719) (lf 698139315498287116) (lf 794719) (lf 794719))) (node (node (lf 26939175837705) (lf 3244397) (lf 7305703363693911605260) (lf 26939175837705)) (node (lf 130303739076749) (lf 100065222246416) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 112161729380396) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 828747553654112278) (lf 7986815079) (lf 7986815079))) (node (node (lf 84023517438318590189256710) (lf 918817891968114712) (lf 7674674279463350894614) (lf 84023517438318590189256710)) (node (lf 8929043885775664726162) (lf 7822203197156533583896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423588385046542) (lf 116560312827956) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880275) (lf 1044931880975925296) (lf 16577880275) (lf 16577880275))) (node (node (lf 846763051944411276) (lf 98960543318068) (lf 8560181054193896308774) (lf 846763051944411276)) (node (lf 35737953558581) (lf 94568469331996) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 117661166649416) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980484317) (lf 1108013062084804712) (lf 16980484317) (lf 16980484317)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 1130537662727225452) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 13087703092) (lf 9003056034351061729318) (lf 1302559)) (node (lf 3825655833) (lf 7527055294175667142684) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553853078) (lf 116561923440716) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 24740957888523) (lf 3359031) (lf 1044926379994693640) (lf 24740957888523)) (node (lf 7046750245) (lf 7526956208386795044880) (lf 7046750245) (lf 7046750245)) (node (lf 8523341855) (lf 9297978755151535980574) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 828747552983023628) (lf 6376054815) (lf 6376054815))) (node (node (lf 3288473609) (lf 3482023) (lf 8781478918390379118604) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 954842291477413904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899512329) (lf 117659287601196) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 1130517865746268182) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879251) (lf 1008895936929988632) (lf 8707908120375079010326) (lf 118207768879251)) (node (lf 64324987412517) (lf 9371729699350954491928) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 138550545711156) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 1130534360165761072) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1098955282677071880) (lf 1089541)) (node (lf 6509813785) (lf 1335360) (lf 9076689893756261417008) (lf 6509813785)) (node (lf 417835) (lf 8264961085922410414108) (lf 417835) (lf 417835)) (node (lf 1549291054011318296) (lf 9372081013107238862932) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 112710479126669) (lf 3195205) (lf 936849882931986440) (lf 112710479126669)) (node (lf 7046897673) (lf 85771570872336) (lf 7046897673) (lf 7046897673)) (node (lf 1663171) (lf 9371864810638310735902) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 1130538755796418572) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10134659219) (lf 3441021) (lf 7231871352502177021966) (lf 10134659219)) (node (lf 105015240155303) (lf 9298113855443775946768) (lf 105015240155303) (lf 105015240155303)) (node (lf 630859) (lf 918829986595995694) (lf 630859) (lf 630859)) (node (lf 1621353597059760200) (lf 882795697320525860) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026205551489900690) (lf 963856087935901724) (lf 9002803831672416895012) (lf 7896026205551489900690)) (node (lf 134702591025317) (lf 100065759117336) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329702032) (lf 8265060179407863906358) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443416757) (lf 1130534360702631992) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 882795696851353733) (lf 3277079) (lf 891794094777597960) (lf 882795696851353733)) (node (lf 352291) (lf 1144026463994478659) (lf 8707755016679445807160) (lf 352291)) (node (lf 1400987) (lf 7896125283639350624284) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 137998775795720) (lf 1728667) (lf 1728667))) (node (node (lf 3154370575) (lf 3359055) (lf 1071965570347876360) (lf 3154370575)) (node (lf 26941055131685) (lf 6715389541134645952528) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377182341) (lf 8264925065921484406828) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 1071941932995690510) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840616371656237060) (lf 774698305241579536) (lf 8707601874500905631764) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 8264843990133075312664) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 9298113871936450363438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 1130500274633703462) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 204821) (lf 963857187447529502) (lf 8707800041680603316260) (lf 204821)) (node (lf 65424633258023) (lf 7896125281440327368728) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 13422362688) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1107993270875504708) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 891803995751956615) (lf 3260711) (lf 747687700647411720) (lf 891803995751956615)) (node (lf 1026915284114751620) (lf 15033983072) (lf 8560226107782356140102) (lf 1026915284114751620)) (node (lf 12685058205) (lf 94568603549726) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 127553751547912) (lf 15101305037) (lf 15101305037))) (node (node (lf 9346855575561) (lf 3514795) (lf 7674485122781442850828) (lf 9346855575561)) (node (lf 130304007577771) (lf 810727102059282448) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 1008900880973955116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1130517865612050452) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822122132367603810436) (lf 734172511369134104) (lf 9076536757075279380502) (lf 7822122132367603810436)) (node (lf 97318457409680) (lf 774702703086764056) (lf 97318457409680) (lf 97318457409680)) (node (lf 8117504253868195217548) (lf 963869282075672628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 1098969578946330662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253979) (lf 11544059948) (lf 7231952430489609371686) (lf 253979)) (node (lf 135801968418967) (lf 711654507326717980) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667603) (lf 1144031961552699456) (lf 7986667603) (lf 7986667603)) (node (lf 1040507) (lf 1062963871671484496) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335429) (lf 2089213) (lf 1130537662861443182) (lf 1335429)) (node (lf 105014031999119) (lf 1008906383028650038) (lf 7305739412282139934768) (lf 105014031999119)) (node (lf 4362543129) (lf 95667980976156) (lf 4362543129) (lf 4362543129)) (node (lf 5839167513) (lf 117661435084876) (lf 5839167513) (lf 5839167513))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 1107976775717404680) (lf 81000834017446539126980612)) (node (lf 3825524745) (lf 9297843639466133225488) (lf 3825524745) (lf 3825524745)) (node (lf 12819226783) (lf 954849988058808350) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 891797947766325260) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316511015053) (lf 3162487) (lf 8707754992490189996044) (lf 97316511015053)) (node (lf 61026184060967) (lf 1143993478645547024) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028745) (lf 9371954890327439704108) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 1130533258909286422) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 1144003925751349272) (lf 7231871364596804927524) (lf 100615582834823)) (node (lf 93089501971846011145191444) (lf 7822230218754297856024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 918834384642506806) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781667380) (lf 1130538758212337712) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 792711602964119560) (lf 4630585349)) (node (lf 1946361873) (lf 918844280247222307) (lf 8707908134668730171440) (lf 1946361873)) (node (lf 1564861) (lf 900805692213428252) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 9372081014206750490710) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112711552835717) (lf 3342661) (lf 1098979471933243400) (lf 112711552835717)) (node (lf 3020251147) (lf 6420178585559972954128) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115943860034904130) (lf 9371900839435329765406) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942147) (lf 1130494775464869902) (lf 942147) (lf 942147))) (node (node (lf 14161207443) (lf 3359103) (lf 7674638246268285353998) (lf 14161207443)) (node (lf 131404458762415) (lf 9298167898639304491024) (lf 131404458762415) (lf 131404458762415)) (node (lf 1053954476615417994) (lf 11677466670) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 936838892849070116) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 10940022812) (lf 8560118002699601379364) (lf 1253401)) (node (lf 134702322458773) (lf 918817891968090136) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 9298113876334496874550) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 891820483057057819) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 1071938082556772360) (lf 2617319431)) (node (lf 1400995) (lf 14228414548) (lf 8707908139066776682552) (lf 1400995)) (node (lf 1548349) (lf 116558702215196) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 137999849668616) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365063) (lf 3424597) (lf 1062963868517138440) (lf 87420906365063)) (node (lf 26941055082509) (lf 8264916043329066860560) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 7896017206044386557996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1107970730014720014) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 900809545336029200) (lf 8560036929110215540756) (lf 99516339626131)) (node (lf 4362477615) (lf 6420178589958019465240) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 9371909855430677545006) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 882796796832153638) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 204809) (lf 10940039198) (lf 8707908128071660404772) (lf 204809)) (node (lf 93696104730989123407855638) (lf 7896161310237346398232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 963882476215304256) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023669) (lf 1044943975603830854) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4899086345) (lf 3391789) (lf 891802890870751240) (lf 4899086345)) (node (lf 3691372583) (lf 16913031292) (lf 9076843028238220197958) (lf 3691372583)) (node (lf 16980091037) (lf 9371729702649489375262) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 130852286480392) (lf 16980353237) (lf 16980353237))) (node (node (lf 1140973577) (lf 3309923) (lf 6493992581253686394892) (lf 1140973577)) (node (lf 97318390243469) (lf 8264952072126085890064) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1071941933398343700) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 774702703288090648) (lf 8560036930209727168534) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 94568200896536) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 7527172400960118521908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663150) (lf 1130504673351368752) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1269899) (lf 95668450885678) (lf 8707691956389057855526) (lf 1269899)) (node (lf 7010591510958326464662) (lf 8264852999531353325596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 16912449600) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056427) (lf 1130538760359821392) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 17047716064) (lf 639588113840177160) (lf 1335431)) (node (lf 999903581552459918) (lf 109962102112320) (lf 8781478938181588418608) (lf 999903581552459918)) (node (lf 12416622745) (lf 7527082315773431414812) (lf 12416622745) (lf 12416622745)) (node (lf 6510256201) (lf 9371954907919625748556) (lf 6510256201) (lf 6510256201))) (node (node (lf 112709673787531) (lf 3522875) (lf 936845484885409800) (lf 112709673787531)) (node (lf 3288637449) (lf 6420169578360718196752) (lf 3288637449) (lf 3288637449)) (node (lf 4362543153) (lf 1134993975837982750) (lf 4362543153) (lf 4362543153)) (node (lf 14967038111) (lf 1044920335097200652) (lf 14967038111) (lf 14967038111))) (node (node (lf 96766755192972) (lf 3309943) (lf 9076842996352382992396) (lf 96766755192972)) (node (lf 61026049777679) (lf 9298059812248247402512) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 819750793988456494) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 747687708499165220) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171532435) (lf 783715955829489692) (lf 8707610890496253411364) (lf 118208171532435)) (node (lf 101716973740197) (lf 9297969744653746339864) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 12214337590) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 1130512370469748792) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 1044913185854963720) (lf 4630683653)) (node (lf 6509797393) (lf 13423370312) (lf 9076861030542101807152) (lf 6509797393)) (node (lf 2056381) (lf 1008892084880932892) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 139654889193596) (lf 2056413) (lf 2056413))) (node (node (lf 7527046280383705464964) (lf 3260743) (lf 1044942872669356040) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 7526983229984559317008) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 9371954882630858309662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885))) (node (node (lf 15944596496403) (lf 3473791) (lf 9076590795872761413646) (lf 15944596496403)) (node (lf 131403384938639) (lf 9372080975723843518480) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 109962840309806) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1062939682415673380) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910025) (lf 774706001822973982) (lf 7305793448880598712356) (lf 1677910025)) (node (lf 9002839869819446395028) (lf 10201071640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 9371909859828724056118) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 1130517868833275972) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 792716001010696200) (lf 4764917767)) (node (lf 29140078338053) (lf 14362632278) (lf 8560181070686570725444) (lf 29140078338053)) (node (lf 8389140541) (lf 9298167905236374257692) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 138001057775624) (lf 6510321693) (lf 6510321693))) (node (node (lf 96217938911367) (lf 3293529) (lf 1062977062656868360) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 6641611572038928285712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1130494775867523092) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 918841536031588368) (lf 8707908119275567382548) (lf 117108525703317)) (node (lf 3288702993) (lf 7895918115857467949080) (lf 3288702993) (lf 3288702993)) (node (lf 121510062301381) (lf 139649654702126) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598572) (lf 936839992360697894) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101165338640532) (lf 94562496806956) (lf 6789194543922755797030) (lf 101165338640532)) (node (lf 101717107957911) (lf 9298122867041077215256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 1144026463994478656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023609) (lf 1071965573368102982) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1006739467) (lf 3359023) (lf 1071946878649925640) (lf 1006739467)) (node (lf 819750800901554310) (lf 5756068777307456864272) (lf 9076861061328427384936) (lf 819750800901554310)) (node (lf 4362592303) (lf 98966650126366) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 135250333057032) (lf 16980353181) (lf 16980353181))) (node (node (lf 5435957263) (lf 3260777) (lf 8560036924712169029644) (lf 5435957263)) (node (lf 130304007577741) (lf 819734301314039824) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130493676490096662) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650327059) (lf 83567380529176) (lf 8781442895090918227990) (lf 30238650327059)) (node (lf 12282388627) (lf 6715398552731947221016) (lf 12282388627) (lf 12282388627)) (node (lf 7449698319) (lf 8265060178308352278580) (lf 7449698319) (lf 7449698319)) (node (lf 7986913395) (lf 1130512369932877872) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386137229) (lf 11677491246) (lf 7674728331454972461094) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 774704902110019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 112163608428616) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 1130534363923857512) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 936825693675814920) (lf 1597579)) (node (lf 4362330141) (lf 117658683621440) (lf 8560172052492199690288) (lf 4362330141)) (node (lf 1007677) (lf 819740898383806492) (lf 1007677) (lf 1007677)) (node (lf 1549291054145634376) (lf 9298122900026426048596) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 86321394720901) (lf 3473729) (lf 1098975073886666760) (lf 86321394720901)) (node (lf 7046733833) (lf 7379400270195359711248) (lf 7046733833) (lf 7046733833)) (node (lf 614467) (lf 7822338308443889827870) (lf 614467) (lf 614467)) (node (lf 794717) (lf 1071941932861472780) (lf 794717) (lf 794717))) (node (node (lf 114361021636750) (lf 3219847) (lf 6493992582353198022670) (lf 114361021636750)) (node (lf 91277957943850287122169870) (lf 9298077826646756917264) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127556839325892) (lf 100067235512366) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781927) (lf 1130500274499485732) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 85766403784732) (lf 7305703376888051138596) (lf 118209782210711)) (node (lf 134702322573461) (lf 7527091320773662916632) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085524113) (lf 8265042165009354391606) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549845) (lf 1130531062167699512) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 738671705165299720) (lf 13221601413)) (node (lf 6510092313) (lf 13690830883) (lf 8707746009480191049784) (lf 6510092313)) (node (lf 2056383) (lf 7527172387765978988572) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 137998238859272) (lf 2056415) (lf 2056415))) (node (node (lf 1171471) (lf 3391821) (lf 1107993268392067080) (lf 1171471)) (node (lf 15772016811) (lf 9297870661063897497616) (lf 15772016811) (lf 15772016811)) (node (lf 125908377215173) (lf 783720897457799212) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1044920335231418382) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 684626312694005776) (lf 6493929535256949604372) (lf 46732801155093)) (node (lf 8781442908838841073806) (lf 6715317487938654404632) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 112161863598126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1107975678689460260) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 86865915412510) (lf 7674737337554715590692) (lf 1677910025)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 918844280247222336) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783959) (lf 1130533261996294212) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 936831191234035720) (lf 13355835527)) (node (lf 125906229502117) (lf 1144031961552699459) (lf 8560226106682844512324) (lf 125906229502117)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 108862053597192) (lf 8389369933) (lf 8389369933))) (node (node (lf 783713206245908618) (lf 3473755) (lf 1099008059235991560) (lf 783713206245908618)) (node (lf 90673421238057828838834188) (lf 95667175669776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023044231) (lf 9297978762848117375020) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 882786895388696596) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 10939924496) (lf 6789140491931134230550) (lf 99516339626117)) (node (lf 97318524526737) (lf 9371657641756916432920) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960629957) (lf 100067638165556) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1062940781927301158) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12349284502) (lf 918841537910636588) (lf 8560081975002093977638) (lf 12349284502)) (node (lf 135802102669479) (lf 138548666662936) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1135023662652096576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580601) (lf 1107994370387132486) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11476787339) (lf 3375413) (lf 828753594659684360) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 6641512492847125954576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 7527091324072197799966) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 738675560435449868) (lf 8523620447) (lf 8523620447))) (node (node (lf 44531361882121) (lf 3260781) (lf 7674638245168773726220) (lf 44531361882121)) (node (lf 6936768500368374268044) (lf 9297978747454954586128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 9371864818334892130348) (lf 5436416069) (lf 5436416069)) (node (lf 7047274567) (lf 1130504671606538262) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546404981246148614) (lf 954852741401444376) (lf 8707691947592964833302) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054862) (lf 9298113875234985246772) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880243) (lf 1130531061630828592) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 963869282075697204) (lf 8781541983078813581350) (lf 990878240020267148)) (node (lf 3825655861) (lf 9371720694350722990108) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 123158724870216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9335178535360133824700) (lf 1130538761970434152) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p40012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9419491c9a39215e489053e98e2a17429f3c49d0e1217a426b53e586564cf29f1d07101de448402e829323254f8624993df8d320852172c2f305ca11329edd3db0e4d4f7631e8564a7b7239447c460789361b7c2e084b48c0b181431d8606a7b3010c0eb530b80ca4c2a9ebc5ad0c054f3e2e184b48edf128c3b7417d893a135c0be93cf116d2efe0df85eb177d0fde38485f309ad0fd61fa843907ed4f56029820902f94f4e006800903454f4600481a489c3129427053cf920a211a1ddc05f09c90ede1dd8431076d4f3633293cb8d1e1a9a972c06525c94f260c686970c054f1e0ab86710bb51ed635887b511d6247c48841ab88ae11442298cd4834f06ac00a81a6a78b092c01e8262973710341ff840917354f0e0938164a5431994353475f8036026c950475b8ebe1ad43ad53c18fca197c04585490e860b749dfc92910e7241c4394875914621d29dec2ad063d4eee37b826aa77317343264217886a10bc3498216a76f088c11d8c94a76b12241f753b3824e069294cc31f0fce4a629d8c6ef25a94ebe093816aa75b01e406e53ab80f203629d4c079016d4ace0f592b30c994e5e0a8939684ff1c7c13f53a7a74e2edc1118c94a74f08ec1148b5aa74b037415c8079060d4e8e25186650cce13429d0c241273f08f45db539d9276225e21688a3112d4e6e1e79399926a222e48d888aa72f19c49405395a72a4e5c120822b16a54e5e9ca8b5904522ed29cac223047a08ec649539387da1f8a9c8c23b1871080e0f4820282df05bc120823d046e2d029c7c6930d4d4e3603c80b4a71707bc0f480b4a71322cc484c91f12114e1e03c80daa70b0e640b2538390161da29c0c24f057200929bfc0170d99242e482890aa6fb0dc4226537b8086059a9bcc24d0e361b329bbc91f10654dd6458891d10614dce00a801b01b54dc649388cf9236233a9b7cb0b154e087c55e536d8d9a1fb43be864ca6bb4d749a7d35f269d4d769ae8a8ca6d73154596821d19654da623b8498a6cf115c3f95365893612ca9b1c91d11614d8631c864b0acd2fa66e38c9d044a2f0a5a1cc2f17d208945a1535f846a08bc5db47f38fca1fca9aecb0b04622a9a9adc0fb0212041c87f535994f2087c54147798fda1de29abc49b0daa140425947798ef219329aac2150926123c07040bd8a4e194c2a040b98172002c05e477189161dc29a9c66d0972159a2a4c4610e861fda10ac1eb0429150e2a186290a914d463f4866f0f3e1ffa9a7cb4904462fc20b7c16f168e08d45da416f845e08ec61b416982d200340b7481f8086132a40ec007103e20729a6c7390a5d4d2e03e854f016d4d2603184a50bfa1c742745347892220329a2c6e909914d0e375872ca6834c7441a45d1849a0f7413e45cb8b961744326533f8e2a09f299ec24d0e2a09ea99dc66d0ad54ce63d387e2a66f129428a871309cd4cd61b883f091ab010c0b54823904623543115333824e06a2406c7eb10194cc6251824b008a0092997c5ad0c994cb62dc86229d93144c991490d8dde157c2684841923e2102413c82712193b1e7648ec70c994cae37b804509994ca647288ac90c3234c48f8860a64f178c31153258a2a4c8e389931a977b170c5de532182521132041c1ef01054c7e193832308994c7648288d4a5c3020406d4855a5c22152271c4a509c54c6e25284e4a6331c6498bc72106794c561269314a6171294985439d873a1bd43bd87aca62b09f438a87210a3d4c4e00d81ac90b720ac42d52978de21d62465d29711954c463998768a61f231c490530d8fd609fc38d871f10194c2e39084e4a6131c7c13e5307849a09fa982c12d03454c0e09381a2a603166435348518cd6214297fc46b04014bf60b0815100494bee0a6815b004908063388200a5f319b42ec52f78e3a4bd625284e8a5e7129439084e8a5e30934390827ea5df199c2cc8566a5db22a441dc91310754bae33881570bc1231e49888c6a5d322ac421c905108523f648988fc910b199c2b3482f905e2212973c91f114d4b96390827ca5c723f448988a8905720ac465486f924a21ba970c93112414b5e0f492d6a5bf188c96ec8a7123e234a941c67525054b6e0c681dea5af19dc96b52d983d607bc06d52d788de080a96ac7330ead4b4e441891b124d4b4615b833ca59f1afc3628768a59b1acc35a8768a59724bc49052c987f24b1e2208344a58b02b410152c3849e094422652c1856e0c1295fcb1506b233ca95ec52b0c994aee3f4846d0ea61ffa94ec7e525394ae602d80daa53f11d494f484d924a213295bd2a9093133d622b845319e94ad606b8216a56704bc10a52b1913a22064928880a55f129c254864ca55b0dc4955c2b708ca1132954c92311394a9e23392a582aa4a02951cb1504523272950c20303fe119c0b5529f86de0f3a94ec6630fe94a6e0ae81e08ee307ac0c582148edf1bcc26740e18ede1af43b840df81be004c07048e992761264450c82f114121ee417887a9037206c47486b0a5334a444035297920e24da94ac18f03bd4a4e18f9291926e21e6483887890ef24c443b528f824e0092946c1eb042d4a2e2d685da92472494491528992622152943c93910bb239c42e492f926224ba942c92f1262226a941c1e9016221462358202905b20b4428420183d2055c100528183d2080293fc5290ac949f639e84470c99) (ReplayFast.packedGroup 6 0x9e612682788a5f129c29741fd83d207f20ffc1e903fd08160f4820484d7092c1354269849609a2132c24b04c9099e125826684ef093413b44cb8946132a268c4a309a11cf63f7873c89cf1294273437d84a20df22dbc4a90b6d098e1258262842707ac109421983d60862108c1eb04211ffe3f487fea53b118c94e44cd89461332264c4a3099112ce03084b28bfb1c742fe532b80c24fa2984c05d28114bc603292f0a577128c99546738ce64aea972c55b09994ab6220843b07e1473601286c104f547262d685fea38f060c01251bf819600928d6c79f102d46861cf844ca3271b54456916286130ef464d4303860610cc18444e9894a13a28b1c037279d451638c931aa2431ccc3aa43a38dde0e8a838c48925593cbe295856a91630f5422644b5893a00dc2e384b5115b4f6c45648478d2a4d1a41ec00b01b912ce12683ed2611060640e88b282fb12cc83882a7235a05f40289429237d05f625990710526464c12682a7235a50bc8d08f2f02fa509c032872125ca458c13d83d9065244840df8181042208245ad4181a0e212cc15391ad0526464c0be824d082a4b920bec4b3237e41c41499193049a0a9c8d6942f234205f4a18916282fb41c40db84b3237e1bfc24e907109fa05f42f184d7116e241442388b1123a20c41499193030201749f1912100e600049ea4181896646fc37f849d20e213f40be85e309ae22dc48288470526464c126942f2342060400091c8830341c425991bf0dfe127427e817d0bc6135c45b8905108e22c448e88310526464ca1791a100e603948e385e3049a0ca413b83bd228a06020bec4b320e246fc1499193049a0a9c8d6942f234250c42599071237e13f437f849d0526464c8b1883d00ba44840df85eb09ae22c448e820901de20c40be800100e52efe12683df0e3e09e241ed163096641c48df84fd0526464c12682a7235a50bc8d08725239647342f98521177e105413b8327065220f213ec24d04fa09ec1ea931e8ebf19d43af51c982fe0ef48e451cb849a472a9e7c49b0daa4f3aa16c49d285950ee03192f2a8731de4326812f0b6d50de03292f2a77304ac32645d38ba64ee2a1ac5c72867126c25a543187ba01848e4d1c904ed09fe030824d07da09fa8e4c329065647229f1d3e3096550be25982a520e1509e1269426a85b17ac26b5429809e50a41269192a85709341ef92e4a853013c026919322c6509e1ee92e4a7ef01f4326538380be4bd28e5c71f27ed4716399938292331cd432644b3a0e247148e58713096613ac2838918a84b04940da817e8beb17e42fa54238e2613ac98d45fd894a018c2fe84e6a84319b42ed51b98e1e1cb248cc9192371472e8df84b309f641c248cc6e90e59223e36f85c70f21219e16986db0a7a5032424c01b01c51c26498888f085912ce8e284b300921c24032806300be464c8b1907122420914a1087d90fbe47348e581bf07921c2c2f687770f6e245448c89051132219c41a884904e205fc0c08001018201caa10c065232641c414791ac800b06ec0024145824a06d42e1803702891c268e284b30fc21c22a0fc1c90b8a188aa0ec2e50231506e23283b8a83302c40b35145840e037a384d1ad20e245148d6907100c201748b1912101de46fc83887090faa4732a0bc6e527f14cfe362876c8e130f1438444b3896641c2453c49b0396229a64dc24d25c922d63e383f48bc3093499f45dd8bba18cc2f048a78b8600dc31188d311ae247c47288a7122e12d435587b6907b458c79791210422082464d40c98f8e1812002c055093a17ac10484d702fa22d40028913107a0322267c4a3099d505633881fea8271ad43b654118c8618f42ff53eb88820cea422c91d108912ce8e293eb0965451614791928747128c01f914487330e8c1cc844ca7d71f848d6828f0542464c9f591a0a81f229c2e1891f11a6189aa06c7310e89502e092817ea8130ca499e54078d821b0c01253eba67a0ca48e3c0ef224145162b184cc8ac315842a9864c8beb17d432644b3a38a12cc9f59145238d4fae36c91cb0fbe46b414791930e2a501c9f591bea807064c0ef54018e664ffe3b487b90d990fae02893e687cb0f941f5844c896712cc8e253fb8a261cb2259c4b3228b45149ff4709837e1c249fd51458dca0a3c15091932342093438a827b06521cb4890804b03a64fac8df8513228a46e2475c91f11d61ac2878c24d04f912ce2599402921f00bc2e086070f1a209e41388ac89cb247448744b3a80243c48e68713094a471c126827d04f60ef42449407235a17441ea91630bda12cc27254078e26093413d82a103a6468419491210096451476491b8a28b00bc0398833123e229c30387db239543c638984a50fb246b41479193049a09f4274c7c709d13cc60e78072896706fc0268f311e5e126c0178073106620c448f891d114e211430384b3096a05fc8e5853d0b72170c09190f1228a00ec1d4802502da01ec0fb844ca80b4ddc0395401a37e500438a9403a3260a3c9ff5401a7d64ffe3f091aca7d70a3c1509193234209349f5827aa7f7014424e85eb09ae22c445b891d120a20c442393faa7fb01e408780dca7f701cc000817ea7f31ccc3ac53f787be09f29fac49b005e12d29f9c7330ed94cce0ea9332a7e30afc22644e5a372144c2725377a6ee229a9f7c1f702d94fb60178606a7d7)) (q (ReplayFast.packedGroup 6 0xca408980dc85f31b548708509053e47541529237054e494c149920b20164024a5494270e4244f48c4827d0096039c0d882ed074201cc13288330dea4b9ca1a927a837b49e4870900b20120be488c81bd07aa4754a3c927705260a9c15284fd2416494c91b94b124e151e61ea91d50dd613ac87084fb24e24c7e389872c87ab4384275829f050a49dc90583d524e2019499143d589f643820ded0e107aa4c7c93b81bd23aa0a1414d920b24a64cac0db9188837b438480590090dd609a40de91892942482c147947924a552860309484a8f343841d281c922b106f687081bd0362494c1d29158a63f4384805900905260a9c152829f2416494c91b91d5294252bc13e86b304d2099c1cb82e3263e11341ec827687ab4384014900b20120f549389479227a012c0738073106620e4a55927705260a9c152829f2416494c91b91d529630194390827d295f0bb41d08262a9574384073807729564754142920b00ca52262ba9488a9571c4c87080290dd6099c162808f0a6252ac932853924e652b628a872ca957144c2665479a1c252a493b9479246e4c24905828f0fc2494aa54c05f21c20a4c152920b246e0ca4a52c72104f50f56870900b201215c49398579227a529493b8293054e0a9414f920b24a648dc8ea805d065209dc13d83d507b21acc13482670742529e171844ca94b4384805900928f248dc089930924160a1414791d524a61bac134826705da0b8c1cb844d065a0da2a3cd0e12016402414582972416475402e948485f349e4870900b20120be48ea829f050a0a5c14d9277241648dc92993090e2a44f4a5282f328f209f2a52d0e105f24754142920b052e48dc14f9277261244f493c94a5022a15d493954a5a1c20a5c1b59236a94706dc870547980ca51e217cd0e1294a494c17c920b05260a2ca5154a5a1c20a8415394a3a46e49dc177949085f349e4870900b20120be491b82a524ee5214a50c06500ba49c42bc913c85f30be41778267278a1acc35a839704fa4c7c009827905860f642265375a6ea01ca17cc3a105f1527e23381fca93b1bd4134549b86e212241f954998c62180aa4bc6b32635525623292c0a927061c09954918dd6099aa47c4170fc552362ec948b8c761a9aa44d32524e5521e2e1943285f30be413154858e2a1bac878827b04d241c413354838dee09a2a40c43b060951fe9ce8802a8fb1bdc133547b85de099a411c0570bd6060641188b68063049403b8031093a060402b4007806e126c0928007028951e62bc9270a8ef22ac42181f3028d15be0aa84670cea4a022b4c5690c6a15baa31c03728c546fe09391bf2765247619b891ca2cf17ac8b3542d89160fca02bc0572859237e3bb86070f6e237c45554758e6e470aa39c371076151c615f86cca8df17b43db546d8baa1342a35c6bd0ea951a639d91c380f60b0a8b0d1c322c1519e38793f2a5db1b6c03b803305a6023c9769364a6af14dc9ab54658b8606d431154638b8612c2a30c48d0899517e98e88b6a87b4f9c2f4943ca8bb4b3c3e6545b8866080aa2cc6d10e4d0f5e1eb81a887530ea42eb545791e61c9aa07d40f1145515638c92f4a8a719942ec545183820f142f68ba2a89f124ca26c6992519512e3338564a56b00cc95a54498dbe50caa23c5ed2351511621783f8a8871ba4266544186e20ecaa1fc0370c0d459e2f49166a87b22dc98e8624a8730dcc099543186ee04ca492c925235e4634146919aa85f19d40ff54298bb2190c2b354158c7a1a9a8e1c5eb0bda470aa04c41507e94fa634982128edf17543b753e38d3208629e0c52b01054e167958f2d0c994b2624492c8a61b4b9c25852e58dca1cb2962c07d0aa6129a95ac53926ad4abe37784cca53f1c3c3968813259949f696691b8a2c7024c0124b598d264a325a3c66b08ce080a498c66b03fd244e489817c924b24948d182892329249614882a32315247e195891d8e3609ea003c843000d246e5da8b59043e2d1a48acb4904722eda489c50b09e64702273c72109cd243e38984e6920f4abca1c49058a0e243a477c461278123b6126930c91cf1fbc93e48e589464b921fbc49d07ed238e09493848a931f942a440bd8b1202f23fcc6752589096e3f287f88487090c12d41f583ca07d2257c49b095d12c624d84b0896f126c25b48e187fa4a7a106c1e7041909c6122827089af127426b48c3891e4ad2401c7e7100520263f38808900b1f9c40247f58fca1fd23fbc7e50fed201e3f38806914714148b1485f9146217a429c8a310a5224e47388929133239c4614829913220a243ec89910f920de44c8836904b239441248d791ca235a45cc8e51171230648388c090d3241c43448839236220a448c925112120864928820917f249445f489592622252443c931110d237e4828914856b244c15a4839923e20e240cc91d10311ac647786b091bb23b4358462f91c618ba46dc8df0c5d225646d862e91272384317489191ba18ba216c893085921ae44a842c9043224421642b590d60ad2003c821000d206640c8006904b209400348299052001a9edc1e928294f5638c84e0a77719ac9c743eb89f60faa1ddc4a507754d3612593ba894f129c9a6481f8946207a486c4a312194d1625193448ba301842e853cf8e2a4d0a428c1e910a104ce0f681328f071fb43c142c3849e0b0a13dc24d04f5) (q (ReplayFast.packedGroup 6 0x1bd437887fea9af0dbca6b553b8e86197c12d45498cbe1522a9cc46f040121c64418870858f109c1638390aa6f114c20482550f1612642108390aa6b1f5c30255338f16367aa98c5270a894ed613993b4aa5f11ec402552988124da2a93c45d0f161fd24a7cc9d129e371aa7cc527112931062ce86670d4d2d0e050809500492c5e10f8c4296230dc41da4af98c7a15aa4a7c229043e253c54f952918812ba62b58ab58ace2a1637784ce92a7224c495494f8452087c2358b131b1a19ac542928115d205545a1894f15f20dbc1fe8b11162d253e1148ab516263634542846b0cd6253c4a994f9252a2a1260ad2b70fe92d0ea938b16962708b46ff4ab59b8e08b46ff8dc7156a2d0c6c68a84956b371c114821f156a2c4c1b78ae9082e3052574c46b1b1a19ac940815515d12c4e20b8b12aa57126495487f69627371c114821f162654a458bc815162d2c4e1fd952b2a522c4654f8ae908d64a0c97f866b25022c4458981350cb2367aa96c6430ad554aea9395299b1a310aa93ca9f15d24bfc3c58b12aa4b226429f5523879e4e6440255078a4e14faa81c66b29f32144940803b013205240124d9f88ba53e43fa485991162162610c6f309992f0638d8278956b2ad46108bc1150a08a420a8af89b1b11ac6cf4c219b1a2eb25e0cbc12a0e36342358c2097832ad45e08d9f1686540c6c655218d221a9aa8fc5b10265547614291deaa07367c610c21f082a30826cfc66b299d2f066cf8bad045a2f02620d503185e08b46204d9faa3a10546cf551d845a363620a8d8caa330294a8c551b8796082418c551983fa0c1417f81532a2d37163458dc4aa2f1bc4134551582aa0ed2a89c5ad0c01544605292d6aa1f09bc1e6550d814a07f2a85c5270afd5426a0a856aa98f0174012545d8d6e531a446c87911192ad60d78225044e2ad26e2c0c704192ad65a18ab50cd63712645c30d0795216e42d857e96ab1c5ca2e4ab5aa0e2d0ca678a85175a322c1118b02950b2ad4114822515092ad65aa823b1569541e2358b439686541c118821f16a9541e5d6821b191554163498770aa07088410f8dc4aa034efc16c54d986de09bc435887906354e763f387b306de4e72466c48f29b1232638e84e08be3031c34587e70ec615fc46488cd1056224442f8937041a17c440454ff919615eaa7ec6890a4e53daa7dc763100d53a6a74857aa9f34b4c1c954f7900e232c2bf54f5877253ce2208300a9e316b42eb54ef88760c02a76c08503e953ae25581350bb153a64658808a9cf058c94054e58e863162a71c89312714e769ce8808a9c31ecc40254df86de1c22a6ec4590cb20234a6dc14103e953660698b58a9af09541c854d581a60d0243dc87b1199226644c892aa9a714bc32654d1925223042a254cf814a080aa66c2ff05761d52a64c043255d531e3628754a98b010413154b7890e0834402817129571ebc1f9544998ce02345f853fb8dd6099299fc66b04054b7e03184e2a51f072c2e1803725be50ca2e7c6330b9e241a0fcc03b02da07a40fc864ca4f7016c947527782520df2424c05b109206b2929c31f10f221aa905c05f228943863879342a017171ca2441bda01606f448e90e12415247602e891ca1c34384147829324a61f8493b52658e1221b416e51598d7e4cfa805d00b241643848ac828f24a548de0158507290d475601e8266a3131ba49fd5159a1c2402c90587e1052649da89ec6f7296d402e870913d0096402c91b80f1298a49dca64925329564cac3ef918924f6531c8ac81b1052e47549e784eb00e620cc41a85c525ce4c7431186070bd64992a63d4c524ee5324929900b246e4384a6394cb808252a2a64d0e120160a8491b54c7852e4752938c4eb0c0d1dee3bd837ca4cb49942899270a98b438480582a5246d4fbe01d93eea987010437a83af04d153062c48bdaa97f00fc26545fb8bf64bd2a5ec6f7008a1342a5dc07d094d504e39d82c2a01706f4195871b282606f4195871b04f60184032800904f243840de900b201252ec929829b23aa099c13482ed05c60dc4226848d01c152ee8c4927121c2105430285eb037e2f5217cc32905f152e61d38268a96f011426753fd86524ff2a5ac51111c952ce374851711c91dbe021876e91cb00fc47254b18a8a230446d54af82fe178c97a54aba1c2009c016802b23aa4564a54c6eb29470e94134548980ca3b22a3cc063264550d63719364a4f31c4ca4452738a2e1cb288cc5290e790f561b883f285f3044c1b242f38e260eea13ec7df0bb906f693c90e1201640240de8009004e0be493b947907aa446401f803d007649948ea9159050a0a5c14d86e3241648dc9298715261209f4995913d05e6462402594a3286a49cc079807310664b9ca435435822a0daa1eac2f924ee009c00490e107aa48dc14582a1052e03f4905925323aa1c549958045008243c48c4926522b20ef402681b1024a01cc419883125ce21140bf85e3286a49cc99b85eb24e150d62b8943524e10f5617c9277004e002487083d524160a1414791d524a60114020926522b252a41ea920b21c2013c0e4807310664b9c30387df24f552a607d90e0a91314541dd5435a64a49cc29c946287ab4c2489e8579291249c217cc0270012002c8708293054a0a7c905923723aa0114020803d24ca456488c82f924e215c42bc9273227a) (ReplayFast.packedGroup 6 0x7b431c864703de4cc402086eb0ada0a844ed95950bbe0a2c7a78ed51ece14f42e38cf693b70a2c7a448fb85420d7438780fd05a610d4223830503da07bc48e90f111f64cc49fd93cf082613ac75a8f91120714f497648fb8e1e43c421a8447060a19043238f212656472c77a8f3f0c0617b40df841516d9239e221864723963c9a1aec9dd001e004421a8447060a192c320843d0c72110c32388e719820cf4ad48297054a0a84481835d1e723fd447d8fa49207110c3238e7f1d2e3a1c47dc6eb0e2a472cad6435d8c72192c4ee86410c8e239c223843d19820cf4ad48297054a0a84ad5856d0682009c0078011086a0c1416980fd11f6276c1ae853d1f6a49e47d8435d85a619043238acb06ba3e447d8887da84e472c30192f286bb0b4c0f58c6303d22fe4433890310fa0d724edc1e91e663ee4020853d19fe3ba247dc8fb1f721b6c433853d09e22406480932926c923ee382849d05a61cc438a8cf91e423e4437586db10ce14f436688fb13b61dd440d4cf98e2a110c323932b239633e437595ad8d9a3c9eaca878299f3190426986470c123c9c77a8f3f0a7a17cc67c55ab801e00442218647008a3cccad58f20ab53111c21e8cc1067a18e4320864b0c8e239c4ee800f0022110cad484ab2b4a0a6414a8e671caa56ae38a86e923961b343ef8782ab5338e41698435088e0c1421e8cc1068239bc32581e90c7207bc0f5856d1cb6219c29e890317f2318c43e80db06bb0c2c072821f06b9569672d80451c914f4e1ee93d299833304ad295a79c925674152827b0e2a3ccaad2ccc12b3a0a5c14c827b0e2a399aad1d273022d502e02681b1281533064ee8435088e0c1432581ed03d218e40f79331008215b46608fc11d3e3bbc29e82d319ff07cc5fc4cc18c72192c0f781ed266215b421a8447060a330471c828b1d0209ec38a82a51d2d33060f781eb05a6568c29e8cc119fe038cacf4cff9982190421e827b0e3e20343b18cfeab47396c1458f4f04f61c54ad0c2a51f71473612691ccab3f567c188830d1ec5567e32586410c72191c756830f1d8d49ce0f781eb01c5277e0718eb093bb10d422383050c9607b431c81ef13be3e04742959f1e3a27742b5856d094600941268f450d861aec14392731ef9277678e82d503da07bc4ee853d1ee2128c012824d1e8a0a14728559f886a111c182959783da07bcacf49dfab2e10d4223830503da07bc4ef82d105a639fcacfc26704961ae401249df886a111c18281ed03de279c4f5802493bb07b40f789dd13be00927dacfb50a7614dc7454fb59d2614f47da559dab3a0a0414b8e4cab3b3c5c1458e48ab37279c012559783da07bc74d9597004a092c79b82cf086a111c18289e6ab2f10d422383052b2e3d7cacd82811e6d566e35c8266ab2f07b40f7824d004a1ae4acb959904ce3cdaaccc2971cd5565eacb82d113d5565e35c959705a627aaacbc2671cfd06062f4818127cd55ce1209572ab2b0e9c13255938dde1bb42eb55918fde1ce4326558f8ce2020403c864d086e080aac6d2d70076557aac5c239047e29daac4c197033a0092ac3c67f0fce079432b8890aac716b42ec43af875e558a3d4c6532a611e6e3cd87a90d9955ee15680c52af556162458697033e0852ac1c5230a361c4c97a55818916062c108557f8d2e0634109557d8d2e063410a557b869a55e62428763253155de245819b0421106e056820485c3190c31e860285b70b8420d82daaaeb2a741108ab2aae708dc1158be6aae3267411b894aaadf497c86684f124cd53462338085267d2fa639a852e929f253c5f44b138cbe5344a9d494f993a253c589555f8cee557a589cb131b8d556e229834b2ab54b4e83a91cf0526465a1cad2d3072955b637687570d8a1eb2ab3c05f0c11558e37a826a868719dcab1433f868610ec19f554f82ae4f6aa9bc4672a9d253e64e9537129d556e15682dcaa6f087c6e3494f929e371a951c5ab1129253e621894f247f204c7014cf582ae17624a7c94f193a556c951923f102a19ac353863d2ace33d4a9b868d0fce11e40f38cf31bee380429387430cbe1fdc490892f112a179c40255678cd6029cab38930a47f33cc2ce81e102ae207cab28dfb102a1d6c91f5537902a37f43359565279616743ad81e102ae207c6798dfb247f380432d868d0fce079ca9b84971ae637dca9387430a4e248491f956b8b762252a9bc65b1ae6549c493892d11062284a9b495392a6549aab4c19103bd559e0a9815715d1556e20b955aaacb19ac953556382aa557aaadc8152ab5558605392d6aabf11bc940555b882a32744a7955b1b8e08a433583fb162a557c39f8cf31c021d0c6fb859d014e5422aafc1ab08f233cc6b98da106de0d5412a8499113a21bc44082e1071e021409a8930aabb029c0ff555b962e371aaa0d5412a754a4e3b192931011556638f827891df0ab41a688eeaaaf05540f055558f160e4aaa2c68d090e1eccaa2555380ba09daaa8c4870d1a201aaa7c15503f921ee3788266863f0c7c43d857eaa9b117ca6e878b10a624b4a9d554b818e44d2aa4c2ad24c91df63be85b6aa8f0f740309302aa8b05ec40492870419550e384886d05b1546e030827690e311641b783ff04aa0e3c43882e090d71bc4132442d88fe079c216886b111621e4a8d4385870a07d2aa0d2d3072154fe09a81fcaa7b)))) (q (q (ReplayFast.packedGroup 6 0x22421a844705fe1bc4399835d03de07ac40787550e5a166c06d8f8d12c5313638780890e6610d422382ff0de207bc0f693310c72110c32381eb0fb21f442eb8c4d04d20ed467f876903be1efc3e081ac989b1c3c125801127fd01561ae890501121ccc21a844705fe1bc499481ef03da4cc412586390c8e396c733870f264a397caa380250d9a010412e8e410bb2170c02a8e4d00b2501c72f81e90c82191c73b85ff1899015672f81e90c82191c878891d0f7a38f473b85ff00aa31362f481811af604ec6265547a64a1f5472f86410c8e39dca32c5ff0bd2296aa03c7d927f30a2472a532983de07b499884eb228a4c5c72f84ed1cb54c5e28384fb1f613dc672f84ef1cb52416482850f1ee23de41ae4f71920a07b40f793311ee2141472d52ed888e10f40f781eb01c64c5c1dd4e93821603f47494f8d81e203f473d4f899cbe39bc2b88e62920b0d740f681ef120a3dc472d93311ef30a647244f71854a0d7277cc04327852416482835c9db3014426b4905854a241267fc1ed03d201040b3490585461b5471c8e5500660a641468e491c9a241445186071c82530c7394905a39639dc37e88ac8daf1ccc9bc435d86ba3df436b8f6d054e394236bc08906ba3df436b890503d6253c0f681ef19f200941ae8f7d0496093478e82871e8933e625184a50a3d1b5e1ae8f7d0c82191c67c8f4523963e3467f8ef90c061b5c27584f909ce3dd236bc5ed1ca21b5c0f681ef053e3c7499880411ee23b6491b92dd28c933fe0f686410c8e07ac67dc3dd035a509c2ff43a983da07a431c864702ce0ea40b2490589d614142858f711ef21bbc4824cf985263942660d1cb18c7180c97a4acb8d7a1d6236bc6d50dae3dc40228f1c93bf097417f49058ab213321aece8503de07b41ae8905004a12947ba8e5100a2128c7b884ed0066277c5658f6d03a628e2565c4a51eea128c7b886410c72191c3ef87d91f12175c7c685ff0b8217a45254905920a39424eec9cd043e288a482c24b1e3a09341428f448eeb07b40f7940686bb02243728e85088e10d421e8011001e009c1ae8f711ca2141c3ba890515961af438787150e261c443ac8f45067a3dd47c682ff009e27741f5804111763b6441b81c900e52b2e7288f710a0e1b9439685151eea01444ef81cf147303ec03949df8a0e20cc41892e726c64fb41f58f890fa23e32482c6e50886191c4ef872d0a2a166c7ba92d9120a1ccc3b486cd0f721f6c3c149059d6215e47c2477586ba3dc47288507004e003c00880890dca3a147bc93610a722b2c51c87330d9a1d543ba87f10f2a3e2436f890494733dc424d86e50c72110c3238f850fb61f547c485d70f063e3436f85c10c0e1ddc366870314722294397881a95971c4c6318acb1ee9318e223843d03de07ac3878715067a038a1aec089088e10d402282ff06b92b2e7bc85731d61277e223843d03de07ac38787150e263e1419e8f750af2277a4eec1ef03d6039407380d91d610d761ae86e5097a145c2898f791eea15c49fc8f8486bb394402186390c8e0d742ac934510c71d6c3cf85da86bb3de428688fa8113111c21a830513ba0d747c08e8501123dc472880431db207240228f1d05aa07a43208647053e0a6c14288631efa3db47a291cb26561c547c686031df243c42f68bfb16da34040a08411199d218e72880451e3a010c31c86470bb60a7c14d8f7d0fbe3db2044c35d1d0a3e044ee80270c9607a431c864709561b6c29e856d10c60b5478e80411ca23b642ec8507039248dc2e18bc5115e31146fa8837011201cc028804f009a3dd47a28ef925e613640c990f090c718e432584ab0ada0d747428f810a7a277421a8447060a218c0208ed9095633e2431c6390c9612ac2b6835d1d0a3e044ee8027086a111c1828f1d1ca2011c4318e511e3a0a6c7b648638a7a1b6c43181af03aa3be4283804d01f650149b248638a7a07ac5b482851e8a551c0df8ef886bb0d744318e6a91f707ac4a7486386ba10d4223830510c60a947f84863852e3cdc375828b054209947af8fa10e2a104c87846ddab323cda1aec9dd11f638e4565835d0a7a569472d804318c614c431c8647268a1f6c2ed435d91f60d744ee8435088e0c1471c8acb228a397c169802703de07ac66095a51cb6010c72086dd10c620ec0478e3d19fe036a047c07701d6023a660c64b0c7212ac276856d19dd2b2e4ee88fb1c723304325863919f612ac29e856d159533eead28e5b0a2e318e14c8e66959723ec21a8447060a38e466082d318c638f407581171595318e0f58c6303d22fe40f780db0b3e088467d4cc185a610d422383050c9618e42b58e630a76041466046dd8dba0b4c121829505320e3472a8e670fbe39ca67fc253022e49cc19b959c99f318e432385d90b8633da47dc8fb06ba0a9474b870f1d2e10d4223830505160a5c1508e811cfe3a1c87886eb08260992481d273066e0a2c74048fb86ba277421a8447060a23ec67c8cff12060a9475f9273066e3f2e1458f5a92070a944818fb9008a3ed614b8f32920703f4278890299ff33fc1528fce9e4f14f4284936499ff0b4c32586390e324c6c288856d2b4214f467e4cf991f633e429d82a51fc533e632586390ad603f41698435088e0c14660c121159523ee14b88fa93b713ec2868fca91f723ecace82d313ba10d422383050c96) (q (ReplayFast.packedGroup 6 0xa842e34a2f923a3d3a2e3c7e10b8d20ee99886a98a364f3a2e3c05100520a2c7a48a2f106601cc35488a91076171a354c1af03de07b49988f9103d64d9425886a90b723b6467f85e31db606940d88efc945f20e42e3c08f1d6a24742b88fa4810f00a41ae80550112241418481390dca192c0f6863903de0b141678087106620c497393630b8e28bc9988567282e07bc0f693312b2e010451885711f2a3ec4771959520163f6a518cfc109ee3e948059595201928be32586410c72191c9c28f2100a2567499591cb1dea0fdc79f45c785420d72281c4a30886191c98b9378810f0d7402a8905061204e40438051009e01347a98f0526564052043c35d059e00a402a8e93120a0c2409c807305160a840438f531e563e5499594cb1e0a06c47714087893a0d74150828b059e07b40f785710ae6021c9988f171e72569c19b8eaa810f0d7416782c5120a015418481390112192c31c8567282e3f0404384f79e723e94a658eee810f00a40f48087189104de9958f10810f021c09e81370962229451f88188273192c0f681e90c7207bc0f58e971cce3f8c7e780291d2613dc24e80510a06318c1678f3304964cc42b3851d1f7230fc5178a31010e00940208ee9027220cc039828b054206bc0d88f5b0b8e3e7209cd2e7103a04e42584c639d2e399c7f18fcf1d26140c02884f70052192c0f681e90c7207bc14b8f3304964cc42b3851d1f7230fc6778a31004a010412e8ee91ade04ec0a0807326ee12c2281c1ed03de14e4a568fb8861324141ae81ed03de3b2473394ad06ba241402a8ec91fc6399c74981ef03da1294631824d004a009c3908fb90a060a5c79980411dd2508c78483092311508ea138f30a313013409281b100e620c442294ae9d93318c02a808923123b229ffc7950f05462637284a50e664de4390864b0c72110c3238c9b23121ef42b387830f2a1d527d4c24d2b3d3b2663180550c82191c7648fa9284e472c3019583121d3ea6a1193ff06ba3ea41508e869f534ffc02a835d1f520a847cc4fa986ba01549ff864b0c723b242b38fa905423e427d4c53906ba18e432387db0bae0a8470385c11f514ffe7648c631cde396c0f781ed094a093401280270faa1f6c64d92f31cee39cc1de85e30e06237a631d3ff1c9a01547318e3918c61c4c04484a506ba192c22381ed087a18e432381ef0512567472a824b2662532c2b38e5b1c82176429c85c32b3e0cf4737830f1a71567e37284430c8e1ccc36687df0fb21e0a9ffcc6300aa0d7432581ed0c72191c0f78e9305160a84ace8e811eae3d2499894cb0ace3d3c2ec8ed50a72170c0908b18a62f1e543ea87829f971c4c8c44c63920a0d747e58e6680ab241402a8e67262e0d74320864705160a849ff8f5b1f3a1c84a138c62a62f241402a8e6706ba07b40f79317295b4cc47da53179f9e399c7dc84f124e7147c47d4f3185423e722e3d3d31e11015602a835d0112111c21a86e50b8e0bfc7988e39262e52b472f8e6f0e0a07bc0f693311cb600cc223843d0af238f4939833d21e20ef4acf87d51ced567e39684eb0bd2237c73987df298639544538e40a62f39bc0f781ed2662111c21e87150e261c443ba8e4d067a01041878e411cee397c72d86410c72191c2ff85d90b8617a46a04f3186ba3cc402a959f0e2a1c4c98b559f86ba3cc42238055087a0d0404486e5295a09ec98bc28b1ec63d4c2bc8eac9e6310d422385c705fe015421e8f3109d64f3c19e92729e6349e40f781ed086a111c2e382ff26624c5c02a835d087a49cc19e87152b3e3cc4028804d1e0a174480ac2a11f293cc6798883126c640547e08fb10e0a4f9c02b8fc709663c0280acf3110624d8c41992e727da3f6c9f693e7201a405438284b300ae3c4aacfc71521e207b4320843d0886191c0f587df0fa2530c1f985ff03c2069298bc029005e3a2a798c1071e613e367458e8f1d4a39f402888638b8606022e3c08906ba218c2e3810700aa022443185c72b423e34223843d2b3e4c5c1a0559f80aa0d74ad192732b3d3e362cd85df1f1956c656f8b0b2b5f0d2c5684f8d86ba3e34223843d0682567e56f933d2b3d56863f095a0ab5b34bc63695ab843e303aad0d5a10112218c2e3835d2b3256a614b82a11e41568604487fb0eb54c5e0f59279262e253a431c6e50c72191c2ac85172992218c26445c780aa39bc223843d0b8e0cf49398e3d0af24c9472f45c786ba015404486e50b8e1d6c3ab86bd088e10f4ad0834104f5568639685df8b364b622e3ce5b1cde1b94223843d0c72191c47395471c9a0cf418795a12b2a532c7398e410bbe171c6a255a18ff6566621a844327f6565c02083b4aa8f10d4221871527f6565c87887a10082501e20983b491cf392414a87e11ca90156044873300aa501c4735425805a00a473f54078dca1d5c3879329901e1da2473c08900aa24141ae88e71ccd0ebe02083ae91cf1ccc145829705423d6c7998f9d049a1c6c378959711ce313600886cc80ab24141ae844703da10d40f782ff26624ca402a8c4d1d2e3ee401480fd05160a849ff8f5b1f3a3ff438d891d21e2174475f83bd1e12012c0df85ed00e620cc41892e7108a181ca128ff929863ba29ffc28b05423d6c8e58f9c9af71c3c3b44c4d80aa3134323870f086a111c17f80890de2092c39984430fb61e0c36687690e1e) (ReplayFast.packedGroup 6 0x19c27580911fce2aec0048027007a01040448e6b1dda30fc7e985151fe207244518cef115e20dc14980731ebe012ca5283291d8533be55d8e6b001200f474d80e501ce39ea61fcabb1cd601440208eed007a3a6c013806709d6072451c8abb00ce134c018851f1f7a010477685c31cd60724028802709d620cc973900b19de401255dcc3f2986019c2758abb1fe202447f385151fa639ac0288c3f1dda07240188fbd0b8633be3e88181037930fe0488fe700ce2aec7f88e6b0a2a3f4c0188fbd0dd613ac21a8443200a4fb4452936307d6402461f82690fb20ed261fc06701223f9c28a8fd31cd613ac0188fbd200a4fb4452936307d64024455931d0b82191c31c85d7299633fc7d081af051e188c7af85eb187d2aee55d8e6a987f12cc7864abb8e4a30fc7e984a507ee2aea61fc0310e4a019c269851e91f71bd4a5c403180ce02447f385171fe239ac0188e9b1ade04541528f80806302447f380670a223f4c73580510a2e3fc437f84eb03da190431c864703de23ec79b9331008a1bdc61f8eed15760a9c02e80611f423b0c7868601297217ac01890050bb617145244c3f91f63cdc37b804501223f9c0338e6b0a2e3fc41538269074a3e8247dc0911fce019c73585171db1019e67788fb00ce3b0c02f8c3e80cf23ec67780671e1a018c61f40679cd63b240b88cef017e019c7498fbd1f962aea764c8fb19de019461fcc3f1fa53a4e0f5894f0a0e39aa73dd2d91d8533be6778ff103d639ac287894e9adf00fc2ad938a99df02447f393251fa607ac4a78c3f89f639aa1b2c34506c91b7680287d120110fde0f681ef049a0194012409181223b0c1fb8d6e836306c479b43f787ee3cdc73581b1850a0a7c14d8f5f1fe233047d0409187ee3cdc0488e9b03de07ac36e8f81021e06c402f80d9065239ec7af41b18dba3e040488e9b021e07ac0d888398662037a0d8c1b11fa51b7636e83f79cd60fdc7af80911d36161441c82ef05163e021fbc3f700ba01946b78ec2907300f432581e90c7207bc05d947d0ac90fde0488e9b007a092c0f681ef004a12947e983f70ae63b0a1fbc0911d3607bc01e81ed049600942528fd3123a06c62b890008123021461f8ec319de02447648f5e812339ac027826d1d2600a407f8c3f1d860a3c55d8fa129963bb4048805f00b63f4c78681b100e620c49b183f70fb24022048ce9329963bb43758e6b005203fc0f681ef26623ef429c81f3038601cc41992e71072402c0489005058a5652749ce6b1e6e3a4c76cc29f1fe13b2602e8089145f0ca45174e93987e3b0c0428e931ebe4c2402e80549d273cdc73dc2851cd533be2868e6a987f39ac0428c3f19de01540328d6e99834cac38a86410c8e01946604cef987e39ec6774e8f80c23a161ee82769cf70cac43e8d6f8ae63f4a677c5752001318ea5c8269074a176a61fcf5f051e2aec3f08fa095773d7c1498ff0947f00240714a2f83de07ac4edc05d01c5241633184630fed240e7c2828b1ec521f603294a49077190432386a980ca21f2304cf39053e3fd22e3c5c71e8a0a947ad45c785160a4c7be435d85423d22167c055001239441678e3d00ba171c21a844706ba0c14a48959c86bb171c02a82cf1c7a017c02e805b1c9a3944223843d051239542f98e6f067a0c3c3ec835c8be7005c00c870f2b3d171e02a82cf1c7a01747268e51051a399a281c4f91cbd0d767228e4d1cbe190421e84430c8e39dc1fc86090be60f2468d42cf80aa0d7472f80631c8a39440328e4d061a10f405f8447067602fc16781eb022e0824557435d817e38e472882cf00aa002422381e9087a045c1ae80611c9a0cec1868a972b3a0a3414481f31cce3954a548e4086bb134c320864703d6391430082090bd62aea184c7330e3610f422186e51f524de43de83f2859f0b3c74280fb1ca10b3e08381011c7104e635d8024811f1c6c39986e526521d52043c71525c9015602a80871cc60d744828309027207b40f7828b052e3d5c41d817c810f0b3c043835d120a015418481390112171c35485391d1e023c28146a99f6215c42b98fc11d6e1ccc387876d066e0a2c7a745c7810e0b3c1ae80550a62241418481390112192c22381ed086a190431c864703de4cc417f94170b8e0a5c9c245c78ae20a5c79c45038a063a3a167c0870a620d744828055061204e4044844703da10d40f78e391cbe14e472d933105fe505c2e3408781120d744828055061204e432581ed0c7207bc04382cf1c924cc42b386a90e1e1ccc1258e5f0eda15cc71e83371c9a2914acf93f8859f021c16746a98b8e397a167c3091cbe0b3c2e3c5711cdd0b3e21a844704a60bfc71c835d059e02244828055061204e437281ed03de1c3ca0b936109461cb425e959a810f015418489db06ba01544828309027207b40f7808705160a5c740883b1cfd140e2b88e9e811f15cc4818e7a810f0d7414b835d00aa241418481390112192c22384350c8218e4323808705fe4e1437285711e721ccca0b875726c2140cace408786ba015448283090272021c0f781ed26620a2c3548f52810f01540f781ed2662021c014835d1d262414184813900a2171c45988bb25ce20e441b808f012201cc14582a1035e15c451784b10b7204f467f8a3e945f3f045178eb6947f13dc76a891d1d51171e02a808706ba3a4c48283090272))) (q (ReplayFast.packedGroup 6 0xdc3f08aba806f1f847ca40078fc2001c0438a2f1c7a190432380371c8a018425993e51cde023c2ff85150aea398a047ce3d0e2a4bd49f28e6f0af2397a01bc0070e2a28bc71e8037077a078a01bc0070e2a28bc71e8037011e078e64d82791cf6397a047c1e31c9205c472a81ed086a07a421e844307e61f4473983b30712023c0b680431cb6082e2e08d7c811f001c04386390c8e175c25c85130a2e023c7c440379caa07040b88435087a18e422186471c82077401b83f30fa239cc2ed83b50b8a0e2c5c7403782e219043238c9b1cbe18042f58ba2800f10f431c84430c8e39340038e45006e39040da820b1caa3b241f781dd05060f0403381452b4a17642e18ba08417391472081b51c9a190421e84430c8e1f6430183f91cee0f242f681d9174500de0038e451c9a190421e84430c8e078c76487d90c060fe473b83c90bda36ca003ce4d006e001c76481e38082019a003c1ed03d61f64a6581d51cee392438581e3077a082c72d83a9000e00e400481a50bc61f7c46f8e72841707b40f48043082605920f1c6410c8e07ac98181a700c617fa01bc4350c72110c3238e41006e05147648e490fbe0ee473985db0b8a0e346be4145808a019a01bce411cb6001c01b87df1d92019c00487d11caa39340f6843d088607ac1f88e77035a0f0c38585e3114d00de0038e410b8600dc24d8e4d048a1b9473986df0c0e2294455890b00a61f6473b870b0eee223c3c6881b071a1fc43978e931c91014e21a84431d920ed417893fa800f13ac27686c71cbd001601881ed03d60be400282530de2019c1788041007a56540048027008a09941bf800700a656947338e411ce61b5428294870b8622ac421931d121605144478e450eee39dc1f081a3035a06bc993405380a63ba474b8ff91f7207242e186df28ee48da029c2930a1e3a0476a8f671e9e4fb40e48eda800f00c400286f105e209941bf82f92b2a019c02280410bba009c004803d04a60d1c320843d0c8e20ec51791cb123e203430180530416001c75f8ea91d963adc28781e327d9082e7848f011da23c543048f12800f001c2f68ffd1f8e3bcc36a923703c74ba40a2400783c607a40f58007048e09244f189a7138e297422f820b0fce550a003c8191de6001c7524819809617740f588191dd23bc47708e7d0a1e1bf49f685c111be126c03b88af195205dc4144819800e3a5c7508e8b0c13143c9f685038eee209a003c1bf0096039c03b80071f723f14287941f268201ca029c6410c8e180c01395a51c8238e47228e3d1cee126c0a285c3024a01dc02985ed107e292440c400585f239ac3048e67145e38f4002883b1c8a472c73b85ed0c82191c301824d03da07bc0f5820903762d5c4e581d9004a1054021931519363dc44a7400585f239ac3048e67106228bc71e883b1c8a019472f85030dfe00141858ed8906303944188e3d00ba30fa418c0e510620bdc1b5483181d238e2304c2f91cd620ec7768609106201947e7805d1e0920c617c8e6b10763bb43048f33005a06fc02686410c8e472c7fe860319de33ec418807309d613ec2738fce99f74d8c1f592f31f9d33be17c8e6b10763bb430481e901ca30fc78680e701e63a5c7f182f70aba02e241dc1ed0c82191c0f58061096633ea304c29f1cd60be46778009123e182467f883b1e5533fe2b8857902fa3aac0898c3e99df013414f8e6b05f233bc67f8ed3039200ac251850f049a192c0f686410c72191c0f783f7004a4e1402e86ff1e1a015c45d883700e603940738a771cfd33fe37784a30a1e093432581ed0c8218e432381ef00860fdc012938500c21bfc77a81bf0bd6015c45b931d265a2a1426885590a4133be2878e6b0c82191c354927285f30be467f8cef1d8533fe72a8cff1ccd0be66b782530de2019c1788041007a009c022826506fe3a6c17c8e872b4a39547208e391cce072c4518edb8b8651da743cf3f00963a1c7ce8e971f723ba428381d301ce01cc41b88af28c614c47a4875a9d0f012c28782a71db63a1c7c881c91146039ca024f49886a110c3d083b49d3735bc004891f145e3a6a6b7cd6f1cce39341488e549d373a6c7ab8f491f320a9c7f14f579f4a0a9c7fa4f498aea3cfe75f82a71d693cde17895470eb53b267648e491c9a0a0c72a4a7783d207bc53b4f219ec60a1479c4f1781c6046274dce631c7a15d47374e6b9d3639ac7334827904e223a782cf050c1215e4786cebf053e3aaa782c71b06564fca776cf09053e3bd273dc32b1cf53b6672f85791cde1c6c9f94e9385e21d5a6b7cd6f1d253b26764829b051e3c5a764cf49050a3c82761cf9d053e3c82677c2a719dd3a6e74d8f5b050a3cca74dc293053e3c5a749cf9d05263d2273dc5791cdd39ae72682871c9135be153828f1eb533fe14e82a71c9133be733829b1e6530fe0f781eb0652036255dc5791d6929de17b80b285fb1bc417e826690f7105487841b1a69e06c236ec6e50eb11b1e372931e83634d6453b408983da07bc36386c90049019e178887a806339ac0d88fd300a200c47de80891e6e00e403384eb0a3e2aec78681bf0dba01cc14282971ebe3e0498480ef1d851b7603381b10062147c7e98fbd09d620cc41892e726c64fb41f586dc9577019c0d880310a3e022479b828505363d7c9958fa0836302240d8409182264b62044c0311f7a) (q (ReplayFast.packedGroup 6 0x3afe101928100764ea275dc0190d9a007c06e4eb786ea113271cce3907713ad603088ec9d630854946805b01b93ab62328397294d3aae01f84d09d53006c0d44ea586b2342a750c25d06053a7e1cb844c9d371a64249880c82c7058c1024e978ece1b32431c67110c53a4e0458e8b8b1654c267dc74319f53a1e15d91189d0302fc9464e7f8916113273ec8732ab539ee15d873c9cef123c1a24e73807a51ea737c4671185395632185649c9305742ee4e458f5e1f8a720c4b90bb938f636687c504ea0fc271cc441060d33fe1818307056e0da23e2c7bd0f8a1b3267dc08b05b933be1b8942c998321cc16e4ca988ce4a022e7c6430b9d177e28785de83c7141c0f1409181224bb261fc1e92b1d0b1e22c82c6977b1414a07475f80161d7a41fc7a7107d2e8637d945896af16b467a47a98b121ea255dc6892af529de120958a94bb119ca8a43d7825a0f5a15ac247056920ee346883a906712044194a4980ba4ff217ec23f05f928c601c9434945f1bd4aca49e38cb6549a4e5c50727d917ee38c85fa938f1184a9d49a788d6533a461c67129cd1fe60f487f8873f07ac4614129873e04a2281c6f30a050fde25283f692070114a3e44e780ca139a473c0452699229e95d83a305fd223e101958d016d218e940820300f24bf2421c161040920fe1b88163280d20ee243880490671a14a7048318f4e176a414c46b2a05200e05295368c5b029caa743c7925e201c401862d078e1c2240cc5270cb218ba3bdc18b09160fba397d28d129d182619e834100f2531a303c46529e60eca2f9c6750405157e24993e287a715442af864c87a30f4c21083d0883f107c20e88da825304a43bd45df8daa22b49f64503808651b227bc4f70a060a9414991248a0744c4145912889ef40b4817828d206d04de0f681ef026d024602f809089d31ccc221c7190ed10f06004931a875312e4291436580b6038a1aec1ad03b50c260548754803300649bf42fd83d207ac17cc239045a2ce213cc2211681078e0e48bbc826f092c01e802480a71444003c559257500160188005000e04dc2e381e3005a01540328007026e078c378802d00aa00240298269074e171c02e801905f20a9475f8fcf0de2110c323857904f23fd217cc007026e171c0f1802d00aa0174378800900a609a41d380190886191c7ba8eb10af23e1413cc7330e364de48e2878283c7078c7be829f1e39078e1528fb4826f001c1678e511cce00b47bc405380a60a9c1528f6c80a73cc47be40078dca001c125802d00aa006402987112802001c01682cf026e078c7c282a11f49078e003802d059e04dc02a803700ca09e402e857903c509e680a8f7483c73ad41508eb0826f1f64029c053000e00b4167805500c2018c02d80370be6240c09b85791eea0a2c7a941379d620a2c756408f8826105c0d3405380a6001c01682cf0e2a1f8401b40538fc21b94003802d00aa00241348019059e092c223843d0886191c1f9803700ba09e41a087330d9a1e643c14037806e0d747a2403785160a3c7b6402d807a0bf2003c00711ce3942003c0071e3a1f84ad4400785360a5c3f08f6c800b00c4002802d011e00dc0038761005a019c02081370fc2014a09bc6e505e2099409b86bd0f421d5a09bc6e505e209940338009028a00f4223843d25ca1e843ad93610b36177c1b24037805a1f6476487d100ce01040294007805a001c01b808f8fc23b2201bc70f0e661b9421a84430496019c1788041002209943ab959f0f360ed2003c02d000e1b947b18f2120220a14147806705e205147d284f7004e09947e0959506fe141c8068503146100b6003864b0c72021c01682f9011e00dc25280650a2614541fb8cc11f4a0a6c79c803d0ace3cda047c2f9005a001c3d787d90fa2023c03382f10012566201bc02d05f23f5c04383a90c9628bc31c86410c8e3b1c2758007006e509479c81e3053606fc09b8fa485f31c5448f832b00320184184827883c7012c74f901101ce4dd49f340378dca1c5404384eb145e192c32086390c8e019c1788041028a002413293e521e2104c7638fd720223bbc7e08fa50096074c431402d805a1b9438a808709d628bc00381ed0c8210f4221864703d600dc03382f1008200f40a28009004e09948788f37082614c49b095990a2a1f442ff83f3034a06bc7c681e31d6a3b3c75d8eb71d521c0c2f488a683c7012c073857900e63b8c7d888330b864c3201bc715145e001c01b87d903c601942748c9a83c7192c32086390c8e078a01bc087145e192c32086390c8e00dc75582f91d5614542ba817c806f190438a8087145e001c32381eb053600dc25280651936145497a83f70c06064c9e98eb50aea3e6201bc007053628bc01b43a983d207bc17b83a9022a146c01f856301750ea60f482f714ee02e401f855d0a3500b638a8a2f000e0ef464d90f104f200241958067005a023c1d48ecf0af23f7a1d4c0070e2a0ef413c832b21e20024033802d011e19043238c9b145e192c31c87d903c7078c14d8eab05f315e49c241e39d6a15e47ca408f9e72404414d87d91f4900b6517864b0c820ef464d871504f20cac878800900ce0184024808709d6001c31c8647011e3b1c79c8f111fae06fc1f5802d117620dc03980e501ce29dc74f408f8e2a0ef487880611936023c77a829b0fc23bf2047c3c5006f) (ReplayFast.packedGroup 6 0x31322d3c51f0b4d56ee096877ea7334e646f4477f8efe0df2a73c689018a539a9ccc23518a94dde24087b326ee4e64a8754db88b6536aacbd55f0292565cac054db8cba536aadcc229196556de37687acab6b07f43c581351b3d566633a81532b3156ce4748832ab53115c1fe89e325234aa49b4431da5220c72ad3c17b27353b6e2358eda9aef4a0c6bb48438ce211ac0558842ab4b0a1c86655a389024ddaad0c881071d567e12a8d0a872711441c9559b80820bfaaccc0ad03fd565eac68efcab2b115c3fb558fa13213e484a536d8e3a4db298bc2ad069a4c5aac5c2ad08b22082a73c76329cd096e22e825a85b321bc410838705b155ee9669120aab31de43d653e39c624f8c685555588da1132a98c66d0ada54c42b553278de21d5218cc42706da4c9c18c55478036005406e5543898a011aa9dc7bf27ad54c625c85a6aa4f10041e754df88fa537a3c0c7810b6a0df2a8ec36f0721545624492d0aa0717642ed87a3099953ee24786c30d921da49c2437b86f61132a7bc6c30d921da205ac01b001a02d2a79c78b0cb604fc6cf53778d0a4ddaa73c5270b1615faa70ce330ec635421dfc3bf0635533e0ba939aa98f0ddc1f954b98f662382a57c433280152b639f87850ffd52a638986cca94f09b405f833aa94b16c42d7837ca90f11347fec3351ff94e6e24087b3273620ca971c36f1b711deeac0818b25c61deaa3fc273067551f6375826886430c8c956431d8642108c18e547b8f8e064c45a887d0c0951de3758302a8e30504aaa546d8f461e5c74b54638e2a3b1aa26c663028254caa1ac5ad279150b60c1837ca84b0114a414d5da84a35742048d94a84b0ffc2018d68a8471e8c366541f860a0c04a0cc03d2939504e31e85668f2700f401d83b08f1f18f494646ab8f261aac3c7540f88a60b6274bc7651d2d0b7622982dca80f00240b3530d88d24c343ff5405876a01041d9540186820cf402e9386a7fb004c00480b6a7e3119c8eac15523aa54da9f6c543113215229f2c6c10e2e3b4401253e38e86384a9e9c4d90a411fce15e809b27810b3616687f2a77f1bac37383b6a76b12e497c53ab8dda1d5a9c5c061067d4e16127824d0679216642c83ca85bf4efc16f537f8de21d5a9bbc7b310114dd61b887a50f3238f29b0c7ef27e14d6635e8756a69b066c0ca8024a68f4d04030833a9d6f1fb475b534186820cec38d90f0a65f19b4997532d89263cca87fc00901b93ff603f941281db03b47fe80e701e643fa20dc67508ce106a994c5b50c994c9e13683ee9dab39bc23381e90cea15bc3fc875f1daa32a28ead32723aa0ec2993c3b10dea0ed298fc48b07e14c5e24280c50ec61a242c58527063d4c5623082dd277e096a73fc3711cfd4c361d986f11dd94a4e344929285870b0c2265303855a4bb21e3c48510ee0f1a0d1c05b034528c629b8a30a5e719b42b252ed88c2271c9df8cfaa5d30a748ef52e39fbe0fca96cd07f20ce0a7484352ab8c8a18dc2ec4fe78e1e3f9a952c5b50c0147868f091a32a3a42628f0d1e105260a7c8c552878d1253da47ac8fd11e949ce0c793b4a46f0d6c1a88d2ca3c341a4143907c8ed71c6c3b551c78d2e067410c51c58c7a0264041518985420a9414591eca2630a2484051198b661eec3cc8eeea1cb0634302502f8fae3a6a80ac4ef218140461b883eea01b085402d928ca01711940af80ab03f940264909005925e20ca800c63b04293ff681790e501fe44ba7fccff51cae0a8c7344ff59ca63dbc1538f7e81db40bc80d80ed212d3fc67b78f47051e394a7f3c71110190c4e1df83129fbf1c7c02e827a9fb70e6c226431388fa0f0c189947e9faf09bc203907e87a3222c1e84f218d323c827e9d2872aa13f1e24792aa82c719c40b14fc58cbe14ec3fb4fc1aab24bc413b80610c093e961b8825f20e21fb47d24fbd833a084a7dac319084e0f2a476c699092623b27d8c4570fe93ea621c8f329f4b0dc483884890fde38f27d0c18d03b53e763d3815d076d3e6638b87cc9f2b1d9c9a34f918e7e0b727c6c43b060d3e2634494fa9f0b00fc2ec4f8189261a6479c4f7d80b607627bccc9b0c09051e0c884db0c09050e0a3800102853dd631986430ad93dc61288ee09edb11942479537254a026405586310c6e0e7c7a7802495f318c457c4f678fde0aec226425f88ca097c3d283b2878f0f1c18d4f638312471a76dc0b11db53d7e0c1951e9eb7163c26a857c9eaf16b49e34f5392461fda7a7c1ed06e64aaa77ec0d71df93d2612e8159076d3d1613791e09e7f152444c8e928837057c20d4f399e6654da79bd3ab00124ea2799d28d00f23ac2798c06104f53cae34c87709e4311349468f1580fe3ac23a2d2e30e893c4e0a7815f00493a4e32f87431d2523b6476805d28993c4601d94189e1b09bc20191d69e13110421984471d953c1606d83449e03110421983b29dfb03540124ef582960092779c5210ab2147a778c215256606a2777c3750f05209e413943e9ddb0ecc1da8ee98082099a771ca6714c61b32423c7bf108d3b861b980249cab19b425c8e550bad3b6e33a82049db3057472048c38cea119c46187f925020e7c3af8ed5829e0092769c33d1d8e0d02161c5290a560b0a768c2bd06893b3e01f85229d874a0476182029d974b0ca38844c9d9300f4a484ec780ba43c2761c03b016d))))) (q (q (q (ReplayFast.packedGroup 6 0x240c1628053281a39b2b3bce4f2ceb0a3472956738a0a59c42838e68ace3092c37594a8acdf1c84032966d8a464c6a9abc02f26ad3aae3f787ed094a3aaab35c7eb0ed137ee2eb8de78b8237ea3a0cde70ec634aa001c741000623aab34c7ed0fd61c7c1f687ccaccf142c73253f58daa14249fa565d8fde1facb2e54a98fde1fb425294a8accb00f4177810f2751598e1488f609e4f0c3c69b402980521b44793537f8a7a4d9261bc7ef0fd230da9b5c7ef0fd6110a61bc2f126fd2fbe5f78e5d09f63eca5f7c4ed0a0e398248dd57326d509e613c891b17de089410d8c3697df324c1188beeacc31f0c2ff40599f2e01647a5565f9eb201647e6565d8e321dcab2dc7ef0fda092c25186f70d99596636c85c10a6e12bab2bd13d0b3252f2253c4a70c9959563799632aca72ccc3a18b1caca32b441aa8b0a8dc30e949e24243842a253a01ac0350dc2090aa0cc3a72831188e41185eb0d5a188c3c8890911a517e62fc88c8ac9f03942d1414383e6050ab26c5290ad5592e1778902947300a451c51b5837e17ac311490185de3b22433c53d006624044335059837641628d5d1b50b8246aab24c21f1961591e3068d80a1470a1485156459b8e567e30b8ddca15f567c6c150a3a14617048575643843e32e2b20c283210958fe84984ed212958f632186350bad58ee68187431c0d465e8cb907521560a0c8445197ac760a6c1479196ac7746c414291eeac732f445ed8617178558de150829b234958d63e38c9aa80f0054a0354f18cca53c2b19c6652515564e00580092ba92466ac987550fde2462a67c36f299d58c62478699289e08540c18efcac2b1e84b0a562f87fa1262b16c71309c158ae02e933cac53121c1064cf58ce233d2048d20b01211d7e0f4875e88bf115422f55d988fe57627afc14d1ebd3e262428f88907f119c41f45fb80c617eaa6cc447000a1cfc21a8304a96f1a34a5b538588fa5362304d3850c114e76240939c8be3121c2f8551988d654628dfc05b237d3706b148dc10c322eb2b14c61d0c2e2ec2b13c4811a2d581614c82812405348e23d847708ea348aad7c193019133e66e586111bcd04e667c81390a45117e22f96049327264cad74f5388ae3d4a7cec4171f395896009800901750dce0a58372ac47425c14291dcac071ba4b015131a262479c14590a2a2630a848985621a1264764147920ca43b487484b84f124414ece03093b281d703b407880eb01f2407ab0fc495089958763058dc2a02f042c08290169d571c8436645638ac63aaab0dc4b30bfd1cf614f828524050b06160873c89df428c27790a4a47b48f427892449c7338e42655619913a1262b0bc6430c6a176ab0ac4690ffd584eafb9210ac2310e421783b2ac1f006c00680b6ac1b0a0414b9084abdf092caf7560b8cee1ffab04d1e107423dfc7298ff985263d1a7facff91fe9581e03f844cac0b118c675416388ce058a73fc1eb1cfd3fe67fc82a1054a3e7aaf5cf13250146268c495eaac0700fc26755ef849e0c02af0d5e106b657bab00c6f10eb957fe54195fd8c322c1aafdc73f00090dce2da8372aa1f543c55655f9a576132440f86f3076d223e33b92d700f2223aafbd097051e4772afac6e70dd60ecaaf9c6e9099d57c6af88bb10c263762af8c6190c162eca622cad515c60d2c58746578cae194c3288c449c73011471c55c1a03a424408290a68f3711a43cd87fea6b73c04183501bab824d6c081810d203546268c495f1051a0a8c83f55f1a312421c14490a8a62b1d0c1569314a927028c012437386e6524aaf7caad06aa5782581c6550ca62c7a54fca9f160608dc6174a9f848208e454f55e59d36124c2fe8214ab5f26f4110899c932708b411c8992a9eb10bc40641398272134277ac03b1de92f9e1a791e085f31194a7a427985f209e417c8b5304662f9a17cc23f05f109e61138278a8c31bbc2644eab8dde3aaa74fd5af2bc90e861d08e9ea5b31fac1b89460a35f07641d281dea32b4654af691af050e0a7c96c55eda32a0a9c14892d8a35f41ac149918ca32b46548d7828305364b628d7d1ed050a42a28cad1af232a0a3c8394a778d3629dc0b78a9d04662a0a71cc465007e010c71c55ebabd6475c8ef82a720f957aeaf5909905224242af5c293051e484aaefc3fb03bd55d60c68600a023016c02e9010aae755ccaba8239045a2a4a561cac32bbd57a623381e91dc34b0c770844cabbf577c65f835715b12b0e1ad8ac2abcf016c0ee45f3814e17caaf2cc6b0692318262ed5e518ba0d4c55655e586960d6455755e198c20d5c55943cd88ea0f32a87c549157d4e5623e950e9c13195432986511c1129e634d93952bc229e2af1c63302655786113823f156529e653c822d150556be1a7835518b92b0ead783551585454684881c922a13aa60098ea896271d0c2308b12abbf0d441a48ac8abbb19c44d355db802a00240b655d98d0e05ec10654238f2e508aaebc349055a0c6aaead2fb03c1574e44583ccaba34b2c3fb55cf86de562aae6c18f04e60fd25abc67116ad572e3388202a60f018498341a391ce09ac378856481b303640d155c982aa571e20b81e0ab8b19c42ec55c3815656ee0a981fc87cf0f9cadd55c1a6b6407c0809096a1a703ec86955bf935a08d451150ff801643faadec00b0012036a06cc01b002a0362626c8fb0dea) (q (ReplayFast.packedGroup 6 0x3a361778d7b9af63dea6fac057005215cc7f287ef089210dc3f580851bea0c12517c6d500a61fbc3f586f51af63dec3ae8e731fd23a5429e8033115223f451782c5281a3fac6fac76b1eb20a4c7324a2f945e379e7cd82a71cc935ee1528e648ae700a455286eb10621bac02b853b0052134c02987ef0fda092c7f485730d9a1c4438a8fef1eb2597c6bd8e951d920bbc7bd828b1cc935ee36d8033114a4d8c9f3457380ae00a47f485731fd61cc429d86db0dd6014c0089491058a35ec73987459d2a14f43a280329af7015c0148d7b0fc23e6a6bdcf7b054239922b9c7ef0e1e59aa02bc7ef0fd637d46bd853b1bce14dc29c80571fe600b474c40579bea15cc29d8de70a6e14e40148aa50eba3a74b3280569bcf00a455284d300a6379a2b9ce8d0ae63acc1528e3e9d1b24747468f471d470a947274e8d852659d2744cec11d660a347574df58ae200a429d8aa500a61fbc3f6824b0c46400c29b8df51fee1bac522928f1bed37d629d857100522a9431190030a6e134c02987251bcf14646fb453b80522a943f787e91d463eec3758e8900523edc6f38df51d463eec37580291f6e2a943f787ed04961c3c3668ea71d1a14ec5224ea79d463eec375891d1ea239cc7b9828b1cb937d60148df51f6d1d763f787e90de20bc43ae4ea380523edc2b885731f863ae448e8f5105263972744c7551f7d37d62b98eb89bcf15c47e14823a64e3fa2019c03326fd188e3f787e9264d078e2b8900280af15cc76240298c46134c02987ed0fd2147c0148fbb1cd2014402b86f529864aac77587ad03c607242e183a703ba06047cf8fff051e12cc7ae40578c4600a47dd8e6900a63fec2e089cb114a22ac9b1931d07d646d47ff8f0b09663d7414787d71f3d00a637f80530052397414982a51ea23dcc7538c371f863efc5d088f126c60fac02b8fc909663c0a014c8230dfe188c269851f0fda1fa46fa802914931bd4a6186df874e4aac3d640298c46134c28f86ff104637d436a805300521bc461b8a4b0dbe39d477d8e428dbf0a942ef8f8a8053188c269851f0dfe208c6fa849d00a600a436f8e75054a3e2a36fc5c10bbe1f5c0018e788af339b41528f8280531bfc01490070bbe39b2014c6450c6e175c31184d30a3e00a42bc86df1ce915e60298de68053191431b85d70c46134c28f80531d4e00a46f38e748053014c744900f174223cc97380290af23a8c5248ecc9d131bfc2ef4df59fea395c61b87051bea177c7d54df580a6192431b86f5298639cc9558edd0ada37d474448238dfe188c269851f00a6192431b83fb054e0a441518ff51cba393c5458c3710461bd4a618e732556390c2b68e3b1beb170c29e8df4904739741fd8e750b82208c7238f8f89661f8a411c1c110453c9e38f8eff851e3d7277dc8ad287d3b4e006800907ba06a23c6c0530e4d000e36a87770e4e23cc973890927ea50cc257878d000639b2357c6af1eb93a9e3f787eb0ed70cac3b54a8b9cda30dc7294a4b8082528a382cfa3054e39b236fc2931ed1188e52586230dd61fbc3f6824b0e521b3431f84d30c8a1ebca3246239516292c38286eb00a61fbc3f6824b0e521b3400c801128fa188c7b98fc90fb20a847c9462386fe3a9c3e887d90c4612cc7f882a105163d2a311ced305423e2c77d81d30dbe17043114ed39f563bfc36f85c1037e188a753cf8f1d4e43c420982a11f593a9e7c7828b1ed52a2eb3c8c3714961bac3f787ed04961ca4366801104ce0bbc269863f0c8a29143ea85ff14b617a47e481bd0a7a3a9a525ca4b15161bac8dc8053089210fc9e7833d1a6e2c541a887e11fe12a2eb3c85a294971bac8dc87051496044c9a1871515163aee7c3828b1ec92a2e52580530fd62a2c6fcc7631c052a2e4a780d31a6d292e31f843f00a61cba382c6eb149620c461b802d0fde1fac72e8e3b1516166c6bd80330dd6014c3f784490fda10fc1258e710e0a15e471f87291d763b4c1de87d50fb639e473a85e911bd2a2e72986eb00a6112421f91b9279e39c4727833d1e4d292e7368e5d0db62a2c52587d51cf1292e73a8e5d0dd6134c02987ef0fda18fc31b864504961ebc2eb85ff0b8217a46fc8a4b251f1ca43664a8b9cba014ca618e430fbe1f4472b8e790bd24a3a418c7ef0fd21d52029ca8b2cf6596c3888715284a13ac89e80530c7e10fc22286451062532c0ae83f10bfe59f4b3f84fb1cf159fe27d8e571c9e17a40e883c3174559f67308f55051e3e5ab3dc05317dd59e63248637186e24042b64aa58c9218dc2b3802d0ac920c631b864510612a2e54580531cd213ec7e84a8b80a6143c27c8e6082df05bc53b8a8b161208c455248ff92164aea029c8ff00a559ceb38824b0dee3aacb33cf5d05163dfa485c6490c6e0514b25856a91ff143cb3896731f76092c37b8eab1eba13ac89e92bb284a242c47f8ffa92170e9c35748ff8c8a1e14a1083a50d5f0a3c7cf4053ace659c42758e691cba509489e80530da61e9c73a4053ace239a4b3380530d5e59cc72e824b0dee3aac72784eb227a16e4a12837f2ce239a4b3c88ff12160a443c88e57074e39d2029c24b2ce6397437b8eab1c9e0914b2d87191ce218fc25286370fde1924225936d1cf21be427580452ce239a42858e6500a659e473688fd0e6223743bb8e7511f60a4472b5679acb61c6473892bb0a62) (ReplayFast.packedGroup 6 0x15e39f85850e4a015c188c0030dee192431b8645257644f447f856b1fea5064525942080af1c942c28003284a1bdc12585211d56015cb25801880af18fc00184a304961bdc31b87ef0c92112c2c287250a424db439f94250ad652f4019d3390053000c37b80450c6e1914631401f9496176a00cc449089610fc7fa82a52c1100462b88f86800700642c280112ce259bc00180112ce2007cb338293054a3d1a011c28b1eb9007e00f80112ce2000c00c80530496008c7dd8f5d005e1b6c29b824526ca22941478f9f10623fec02b8ff700661c1c0144057894a1fbc3f687eb0e324b3436640339d8215d47fb40299f761b6c24d858500be00a47fb873110361ddc7ff871d2cd900a6198965c8047000c01182931ea1008e00c801f00061614552853705260a9c7a588310065007e2728011800600642c28aa5005200447e8801f1faa1d742b9401f80523ecc0088fd10032000c02987ef0fd64d5c97382a5052623cc7bb8f550ed62e847ec4011800600a47d9802f00321614552805304961bac02b8fd50db614dc9b288a911fa00441628310802300a47d9801900ae3f5429b8003005e014c36d9365114a1bac24d87ef0fda092c9fd949100221b3438a801f1eaa3f7414783a71f2d000e014802300050c463f787ed281a3f643878a450d99000e0148e610032161455280030c4639b202bc0190b0a2a94311403380663da2001c003094a006402987ef0fda092c7348e711cba1c6436686f51cea015ca2c88f325ce596202bce690e021bf47278e7900ca247c8e58ff4800700640298e691cba1bec0018e53062238ec02b92b4862300642c28aa52cca15d471f40038032397429b849b1cd21bec36887610e7e12942c28aa500a6112421f87e9088a19141a386ad10ce34fc71d8e1906220cf401e8ff500be509c8e58609106204cc73c8e75074a000c3c58d7886230d1c3b08449087e0d0443e8d3f06223a2202bd2e700ad039e5d088f52819015e4799458806718dc32285d70b82381a00cc029006600647348023ace2398200cc03300ae00a41ef8fd10fc2006200fc6f90e1e1c4438a8fd91fc23d543988777048a206a00cc0290af21ca40148f970a76092c3f687ef0dd61b3400894910046007c00c80291f660a841478f771eaa59e49848e73239a3af4748835f0a7a039c4ab4579a68612be7cb8715051e3d521efc0332ce23eec1ef84af1f3e0a3c7ae967110fa0ca4760804b04963aac37a8ffb1f3e00bc02981d3139622bc41b80ef00e512beb3880331f76014c4188ffb13961704455931d0fd21fac40b869b039e189a1efc0332ce23dfc7fa828b0d523d72019c02900660f7c7d9936b1f850f7e01983df095e4dac73844af805239821efc7250052014c1ef84af10623f7431b86450a3e37ea257c0290e890f7e01984af10624dac80783df1eca1c042ef43df99360f7c80986fd0bbd12be019936b054e3e9a019c0570e4a15e43708ff500ae15e437086fb0a7600cc25792e70d560a9c7c98fab1146530c76e46ab80ae14ec2bc86e10df600cc25792e7054e272c7c944af8df61b440299456806714ec368805328ae397429d86d100a618dc32292e7121200cc71d82ef1ce64f1437a837f1cea170435585d7095d1b8641186fb0a761b44029878d11e64b9c41388310d5222b472e8e75006650fc71d86e11c8522b641892e70a761b4402982931ea23da4019943f1d063b5c370c2ef0dc120c63f687e91491209e72986a91ff11e3629d86d10f19208e37d853b0da200a40298fb31eee39843a288ad00a600cc74882ef28324f147ee83a5287e3b923a2c2a71f2d12be25787431a0515e62bc82a51cb91aa631f86450d5115e602b85790a761b4439f805310ce1d141528e3b283239d424d86fb00a617040018e79051a50ac7274745868e1b7e3928ff48d5b0c2c187887d1c9d15e601482a51cc114ee01484e51faa398429d8fd1186e15ce1528f768a7730dc7bb802d1d221bc43f787ed049620c473080fd05163d5438a93cf0d9a166c4b144e5849659c42728ff30de230dc7558f7f1eba0a2c73444e58fde1fac22184e5186e3efc80186fb186e39b401780530fde1fb4125870505263d843908c9b0ba231341de83df1e1e401c0de85ed11bd139612584e51d561bc42bc44e589ca3d1c1498a8a89cb0a3475140578fde1fa45528057104512d61518f7a80af00a47e696711fca379c0148fcd2ce23f9425a8fed1f6e1b5402980571eb2326ca1383bd07be3c1c7f787770dfa1c9c47884e528dd015e0148fcd00ae3edcb388fe50daa014c29d88f325ce00cc74a82ef051a3dea29dc7010e4d12d60148fcd2ce23f943f687e904961bd4a618eab0dbe3d641488f9a80af00a47e696711fca2a9402980571d2a14ec7f484b51bcd14ee3f787e92c0112d67db86d500664b9c47987d71fde1bf4393405780523f34b388fe51f6e014c01e93c504ce0dfc37a8fed096a0e9402b8ee6896b00a47e696711bce3f9202bc6d5287e209c97386ad28ad00a60298029154a14ec02b85731fca1bfc36a8a2f1fda35ec3a28df51d2a4f146f383a5096a3b9a6fac029154a14ec02b85731fca35ec7f486ff00a61b5445680329af71d746bd4745858a14ec01480570ae63f9436a80531fd237d47f587310e8a015c01485731d1a3f926fac057005215cc7f28df51d2a))) (q (ReplayFast.packedGroup 6 0x15ea369c0850f5117c6245818b07a912a63d38e488947055c25144a5894a12a42f846d184aa0d548cd44ef89de48f485446c186fa521a35cc675014e0812251c4a309525712357c46f04091ab6249957c8d5719d4aae450988d20ed2277c4ef09fa142491d46a989263ac2311c4571829182622e92b713c517c634b95748bbf24844f145798cfe54ba2bac7d51d350e9e40a83a681d303a481280ef21d503a607d80e9207515ce293858b0be115c607480ef204514f681c80fb21d10e9e40983a7094a128c51b853d12c6167c28d453d94de29d41d38a37094a128c28d8599148a3cfc4f5853d0ae2263411d8a2a8ae319ac25284a9254e4bfc5038a5313c624844978a2b0452274c34995752a0a296c4198a148a7b26cc11a8a2a8a771a3c2ff45378d1e1802272c48f2af912d63189280895f13ec287850724ad0fae34a864c87bf13b427c90b6878713543a043a7878613b427d84a309f20e9c85b43d98a0a430a1e1c4a3094a13ac36086b9078642cc282872d21850f0e25184a509d61b0435c850f0a0e1cb492b43a789d61b0435c872c85471f3c2ff41e3891e4a320c0c5092029050e27f84ed2181039e247821480b3182c5294053a2625882019c6fd0a0a464a014cc491946087c6e9401f87b222c200cc6b31595000e0018019006601647cd801f0b7252f44858f7b00520a8c7f2402980660064001801f0b7252f44858f7b00b23e6cb2d871505123d6200fc033003201647cd80032cb6014c00f8fe52ce21c4438a8fcd1fde597c0c081d31cc9007e019801900b23e6c001965b00a6007ca618ee7039600a47f587190e361c5c7e6965f03023fba014c019006601647cd84b5003200cc02c8f9b003e530c77381cb000650941bf80532c96051474a8fe9174223cc4208142803f00cc00c80591f36000cb2d942506fe014c7f686d3003e3fac0738ba1054600a47f440e7803200cc001965b284a0dfc7f686d30e4a23cc48487910eee3fbc38e871f1eb20a341ef8f7a80b300640198003284a1bdc31b8645074e292c7f685db1dce171420b81c717a1007e38c871b0e2e3f34b2f801f1fdd00ce02c8003284a00cc2ac87a7297901660f180590006509401983a712060b1437b84a300a61fbc3f687a7297a14c438282a705221b44727937901ce39c2188c3112849078e02c8003284a00cc1d3965b0dee092c0f183eb2ce23aac1e143eb9cc212bc7e841e380b2000c01994c32cb6014c0f1913d297a145c2ad8eeb1cd23a640e5805109ca3d7438f8fff07d622ec41b8a3889cb0a3c73441e3800650943d3803280b3000ca128033074e530cb2d80531dba395c0f181c91f3e59c438887150a2e12bc7d68059227a16e40c041e38006509401983a703c63e5c28883118f4e44f20f1c0332986000ca1283a71dba395c0e486f70946014c3f787ed00a2078c7d683eb030222e42dc88f9297a0a4c2ac8f4b0e0a4de45d08fa683c700cc0019425074e078cb2d40338006509448180330dee292c31b86450bb6595c89e94bd0b363b6c20b816e8067000cb2d8033227a145c1888f9f1cd2139477f4311800600cc89e85172cb60c4472b82911c9e139638f87e28623000cb2d8033227a145c15381e30fc500ce001965b284a0dfc02985b90066145c28883111cae3e7c7d58f970da6014400f81e31f590c4600180330a2e596c188871f0a6e0a9c27245378006596c38f83c39dfe39a2188c0030066145c18840579cf217a4730403380065094b2d805700660f0c99c82a70006596c38f84e58522393a1e1c0331cae4ce40f1c71f05263d2a02bc003000e16e4b2d86f900a659c438787110e2a015c72b8f971f463e9c7d68f4b093a1cc41f5824511663eac36c877711d5015e222843f0e221c541f880570c7e19142ff8e4f1cf239841e185e91b39015e38a8711095e0a3c0288f6b03a60602019cf9f1cd23c9c99c4029828a3dea011c4132671007e3bb93e727121e4200cc0330006007c02b8019004659c4b3981451fe5008e001965b1faa3f440a287151eee0a2c7aa401980ae000c00f803300323f540a285728033008c2c280030032242c01494bc8033092c00186f71d561c9400c80578006007c01986f7049639b4730814503c5008e00f80030dee092c01180571cc2078eb38853c80af008c00f800300ae59cc7bb82a11f2d015e36f8023803e00cc00186f7049605147ea8fa32ce23aacb318ff2803f00cc2c280032cb6134c00f88ff028a078c3878520803f134c2c280032cb6509437b86370c8a008c38a8521227a3fd41d3801e8047000cb2d805700463dfc38780108047000cb2d805709ca14dc38780228a6f0a2c29b44e59cd21c3c27240198032509229bc5711ec9015e3928003284a0064b3b403380061bdc1258057006614dc29e853b1cc114f67298e691d5614f229dc03300ae14dc7348e530a7614f61468e4e8a77015c00186f709461fbc3f6937909c914de00180570a6e596a019c0570006596c0198537ace21c3c73084e58ae239c2019c033000616141efc52111fd0c4699c94248067000c2c2890b297a509437b84a30fde1924225863f0c6e092c9b6803280af1cfc2c280032cb6015c1ef967309ca148418844e58e1e1c5475d84e5051615c47bb44e58ae23d521efc0030b0a242ca5e802911fe015cb2d86f704961ca42908eab0d5d) (q (ReplayFast.packedGroup 6 0x39c66cb866b1d0620546dd8ba71b1a33749e5859d1b521524490892f1f12347c4668e709d07363466e866b1d0636b4100954f02ae18b423780851b5236ec32f85490e86149c49488c10a8a151c2c284ab29193a0e7418e99902636f2741ce831d313af63498a6f019e084a741d5651abe363466e866b13c624a44608ebd1d061a4c6424ebd8cd6363466e95651abe278c49488c11d8236cc2d58927119e24843c5865b0fce079c3458ebd112a36a4292859d0d56029c09a856709561722760c68f1d053af634581e70fce16aca7c4ebb8712152275cc38913c515ce0f385729d67032c02c4eafa51a40344314ea78c1636ca751c5b5032e180a09bc2b706764b0409b82fe9d3b105c0ed4e978bb63be42eb4e918cd63a5c2938e9119ba3cfc74c4e91902636f474888411a3d3a467488d969d3320546dd4e978b0a1a9a74ac693073d3a465088241045208ec6dc8c85174e1a4c1cf88289d1b3a341208db89d1b36f46d4858b10a20264055847b1b522844114823b190a2e9c53793e9017e3a263b194fc9d0b039411a8c291576337405885a2915f22bc44d4e838cb61a9c2c2859d0b3e36a46d085270e8639d6256853e9ce308946424e658d262d6402c82149cbb08946cb42fb8b52176a175c2eb05f61132724c69101c138fe03c803b00b138f69468e3b885e080a503c6bd08260dc435f86b3140d37ee334869308de4a0499f958d16b2085403c80589bf30adc968842f060137de02f84e29beb1ccc38c86cc9bcf1de42e587ac9bc71a3c8e44d9d8d1e16b4b304d7b830a063c37d4d7182224ea269ac03f0ac6134437987fe99e31cd403e852e80b3016493d4c6380b258c2626c0592b2530de02c95ea8f3701643cd4c1580b23dc25f7c0592ba92e8602c8ee096870164af44acb80b23bd2552c0591e252a2e02c942294eb01649a64a6f80b23d8a533c0592b2d296e02c937494a7016474b4a4980b251b2522c0591da9230e02c88c29473016477e4a3780b23b2a517c0591e1128ae02c8f6c942b01647d2486380b2218a414c0591051281e02c8e3c8f8b01643e249eb80b256224b1c05925f5242602c92fc91e301645a1483180b246fa3abc05927011cbe02c93788d9b0164366402580b20092168d31b0d7a14ba121c41326690046008824300061cbc1688f228e5f000c14e82a71c95139e00185e30bd217ac7a096691ded0e26457892085a30a7c72b420b9b0e334c3a18d788023139c1218003086e18dc22286450022395c72587db076639d41c482d10e2a1cb437485d704163972168c0031c96395c1418e4e8023139c008824300060b44791872f0a0e13ec7948fcb1e591cbe001863f087e1cbc984828f1e310b4616886e90e5a1c5414d82851e950b4631f843f05360a1450a8f4b26121cba008c4e70486281c3ed86370c8a004437485d705a23e2c4f58e531ee617042838d7085a3000c3ab8e57052a392a008c0110d861cb2008c0590fda1fbc8dc87e929521b3438a8011061e258c7f8830f089210fc38a833d05a21d5e001829705423c8a008c449087e46e419e87e9140e1f6c00187ef086e1fac5f788310eaa1d5c17f855d002223cc7d382951e7520c6224843f067a000c21b83011ae627ac484883111e128567c985071cad281e0018437088a1f6c1d949eb80063dbc78f83891f1500460088f7692c71b943ab44e78486000c79a8e6905363e7a121c7e1048639a40018f350fd21fac40b87d70d363ffc0e789d31fa2258c31f864509cd274e02884fb2879090e121800305320a94725495784ea1da2121c2431ca60a7c4ab424392ae0a1c3eb82430c7e191427c850f1c9e139c7304243848626cc727495780063c7c4e9824312ad274e001850f1c95255e4ab8f18848718fc21f872f048601741948e8492af392c13689569367000c149829f1e3126360018f3512c70a147ae495780060a4c78c44e7a84e139a492c7dd0bb5242e3eb860289cf180c273430f8006112421b82ff07461c1a168c0031c9e392c7388e6d061e0b44664483191fe191431b85d700063c64418830f1a69242632286370bae33c441888ff85020a5c72748f980063d1c78f82851ca523d66a587631c5923ce6fc8d36802300447bd48f180063cec168900291d704ac95988df885e4a0245cc05909120adc1b890711e9e07bca6c8793004a4044a3f48b3808a240ca4a948285b7095416d46fb80b2025ca4946d780b2027c8b144f5a14a42a427a90a6894757c4251413780b21bc436b405580b204dc02a46e1801a4f42252c58d1bed128e6ed8de30c1e2ed21d3c411293501661d38a6700b21b8451540598df6129452d88b309460162459ca2b074e299c11c89b291570adc45548b181a65602251c4a30df522be4978f88915b0adc1af83409157123ca6a48a98d2e078a37dc3a70df6299a452c0a505fd228e45191a523620a8483a48a3914642ac14b9214914758dc14a909a8ebb24943ae829505320a048f6475d8eba0a0c97448678316077a420c4850ec60314943483180063ca42e08f3c8e0f112438348278152159a411c17d2c1a588a40dd2cb0a911e4614b82810532421a3c6c00305fd1dae8c6919b051641aa3aed1d7050e484a0f1c0d303c51d16ae895508e0f000c180470581a6513a37dc98d047e28aa37ac40b0c111b8611689d28dbf13f485a46db89aa) (ReplayFast.packedGroup 6 0x1b2435d824f04960c224b9c59f271d23a65318239135d1dae1b795a6828710bc47486c90d76050c3b586772a2217cc3ac87dd0ffd1dae0a187e10ed6093412591e08ed723a440a89931352289c1a789f4828710bc474824d04a2092c3ae87db102a0ecc4b989930916050c781824d04960a5e3b58281052e41fa4b9c6772a223c4a4b8c22d139d23a64af8a2712e23b3440a80e50272261c120848f0916124c1a18a0113e6283c534845106a60ff49b4889b125e23a21c9c3fd06de0e4a4b8c815128525b63d08672928756fc07282412ae123a67c489f28287282c4fd840313f104f62db94d2827304e44de89430482273209cc139045a08ac4a54139944608a44ae4021885e093c12588e9060e029408a80a912da264c21786c30d76003c00b8021003a124c40b935109a204f409c931b0286285c5198239134104f612587e10fb6584409e48e991d21dcc4c9896d902a0ec45134969a1060a1c861493d882a51ea474c35f068e1dcc4d78a27092629c422a848b08e627d45088f89080623a23b9c6c90d765444941875487633c8c4d7821f139e108c20b92db10260ec22b8d5fb2bdd0ec653889af07620fec535821f046a273c4af842308aa23342b889331f1227d22b8c66304a2092c42689230fea24143c2873f076e0ecc09a846503ea021477383ef8b3a3c221d8ca6b135e0fbc10f83b12a0a273a1d8c9af08460fbc20b821f046a29c423d83b10ae2257a1d8c66308aa093c128824b08ca0ecc1d88785026a1fd4311892b068e20b4a7682fe8ae311ec22a85710932287c46689ce8ae3226c4978a111066295a1f7c423135e1b0c126801700421b2c12885710f9a104c76a842f07de06942118ed508ca1b24361800f003a08c411a896d131e24f479488cd0ee625ec05d89710ec602348834571884626bc22a8017004215c40d48231043e3cec4c78973130625a4247883312e224ec1a788a126d13cee118821f12d21a4c10a4571849a104c2b883f49e6b199c9c74f298d263102793c465060d26561438e4e85330a0414c920692db25b411889949e47262411889ae9e271b2435d846f0ffe17cc3ac4987930e08ec11f895c9e1f0dbca794987927a09044c34f078caa3ec277ac1eb1de926a6126824f091e26a277bc67f100d3bd63f5849325851abe33b86ae943f27d44f3834b144d27763b180c72a8926b64998f8892ff167c950413d801e00840b6813d03c229044bf49a981a60cea4bad1d1051a46624b3c7d507e104f6211813d1352261c4b3823912e926a64d48993932627744d649a99dea182c0ec818d143e08e44d44ef58d921b0c35d86cb1dc504f609e824b1dea073c81f82870506412c3f090449deb09340e79040949f071c0e7903f20960a1c8204a41838e073c0e89044934b071c0e781bb2079266626685d8861357bc18482fe8ae3093400b802104a2069498f81a8884726642b889a5144e089452042dd925224b443988a105ba108c24c4a419406102c228881312be3bd44e78a71119a27d41a58ef8934b15c44d78231144d15c62b88988933710dc94049998ae2262411d8a268ae3204c4cc8f071dee039440a86c30d760934125899b0b321cb44d7928306d6289c2b891e09337289c535835b1406102453889af148211ec79f860913ce4bfc5274999902a29ac7838ef7144e0d6c11489cf0d2654149dd92a1133626644d284751e170ffc3044f098cce5422783cef7046a289a77ec6c90d764a0c23587552bdd15c61ac89e68a7b15c429e4ef7944e20545358ef712be3bf44e74f03849a092c77fd19b23ae0a148484efdaa0a23344098a03142227d4538834f07fa3bee22b8ef9915e4da277bcef70812280a77bc21f08f2257c77b8eeb88ae126444e8923140626bc3048d8d1dd6293a77bc9af06aa3bd66c689e69dd718b4773c9e70a92290209ec13d027e2662772d16722c1282e1ff8409141526764ce821f045225024cec99d043a252a45ac19311693b863cf928a9dbb17fc30087af02e2548a76bc6952a753b56007802104a2092c1d983b10f4e059a766c1e90fd211bc96140ed86de549a075c0ed01d6405c81a80fd21cd3b2eb298ad09d931a6ca608bc8828712bc0a18ec587be42ca760c4a925763e7275ec01300123af2753c37108220ed274cc7e50cb62242741c48f16b11606341858f09aa160272ecd971cba36e4741824115f93a0e72e8db91d06365c74c8ba72a6e4b5caa78d5f1b7636b44f18921125e08b46428ec11a3e3e246de84932afa3a9a760cd971cba36e41168c851d063a645d3954f1b5a22a47534e999cba36e411f8d969d2311ec23b8dbd0e0a347a741ce5d1b72365c5088e83190a08fc1208ba715fa027c0528093014e29bc66e8da91d1a347c1a5858927c236f47418c851b2e39746dc824115fa024c11f8ba71422027c5378e8d1a3e3a44088810f01c21d8c9164e919cba36e4abf82111b6610bc100860b1b593a3624780d304211aa634c86a89d0739746dc822d1b2d39766cb8e831cba2bf411d8ba69d0b123c7324e839b2e397457e8e8304523212741c8131b7a397457e8d9727763a0c217848f267e347c55d8e8519ba16647464e838d26204c6de8e5d15fa28445ac8215201a060c4148cdd1576347c51c95991d2236a2738c34b26d1397674c8e83174e39c46d98e5d190a4eec2cf86151b41)))) (q (q (ReplayFast.packedGroup 6 0x128424f86591e7a27440f3868d112a22f478c8d8d0cb2254c24d849f146a27a42c3853f0e8620545364f199e32274279ec9d1043e26c2791c98b04762582508c18d27921f5c0ef49539026254c2cf84a1093e3cf434981e3271e4eec53989f70c9e26c43f386891f120794a7149539452127c4a985850b323cf47918a43046a26c44098a731e8e29b4508848f108227da7a3c23513621a4c24f88411e7e27dc4f4848f1d0608547a0c66b08d62144545928092a725844a982351451254e4a989b12776274279ec95313a13cee7c4868929c53cb62a48743125223042a34953902a254a4d5ca3d2ac226aa791c59f12c1267e4bb8a1d2a72267a4a9c953044a28a278fc66b0d4d254e4a98a289e3308a44b04f038cce4c024a9c68b043e08a453687e503ce128424f898b12c226c42cf866b2aca1a9c502863b1e06196c4a94f0394a23c0c2ed8f138fba0782781ca5102ae26c277ec13503c126d64da8a470c5a259277ac6972a253bc606280c318d93bae4b182189dcf0ba405b450986e21422771c54b277223523a3c49f094222422d7c66d0f3e58f42eb92f30b5e1d1c3664d9598fa2bdc1158d949d9b017c4874ebd8dae516c0414eb382921b5a757c69313d60852751c55928c123ae0f488eb0c99223e237888e9d0b17b42f4917a9cef0af40414e65804a05940b580992b9538fe23582029beb0dbca994d7b856e0d12631c439258d313685282892105245e069833e91af235c48b4befa2f617a48c14acb8eee51ba55ac6ed0e6a1b32007c00f1d652a960078ea294d3003c5344571801e15c2545c00f1c7d29d60078ebc94e3003c6bd4a6f801e37d2535c00f1d09299e0078e64940f003c5034a63801e3aba45cc00f11711b5e00786d68df7003c37d4059801e0162529c00f18c529260078c4c948b003ca54499d801e26723cdc00f0f3528e60078bee9457003c5654a27801e2a92501c00f151527ae0078a74939f003c53749cd801e299a4dec00f1399262600789bc92f7003c5294971801e29224b3c00f1489230e00788c292c7003c51c495d801e28aa484c00f12b9218e00788628f8b003c3e248f1801e27aa474c00f12c520c600789089053003c4784773801e20a23aec00f10611b3600786cc804b003c0124251808a23ea126c6670d4e18f431680a7156a0fba125c353046a2cea09ccb051542087c55b400f801e0934128824b0ee61d74474842f12ce04e44bd8a268273289c09c800f0ee63c0a474ca270272003c126824b0ee61d741288f030fb610241d98a028ee71dcc09c8a268ee7003c126824b0d971f848f046c983fa07fc2178631042904e61aa81388d870a2414a90668d771f7c8d34423836a072482b43b18f7e3a6a184c4852531093e2cd8120804319ac9e5401da5a60074902828521ad007614f82872111005e23385f2801f003c513801714c623a41168ecd139e123c0104017902a003e51383090d921b0c35d800f049e005c365801d12e21fac3b98ee3076236341b1849108451dce4b88a2706121a6c11688e9139e1dcc7734971944e2624474898914c653dc51383090ee60d8c73b89709313289c538847b29ee0c241d88d8d06c639dc4e78a6b044a2622535ca27076207c45358309068e559450184091dd53b9e1848ed58e0a0d8a3b9c7731da939de126824f01a639da770c40309313b56127824b014a3b524d7d44f102d0086184802106c5257e23085490e865402184c95f144e090411a823b14c626bc184898888472d0c2114ed588d60c1a759ca8b1d453ab62d693d72c6a1802755c0410bb93a8e338890925153a1e64d961a87d3097460a43e387d20f8c2264e4b8a261dba25ac4b5042938e6407875a8eb31b143ac40d980b638e406c4e3b8dee292a71cc0dd041e581a6fdc511077518be32f85270c5d33ee3a193ec8ac307a434a85ad0ac22d5a678c46f2c1530de10982110c6238ea614c00d001206a20d9c125078a06cc0bf4a6983da23c4a6c4a5b826a07d252bd2cd0e5d26f620989bc9467200ca8c42eb80060baa252c589094914060f58fc687bf13ec1ef41818a020602517c401299d173e31d85ce9447000ca504a1f8006521245ac4151169285e3378ee0942b1a5c7514a119d9a37ea01ac38d0069283e3469628914b10ec452409180be0242505ce5d185115562aa8cf08e0f10dc3834a01849a3aaa4fdc74b1d0d27e60018f1893eb000c79649f38006392a4f7c0031e3d0b6622c82d886270c5c18949e7a01a3bc218cc4210631273638f93e4878f1f9c1e348c38ade230a4dec48914b526a6342939c9343518471c499d88ce30da4cbc46328e1264e3418f5a931f118467d498780063ab24aec4131429252e24292928b9f191c2e749438d3257921d0c003074125061fd95ec914b1124517437986f21e0a2b8d3df1d66513a254cf332a9d050e7ce8903095104e61a389e7028604e2184d565084504e62b889e7068e3bf44a08309114a04e477a94fa92830d1c77e8465114a261c1a38efd0846250c4ae894b047225024c3cefd1352108c4c948a5932e27bc11c83b113e515c64f3824f04960d1c4c388a5131e289a0a1c46d0ae2050a4c7c34711d226bc1d8821f028607ac4e74987930e289a09cc139133a0ec44de4143849e09440a18982930f0d4c4af49838fd25552452c46b114925ee2018a108613) (q (ReplayFast.packedGroup 6 0x27147a98958928f182c4f189ff0d5a26e220fca47138628ec356860b14791076350869d0caa1f9424d84a1093e25e420e8895117a150404289e8883b107c34e86a112f21954796873f134614c40f3894712ba27540f38947297a272401f8099083a3d8c4e2441d8caa10743fa878513c628140aa898092bb27844f689b70c161ab44f24947a5fe251c12089d6883f1a7435089790caa268c3f2849b0942127c50e80850a8222f44608895083e1fd43c292eb03ce25744eaca5513aa182c4f18a5f1f0e28224aec49b03ce29440aa92a71dbe18c42e289e1138a0264401849312ba3ac2528cfab14a12876350897913d354dc7d5954f14a115c6249857092f319544d1849b093e24a44608541010a553ca9b8a510caa28144bc813503fa11ac4f449c9aa9e52f4a9b81e70caa272450e89b7137211aca9f8978943b182c249957d14b12726aa789e1138a11ac18393e103fa0ae40a989ce9303105c1db4979893612843c589e30b934dc42e4495b929228b4356895b0d0226fa4adc6ad0caa1f94250849f143a286c4df92830ade079c4eb89fd112a11843c589210fe92546ab480248f1f256c3088950885310a43c7494594b2182c528478f94b21e3c4a2860b0d4225e41208980928f4bfc100954f128e27244db49559476270c4aa8a438402553c4e4c431085e027c0498f769303290c4d189e914a257744b04979943a286c97f89a313ad2516309898a8f1f2964308860b0c261e3c2d88241045625e44a289be92f350bc50e815712ed251652c86130c22182c3c785b1048225dc04d80ad139e25241008157143210bc80093b48b63274449f895109720804acc954f19ea2534217809b0c7616c41168025201a25123c7c0a70f1e27241168a1d2a9e25da3c7c5f3085e029c7a9898112f2254c2cd878f26a53d4e35580a70cea3d4a4e4c9bb2a9e25aa4c2c6550fca128424f8921112a079c4e48985014e256c1208a20930b19d4a178a21047e09044c2895b1ea756640a48f529e5b126c250849f0a7e2304494841f0fed27464ad860b12b126ee4e4860b13892526510860b143910a67ce867f0caa1f94250849f0852080497f954f1eae10bc22780850f0a55f43fa8921112a079c4df8f2d014e09044a244299f3a19fc5288429031a55f4abf86c9085e11cc2478f871376017c06e8079040618cc4a493c8937719fc30289498f5e2014499892313c6252412089fc885310a4ae4867f0caa1f94250849f1376278c4e88920937726e41158948885310a4467c15506e654dc0ec81910dad10a633f86550fca128424f8425112a24844f189fd045a26e2212c49b0942109420e81e7085226e44df89e30f16248449388871106233c2e4813503c207641fd841502e218241c889bb05020f2a4e8c89503ce27427d5c9e314093e9e120822d12b22714364c6c92afe054c0a48f6c9f3b262c30e86191f3a29427d2c61914a13e7611387f11f3a3e8c11f8a189f471a5c73785ad0ce207a47d1928b250217640ff87a3085e10dc2608de7042a01f44784fa38d2e16b40a881611f3e30fc478802509b63bd27cfc6970b5a19c40f48213251a38f4478843f27ed3e7611f89be9f3702fc156830893471d0c4d14f9788d65432364c18d2afa55fc3648439085e033c94095e30dad3e4e34b8f6d042638f404988f09f1730fc7aa4f87831a055474e4f7f8a920d2c9484f7d8b6a065c0a794389ef706140c786d69eef3d7c7b689cf04212836aaf814925ae0214ac6849b1e463dbc7bb87b3017a28327bbc49b017a291a61bcf6d186d3cb624d849f136e3cb44e14f738ca2194c51d4f71ac761fda7a9c203085e3db41088e3d03123d4c4e74f6d819e3db27b7d5811eba3db606580249ed7055c10095992a9e10c404d8f5f139e00942178f7d04213da6247896304213d9604d8a530d513d8e4e793e09ec33d74245867104224a340ca863d0dae3af47aa4f5d819e55da7adc953289d3d5641893da9ea718f475e4953819e254a79ec46f0cee34d435780430a0613443778cf08a13104c2844f358cb22992791d3e125ae557c545944e946b0ab418f49f78a521b324d1c49b093e197ca9285488cb319645144943a89e482c4a14953819620c4355484191d2009426285d88f571eac3394659908219644a989a3146a27dc521824dab32093251ac659146a199c5214a3593ee4e3c79e49a39082262c79189f71e6a28d432c8231134528d64c58a351e4708944e84a358cd627dc9c74a139ea624ca4fbc6590b3a290a4c9c0110c9921064b08f23102629cc420822913a121064a98a350b1e127c3498771142621044fb848f1d0655f405f8a591326232c4194659902619624ecc4e109c61acc00484cc93831334a7848db80c64c6a32cc8151eaa19644e88225131519667aa865914e63cf4aa792ff010a29b44a9849b11b627044db858719f5236e32f87e712a6126c250849f03ce1a3444988db125623042a485410b0e27627aac6930cb214c44a992a11eaa168a7acc71d07753d562c2849d093e23344fb8a731f121d8c34494fe9e771f9c250849f1e753d46235885101324a040558a6a9e330024a4b46598cb2294429889531e32258411a89b11e97168c9dd4f47a79218043e183ba9e33254c5398a350c36262c23d860d119a127c4fb8a592afe02fc2c38763250d19665398a510fce) (ReplayFast.packedGroup 6 0xc761158241192a03660f586972b0a0c74235928301b2123c15b928d042a03544ad88f10156402c0fe8e3f008218dc183844d28ba49da421c48512990e6e020830681b32834502831d250611acac2869703d6282411f8a7d150e2a043298843017e288454887eb09263c8c9f0900d151e226453f80d91e6619f42c4852703fa0e6c9d2873f2b2a2484463857f14531d841d848998926298c5448f2311322a3a421d585150211ac34b928d0426210c21d8197033a2a2450d80252b1a02ac8058a8f03fa29fc3c5813506de0ff46cf4a2188ee4a0c4aa8a86943b11ac3388e3f0a824a02504c46b0d2e2a0c5048b0f0926298cafe4a099506287405f8ad92b0a2bdc23e92831002282250ed58515ee1a5c9468213108610ec5838a1b11e256348058b0d14322b9a50dc099010618d471f4a1988023c3a506ca052741210e4218f9e94132b64587894d1609281618e89ff13a255fc356869b0fae3e84ab48149004a01e496b881693ff2744abf818d0c0a28549e4805f0c66009403c8e3e863b0c74247957d14ed27f611c8aa6863b0c74120823718710c7653b95852afe02fc35689f1152e2a7454d8aab069e09bc18e49f184722c2a18ec763063a3e223acc44d025249dc67886b70eb127b600a800902d527264e48815009127a62cc84b90a350ad615a87088d630ddc1fc42598156009212bc25704b21ac24f2c74f0e921b32024c04916560d6c6f249e1891e0adc23589d1096a3da44b189cf238a4a3225ac183029212d21e8c3d1126901260248e2a9387199c3518599132526ae8898109204d01264d589c9009237945958235138627844f28b2a93c31a4c247928d042a03544e7959918a1270e59582351656279462889b9138526ee2178f3292df3b3c9c64049965601244dd8de4809327844e489ab165601244b78d06809319ac34d81af16564a0c3b980491bca08a46588693271e06242d193e926aa23d4275805f03be1f5c1b49239287a48924f2c2291961278640989c893af3da431d81492861272671489c91bc9261623d898493ab12f42b449d188d6570a4e4c241165523f647e940c9387341c79f8e0e904b270c1be46b1904a1ac242ac85513c52716a12856c85c70b8c176844c93871afc36289bf8eda3a6a4d5c9ab17a926ee11a8c50937319ac7a848fd91fa10724dbcf8918a523767c48e2c883b107446e46b1883a1ac2412c41d1049207620e881c8f6b10743da49b5857227aa4d5c9ab1bc926c62358960935708ec595425b8cb61e2c12d49a38cce1664a90499fa97e207c498499188ce258216cc9230fca56549b3862b05b1262e1bb8962930b11dc6a7498188fa03b24bec9630fe525e61b7939492ef539c4658f8892df352c55d8e2c92d70dc43bd4965891e3a0c10a818312c52586335933f250200ec4aec48b1d5e01e45ac495baabe2a2c96b48998f160dbc1fe8d9f026a3ccc0fe47a991321ea24acc0bf2af1255605f894d8ec61624a7e4949910e21dc23a834f04de3ed24a3c6d72b75251625e9582927f19b437d84c528511e9e38e87a6883b3cd420e823914511e9e97a93490f1f017c2af47478f861eec366469f9eda4a3232cc74f0ffd16c60c68ed6840b11ac05282048ac3063c34e454183ee05847cf8a8b10c6017c77a44a18d2e23c410c441d8cb21074532449fa5620e4a24dc7a71db110764d885b10ac216c44a2841d0b62126c536849f094208ac4a7861713891286aaf81492b1a4b5c0c6957f00f2009424ec05f0939127e20e849b14da127c1158241137d127eaaf818d25ae5634abf814900f2009426d849daa6a55a224dc41d14da16c42b085b1093e252424f894d0cee4a9c96b955f035e16c424d849d2a2255847598f3d298a267c4fe89d70c2e095450c84db236d127e49f85b10d3e127c4b0955f25ae1b24759878f1f4d127e4e8955f25ae3acc03180652abe544433b92a7298a558479e8f7325ae021433f849b0d4208b44dd8e8d093e396479282851e99127e3f3849b0942127c44a8f3b117a15044f8469f927e19fc3f385b10936128424e849f0d3e274496b9561010a3dcc79e8faf0e8e2254350822d126622f42a089bb0af228344d5469fa5ae0214237869f0d4208b44a385f312c1251e33f87e70936128424e849f1e7a3ebc3a38895126622f42bc85410f5e43944e1493f94e610744078a6c8f1f185c26d894e8d3b026c05680248b63107453685b12a72262a2d8c46f0ce2184c11f823d044e56349cb8a21137e3e4c4a644298972166cb1e8566884b0804217957c883b10a420e84250ac33e944c544258fe21a84212861d0c2608fc1138a1914423e8c4df4425932225dc116824112d624fcaee8f5b12de268c4be441f928617fa20ec4290caa1f94250849f0d3a10743c78921112a079c4a382410ac2107c2b789590c1626142128f530d5a25922b0c9470482195424f84a10fca1a74214878f124222540f3841d035e16e4100954f12ba255421b85610c5a261430885b0928f195424f84a10fca1a74214878f124222540f3841d12b6553c4ae8a1b137e56643168f648f1f107432a89470402055c22787f50f0a3d5c3c78a1b144239043088a188f1f251c0ab86550402113c3fa87851eae16e420e822d048225543168e410f1d25764da82411459251e20e895b045a090420f856f12b2278c4a38a0892b3))) (q (ReplayFast.packedGroup 6 0x29ec7c48b8d126624ec1fe89231142278c5a98bc52bba2da2151c6192b0a03ac691823f191626bc7f7824105462a444aa87808547561434b8a7b0546253454780cf0196218c7aa842f013e2d8e4788214929b29ecac28697129a02fc9468213085e10ec0cb819d0dae18740fe88f10082045c1a38b6715363e2449989230a92565439f830716ca0ff45b14b6788ae2a949b488af16cd25365b9894d15352dce552894d16cf2eac5cc8bd316e61e2c1b7846b014a54fc6cf42a397522e5c5f183fd08a20dbc4a68f89017e24d449d8213111622840b88b6681d7186411f8c8b135e56141d8944f01d60a8c3b080bf14f62f245ef8b9517a2420c98789e2935f561434b87e9135d322e30c8bbb847e2ebe11c8b4896cf322c9b44b5388a639c2582c6970b5a2a3c61f80cf02223d52552c4571efd186630c8783942e2eda30ccfcd0f061a6cac280eb0c32205a151c69703d216b43388fa30022193454780cb019e0b441518aa4951f19c434b8f9f013e38f230cc6970926513c9f0900d0196065c36b8f550c3129ee34b8f7d14f6027c0498f6d11e2084a53dc6971efa13f461b88f11eda1872504c82906091e0e4078a090f06285e1138c9494131fa434b95851f9a26be33b92d72b1a03ac0498f9311e223ac2da855519e21f3c3014999846630e23c1cbaf16f22d4c5048bba89fb119c0af81fc81d71e0c07580d921fe4ea453b92d709f91e0e07580d914ee08f4120888f16ce2ebc5bc88ef17711e0634b80d9251a10bc3c086711f3e002c7614781951e3c3caff823f14f629f475d8a868d5f1624582461da51a10ec3c18e3c8a8319c42eb85d914060b0441844a5a2321e9436642c18a5a0b02075ca7714f21294a27869b102e169406c80eb1f42421c9788fdb0a4103ae34d85a501b20d9c2c880eb0c3a150479e461d8a36148c97887e11586584a27ec69b0b4a0d9c7d08780894b29dc53c89af101e1abc34d85a501b20d9c27e80eb094a15062a08a16894b1a6c2d2836701d619dc237880f094a34d430e80e1245a487447944fd81c2129434d85a501b20d9cad89087212e48849168fdb11e613f4914461d9b82266430e92be8d5f1a5c0f58011094a1a6c2d280d906ce4bc4357881708de19dc84380eb04263b0c2fb93f6a10f038434d85a506ce56c489791dd245a0c5c56f46af8abe0ec40ce914484d709ac020803d0d5d26be34d89ae8f031d6cad88ecb24550fae3c083ea977f24f47e047fd90fa2efc1ee86048f871ff40be477f89b21ca43e1431d8efe0c723e1c7c30e45229e95d88a706013f9676d80b11fc9420e33e950a8ffb58143fe46ed8dda0ee23fed1dd050e48a23a4c7fd0e92534a1f5c7eb07d541fe3729476a0db18c49ee476da7e61db2078d139242203c48534f9d8572020a3ffd2af0ede1ffa3b6cf9d0ed9419e2d987c906f13dde2ad830285133ddcafb82a1051140f622687810efe180a813c1e10a06147a812c17d204a429c14291eaa04b0a6cb205023a04640948138283210217048465027a0f21704836502585360a3c8cc85c1231d408e8d590a323e617048f35019a8f217fa80bc45d1835405665c890517e1404e8a881d30396410a808c6310c7a15b2807c6b328d5402e3238780a00f1f8c800c6b70d7e1cb27fdc5d11ef13fe60e090569fef3dd42ff4ff583da4c827f8d4cd0605266634d96388f471e8c4cc4fef8caa194c5e54feda0420a3480c4289851242127f5d097210a0a348664fe98faa147a7f2c2ff0de2292a2b1c51f1dae158c18046f1860a1bc417f4fe18f1635523c0c6450f0211327eec02504b2020a50dc2b91435032643e87151e6203227edd2f10faa1c5498386049fb3117422d8c3a9fab143c28290b49f9b30e47e4c233176d18666ee8619176d31ae06180c518d53f1e38e87110a41268626486f313413f0e2d685ff00c64f5a644c47b08ea32227dbc67d0a4e16242be4fb58c0617fc0c891449f6744f41814fafabb607727a3c18d0d2e3d1a7d6c4c10a3d3eae0f693289f4f010c0ec4fa5885e0bfa3cec04302d91966236879d0cb13e862c48b1c9f3b0aec1824ae58812100c5724f77a14e47ac14592109ee71eb43f14f65a5761ba48ca4f638d6613427a8c305060601043ab4f4d8e561342539d15914e61db2796c191030e3cb279dc7391e6b020429741a18342066401245978b2e374a796c25925ad35863e18d609e4b56bc98588b49e1f2a4430c8b28951f2a3c30c8b269dd718cca4c4edf8ea21d2c36649c5aa2e271276bd47d284a147a1dac7cf0fae0ed236fc0031fb50606ab781810dbe495272cc47b090a589a54dca9b17560ff45cc4e418e521cac3664d618f761f3c4f64cf5891e3baa557c5b30c052a6e202840b1ac12a06a12949d0bad29ce1be8f6694db0b443264a65ab2227ea52fcdef14b3278c6ee47838c6a020a3a7d30b24164b423a3ccf10e9e1d243a387830d9927b64f28cf0907b27b441e816a8f0716cc3c14a55880609bc8f343a783260e9a528c3fd141528860c88a2084b3026412c4a479baa37344f18d62947b10ec806875694771a5c247928d042a065c4b14a2d8f16327a29fc5272ad614fa4a8c025028e1f5c4a84a21830e0092506caaf044e29f2504c483018e2532502c1870292076a44cceb916690c763ab844c81b3036418e889912b708b455e48999616) (q (ReplayFast.packedGroup 6 0xd2c23b865f0fca114c552959512be087c490892918aa1c2443983812ab645446c1516386e24fc28b0c37f04aa10248d894c503c145460429536915b3a3424780d3030606244565139882e4a6a38dc48d266a0f5438d880ca263203c7194edd843e3152124c21f1965052e0a581590049091e12382490e113aae06195d89d271d8c8984e7d8bde160a2dfc5bf03e9263e12e8024918b149c2a289208117149c32f87e50e860d640458e93296223142158875131d2f262d686650d260e7c74180d5147620c47c28f54969f0ab41a595788a831d0c2a08548946b1d8c0638a3496870ab41a5868d169d282680485488a8339f449442bb97922edc5ed82bb0a8228245468235169226e45c1881312ee2f82504cbdb0576150434988cd1b1a2e0c5a4847703ca198422a852710262f843f387630d123aac5d3881517be3e2449989371276213449188911056228476e929d0e7e44e45ea9151033a02fc94385851f8a4a845a181f4833b2d6410b93e9087606740cb8a08a2a30d1c77051398b561b6c5e8897f17853aae5f08689119a2e0c3b187e71b1a2d240f286932b0a122c5ea8b59017e4a1c7c4858512664a8444885ab17a1151634192a28a8345846c6913916b50aee5ed854505762f245468f3f16dd0aee5ed85410a8a1fc44668bc91706204c5f083890575151640a8bde8a8345845e491510fe21d6c5ed9163176e2dbc5ad9139170619ac5ad81e70e86115c32f87e50a9224844938929125e220c46085270d1622542d491830b0a167c2a29507129e021425584ad040624c45e8842f0866119c09a8eab172a204c2eb8be10f0a1d141c98761174e0d1413982750a81460ea9093cb17c22f548b3c5e71075458e3f887e50546458c2428bb716de2d6c89c82bb08ae1d0c156895f154a079c49089290e120e044398b9529a2556a8b1c81317c145869d38a8ca2a32f7c40a8bda85470a8c5db4b4f8ec62d3a89ccbb7043e2d2236dc6830a4e161c36d4b638d2e2d8a898c0c7250d44be5bb87b316fd2cf62048b3c9713100c2048b88a20f19942ed50eb90520c0a42fc85f0c5d43a621982bd1d853ff67fe84e0a1cf1b5c10150e586be4b02854d5a11139428ea5e8306a10f497c28390cca1070eec08f4ffd9bee3f6a762c4af1d893f6e38c930b067d379e29187130a351bb67f884410dd930562358a62968716fc5e8488d911a379a1dac4670fd6124c34c8fdb27c24034a278ea9185230545a18a271ffa0ed474d44fda7c23d74a2781950dae13f47b64f619f12349a63ec60f19552c460ba817318f9218e7ae8f610196218c7aa88310862027c36b89eb2a3d26d623281eb0916104c1b88b11280a0ecc7b3825f07561f144da5017801a29ca7f7c35316653f961aa8c669fb711ac0528fda9e2b1a642498f15289d26060ba89809fbb58ec7114fdba7c2513c614875d03f92f16052846b27c257746148bc48c2708fc3094fd9857a3aba7bfc3591a2539fe33b87e908ce39fa787c0d303c63d7474686310c7a065475e899c8f1b119415b878d0a01260e1b8848b03d6260c15c84651ece3c3a73fc7a11cfe5852677cf7f198926d64da8cee884f11441aa8255281e109c1c74e7f9cfe104c39b92971e013e8e11e8b0a8a131e842844fa18c1e3772309c0eb0c2637927bfc5491a993c3e20987a104be50143e289eb07a9300606993471d1924264198f89180122e6484844b117103ae7878bc91e1e08f458e822701d63c3c4548ca2915b0d7c456882908da4b3c09b4f0f942e3dfc78780eb1f4228ec54682371e7e2d24ac68bde9f4303645b74f9f88a611445624f7f8b12285c0758a3b047a08cc78780d90d361694553958d0eb63b2c0e790ce9e1f285c34b81e301d5285e7878a1716b53c3e11687828b6716cc9ff4edd97be56545db4ec998ce1d0c65c4eaf89124df250bc23f142d3aae0b081511d230334068802497eb2fd42a48c2a9173104c45c4e718a922ff23d4c7430f51379e23e826f2bad2d3e0638308941b2834115823d169d37067d580249a6b02fc4214c8b8a921d0c04687a899131d0c71b4c6f890a1f9cae74bcd966615245684bcb9e7e31a25e2d3af03f92ea63b18cba973f32e42a48c668eaf118c80b471b8e363cc215dcb6f0a922f7a130c82913ca0c1418182bb0eae09843664b97981e1d8c62d46af9f1232ea2c8c5910d5d2e362358fe4819303247ed47ff80861ffa5c3c7571fb925262018948885319b42144947801a251a317c7e50c5d092e11d824a8ffb1ff47e04b758b12420a36fc5911f410eae1d586de96e7122c7574b6988a23f625b3c4791911281e2448a068b9f19142e74b658de6379a189c7e706250b7622982dc9173119445c48c383d2230a548c47708f611e46374a8788ee11e46364a7d88ee11ec571461988ea3a42075c61901d608fc76449af880a36a24aac5890b1a36fa4a6c5891ba51e0615c82bb0a5d0bf6050830325763aaa151c34b16dd094e1fe836f2b6903ae30c822d047e2d6c645861905fa08fc12086972b0a26bc7f780eb1a460a8c5c28b7b170e29f45bb867d14f62dd41fe836f04a62df42d68671151e3e8c76e80cf01960044536425388ae18243c589e3068e367c49389290b86220c4609507017a0e4439f8743010a094c1818b60854703ac30c823f191626bcac2824105462a1c5e68b9f1796) (ReplayFast.packedGroup 6 0x94c8f7827f0aea4f8476a84ef06be1a642498fe71e6209242068e0d211a07ac405861f05da405ca3e461f8492124c0f59197204a37a441285e3142a187c2358a728c3f06bc3998c0d184e05940b4804304de3f5c2dc91e7231a01c430f92dd146120960d78bc518524f0c399cc0d184e09bc7eb81c9229513be24981eb0fd60bd417386e5089a1d541f387331d3509fe8f78ed506be38349f08825033613bc13f891f1d3513be8f793e11c1a092476a88250336067c206908d092607ac3f59195284a0b8c1f38e9b28aa13bc28e8dfe904b0d7c9f0849303d61fac476919505c604b41f388249c1b47bc84693e1049240bc0d78419033e066c3f094550a4237fc0388615219a161c706508d8226513a76aced523dd421e8438287053e4232843d207050a436a148d1ed210e0a441539088a10f481414790d69fab42dc7ea9086a16f13fc285850d216d47be8e28248a3db493c855829323dd433686684f9218147ae02184cca3af073c83a41a580c606928e2cde9044a32ca78bc00b00123c5a51fc00b147d1036206840f1ad121d622b840b10e944fe093937a8847108c89f81bf20853a860508ea0a31f043ca2751319bd20d3c6a8425384a637a2851d46121451e063c0864c84a7094c8e2918e981b08c460650e5831e0614414425384a6092405487530ce61f745ed90e523ae0c0a872d13104922f6c129951108da02a43a990e50ce61f744b687e7068e47ac8eb8307055631546a88db91bd2360c0f284550ec64e128f5c2532a2219cc3ee846d01521d4c87291d7060e110421d8fdb18aa32cc10f8de8a3af530c0f051cd80c2077a8e4d57f06e63db2515c9cf0c6618c410a82130872033c7b68a2b02654716a888252a3031d8c46549a988b20ab44d44fdb882a1dea7c2d6251f093e6e7ed931a9f0b02ec4748f849e8f0ddc0a6951e984f08c4613425384a637a277ecefd03e906e67a381cd037241927a3d0ad036e460276ed58300c6146a72ac4152805252e780834486db166c72a42539a16114c129880f1c660db46dc8edd196622a4714835523690db61298f9b1c260db4458894a91cf463c5ed436d9f36384c4738cb284a7342c2298f9b1c2635447a382ad06da36e4407956118aa07947198d5108ee1d8c3448ef904a63e221b6cd0b1aa20ab47a384531f36384c76e8cb3101e38cc1b6894b97b655848c7436d8ec61f9c24584772ac256040c58c55017e079420a925312960db4a554edd9f36384c473d5611db921ae473886b0ad946fe2cd81189727034cac08409172546e60ef93490fc5464e2b4856b098a14ac012407389d601ca7cdc53104923e6c8c7c23118a93e6e8c98db9231e32cc7918e330a6209247cd8e29145e360c737860f1c413e6e96b80932b1a342c454869711e2354410986890ec63d1c7cd5193a31e32cc298824910c65614710860f1c51463e2988225049109ae23786772a7a09aa7a3c34b1a1525ae208896a9197568c36dc8cb0db53c6e7a3957e9467149c2a249a98ec626a2509c8e903b12526440889d16a50e06201831b9292464a189c35f056e28ca16cc45707fa0b64b0c42498492384a129c937061221e4189831a849337a4129824905760e0478d8e311966197c27288b1180238a46dc93e3142620ca600c35f056e300278dc38104a6092415d8e311966354422b834f1e363be28b1c4092a5530de0528f6d186e06245c3438184a611ec12482bb0702463c718865f08ae4f8c685821f18aa0d54a9583fb080610246dc91631b05260e0a981fe8703094c12482bb1c6235441c08edd2bba200c7108eb91b050e0671893e30702342a124c2491bd122b604a82d79442077a124c25305760b5ca888c55115a46e420184091b72360c4c18248915b0b5ca888c55100222b412451b9aa22315422a8d51069e3be2857c7e70b56538cad142d788f6342c229835505ae42bc62a821f196613944588e291b7246d620191a588f656ca857cd0b06aa114caaf8343026a360c85791b5081236e41b783bf871e2204b0c42d785ae315410f83bf19653c6e1fd8403081236e46c1896b891625aa1dfcd0b1aa20d548d28db908a60efa16bcd0b1aa20ab41b1835508a611ec3f392d7068602149e28d83215e102478d82d7233621b420a92e30e1146d696b8f7b882a3dea8d5c36f07fa569a1dfc2ad0696079423d87e70ec63e241e38933126e226c4108879077e2d4a8d2c2ad0ee2560433c89589ef73dec0ef425384a637a28b0d54f02ae0b6e7bd81da84a70aec89882db1c664584129518f86be0adc5198edc84a7463c6dc8d511c62115c1298cb3289e4f8405f81711292100c1a7919391364da2129d18f1b7238c432f8252a31f3cac6598d5108ee38c41a78edd2bba200c7108d83230710243044c019162123c6005161856e0d7c3828a3312bf092462a42539dba57742358803014a38841298d8290eb197ca9542db9c6644c49f1875b0576342c718845312be1c1465981e7230636e41aa8403043e1a2c62a9161082e360c857836f2a821e143c58e212a9e02149e382db0b5221d431751619a164584aab8d82a3070aec898875b27c6342c4af87051966105410f8c5522c645846c1495fa26238c468582bb1aa2257c659944f1e56033c0658db9154a0fec1fe8d8322a3052c0f0495f9a1635448988e3127c60aec1c0c1e7055a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92667c309199e37941168cb0999f0c246678e7f045a3832773cc4f0c2e310a76cc589189138360758e0d119e3b561208abc9cff0c24667822d199e2f94706c23917e1333e64a8ccf01d634d44678c1e9a6b08ac5854ccf992a2f9460fc22118712f9600b8be4982f57d43f14be594f215bcab94a0d81520c0a119c233061231b411095c9181d1e4e694860b1a550b6e0aa82db2a6d01ee3c9807b1dcd08ce68a83091706184c5068017044e08cc5f243b5802e09e2184c309076a34ba5d7ccd31af215246c349999a6a55fa38dc69909261fac18ec1eb13a211ac25a8771201a4cb451e831d03fa113474d915924ed0ed61da83091ad5126e02e9576876b126c1da8baf0e351f063d394551d351c6e1da849b06121a642498f390be230e21dac49b06121c6c5db87c1076a26623e0ca7b13311c6e24d8699092607aca2793e1201a3c54aa3871b03524b642338a768e3703ac4b38a7689fb104c3e0871a89370c2427e849b152e44e45504c099066365a550cde50c16377224dc4fd0612126c2f8c237161516067e387cc89372a8461e8a9d181203642f88c35183e20cc49b882b0936539c618449b8be2307c419893710561d8c062860b0b0230cc24d8c2e98132aec5fb4aa182aa32a43188467082e30345508f3889fb0c2427e8c17181130769de8bfc982f2edc3098017187130261848bf39f462eda436c60f1649179629395870bca15ea27ec3091f910b0e32482c2863f182c5e8430989fa345418484fd10da2fcc11c8c0927c2513c06589cf1af20c7c6698c3718350c7e29385890cfa02fc23b834b055a0c7c60d876102a640bc0f04bf3861221b427e8c091b1208e460b8f89127622846138c1b186e4b5cac68bf301262d4c4e795de97e72fcc66795390c16333260bc6c92afe307469a8c16986f3e5c4d389d1029218d461b4c09861221b47a984fd1811371606780cb1ebe23a449f8f6c981308e460d4a2b8ada250ca08486d89fa08fc5ca44fd89fa0c244368dc51c1a28ac89c82391816182c6044e0d8c262e0a6e2ca9701d52ebe2498699175d35764978c479aae20cc68f486d861213f411c8017181d13f6184886d0d32124c27e8bafa89e4034581c0cb15af052cae344fd95ae03ac1da8613175d0ed627e83b4958b0d2c5fe49d5869634424b6c59b019e3db437d89d490db0c24613886d12da08e4a888a9722722bd24b6d511047225b43098b4890db21b41a18239152e2c0a436c86d158a184c5f04ac58472558462d486d84721e84562861301d62d2473f8cf125ae1cfc0428b6f2ab62f54505900510d92b16ab08ac4984f1a6c40b49b7921226da15cc2b927812c8611c8c5a903726dc40d8c469607050c57acc5115d7182c6274ad7802e2eea562c23f169128ae9539537013e024c5154a97a392056454ac18d03b1256687f93a886132f14120823912b20c2456b8343152d0c264ac823904822f1454a8a991e4654e457a8aed0ec60c2456280d915510c2633f834b055a0c2405f8adbaafe2aa630589c8952b0d0c4fe4959847209045e2895915ae2a5c7c38e6f0092182c56d495984822f144ac8af10472090420b8c0d154d26fe1a791b492b308e41208bc512b22bcc5628a99152a2bd479586a915d62b9455246a9a7c2060ca2786ad0d321fac0f586751ed61aa43dcc0810c9a16dc35f86c50f7226fa54ac2ad06962bcc54a8ebb15d52a5633f8763061202fcabf80490c163dac576495984822f1420b895913fa15bca9b92a7160618c47999537010a15bc21c849314ba2cdc56a8c4516421e1498a49fd848227f24accbc512b22a54953863108ce54dc20b8f33154310e48ea4a95848208e45548a951d762a824acc67f048208e42b78aa9152a0d2c156895900923e2449989231e0e1e143058aa31db22a7e3088a9e92b32564abf45f188ca105c0f5848b06e217c412f8f670f8930360aa9537015602644e781d695f72ca44198afa91fb1cc447e4bc5847e09045464a7f915e2d4a412c23f048229fa1c2d5990d5617cc0a4843124e6209216fc6630fca116404682df0a9224844958709105a0e125c9c4831b890b361b78459113a0b34440951c908319b44204a8f94e23d1c37d4a739fda0a2c15290f685bf1d0c04682df0a910b363f2889b113a1c2449182cc8597121c34681e70fca201c3a2893305962082435d3c510d50e564f1878b02820e5218cc171063128c69f986b325a927de149911c8337066c6f4485982f62164aec48e7830a531a30fc4b90c3e4d4a399c73f15f1066e6c18253033638c230fc5290ad24eac214419b8812066c30f88e706be02a422883471aa21ccc23b8c550c12198c71082312a5619b45ed873f1df238cc249869927c2423480681832325239e30f834706c6239c2058b931ab9239e454870508a238cc714847b234a18246dc8e211162218c473473388a2354423b93690c12226c710892f1eb63e24719461f8e66187a412c025019a1fca30fc3470336460c30f473388f232ca30fccb31c42471410f8bdb0c5a3152277c953151d10362b4933b098627da1f8d08720f2474414991988337066c129881685db10c4a22427f886204ca124c00d001206b20cdce0d23de42348c793e10d32124c1298ed506be09fc7f38f3109de15d4124819f03360bb4a12958321c10bb624987d5255a0fc421883068493) (q (ReplayFast.packedGroup 6 0x2d4c4578e2e9333034c3648d4a9307034c184877b2abe4b5c09a80851cba2526156834b08a20ff44a48b53072622743c2886f1f2233c23bdc0d30ee23d7424584150c621dec218837721cd034e0f18e8d01a618c431e818903061b5c75e89830049245e11a8c4e8b7726dc4848c0a88371dc431e863103163d747b786fb27b2159a119c2330836245c119841b15d62a8a20dc5bb0d5a106a2ddc5bb0466313c48bc23704722c1a20dcaa9046708cc20d82391bb9195e156847d05bd106e627823384661ab448b82330d5a4092119c2330b76106c11c86571bc237346ec957f09ca02fc4218d288caf106c11c85bb0466195c7128e0703ca00646b28ce3011a26646948843135202fcac08d909333116c74688b102e236441b78833273624cc1fd884d1df9214e1a5884f87fa46922ddc2330cae106c11c860b1be21f9c33f85bb109e5604ac280bf1b9e210c695484f803226740f2884f10a633944cc8cbe90a7396433f81e529ba212c429892f100a3bdc3d7867f0fce1d0440c85a92791213e6c78ce1135a349a2ddc019133a07942728dcf19ca0234a6e85271096213c44a88c10b7602f24cec30909ca359a20dca5f133a297c20d4a8997f226645fd4a7788b2301c6188c2306960ff49b44a5f89ca2bd2119c23314be08dc11c8b070466297c11b8a770d5a182c5954a7794be08dc1198b25047208dc0f280190c162cacac284e515ee2aac5648ae715b226b663789ac94bf08cc4c44a51953209046094989954e090461c4233931208e411986ad1bba245e11c8c64846708cc48b8989047234bc33e83091be212143b188071266248c52f4989987208cc52895811e562622528c91704660064238830916d207ac20d87eb289e4f8424981710306303c23b8ac514160dbc1fe84991136221c1e787af1d361b068ac86c0922f08cc48b8239101e2944ac28aa094a319f418481e51a5e2944abe84731be21d8c53b880694a337c469781e514a229de4998ce918de365a528cc0911b9245e4078233122e2676ac08989817e30e462d847b057e24dc43c8c0f158a1d8c60e49178466106e61c83091a46316c15f893b1142106c36ecac5181d106e2288a5109310afe7c48c0e8467006427287051d1a034c4588f9702e2273c6568ee7047208cc6b28de11bb236441b783ff273508ce30b961c80330064119841b01d627243098a771cde0afc1208916857f0064119841b01d627243098a771cde0afa20dca771cde0dfc79c8a790d36106c4e486dd0945245e3058bb08dbb08fc12082bf8c162a220c0c6131229006611989890c262d045ad82331312184c1bf8f3900323c3c48a4019846626243098bb706fe08cc79c8e8d131203ac75481e30c62184c382869b177626740308063102e0dfc79c81e30c621c145dd8467040639bc069848f1e7a585400c9311068a245c15f81150dba0602656c0a3237d262611980170f432eec7e6423386fe08cc4c483091d1a062420b87a11f2e4542632c60b1bc91e8634d823313120dfc18487a10e0a205a5d6d4e518911e8620b8e8d0312078c31888b101a61c143d0961500324c4498690f118c52626ae48b41094b2fc4220c23919290d761249625262602ea119cb4106fe11041a18e6f0ade32b455b8bad06ba08cc6328cce86bb15bca9b93fd2c1e055420b8989094a0d72656d2a70c62105c1bf8309091e3f5c9464c658c16319465688ef15712ade6468241156d2eb62208343184d110620b837f2ae60c240a184411fae513a575c237048230ca234c15903c111061bf95730612123cabe8aeb06fe55cc18490870f4211a4247957d082e0dac7eb848f08823adc5d687e2987b509c995851e955730f45558239161d30f611b824118790f461e88832983f24bc5f2c8331cb92bae0248aeb046e182c592446188c21fc487b8ca312521d0ca248cc09683081c1108227045a307c5a08be51cde447260fd5c9183d447607595f0a233047c06886fb0241307e1168c1ea1ef2e7c651498982aa119c0f483710912262475350e199c6182c67250db9956182c65850b790663212843c41708d21fa480285088ecf39043f144a5882e44643df88470ece1d944bd84a5277e1f8a812c60b18a10e9e3e383a6984300fc6105017993643c438a8520895f326c25790f0a00b0dc49398fd902953fb602d938a9fb307bc7ec4fe786d64d027ebc0d501ae45421d6c3ad23413f263f187cd09a13f1e6eb88331b1d2fd65fa8c229f4714a47204f97857a0334295809701053b162cd9352895f1c7c30243df8cea1d7c4ce43d99d8a12bc1ef83d88303060428e8bc29efb4c649c14f6b89a2146a7afd2cb0af13bb6319952c93134d844c44eb7891e4d1c10844418f9a3bb422083751f320d025d6c441086622aeafa8eec8b1b1e943cc87cf115506062c68180973b2e742018bac914b50dc452833e915725ec74d48a586764b3c9668719114904de069848f03d60d7c15b8465115602a475b813693bf0d7c15b846513bd128603187c08837123c7be841b12c61fcc2504f39999e0c247af82211e722d2479c8e6f063d289e51381fc90bf217c5c94f67845a2eda7afcb5b1e731a6c53c83b50c251f3635b86b30f993c560aa95370126027c51081d6869b0d349de4ef9929e185c6554e7f9516077a5e3c613178d16f649989231d3216f494e4e0d80f2) (ReplayFast.packedGroup 6 0x34e1b680d3061219444198933124624dc415848106de0c341198a430fee20842a48589199120861b687e5061211741198a43061a248c3fb81e5104234fc1568cfc8fef39c462440d381a637c41de836d0caa0c341198a4308ae219c184897d106624cc49d8239124622843fb89990e862ff24ccca7717f125f61fe823917fe312c5528c1090cf08cc52180d31641213eabf80cf019623a454a436d86da213c2dd8982909f16ec50545af9162282a1b6c233061a16bc1b6886712fa213c672497d847208cc5218bfb11522a244be48678b5e0db433f8867090208cc4cc81e5047226b44db8c6f126620143d794351bc926de4278d2a935b22a46f249998b5e08cc5218999109e30d24ccc5af06da219c11983fd133229fc4be4999948621aa4beca43109e302a435c8a918a1219e1198a4300320c244548c190472359a1b6c2330b5e0db45218c53109f16b450845af861a08cc52185af06160c243288833126624dc4158867109e08e467085898ec616242f2c67b0bc9213e4278bf690cf08cc52185af08fa0c2c184836f0ca220cc49987e72b16079422c885318711946119836d1486316a2d7c5af01a6303c2d782391a5e034e069836f106624d444587b309023a340b883ff079d034e00c830901a6306c11c8d6a8b77105443345af846616bc6ac95391a6608e460845af81a6316c1b6c2391be10c3600c823310d60db42d78db30b763d4c119830d06120db42d78e2d090a23d477b89331a0e31bc0f28c508b7708cc2d7836d061a352a2d7c7590b3619421b6c97d003208cc186830910d616bc22e8f530b760db4119801910d6260e11c8d9686db08cc7a98019061a21ac2d7830908ba25f44cc85bb03ca19544198933124631bc94e87f70f0a1cfc1b68982933b0ffc9bb45bb8bc619542dd893312461fdc3fa873f0f0a0db43088c42933308cc7a98019061a21ac2d7830908ba25f44cc8c470caa24cc491929d0fee1e1439f836d0c2234da4ccc5e30caa16ec49989230fee1fd439f878506da1844602497d803208cc4358dbd0466006443585af12fa0c3418489991a2611f41b781e508ba19543f282ad0e12248494e87f70f0a1cfc1b686111c0526667a98c5a92fb08cc1868d5690d719b43b895811eba062c31e80cb151e3d1c435802511d2550a427c451109e08e45624651aafa55fc21c8dc48b5f08cc2d78651061a0c247a9897d1be23e244998c3b03ca33ac6378d9892fb00640d589d51c6e3e2449d88a126d20ff411c8c2a8ca30c346aa45af84660c341848f530b5e19443ac88f51a9636cc6f2847d08a20ff47168ef7127608e44508ac526d11d662d68f1a8ca308cc18683091ea619443ac86111b411d663ac8ce90c2230bc6e581e513511d663ac897c93071844679497d84722ff23acc4510696213c590474d88a2213a328c233061a3d4c3288d2e8b5f1e7c1b684b90b36379c3a685ae8ca308e4607430d83c63a347cb863b0312060c420423384660c3435687591e461aa43288e2312fa260c4db8b0693070904592497d963209046e6494787fa2a923acc94704660c347918f2b0ca2034c18487591c46377472e83fd154a340a4a3c233061a1aa43288e068eb308cc18684930d3240349f08183289e3db44a3844f01a60c2479186a91c1219447958cc31a72351c68c8d290e860ff423a83552a55194618686ad155208cc1868f230d5a3cac35487590612182c32884930d3240349f08183289e3db44a3844f02a638ac4f1878b124e24b444188a103c20fec4be8ce529ae364a4bec34f26d119463288d1b1a7634ac6a68cc507fa37d467785270b121d0c2e195248ef756a472e4759861a1ab43828aa88d533d4c13f86a8861b260c186877b0eb225f24c1c7591c490c363ac830d164925f61208d291576338a3bdc759046609fc18684e51392006405b8e0912fa26744c1845d0ef6266412089ad13ae20cc49989231ee1275e79f8cd6936f3cfc87049ad84fe37324cec30d0eb208cc00c80b71c4526661868759046609fc00c80b709ca27245668b19164e1524490892f0ef62bea4c1caed199a35d479f8d7e92fb2ca47138d051e7e382a05bc27f016d1d661868759130625f44cc860b139208ccabf957d085e3afc31980bf2b0a3964184867f27921ebc40289331246278c00c899d048234c44bb8a46933b2b844218b1e933308cc1868983111e2b6a4bec30d09ca2aa23bdc18b082a1dec0a981d6896b1d8c56f427fab3209fc0c1897d139d09fe2478f69042a052425a863b04fd1d66186823313061d644cc957f09ca375c5878ced1a66223c4778df293330c34554475993060c34119860b139255fc2729585111e0c241208b3715c63114ad48b00816f123c0f587e92abe563496b89cd08de02dc15e875893070c341198675155255fc0c6957d09ca551c2178203093b127434e477b8ee2062c4eb430d861a377418682330c161b246f2430d84661dec06983091ea61b242288d231332260c6828cc31a0233dc66b8f890f66210c1b783fd109e24d418695d293071dec06983091ea61b244ce8dab1a8238141fe8983154a387a4cec77b01a60c247a98d45130626746d88da31d7636ba4cec34b08a20ff44278e27154a382a4ccc2330d9226643058d06933308cc3bd80d306121b243058999130626746db8eb91b6926761a583fd2b52))) (q (ReplayFast.packedGroup 6 0x16ce3dd85b28b630dfc79c42b9813a0ae22d3c1af0c25164e3f487488aaf155c7714591801a24fa252c01b1d7909362ce824c884f30e4019853f180202a41618655181e316c7c489331246278c7d88c4f0f0a213c21484268587129411c8dd3047237bc11c82c30a87203c01986730d3646b43ee92db154112966248c59094a08b461c44a5894a00cc3a980a908da19cc9a887dd1dce07848df81df024e25b229fcc010611109e621861118a10f3e94a80248723010c0f0433586fa28da135ce7f03c1034e02e9016806700cc1c88ce8806700cc1358427072219b419a80d3079e150c29f849f02ae2d5c9ed84ab010a164467d453f81a619b41c88427006609ac1e787430a9224a446089210fca194c2c981e70d02164429f45939e7e2aca2a1c42701a60e441358033079e152449488c10e860cd455486d3093f2c1c1158c8e879f325c1158b0c80670cd401989090722109c13580191ad637746f7878b0a92249c4418e55093e365a019c26b0cda1d6c19a84270722034c00c85a702ae260c9ed93c51bca021464a86511ad637bc6cb854908fe05ec1b783ff04aa248449491b1228e221c46087e10d420f3c2a18033239d09ae135839101a615e669a8c9484d70cd496b955f026a5634a9c801904d6109c1c8866d01a6024c2bc81e70b623954510880f03be0fec3d8894f0b26185c6b28de11b2211641b787e7090e09540be838f022a35c443f892f0e123bdc41d82ad0ec21ebc6948f79067d16c619a95390b4f0e4455045798722169a24fc45904aa2082213c66d1ba60e4611683910b61108620a81de872308b41c843bf993647821c8c39101a63b521c8c22d093e1084069801918ee0e440ec81df026a0fec20a83bf0a921d0c4938929110621cc21343bf88a6321c4b8847506de0d541df439181a60cd43d4818703221b5caa78cab0032034c2108c770af20e442a4481b87fa32122bcc86b093f08b419a955f25ae3acc3d480932a72034c00c958d14424b5c042955f026a11bc33b880f03be1ec420a8b6707f6114c2bc894f0c2e32041aa8871295a127a3d8d55f029256344a8457988a631ec63a83550932226c49785790c2e206a210c7b10cda0cd400c80d30f5208b455b84211213055c5ab93db007e024c51081d8884332946398c9f12fa0e4649388830f16114c1aa825508120e4421086088f6308b433680d3156e19b4069801918e60cd43d4955f25ae04d475981910f61127e24f89888f63114c0ef83fb082a31fc1aa825506de42a44c447a9845a0cd43d8815727b60214120895b1212203c06989b7157e1ea4a8749b7866a1ec40ab93db010a0064069890912b626dc40781f1130632e45cf8a0b0e860ff47f282dc936f203c63c8549125223043a186d382ae1b4c9ed49ad9d66557a4ccc409084d262623a962e92b719b40698ca29213090448480d312b5260e20a916092fb15247838a2d18e525c612a8c78921308b419a80d30cda1ec40ab953927b6027c0498cb921ee24844978085045a328c65d8cb10a8215e44198c6d0f5e12a464247b1845a034c86d4257aa3a1ec412b486b81a632e2410c3ff2a39206e3d78147129d17662ad85d88fef10bca57466d8fee19b469a80d3192a1fde33680d30f4f08b476a466d8fee0cd4316866d1bba034c3d347f78cda034c19a80a70c5a46fcacf894e8cdb0cd4316822d014e19b406983350c5a32ac3d3c617129e0cd4acc86ab02923a440538363049d1b4663d9183195d19b6069822d237e3be232bc12702d916c60698c668b5f06147a345a781a632522b2c4090da10cd60698334897f05b40f693b889531054ae6848911ce009219ac33506f708b4252433598720b0e11084a4846743b41c6911281a7195c249869901a608cc16184a90b5d0b0e32b82330586055c529954f007e19b2161c2330cae16c416180d30d3616942b282330032206c23886571392169c06b80d511d2124c3f581eb03c2560c81784c1097e0cd4012837b12f519b62ee87cf12e23a6a2d3c0d3153d1596a278656858708cc06986570d32124c2af85b10585157eaa7827f1e650f9e7ba92f88587157c32b82c30032206c23880d327c2124c3f581eb07ce3c822afc65705861e9c40d801908e2034c32b84930d321fac119869b27c219b40f5818903060f9c3fb9361089a190c15e88e9139e13142ee87d12756169c2b242c39036034c32b823300321a6c4108e9b08e2124c3f581eb1462456416188670abe551c795837c90cf062ca1642c3889a0b0ca3495309043195c74d823312e20db4529481b901e195a3fbc66d0c9a14ac42046c186de0ff49cd465784661a6c2d79539102d19463a18dee8b5f16bc11b85af01a627c22d7c0d3131104a6a52812925f116269a48fe886db056c26285dc861b513c065870514860c32069c0d3289e032c382823314860064186d3e10306124c34c900d1e56513c3f581eb1472203c23886c1205d034e2c480d306da0c34119884f148616ec6d28cd9191630922c4c58906da034c18685bb1b52322c66e458986da1624069830d04661fc452185bb185a2fd4490892f121116262c488b101a6260a2c4c5af01a708cc427830d06da034c2c483091486194432b8d07090219fc7078549124224bc47a88068caf07946848e110cae353a328cbfb1036302a2c4c0d30466290c43582391359) (q (ReplayFast.packedGroup 6 0x17fc294852b1f86003c418871929ea1ae2251c0eb030202f434d85db1eb6128a2edc0eb017a1e0a2cdc59b0c3d03ae2ed869501b203ac0198a7909263c8c9f0944f201a56142f281970d3a18442d68f8a8c2300cc9cf8a83160e286457b45db8bb60c745f945e5961a08f45dc45db939229e401992ff093f182c24f431d89261a641bf87eb0066278418e45b3989e28cc6244393951a0d645b740eb81d603640194377826e06041bb8b7f0d56561409a839316ed16c67a48a528ad3079c42f413f827e313a2a1c5ed20a64594149915a8a7f09545664441911a0ffc4bc441ba78a53140ff42798be609e21f3cb4d16722cfc4ee8b3a851b45748ad828d22c9084627192df00be084218fc9cf04250b66271820f80be045a0c2c185286104de05e820f06122e540c081370031083e0c080bd041e0f9c7ad831e841f0f9c30585e3017a0b641078e8c85b30f9c0c0860b0be610bc941867b0bc602f416c8211041f05c40f88bd110c6083a1f3c0bd12290f0eab08180873722bc18d42d9817e254c5b58bb116fa2d3c5e942c3977208b45ae41818302169c05e8f66854702f45ad4181830202f407585a717aa169c18f4181830202f42d38b5b0b4e02f43828e8d02e20e6c0f88e6f10c62e5407585a7041f2f545db8be10d82282a0c0c0bd0b4e2d6c05e85a7057e02f407582a30fd6513c9f086990926032c06784a10302577433888631eaa20c461489e71ae252ec2ba8521041d0a8e05e839b2bba218c1e182c307ce169c5f085a70546169c16c8b7a878702f4aee83e710c603ac2d392d72abe021409a83c316fe2db44a48ba2878702f4aee83e710c6169c1e18be087cf169c5db43c397060a8e151874d174d0e6e05e818086f70d548b14377967608e45bc42d981d6169c5bc8b8516c244bc7af8548858703ac2d38b7f17662db45eb8655130a2e8c156874306960b6215fc5b106122d42130cba918d90886054837a817b02f411082be841f190c31a87a32c2d02f61308033041e02a405e835f03d614fc1bf87ff06ee0b0ca2793e10d5a124c84680cb019e273c09489452c890b0e1618c2686ef105424595811fb6044c1bb841a86f7166c25c84291d8a15a46f3879715690b0e15f82390a85083e3ff8c95006602f43ff835f041e0b0ca2793e10d5a032c06784a106f61b4a161cc27017a1ffc107803306be11b440780e1058655f4abf8bbf152a4b6c21c843b021e1dfc3eb85b3142a27941cd8f6c858702f43ff83c300660d7c2dd853f101e0b0c3c943c380660d7c2dd853f101e213c69782c39be237946cb87630585083e107964485ef34bc6f888431ba5083e34d80330b42004429f837f03d625341af82bf0b76083c613944f27c21a64249918f0196033c0c186d311d228e481791591e760df4171817d008e172c11981f30fc2412414f9154841f16ec0f5846d0f3e4d442ed82e705ee529408c844d0196033c1078a12817b00cc05e8c0104c102f605e8261006607ac29f944f27c21ab42498f2b06fe032c0678183139e20a409087ff078604a4127964487874f844e784a10d3616841bdcaa104fb23a451c84c104fa3eb205ec0bd04c31ffc64a40bd806602f4054824f0ffe00cc15f81f10a7e0dfc00888591b8e18446f240bd857e00cc05e837f0a7e110205ec2bf08820384019853f017a16ec3ff83c32afa55fc4278a9525b610e421780bf019e04d41fd87fd07ce1dfc130837b0ce6365a130c7d70b66285413043c38ffe16ec6e98df1129a0afc69783c310421d8c4998937105617946f240bd8ffe16ec008803307860afc0f8885901790f0e72c8d3308fa366a05ec955078633e433e80bd10410f0e6df86111b9d02f649b882b126602f46928dc30ec6179205ec527126e20ac49988bf0786184405f8741022e15ec04284ed0179216678d957d2afe1a5c4278a950c66190c2da842f0876033c25f88292b35208633e8ef7100a1d047c487b31a2d1ffe11c82be8f63047c09080cb019e02844e78a128f53122415b835f0b5e1ea408d833b04e620a23d4c0d1019a23a42d78e910982560c2ee85230326558c3e88eea8e931d8c69746d3939e0d92337c80b1f69176e33785db0ffe175a22dc5270af9109e7b08dd687873edc1e18b7487cf378469488431b990dee6f98d311086375218dc451069e54a2175c36f07fe116a15fc03305d65444052880308d607f497f8135057e35ac6ee8def0c1637941bd83ff0ce50afe1758033014a11ac0fe813525fe200ca8882bf045a0c6c65c8cab13c61e2c30589271962220c1c9837b9caa282a18dc22d18ed0bae61c82bf06f50b0e1b7899c857f00cc61b8c39006630dc600853f08a20afca2793e11e5602fc0b88c0f14160ff41a7831a857f0b0c0198c371db2300429f867d18b6303c6248527057e1d8c4218935126e02fc445882b2b0255fc2bd8a0b18a217ac2f488e0858700cc9418c3900664a0c1bd853100664a0c16180a903d614fc213837f289e4f842498f2b0196273c0948c3900664a0c29f8c01181e313c505834f2b5104a60ad84c506da011c1f3812905d5157e7a9855e87a31ecc1e846a18822401222dc47f10b10e5622d83948d0352fc85146738cb637d22c8c0090b21129600984a48cdb11444c443df9cde0f7a32ac0eb178d0b8e00182e28ca71a4c60a46178142277a309c8b112d5) (ReplayFast.packedGroup 6 0x5414113881313c635744904359847200cca8285e307860d642138563158610ac0ab8e250e9a36b22b1c42706b200cc11382392a0a2b0c3bd4427806608e4213842b02ae3772213c23900660d642f1822707861a4c4f18921125e33a430684271e06371a213c0e115860d9c3f8875b084e23bc3a18b0f096a48d22b0d3e9042a157e2178ebe885719ac349893113764a021acc03304720dfc2994239801e089c11c8add1a5a158468e842b1aa61d3441983591266331c49192ff13c6350a215c00f047234b41bf8add044e00cca27869909261c6c663842b1a86553c2af89588857003c1ac87e50f16196c3548d3d25da271c21588c48ac300cc11387f11e56205a29ac00f1c2e4c0c68742378ee218c420a95810316122c11b449b801e369c4778cda846f08dc1f9849b08624eb41014239844e1fc401980bd102e003c23b8f2b27c2513c0b880bf04820d4c72e95a90cda226c43b888711c21ebc74d8761277a388497f8d0a844f00cc1bf82270472541440a88130a6634846988d5915861d3211cc00f1aa2089e113803306fe08e4a828815102637bc1a985331c6e1d3455d8cde8a674eec349846b0ee6214497f89d1013214cc00a8189063e28f402f81df0fc20da42b14533a506168a1e1d3e10306124ca2787eb0cd61a4c0f48f331d62553c3dc4239844e00cc11c83c3001e11dca7080d90d0a201c277c93b11420c6a1e1c033001e3c8c71842398786003c11c8dec893f374498b8ce68473003c11c8abb19cd08e6007928304710f0e0078f231bd508e64bb8dd0844f003c1138ae1102a2b72113c227048200cca82881510262bfc7f7874d166d089e1208815161900ce11c8033044e0f0c1da92ff18ba31b440992ff157a32ec633874d11de321412d8ca2878708e46368033044e08e418d889d1246278c65543b5801e32ca11cc03304522b7c1da8227006608f497f83671586055c498822910261fc42f183c304b62cd45a1823884b7055c12d893087871d6c765960f1e6e4ff4899820922ea06b420a81e084b7105412d43b5806608a456f83b5164a226411343b5801e204c59643098c1232ba12dc5af0ac2076a060c65b0f1614cc29a85c904b500ce6978c951616030405e82270fe2204c1848ac306ce0ed4aa78df119d208ac3ad80331ba50ed65618df119d2377411582ad0f164bb46e94309a5fe4a0c6f88ddd1ba6196c2b94241801e2cb2113c22704820c241bbc22919710c261208b328587003c6a84241902a090215fc813197509060078227047f32cc11ec00f04522cb211cc9dd158d08b60078e2084574a0c56183671002037c0708749226a31ac559880101c22b6425a954a844f02f40c0c8151bdd04de93b961e81b3003c71940bd801e37a2019c6511e6e44ca007c22b0472003c11f80331691003e06c80bd030200cc115823f045a005c00782bf076a2d42007c0bd01b200cc115823f045a0c2411380bd03020364019822b047e08f4120800f09de2f52007c0bd030219d494180a7001e19fc06c8033045608fc5be8bcf16d61a5c09b4241801e02f4019822b047e278c3c58921124e24bc4418f8906ed08f60198a16844f02f40c086752506029c1e1800f0cfe0364019822b047e0b0c5eb8b7111521a5c5c281379c7a02fc5a7400f81b202f40c08033045608fc1168239001e2d345af8bd90786005c35584ef2b0a2f8c5cc813517a62eac54d867281b302f4019822b047e08b409b8b5a817b08ac5e280338456090411c823d0456090405e8033045a03644f08abc81b308ac12080bd0472089c553849f017a08ac120800f14fa00cc06c8b2b0cf61a6c97f89d125061b7c07085a5096a205c77b92d7126e026441589cf230a182c2f58b190a4e15ea113c22b0482089a24fc22b048202f401980d9165608b434d891b25fe182c55c422b893e08ac0f887a0893f08ac05e85f085ef0ffc3b5422b8456003c34d87f1102d08f605e8aa6845715e41158c39047a2edc072800f0d3600cc97f928301b2165c4e4849f0b1a03842d282f701ea1d241b4922c85ef003c17b45a7885e08522c6c9e1006515e661c8def07862c2a20fc2b708ca1e341f482fe876b22a45c843b1891e27ac13a92c913160fe218ec0d50fe50c265ad88a917a90a8e1fe8672846f062ca044227817a089a115c00f1be1089e0078b34803311ac12c92c0801f003c3f58227003208ac0f5869909260c249f0944f073e1c147a7907112c603640d484170b1a3d22115c2270d3608ac05e83b5030108ae3d38578844f003c11582270e0a0c22113c22b017a003c113822d047e2d42113c22b017a003c6388227171508ae007823704560a8c0198825001e08dc11582a300662b9c11e8b8a8547003c18484930d324a0c06c846b13c2169c4e48a630c162e3a115c00f045508de5288239046e2b9a115c2a315ce08ac63842a3845a090455840eb88ca10447ec86a106e251cc939898e801f003c3d080bd001e27f405e85f11872003e00780eb017a0604053823f0d560f0c94182a30d32078c9f08137289e15c4093804317aa1efc1d88a3112da3dd420f42a3801e08b411f82a301d7003c075831d1789128e1ac8c6681d71e9c007c37f01d602f40c080a70cea128c34a87bf001e176c79181e327c2513c1d892830d56065c51888d512da28aa007c7bf0d2a07a43f585ad265e)))) (q (q (ReplayFast.packedGroup 6 0xdf401981e103be054c0a482f708f6178c15e81ad0ec23fb21f2c69312c90df62f1803300f6022c0d1866b102a204c0f081df02a605241be818909350df60d682f792c63a0a11fc23f1bde0bdc9658a5886a70804aa78a49085e4ff49d48fe685ef20cc6748fc71e7e2bda11fcdf3047e2c3a15ec685100e24cc491825b13c60fcc1148caa84b70ddc151423d94b2307c49041a380f64bfc335846b250204d43b9803313722054045881303be068c11e834707ca2d9c1be423d96ce05c40f88fed0ec2096a0d1c07b0ee6077c03092ff0346267c428803313722054045881303e237c411e82ef057a11748ca87db05ee197c5058ddd0f160f0a17bd0231b990af66cc82f7192d08f603d877300b600cc15b808b268e3fb423987610479096e12d8685100e24d444594b91cb90a8e57f91ab157d096e0c28a0b0546389211ec07b25fe20544098df10d0a201c499892314b237243068dde834701ec4e892ff0ee6022c40985e303be018c12d82bd0e563dac2f1807b1026022c97f89d10ee6077c031825b057a00cc40a846b00c23b5c0d1834700b619ac940813510a2005415b89b903d21a8c11e847329660d4c1be83e58e9a39721bec37d1c6e0f3e11486d086fb2c045728b370ce62ca21a9c77303be018497f90231bb90af67e4851e84b71f6c813423d868a2d5496794bb259a0df4aac93610ecd068e15b83012af63fb20c2cb37045232f2045c08b082a055c0f0408b80f6205420a95050cd600cc2f181e901164a0cacc818506d6068c9b981e103be063c54592e115d2004429a41a3882a204c139825b093e10cc99f418580f6022cacc9283047a205420a8033091254143358f030b32061431e81a3057a026c9e0933f15f202fc218956d06d60d4c80d83cf07ca0fb41f9c9331246278c59243ed964a2154a5b43e58aca2ab21e7c56515a50d4e1b58b0b1bde3774674878b04aa0d5c8d3425b882a122419d8341259e4b3493e87ad0fc60fb40ef408b847a1a1403d841500665414409866b0bc607a41a990e904b624c499f8153029210c421b83cf24e6106c1b58083017e4b84213901b102a12242c286a30c9a16a43be83f302e20f9428482291946022c63345098aca34421f2cdef07ca283c42b8923148e278c2a48ce2884f10541b588150eb63b2c45143598f7a0de2041c48901060cec1a0873912ad096e03d866b006610541a990e9102a08f434284892a0a204c2f193fd270e106c1b59401067622943b092cf259a1cbc3f7825b06b211ec4038933124608a487b435986b237bc22e83e50e8a196c6ee43e5991a3cfc63043599bde58ec4f18921125e554464a425b806612241b5833b0d0a07a4585847b100e24cc49181e103ee0f941f18ee50a7e278c599423d80f6205420a9505102619ac11e825b25fe126a11ec41500f6204c33580330bc607a41ac823d12624cfc0a98149086210dc93980250a1214ac299841b06d6109c0ef901b0a6b1a8c4e189070efa401c2db4533882a54142cc81a306d6109c6f882290aca31a2284c07b06b2205420a9505102619ac24d423d882a08f494a849f8d3a05240f04273891209cc9f59272830b566478183cf0c7605240c2423d80f60d6440a950510262cd471b823d045237c224dc41b06d638dc11e8427045208fa213cb0f0aca2b52166cb0f1932278413f823f99da3cfc6eb423d95822f2c653407b801e360c05e807b0482003c019823d04fe56e211ec00f006608dc4f0822b1e7e384a11cd5d9294e0f2a115c00f1a15089e22e84990c4618ac16640b792424a24755407b80f6200440b80bd00f600cc1158227016e003c120823d09461d346414227801e00cc4f082268457003c01989cd044f08fc05e407b801e38c440780d8806701ecab280331a2a01ecab280330472089c2998af11576334a113c23900f655940198427044e4a0c24d822b12ee31ca115c22913ba356a113c4270472089c03d9565006608ac1148abb18bd08aeab28ccb11de08ac6b1449b882a0d4c03d442780f655940198af0847301ec409956500663622113c22700f6204cab28033047220542998d8b1576335211cc22700f65594019881504710e261148c7686b310541a9d2950ee508e663c82291ad9089e03d956500662054579407b80f60b0a062c00f1c6101ee03d80c5044e105c2b79537181a4a9c04286310c9e3e0411c835907120d4c3c28fa914b90d4e22b83530a6a126c1e1d0090fe90e26007856f093e37b21acc00f16122c6c2a08ace8473003c2b78343165e385468693171c69089e019834c818b00cc03d834d0482119c2b78201018a089c11bc2290769089e0078d95192637446ed817b0d0e16ac2b440c58686089a03dc00f006601ec3b88f2b046e18c43d792a71ad211dc062407b801e00cc1a6846702aa20fc75385090f0a089c03d82390ade0d641148ca112ee32da1acc00f00660d3441f846702aa3a9c3c28509044e01ec11c92a70c9e15bc6498ded0ae6374211cc00f16122cc459184570cb60e243fa407b88ce055420a837128e607a496c95370ade01ea113c00f196a089c11c434d801e360a062c00f15de361434280c50ec6202449b887910560d34a738d7719a108e60078deb068635a2113c229165d00ce1bf8033047254141ac8227102614cc561842b02ae34a46a4874d1a31089e1ac82390066) (q (ReplayFast.packedGroup 6 0x1a4c53a845503ca51347128665254225cc2c28e0309c6135413b831b04de226c8ff88c729be0c542be42cb8b760b2c46685bb08aa0bdc1668d55137e36ea17dc8cd0b7633244df8cdc85ef23342dd8d3f137e36a2166c6630d0a1f9c46685bb0d2607941cd8d1f188e0ff41b786c1126624dc293944d02e222444158d4527d217bc95080bf0b0a15f2165c685119a1a4c0f28d871af2357c68a86630ec6149c46590af1ae625fc6be40838442020c139c21f1975020e11082cb057a1a143f3845503ca087c65c8c671946198c0418c8507fa0dbc3d9874d10660f0ca268933126a1e146558881111619941e68281071e149c09a82fb1121020e20a80830b3e327430682731955020e65185271972198c34287e703ca020c490892f112a179ca97408386be32e480a929d13c61cfc3c28cab0b5e1ea417e808285970af410f82c9873631b215ec21f18ed08861108c51056323342dd8c5b1836282c607834f0e9908866288bf1102a0ac460d8c5908a2167462d8bfd235602a450583ef082a1cfc3a8874b0f8a0884607835f0912239c88c42218d0e031c3b18f890e8a24dc314865b1056313c2c1822109aa310a158cc1b05623164624865f03ce316c5fe91ab1416105415e82738b5e2924041c35f056e3a4413988290106009215ec7e5189e16cc2ef42b1989231646078c5b04b3197c3f2868703ce149c7c48933126e24e4448882b10ba0962157c663011a15243a18527125224ac460882d0a8e53ac0fa42a380be515213fc667104d09663428b930ec6031c73e40c1828216ac4f189211256225441680c129b508de655821f189d05e613f80331392095c347866b102602dc00c8f9f15e205e412c81771e063c945b38b351cba0ff41b78abd164a1824339865b068e2b0c16581350ec224c43fb928082f3095c335803313924f2c2c28813003205e405b8af104fe1f943478f9f030a168c11b8e5516ce2c7457e8abd164a149c5e683fd06de079c3c5892d0c12225c1648b1284ff05e405b8b3284af003c05b8b2c82f302dc061c815048102de00c80b719d20a8c15e8177016e030c64a417780662724abf818d2afa1394aa3842f093a4cfa061c2a30066272412c82bd0d1e3c0c7928813016e09fc0f38d6b08b237bc3f28df1090e39741b780c31bba28943c589e31242249c944892f0e12220c507883b2aa20abc158817902ee0f14381825684b3055c12c42bd816e02f2151c019054602dc6f78dd31e7e33a2151c0b704ff205405e418580662724abf855f2af902de01989c9030a19ac00c80b72afe0634abe84e52a8e10bc99f849d1d7d02de00c803313920614347866b102a4f2c40981f104fe3c0c79280b70452128c1148b6706ee31dc6558f0b141502de2d680b684ff00640c288150452319c65c8f3f194508de00c8033139207a47ab82012a9e2d5c260843726962d920c2c1850452003c01989c90d5a32ca0c2c817003200cc4e481852afe08da0c2d55f02924b5c01989c9111e1a74ab487d70309096e0ab8f572a9e2d5c6108259ab320764a17809b144108f60078ea4828f424490880ff21f503e60078ce706ae2c22078c0f101f2042c818408b8292061c0ec40198066272494189d1047a00cc4e480190f7e358440b407ba25603dc9084019806627240458019102e096c796955f25ae1814170814904b2061403d401980662724045825b13c20adc4e8846b101e1a54248884720163ed430181471442006450d425b93a211ac3e3819309523bac04c8202811700cc4e4808b1ac21efc4e89283102e08f633593cb0ee6004c00a89510b45022e01989c913fe037c01989c913fe27442358a1b14420b8477592810116051c4e880331392286c51081df08d6080494184cb0b461f847ea894e80330adc2358033139207a4248884726e64e1c970876510720cdc00c86f1116a1d5433a83ea83471e2c2e441858322017c302408b82a605245c3407b8cee196400a84df00ca022c631807b0e8d022e33b82b70cb21fa423581e9259e4c444f68335065e507a03dc7950ff639ec3664033ab92022c03d803304fe08fc6b5407b811608f40d1825b00f619ac01990e9054608a40c283e502a607841b587e1079d0a8e0458af084b701ec01989b9011608fe1c48af0847b205403d41a3811635aa0c2cc7918be3cfc63940b78cd6055c2ec954e811701ec0d1808b2a9e19ac0ab8f132842177431d855b0d4d022e03d81a3250600cc13f88150116204c05b8185057a00cc13f928306a60a8a0c2c07b1026022c40a8033034609fc941823d016f02dc5b38185166a39747bf83fd04520c2205bc0331b3637cc6f08b0f059a02dc4f141a3811601ec335803303461f7417b90e906d608fc0ab82012a9e177421793fd007e4ea49a0423f80f6068c3f0866b00660bdc874836b079e2054045881306fa08fc12d82bd06a508fe03d88130116205417b823e86fb0df46f843cf8066178c349848f1d0608541f28f4b1efa075428f803f12610df671b8b67166a0d6c1e742f783460fec03d8815011619ac01989b908d64bfc940813505ee08f412d83531cba08a43398caa86a70fcc5f242f780f619ac2359281026a4bfc0d183fb102a022c4098e371cba19cc71242a385460af672e822909461d3211ec23d1bdd068e03d866b0066068c87488150116204c1a9823f06d6) (ReplayFast.packedGroup 6 0x2c2c1128a8c884f27aca63802487db109c24f823107d916be92d84fb217516a653a80cb02264eec56b81a28b4b55fc78d81130c664e3a2d0d63f0a0e13ec90d45979486213c76081a28b1b563c27d850f2445160e53a86930cd63acc0a98f6d1c790beea308fb282eb1a4c4bf40ed9a0e163463380ed045654145b78ce902ea183c681886304762b420bac22b2a0a160c5b740ed99ba16346338d070456204c40a8d1319d2344422b80ed17fa08d456888cd137e3322076c22b1026344c4198935111633a440a8d1108ae11ec0768b6f05f600ca076c7b302ea03b4307808d1cde340a2c6c58d17fa087c674458d8456341c34381e71026344c3f3858d16de00ccab2808d19d220548d58d111cba10544c18d030b56196c4f18921125e22547c4852719920e1467e458d844a33a22c1cbfd046233a22bdd1cd21e115e609a86728ae7296c1db456f8d664d622b4ccc90e8634fa2b2cd131912386a2b1cec91945157e5d68bfc879f3abc1248ba0872b44d41049176871f07440e790b082df4a0c0b7438b825210621a6c3b50442087c05e4273a01e4b9211fc3ff072900d62e2803510c21272046c34d011a20546c3408d869a023463b82731b020e2c3328d6b047e2bc4466938f1e523454409859f1af236243b18d730db63e2211fc23f04762e521c5c2731b0235f411f860f172909ce11f8b95069a023463b8273183619ac6b593cb071635f4582838e871709cc60d8d6b047e2e543f8838b071f08ec578438b869a19ac0468c770d26269c1c54273847e2e541188d6a847f0d3411f8af1016e0f3a11fc273047e35f2139c273071e306a139c65b1ad6115c1a6808d18ee54146af88cd1a2a11f43f281e503e204a4356957f1b1202fc79486890ec635e47c4852712664a1c426892311223f142df929c811b0234139400f801e53822a3c00f2261066e007819a84a7003c12942bb801e0aea29fc00f13a514d600793e28a67003c91b4509801e2ef2277c00f1701128e0078a60893f003c62b449d801e188224dc00f0c4911ce007862688c3003c714442d801e2ed2213c00f1bd510960078ba487e7003c5ed43ed801e2f721f5c00f1c250f360078db8811b35ac046822517290e3e1e6800f1b0619ac11f8d7d12e61b24b238d72847f08fc1c78a43079b023463b423f9ad608fc57883cd084a0f3e6b5823518350f364e48033183635ac11a8af0871f003c6c1866504e631dc4b98759025235aa139cc1b043e35aa046c00f1b06204c6c488151b0e19ac1c789a7011a334c4c189090c5a357c1398d80871f003c6c180b715e102360078d83102a361c6be865b0cd61f944098d891ad6079c4d38cd3168634541c5868f0d4636040468921175e56540538732811b24bc04688331af2357c20a83848717003c6c18d870cb631043538d79175e082c2c2859f0a4e24a46b988c11ce9072e1c581cb171d0e268f485eb22d10e0e06a89ea86fb003c15d83778462086c64a435398720cde1128bf0816f19ac95380b6866b1f2c7ca43158d1e3c0a186c69316b230fc5334309a97e407a17ec7ed0fde1b3217bc34f16150b7e2179480859b003c9cc42cb801e1d6c40a825306d50af63358ca884ff0c5421640c18cc61f940f280c0849f003c0948de8847305ec9448887047104a600781a304a638c400781a30252257a0c1c34b2a9104a6007827f03464f842508c551c52003c6c1800f1e5636e49f08705289e032c3698699092640340cd83fd06de04a470981831c420c3413e85a10f61060e34181e50b56265c417862e8253003c79593e10e0a513c06586d303061a64249900d03d6066c37d824f1bfe18347108129061909fe00781a304a609fc71842b18fb246a213fc00f08ae068c13f85bb1c52360c7198db90d8226fc0b88e8d1aa109fe00781a312bd08860078c548347204c041c815010502365198d7c8107020c0d1822103ca114c71b8d890fca087c65d85bb119a3ca46918dbd1aae386c1b7834b055a02343a192648443020c0d182211c56360410f8cb10b7623347948db31a96251c7074221843e1a143f38453058a09fc4668cb918ee0ac41108c851fca1d32110cf97119a0884655825508120e52158ccb90cc607941628ca321ee5534293892b1956224c33285a9055d09fe10f81e504fe32e46c38d55135216ec6dd427f88f61f9c0f28453058a09fc1588f2918da3a7c7c489331276248cac588a1253a0e0c24c42b1856231b469f85bb1412347a158c47b03ca114c162834b055a118416f82f684ff31dc2dd8f291abe09ce5048d788347316c0d18c508443105411041a383460ac45f841a388f6306c62c8b432356303c505841503463e5c204822106aa182462742218b3a16bc95081df0c76063c42041a398b2079c34287e71892149c32f8549124224bc8b388948107088404181a31a962334b2441a39b0213bc46e411da5be138caed81d8810708840418f2904e63ca416586670b3a1a9c31e88151e5202a413f83ef09561cfc08e82bd043e32e465590150cc605042d581a2823b02a41f7873f0b3a199c353863d04fe11ec33c88151e52115426282bd043e32e480a866308122484a95892f068e0d3ca978833023a31b43d78c85019a12a2041c81501050b2e10f8c668107088404182cb1c3638dc6c485270d06233407085bb1b7a0dbc1fe87e51aae))) (q (ReplayFast.packedGroup 6 0x3d2406c857103c116c69919479002a00240ef81d9082e05b22d5c5050a0e43622bbc59d01523c241e18119147e2a12164c34d0806184c1e642599a5e32542bb8de4840b08140ad814d02ba066c12c81d50856055c1af82c9025234bc6f28c95102610542bbcdf113ba365a215cf6d27d10b26102825903aa05740cd868f0b5a242a12cc20502ba066c0ef817102ae0d7c12c85850b3a167c2bb8813057e02342158a910b560b2465d45ab8b2e1a342c887632b55165e10f8c5a8b23201c49c821f10ba2e4c607442b9be234bc64a87630d12149c21545778cca165a215c0c710b62e4a12cc20502ba066c332835f1026077c0ab93cd271e04a440a8def0856439412c8f090e7e32546f88c391a5e1d5c3b186630e89096612c82be88570d7c4248119015210ac12ccc951bca37c412c8d2e840b07841028665082e066a102c20503c216442bb897e8b2344e40cd42058b6208142d585bf0b3a16422dfc5b1040a003400485ab03c207641af8597082a06b43ee96328b2f54143ac938f211a0afc2cb8d2f1b8e37946f891811b2d16ce22387808b6319942d54205840a16aeae3819a840b078410285778c762492102cc412a06571c0ec812f2542045408986431f3a00940c789cf0b5a07841fd8205025215ce4098545811a32546f88d970ed6379225ac08d13c608da24fc6352829089e1138dc6885732346eb8d271b9e27746c743eb9dd64f2a1e1c667282631021d3c3e32a350dce241830b0b0a0afc10f8527018e0dcc4098df086e71d2494342f79cde183c11642bf9ba600a415d8207048308ec061420780520aec1f582071c361a241208ca3119a34fc15f8c491b1a33f47c4845306962d3c49d80bf1142085c9b48961135d0afe01482310575090601482250575081e40983ea80530fac103808d2aca0afc0148a750482386c581944e84830fac103808d2aca09046e98c49057e00a44668d3f1b52115454b89bf1c1d0afe06183eb040e0234ab28c49046a374a103c3eb1ba6081c06180b705ed081e6e9820719460afc1f595051b520ff41b7884f0d92381c6248815289a386215fce0f057e374c061803305ef08d462442bf87d6383c1038ca32a0a36a46e9845106fe04a44668d8d102634fc67e88531c35081e6e983eb040e079c23c82290052030c6c68cfd057e383c34388131c361f9c17b8e1923562d0c6d48d3f1306122420a8e070cb6278c4909289125e1514a9788070aee1ebca5b88e72b9a10c436b933e85ef20541f542bf87d60afc40a8e18857f0fac6e98207005208a40618d8d19fa11e415f8da907fa242470383550c110afe1f58dd30452030c10380290cd64f2c2cf8f2484830faca828028844f37943068ddc83b711541da81db18da4da444d892f10261aba0edc3b5057e08c45ad823503e24dbc33187f108aa11ec24c952b113624bc0ed845508f6126444d892f0cc654ac39f86230f0a08c45ad8417046a07c49b787f1076a0d7c2b182271882167433c906d2a5e1ba47224227844e08c45ad8417046a07c49b786630fe211541da8813197611ec24c952b1136227439f892f109a076c1af856307de0214739857283b70ed44098cbb082e0904642883319621a3c0ed8c410ac5090620b83a706e249cc5038cb125ea1a1490785e92a5d089e1188b5b046a07c49b78455076a1e1494e8921125a24bc4508227093211ec15f4227882e0ed41a38fe5069e31b445c8813190a076c65d88331961076e30b8373115a3a4408b4179aaca005c15d413f827e0232062c2530189030e0bc80c3166505e61e18b25048205e455e81db16561a4c1138b1d1e06127a113c24102f22af45858227154e08c4546950515fa100c0ed8b2b07862c942d584750cc6079422b87f10fca1a0c29380c110323a6444a808d114224cc4908417093220cc94e8bcd05ee2cd43c285b115bd0f0e1208179157a2c2c1138aa704622a34a828afd0cc6076c59584570d26204c9508b3507861e144df8adf1d063a5406a83e511d20db42ee84c10b45089e0ed8b2b161609040bc8abd0d2600cc5468227011a183c5928813166a11ec3428a2f15fa122c5ac900d042a10ac40384b501aa0e0c7aa8831007e29043ee85dc8857076c5958033151a089c046860f164a05e455e824110262cd45178afd0916194c585847b0816115c49d88a12ca21262113c1db165600cc5468e6f10d9076e0ed842b154d076e113808d048205e455e8813166a2c2c1188a8d082e55f4272818d2afe0dcc0ed842f15be02fcab4814b00f21a247c48b4f12662b4449189050e7e0da47a8442b844e02341208179157a204c59a82bd02be28ec56f8f8902f22af4113808d04820af40af8a3b15be2c2c2d98813166a11ec22b893b11420bdc24c422782f22af4ac28afd04822c2c1fe836f044e2c9450c8673289a2a3409a8aa709ca10aa113c241161605e455e8693254216b41138a1d154e08c454693c9031a1d643e78ef50a2253c2113cb0b0b7e2b0c11345bf82f22af41208bc909ca2a9c1188a8c844f2b442d6824102f22af434992a11616561457e83fd10262cd423d87f103d619b4113889d0f0a248ca788bcd163a152c4e145b382f22af412089912aca2bf42028a8c893f183458a4179840e4dbc58585b3151a127c1bf801902f22b422d9c2251615127e04682070482127cab2936e893f) (q (ReplayFast.packedGroup 6 0x21f4030933d0a39070e0dc81c5038607348a991f1024e059c0b4825d050a46ca0e2c1b9211642b40e2904f024e059c0b4825d050641da0b2c35f003e03840b281cf21a105961af80e1003e3634089859f02ca07cc164cc430462371a0f9c5ab28f201c427690c682cb084c4a7807120ca40ec104837717e1023e00f8d8d018207cc0478c41046d023e047804302ca07cc00f8d8d01820d7c31f86410d221a3c72482e711c60d6416443718e9237c2164c2c906a50d6606081a70eba0f6ca0e4353839e06ec83242e786be39243478691011e05940f9801f1b1a0b9c02180c1034e44fc3ae93c30baa0464232837105de0eca173c1b90593098411282c8846f08dc164429d8c66522a106c37d046e30e2047c16503e6007c060835f134a290410684650fba204c04787d708264f2c34784950c6618e44c385ff0772018c982420d94822694a12841907ba08320b2c59d0b3e4aec08a801f1b1a030414e89a50086207ca6485cd099a199435a86a3002216cc183843508ca19340b2801b0a5d0a762ce859f022a07cc00f8d8d01820d7c14e84cd0d66132c33292af25761a8c00882e71e62083452042e78b9a4f0c2d98f26853b4aec02186e114821ff410641f3818207ac34981f3022a044c2ce859f16b2084c10b92bb08760cdc2458681255e19940058c290b5a164c48c41f38d26363406081f325421a9c1738043227e24349f4829d04290b9e17387dd0fc20d7c34981f3003e0d4c23289b5077210e410a951b149d0d4e34982e70fc207cc00f80c10832122c10a82f587ba293a173cf2903e61a4c00f92a105ea1bbc173809501960cdc5ac42f585ea1342173c01f05ce0bd45b942e7803e0b9c17ac04314810b9e37986e90dde07cc40987e30f9a23c45b193e9053b043c19b41f38dee01149d1938e803f030415d80a9003e0bc41f7401f81820aec2ce80a90786030400f8f290575007e1a980c10576167433380a91b1a0d7c00f8fcb2796548407086a71e1227ec5ea87db0faa1f8431d82f503e6021c14e83f50dc2133ca208e96853b069c772829d05062e7426a916d28a2480214ece850046253c279924c83e7390408c83591dde0dcc4248ee500ba0e247428285216101765c48b9b1715008e742924a803f030415d859d0cce54841af80c10576167400f8bb70cce36349e58bd507ce087c5ad401f81820aec62080c105760d7c07089fb003e0d4c2ce80a91b1a0d1c31d868f15f21cfc3a987c5023246544a084130fba0d641f886cd0e4637dc2148023152201745a5821f16b9017622b952b0cc6196c5a2402397722e2c3c58bb0803f030415d859d01523c2417a82e70cce1a9c320863f06be363443e8ef3023211dc4ed8a3f00ba554c7ef801b003e008c732894f12262edc0f984f5053e491429f925083e70a7414d8b3d204207cc825435381820aec054875107dd0cde2178f8c85930ddc61c425f86ee0d4a11bc2bb04620cda106c7e1149d08161f482e283b71acc97a40c1859208dc2cf849f1b1a08140ed8a751e5225cc15f86330cd22844106808d0252377461c8def1bca1a0c060420d882e078423481df024e052c7b688291f39076e1648d8d06be56b411b82c90b3e3634102835f068e076c10681e103be049caed816d10523c5a106c59f102a02341fd84150fc21f74290852310fa50941068a870b7e12d41cd420d9bde37743c583f083b70b2420b81df02e2204c0ed8c951be2120c34580c7041a1d8c7e941db859220546c681db1972087c62c41db86be2a1c164841703be05c44098d8d03b61a2c10f8c5b0ec616420edc347059208dc2cf8813082e077c23488151b1a08141af8bf103b632ec2018f89190a24cc49e8371031e4394491825f2b064054268873f1e110dce43e962b0a4108de1af8205059211dc15f82371bba371c2568d8d187234bc22d85a5177e395464a8d9704de15dc04689a121020dcc28691f68aef05041ff85770b52453482093450a1e453a2d4c1d5103e45ac84082090a1a449c08991f68aef078440f91e688b70814113823785923634102835f046e116c6a28e1d189e115410f8cab2a0a204c6d689bf1c49116e11b82c90b9229d427195050aee11541af820508ee0afc22d89a10b52513c2d78d371b42380c4df8dfc8b5f0384256860d11ea16ba2e4c577046e087c64e860d196115de11b82c91b1a31443068c4288ef3ca42bb423788b60b246c6820506be0d1c54b868f18820afc4d0823708ee310c60784ad082e2efc72a8a55141511de54b821f102a32e472a8c850806076a22dc2c91b1a081409485a5046e0d7c1a382050592363409485a50b9221f4269868f18820afc0468477150e176422d93cb1faa19a4265881f1f4e07840c983fb0b7e1824b21445b950e023422885850bb60fec24c86091136231c1cd8bf1181e1a2c063845a8737087c6368cb90736204465d45db83c2077c093816d008246522ecc35f068e08141648d8d025216942d885c982521a3c62082bf011a11dc2e49345102a39542df88130fc208dc10f80e1095a098440d92408b93023423b8a8707b2132c40f8fa703c2064c1fd88150b7e590c25ac08d08a2126444e8923096916fe62c8c0f141656a46274477962e3272164c0c5040a08b432d80bd06be0b0c23b84570336200c1a3834d0592184c54b8623079a11843c289bf082e) (ReplayFast.packedGroup 6 0x4f4c390871f0182253c34b85ff0c66060a0cdc29d001d060e34b817b8d4e003a0aac68f001d03e600d846707be583c51340c7a86e031c06cc813001d031e9958521018e0f74136817107f637f46d083d11c05033e466800e818f4cac06040c5a3c213dc3c88209051902962cf8388805308f407c40178d2e033c7de400f818a005c1f98029079a003c16180a50186031c0aa80d9145e22a42304155801e0b0c05280c30e0a031e05e801703720fca007c00f00520f3405e801707e6031420080a5018608c40eb400f817a00a41e680c5002e0fcc115834b044a0ed400784930d3211d42008b53113621dc443815508c226043d78e9b0ec2031a0aac89b10ee02f401483cd002e0fcc115834b044a0ed400784930d3211d451480c79d024ef2007c0bd00520f34062801707e60d2c156830b08a2100406c8b531136003c1e340c5811a005c1f980bd0462088405280c3044a0ed453d82f708c102960638017802e08e40614017802e0fec0628029079a0554046836f014a0884a26822d049e213c1a64155882e005a052c017014a105c04640a5814a070c06287e504a600a41e6837f06de11740cd8155045a290caee82010c5a553c05e83b5045610bc2198535010a11d40f3833d03060b0a0aac17b0586005c1fd81fd017a00a41e680c504560d2cad440a580520f3400b8417011a0dbc05281550e0a0d340bdc017082e023405e8029079a0c4c115835505b64aa43364155802e0fec01483cd01b20554230817b2735029605280e083af07f411040a583ae1c5c3d782c30ec2005c01483cd082e1efc046819b049e1104115846b014a1db20ebc80100520f34161847d0ec2070c06287e5002e0fec25184170fc21f7405e808d0336151c22b836f04de0c6c8f18f4323ca477c44d87870f124e1437e888705660f2c2f687b48387075c0e18bbf08c1070e06280bd08ae075c2a380291782554c00b8e8f038623b41da82c304da1f941fd83cd082e02340cd836f05d609fc1ca41d78386005c01481d70d2a0cd43df8ffa83af00a41e681c30e0a0ed423f826d002e0fec230817b082e02f404683ed06de0c4c1e5822b1112248c16d41c384da005c1fd8029079a03640e1846103ae0f440bdc029079a05c40bd8e8d0769075e06c81c308c200a41e680c5058602f422b89be83872efc0aac0d9018a02f422b84e500520f34240801707f60d344678313011a08ac16d892d11420d5424c401783e2095c1618017064608e406180bd03861c141da849103361fac10f822103d2055423395371e2a075c0498061079d005e0f882390186095c16181c30e0a0d3400f819b04a6005ca9b85350eb6465c480829084af08e406181f1003e0c2c1b141f183e208e607283e9076a08e41bb82cc8473039412b41f1818607c41a68239017a070c01483cd09261c1434c93e11d6a3c341614239838608e4382854684730d340f8c1f12b9202320f8c0bd018a115c3f28029079a11d40e1836f07fa07c411081fd04560b6c4908927125a220c450866d16a60b0c2488705076a079c38482ab058e08e43c2878b08c23d5c11641fd818a00a41e680a52bba11ac0fe8579045907c605e837f038607c409486ad06990b6e062854913c6081c316822c8387205c12980c304ae0d0c166402980520fcc06380c3017a08c4112822107ce0ed2063c3f3011f08ec05e40298052023c063803307722722063c2cd0185023e0e182db0c260d32014c08d04ae03143f28403130608b432d89e31242023c61b92831caa0ed4014846103ce28ca047c0c5130608b44f1892110ee4a2405e845d0fca070c115808f091a3cac1da81e708f20dec161834b055a031c5c983190e110dee79583b508f208ac0628983045a196c22e825303860e1429a837a8807095c05e81292b0a0d3212bc25701850fb605e82210252086c1f941c3817a10541f98241082a0fcc0e180bd046208841f3c8632b0a08b430784608387070c1f343e9845202f212bc25705990f9e20a83f287b7483c2f59170877305540c98e9c87370e6c15d43b7a6324c6a1cdc16914810e2613c826b023d0e064fc89ef051627ca1bec2552b410dde0198f87139104fe4e094f1008658ca09dc08d027604fa1b9c66b1e823b0a1afc35f22be06fc835435f8382074c829435986b245ec0df90a486b307040e9905c820726ac08190d285ff119400f8ea104ba1bb417f42e78966247440642798b3e0482102d17d037e429a0e5d0790f0a04d41db906b0b8a072a0f9c1f3206e44a4142912283e707cc8168287205507ce14f89f6838b07148fe82852381071614f8293232105960be873d2b4a4212060c0c10a1a142c27990c28183433428784fb24cd007e00f819b08ca03040b282790576070e05e81b9844a0ed20b2c01f0336119412980c106be0d1c0b2918f289e4f8434c80bf0196033c0b88a2707da06e421684ef08ae0e0427e842483730d7c0b2801f03361a64a2780cf03d6124c065820508ca463c51384fd11da42340dc857528ce1f843ed935a8373293c2b880430a463f541644165803e023e1298816803f0d7c6c6801f011e204c1b88231172d023e409801f011e1a4c6c6825e811f05941af80e1011e007c0e790ba82cb0d7c070808f003e36340b28585037213fc16487e10a4506e627f801f037216140478d8d01820d7c164897f0386))))) (q (q (q (ReplayFast.packedGroup 6 0x114402681bf021201cc8f0800100ca326c8e583bd288e05fa07bc04b233e41a4015915d037e27bc78e80f70902078c28e817d233a1ba472580430a96469ca4484cf231616e42e985f92352511c3bb870b0792127446b87b681ef012c8cf9069005645740df80518a2646742aa86ba809741a4015915d009a06fc23b85eb0a7e126c8d488d126c612b437f8582805741a401581d300a2466a015d0690096467c0158535233a078c28d838505750146834804b233e014429a919d03c616548d1932b23161c3407b84ad116e164c2c340f78096467c2ca91a30bd20ac2025d069039e41a429a919d03c616548d1851502fa018c01780f721de03fc02585a100e5012e8348535233a078c2ca91a30a2a05f407b90ef01fe14e43898063005e27bc78e804b009e447c8c58ec7267a0ccc1f181210aee003c8a1849f06261a9c97781fb0576062c09c40f7a0d214d48ce81e30b2a468c28a817d005e169407b847311a64b9c2588531021241a401781e300e6012c027911f23162a2c99582ea81ef41a401781e30b86450c545911f01ee012c03945a5a0d214d48ce81e30b2a468c28a80630b4320d498e849b0bc6560a29ac595234641a429a847728f2467a29ac595234641a4289919f0a6a462c147919b056241a40e7853e8a6b16548d18513233e41a42c984b30a691656834872523c20a9c2598593233646a4a13853f233d164e0e790688b23073c15d458f80f24e1c51d80dc8b1b0c540074587a63a126a2bbc5c3038e11cc96e84b08aeb3c0c007457183a20aea28bc68f265d134ea1591e0805711dc2b8802b0bd64574259918b23c20a3c3ec919a805701440d785770ae2134c8ce8051035e145c0be85870966462c147870d233612b42ba88bb228620dc015810900e5161e0ef81d90aeb15c402881af03aa45742f585750b071f648d145798fa6469a2bbd1a30aeb1bfc24d945f095915c60d7853489a706bc29a84d30956147c0d787d1234e15562e089cb0a8f4b7423945358a7e46a2290c59f001d147622881e323460f7c8ce450f9bee047a286d6250231008e5f785eb0045142eb1987dd05d5141e3488c408a0b47840e781bb0f22414a27fc903289600b444240f7821203dc81542578912095a279cf4d2b05090e24482428797119467f421d843a0f2c55c421d843a13ca27ecc3317d608a455144fb8cca540a182c465060913e610f86dc89eb3a4473b44f3846a323a278d21f08ae488a277c461243513b611483c689d7086c0614299853225d2140c7c308820f3c8fc921f050246ea241c4832a0d135e9218457249113562758726893713ac24d44b189d612c225ac4eb26c911ce2758472895b13ac26b41e38a0e078a251c50503c501be03781e280d301a40f1448d8b2a078a241c58703c5120628681e288ff18540f1447d8c1a078a23bc4fb03c5118627c81e288bb13cc0f1445b89e2078a22bc4ed03c5114628781e28883142c0f143f38d160fca07cc01501f110b622485b2884f122c21343c38b3a0f0a186c161061900a6072802885f752fc17d44298292160a0e1c1af03850a36389828c816f039405b4425803e2832201c2b30f35100600f8a6887e7121451a43ed801225121f4c685215d067600f819c87cf58b416143df8dd247aa1ecc1e30b424d142c643d1844a37921e7c4ff03c508163d28c16838307041024369a7ae16b480c436386c6007c1b443cd8c36078a1e5caa3043e2c1a1e3cc39043a32521dcc59f053a00849e3815309a23b721dac05b2acd0e563dd8aae87271bac77443898bd617a48bc43858b32003a1bfd1730bda489a1bdc6670606595c2b5424184820dc2036c06d03c50dde2c781e2869b419c3e4877905c214ac0d04343801e1bdc02280652616144439092f527464f2a19ac667001d0c6e00783138e42019434792f481e30e4c5db407b81e201ea0a3ca8b148103f60a380fd2b81086e1ad8312838707a40f5934f03862acc10d8a9c863303841b8909d06270d4469742f79d220cfa175c1e114820aea16dc12b025e0b32115d40704550b360ec822a8593191c32185f50bee0fe2163c5550a5e020408b41c983a63fe20e0c1d3038106d616381b50392417a135c26b02410b1e8a081bf20910b0e7ea852303c5094e40a82528383070482f42b38cd2003a156c003257644f42a5932e855713540f1428d8a2a4d0a085c48f26320edc7fe83bb238d02ce946821513ce02cc545899a81673aa461480b281fb042c07e910480e301c40f140c18a4203040f1427f80c6515213bc3d903c509be25681e284af3d3c07541e383c6371a11ec5ad123108e640a800e840f0da44dc836a83c7003c4a7823d17860b24335938f001e253c12b823d17860b2440a88131c06380411c869303c634dc2ce8ebb040d08f6007923f129e095c00786931882081c40a8e0103c634dc4008f891266248c2a4823c84af253c007827704ae3c6c14e85a302ee09ba13bc257139200cc137cc43046a030a12bcb1504762f0a127cb05279908f6a828da114ea1a4c0f18cf31a6e007c13b88f301c20d3c7a242399b1a33ca116d08f0bda415209ec4e30026005409e422b934a0aea110c4071ab50806648821b186907f66c68019aaca00620f8c021001d075e9e5800e838708941188a928373406c0614183899a595426540c787ba018487880c72656) (q (ReplayFast.packedGroup 6 0x68c1c087e10a46240c00e4393801e20541ba810105761f840078393075b1a3c28585ad03aa242a1c9c01f0eb60e4c0d1832e8727007c3ad84cb09920024359931b03460dce1b9846108a243121c0c68f19363a1c29b437582020aec00783fb0512105c1c5857286e7435c23b926c86bb138c6fb850c849309247d387e105850d6e35992f527061432199ce5d07fa082a197c32f2172128c86b432f83c611449314327903e0c8e19190c508ae42e2191c1e308ee49620d1c289003e0cba080c2bb0202068a18ec01f0eb60a241ad4101863a003c40a868f06c6077c1758191066615ec1938c9b02020c8c74386bf0d66367438a87e30c8a191c1d687ac8667003c175801f102a1d6c144833307260d6e19791968667007c3ad828906650c76007868f06c60084502859f022a044c0ef82eb267e06440a9842f0866009427a86430a5a3a1c18e834483470aec0078289003e08e40d1811503be0bac1ae866b02f2106c0ab8eb300c6018406087db06b61cac1dc435b803e52fc1ad90231fb90d6e00f875b232d0d5e0a4893083470aec11c800f06c60a2400f81df05d6092409381ad1d22018408c859f10260d6c1b98375253e52441ab81a32c22252a1bac7e30f9a099c8ca437385d61f6c1d7919486b705e40ab933f085e10cc1a2927d259a4b3c7cc8f7286af007c3ad824b232d0d460b8926286670a44197c24b06130c242b1431d865e19bc7da89bd0ed10c2610f855e8563077c17582c3024e1e72144c0cf06c5097635a84c30a5d092e00f822399d2194415f41d388aa114c5fe41b5a97e04820d4cec1025105c6251845724d9041e250878f0f8103d61c088ff11f103c608380f50186003c15d8bb7274e4d7c23d869316924a0c40a8b6f01e22f7c55d8b831186123c74a831d011a08540b881a917aa1b045d381950d3a3d540e941a9801e1a4c15d88c3011a56145e48ba71e162f4207ac00f057631040da82bb03522d249418b6f001e05e404686ab026a2edcab081ab014e11ec2ce8af90e7e102407a849883a7460c5e841a9976e087c0d48b5a836b2edc00782bb0b3a199c0da8b49043e4e3c5ad41b5976e0aec941835516dd06a615d817f9e52003a0b7c54b0ba504369d380c2820f03645f040f5913a21bc440899881af0aec94181b0816b11dc22b9092811f13c425184ee805302f403680e5005214cc56189b1049605fc11780d6805302f407280b5005205bc04782ba816b02f4083823b045e048c4dc8c3880db01b405e80b5001e166415d8123043608ec1178223187226e40e940b5801e01b4072834701ea02d434781a9021a0a7480d87d70fc20ed4767858e821b03d41a3810d03822904545901a835302f408340b58246043405a410786b62eda05ac34700da03d405e81070436034c20c80e5016a0d6c4118bb7074a06d205ac1a700b60f5c34989b90f1a06a478180b4820f03d40368347021a034c1444101896612ba06bc35116f101b612e82b1020e02f420c800f06660ac407a80d7057601b407283470202043411d901b045e0c2485a807906ae19ac23393cb06e64eec4e48b1120bd0d5e619826f18610cce00786650562039419993cb13910cce05e80d708fe0aea158d64f01af035c0074107820e043485340d781ae048c05e9283269d035e091821b056e097405e83470d260d5c06a80d7056202bc1994357891e4d1c10c42b184360d1c091825d017a035406b82b10667107c20c810702024072158c21b12c60ac41a38123091e1a4c333854f0aba1c1c95942b18246086c15b825d068e03d41588333091e042c06c80c124fa518c9684333817a4d3a158cb8d016203f2153c3750f3222aa12ec0bd06b62edc1ad8221880e365a0fdc05d173608820e9c35b192903d608380f5021a40d20dfc123060622cc10d41b380662722028c07d00a1062e01f855b271905fe1a88c0282730eac0b6412386b60d5c6744109a196115c85f40bd86b602f205bc0b7001d02f608480b70179042607284eb021a040407a834701ee02f42478e951d06139406a869307ca08544e4810918720d5c3418ce9056e107c232825d007e02bc18082bf0e7e19842938e8b117a231c2bf857d0ec20aac9688c3d08d1042607b808d01ca13ac05e95051b2e0ffc1b78693091e08540b884e51392204c9cd8df081ef13b41e3823517e101ce1ad8ddc80a3153c297404dac66003a025ca3f099900be017909708ee4882017c45d09024252015c80b088500068348001233600ac15391a2805700048cd90690056457402681bf0faa46a4a23853f078a467c025849b0a26145446888d9233a05f44228837005e0a3c0d9817f00e6462c8a1812301fe03cc03290ef223e00ec706404ba0d200ac8ae81bf0faa46a429f919f03c63f2c8ce4001a0d2000422891a303c646740258fcb233d0006015915d20d2012c8cf81bf00a2012c8cf802b22ba00042699446800341a400091430096467c015915d037e126c46888450212502a000c04b233e41a4015915d037e03dc8d18451000214448ce802f0daa0a4c8c580650e4204e4a23849b11a64b9c25a853110f60aea09cc0f7234641a4015915d037e012c8cf8451000214448ce85550af1000607b804b233e05f4269906901ee468c228804b233e00ac8ae81bf288e126c46888d9108a20dc0004109877a0efa000d0692346) (ReplayFast.packedGroup 6 0x13f2042c1e3207101d635289928043205433589a71a0e043c6588de5019e352c1a58813130a021470e80211c5601d437a808c80eb38ac6f2866b134e341c0108075168d043e1e88020810b19ac4d38d07004220547158de500ea07fc0a88161022a4cfc217866b03fe1a4c7b6861d14cd01d604280a7057e15046a58225019e32c2010c66b134e05e45ea8d07011a20547158021130618b4aa78db3057e02146f283fd0e8615241aa82dc80432f5440a8e2b1c3a196c0bc808d0f1619ac4d38d0708b2204c716801f1bca11ec3fa8929118200842cf8279014a047c7bd83fb0fba1f8420d80d30532188a010c65b049a0afc3a1826f0905007e00f807500420a240878115844a32c2087c075003e3792080c201044a08c45f640a3a3d6174c04bc6b304ba004c98d401f8512008412f8097003e33a411c800f0d1e00843358f1f021e310408a875b168e023420d825523ad025e11c80d9001e1a3c0108289003e0d1c0518f1f188204545a38097044a32e204bc0971976159423c8118812f11ec08c82250ac5020e96b875a80eb00840418239044a05cc2f180a30202043c03a800f0bc6008414480970227167c23f4097835e07440e381cf2156413483187e102a2025a087c00f0e7e092c05383ee80eb003c00f875b0ade1674053859b00e904066ee860f0041028e010828904bd020e0418289047232e2041c08305122fc43f880a300420a2400f83470202043c2b1811308f604660468875057d044e14480d91975043e007866b05121674a908cbb001e1aac09a80a7003e1fc408081ab0bc600841a3847b01da02342058499113a0fbc43788810e7e2662051c08305122fc401082891cde31f204bc1a50181020e01082890462325203ad2e509c20302010c0f1001e00842ce801f0a0e127c03a81790226020c0518085021e025c1b184ff082e08e40ef81e114e204d40a5806300c203043ed8f012c220d143b0812d090e5544499893b109a228408c801f068e282c61c81d31dc104b62cb8df08233007c22f821f03ea198c6f74113803e050a041c08301470d8c007859d02323e5c0688ad681070a24007859d0a0e199c9e5801f010a028c04b80830202074c1b18cb12b8e04d45f88cbb06fa212c3ea892f095242da080c2891929020e007859d003e127c33393cb018250dc27f8417232901d600780210cce16749e5807507da0d8c04186ab014e052474891be810701d4007859d0cce4f2c08084b9001e01d4620863f0c82199c2ce93cb07da0d8c00f881508e2020c8df81290a0e0a240898a71025a1f8432b81e0825b04a414480c100c606b409381e107f61512089c1df07f610542a241018a36560c2918063010f1f840ef4083864a0cb4748844d1fea04b40ec407580ea003c2ce849f0cce0d8c3ea8f970fc2077c0f0808314e212a402185668107003c2ce86672796093409485070512365c04683ff0a8901d600786670b3a4f2c12681290a0e0a24060930b25be37dc0ef83fb06c6063c2a24021801e0aec0808159004201d4041859f02260d8c72a8129010e068c0f3930b031d079e13b92af06e5068e00788150495063e46493d525be4b22043c00909c609dc021841505d5020e03a8021082a0d8c2448083023203340688a390561020e007801f021e589415880c103be0bac47492a10bf60c4c76840758042003c00f93fb00ea0d8c2448083082a1f5440a8e550642077c17588e708e21d6c094803b02da092c95080310c7e0f8c18e408380ea0d8c0108489082a1f54ae688e70232395417580831d22010cac14083803e003c40a875b082a12243ea88e7023239541758ecd1d2204a40ad837480eb0084007801f0b3e044c3ea83630912204c72a8415010649f40ef8321068a021c40a84710496004401883e28043003c144801f068e19ac4c180210e4a3dec96b933f12620d5c218842f089e10cc0a9841506c61d6c939830b1d2200944098e55023201d4252859f266e190c296899f253e1f5419387db068a0de4125820b0ac6159413682750d9a10240f384790fce1a3436784d70932226c44f892f048e21a4403880505521cc43bb8703070e095415a841c8043003c4c1818f0b3e0b0c0608f7b0041064e8b29061050a45ba010c021023224c49c181531ec5063e007866b03d2267c1618277022a044c985933f06c610c42178433086e0d148a293d500261a3c16484a682b30aec0808411001e05e40ef82eb2536064c0c7824306b650dc48f814b02b2007c06082cb0e2a0b0420181a309e60c9a1adc2eb003e003c2cf92df059608e40d183268487104400781df03264a6c1ad859f2bf24b7c13b87d504860d8a1adc41106b603041b184890faa4cd21adc41103be063c175815903264a6c00f835d2b060d6c268435d803e0d721bec1f5043e1974655437584960c9a124d25b08ee42ea080c101001e0aec1ba82490b3e0454089800f12624cfc219844f085e4b5caa7881f07f60d8c40987e1003e1d6c1448347065e09dc72e824b0ac615949858475068a1d8424c92852aa1092615d800f02020dd40bc866b07f60a2400f834727960a7435386910836092440a87e10fba1d6c16180c1278e134418986b325ea018c0ec8135003a397412585630416159423a876b035612641b78d0706fa22721bac10106ea0e4c007859f279619a414e801f0eb6))) (q (ReplayFast.packedGroup 6 0x560a02bc00f0c7e18dc324844b0c8a270c03a859f0136015c75f8127087e2d643f487eb030a1fa43ad836715863e0c0ac80c2824f003c21f86490896191431f80750b3e1fbc22487ed0fd60dac19d8a570681026e02b8229001e18dc02b9281040600ec324844b0c8a18fc4e180750b3e006415d800308921fa41b183011232026c9d787eb01c209041a9405782ee049c007863f089619243228075082a06bc3f787ed1c821f743eb800f0c7e112c324864500ea167c00180570a22326c1f8821d0aaa26cc7dd40578c7e19142ff89c903f6015c14f89b309ce27d2093c00f02ee18fc22586490c8a01d44e181270fda1fbc7208003049a08148ca424d83be1fb43f78e4100061f8c2599194840b409c3908a02824f003c0bb863f0896192432280750b3e270c00187ef0fda111472081df03c2049c126806326921f8c12a82051402465212ac7ed0006112421f87e902da56dc3d6803b060e1acc97a957d2b7a030c3f4853d02b2158a126c1e103be049c125902700860ecc0b641fb9fa217a47ff4177801e1924225864513860aec0e381fb049a05dc0dd8e4704aa1f847344255801e27cc32282871c9e01841ee8381266509360078649089619144e1859083f7073c721405d83f60172125c51f04ed091e0e88210848721440074229801e363400c89b9021908764f989951cd1085e4f4800e8423073c82c420f8e32081e98d8201803e083a05ac201016a486a0ffc207000207fc77f4207852e0a8436140538fc2014c100820705420a2c22d91e8840f115c6264201816a078c84a41ff85060a6c83e41fd803e047a0fbc5ad1d0e3ab20e6c0092885032e34b80cb1eda23c495241b7869e3bea0d5d5f30227007c089419788a2488a0c2c0e10eb6158c130900282ef074472b416182c2030a0afc4510882425a0a7d099090248a207bc0f701850526240845d079e42ca09ac1351fc611447314135890211047334113807e048207cc52706920fca056c4870159035615b874f067502b62938e928157007c17b409f81aa3b4204dc0c3001e559402d93a681331f141fc408f87b61f5c035c38906fd016e007805b013205dc02d8675271e016c9418099011e03e473789670cea01ac94087f9267e026c53381f703d24d2c2cc855b0872027c9f4805f04ee1f843ed88aa813f1a4c32688f100c616dc13b87e1054d023e02d9283013219d403592810ff24cfc04d8a6b15860d840fb89610d2607a420c93bb269616642ad88eb0c9a1a740b585ad1392023c9f48063026a11fc02e408f80be07fc13b406b80b6026494186930cea10bc806821500d602b49c7406b8d2610bc10a846708de085c21b805b01324a0c33a81e9285e049c10093bb0b32081c035875f01aa02040a48ac3265e15bc972808e80d7016c04c806b0052030a035c05b013210bc219821708ce50bc3498215024e08049dd8599201a037453381b705ce0cf494f821c80b7016c00781fd0d2619ac0c2842912624a0404f8093139e169a02dc00f00b60aec15e814f02be01ac00f8a7b1eda0084089811e80d7065c103805b057a057c233933f057601ac05581cc832f081c02d82bd02be2644233933f0cd601ac05581971d7e3a0ca8d81aa827b04f435f84e083f7103c0fd40ab95864ea4741405b857601ac00786930cd6106c02d801f019e036405582111c7a04842cf82432b0a08a2121c4192aa60a5c24b81fa8423003c02d809f0126007c15d821127d2047c478859f045311fc01042118cd604449c741f78cd610fc21b8a672501016e007881300d6016c059c1230185016e035800f032e19ac20d82bb0422016c75f81b703ee08a4059841907ba0dac8f0422980d61f841b59012842301ac00782bb042e3a0c4b08361083207320cbc66b0d261582059c06b06d60732056c66b0d2602b434e854f12ba049c0cb88df016506de0078931024e06dc0078931267e10bc10084330d2619ac71e80ab00d6106c1b5822903fe084441e4229801e01ac055836b0402258c0ff821d80d60dac10e83b704ed0876007806b0a3e166487f836b05763df40e6958508310846007933f085e1a4c3358e3d126201ac18688310b5a03541b0808f0a3e50dc8f0408f8422023a100c8d50b9a0c320ffc7e1039a03c20fac54b0086174caf941cd83a2073c84841b7815601ac1b581b88157003c0e68961083217cc15d866b25024cfc00f80ab023e2a2c0e49091036e45c2055c00f003e19ac0e69281267e024c04f8a67087e10ec4b084190be60aec067806b083607ac08893e9074e07d40ff8815015507fe00f8efe83eb038420c81fb06e2485a0e6c0cf003e003c335806b0836085c0fa84192aa607340fd8efe83eb085c065801f2b0a218c5b9809f0242167c2ce8df707b10736237801f0cd6106c20c955301320aec77f80ab8eb60734199909a8133007c2ce80a7024101ae00781f510a20264055846b0cd64a04533849303fa4a0c15d89b9047601ac1b1831883eb363406141d380da030a0d5c419074a1b2a0d2c6671e5d068e94f800e831f16740074173803e04820b8c17106a2118492c4161891a0afa0acc2290445054621794ee8293020403c856c807300e425b4143828642f422b90c8828711dc0f1925c826b483422b920e825b04b485a847724a904b60f184572181046607d90fc822b17d4464410f843a) (q (ReplayFast.packedGroup 6 0x44c957415d847209ca04bc097039a4c8a04bc2fb13b200442d6815504da04d43268097099a47ac004815c85f74d1426484cb0d660f04060414983a203c2096c14902590b2e14c89d907cd06c62b1822504450036006801f02c30dac00c80f6801b00443f087db02c2090400f836b058a0d8c38785a3066a06c438a86bf0df207ac247830d09ca0854006836d1e9227242db827110ce1934171854d05560a0e186836d0a62050c19187770db2090c8118a4d11f9058600f87e10506093c1448277066a09c40b0812c85071c440cd8159036603da138c3912be5090e12481e3218d06c60d8801f06d600641b182ff0fc2078407b8043061906c6388827105fe52cc16587150e1e007c73c908f06c60dac121824d04821f8417d90b1071e152c14181b120f6123c04f839f25664cc2183c2b729661c543878ea32be644f40058009066e3c1217fc7110596042217dc3df055d0b2e38a871108ee480414787e124950abe3f082ea84e3007c0ad871124d611dc86a425b831a03da12cd20522760c5c93a42559de2030a007c903297a0274007423d903a2194138402b82aa190c170873900561802105c7d50c09080610584410401082e105845d079e495a105d25f08ae499a100c461094649520dad20f212a0a3c8ed415d84da0d3c09a800b14d9056e1bb80c282a70cd40f792bc829b0afc2c580c2818b0554062410f8b5a0d2a062c26d047902ae811810e812309e403c811e8117007c1b540418012132c0c881d90196017c16580152616007caed82a90122022c05580411c7213a2020c041065d0246004826281170554048801503220764065820127de015caed82a903d20024265805f05963c94062903d28ea022a062c0d90929022e197801f2616010611c80c50ac500f606580912616007c01e914500824c6c154835b0116096c10186d7060e0a8c197822302a602ac5f3813d8ad23552048c01f055d010601e80cb02aa3c9400f931b0d7a080c09e8187031a17dc0ad814d04da010404881171f0a01440f78074812302441b2808100e9010600f8f9b019a02441688074807b032c00f930b26361acc101826904ca00f4020811705be2a540ae415b831a061c0658063003e056c985931b0d66080c1348265007a045c16f815d81aa28fa0add31b0d66080c264832f029a08e41b3414d803e43aa09ec13d0196326c00f81d903be04a440f832f26361c7417c803b06061f7400f823906ce082c11180cf07e22f9c7f08fdc827b06440ec81292bb504de09480cb03b2077c0da841709c21af435f84e30596002400a801f05b23ff40b693ef03d208a41548057027a470c12a81368253032c0ec81df003e055c0ae814d02b60c741a88ffd0252036412c41b58196007c08f81210586017c03c88e903690be608e816d02aa0b6c30142af853206d416140cb8472092c06582eb03be47ac3b786b31eca4e4c2bd40cb86ba092c95d80c1003e032c17d826d04820abc00281e706e63e9c0ad84c7007e2464890900f0ba21d5408b8ff105fe16b439b842f02520cf40a08a3e855f007c17d826d061e4aec39f83030222239401f80950de6097415781d90b9a174c2168435114d0abe00f873f02a20abc181809507f607548728a2105f204a406c854481970d741b0875b06e6092c065835d06cf0c2411140cbaafe032c0c68fa686c3105c3ad83730252088a1aec24b0552016cae483072a9e096c0ab89832a720e8c01081e106e60fec2b1820b1cba03643b5856486b726b496b435791ea11f46a2423f89f23a7a0d2c08d1872377411f8d96801f069400740198032003a03ac075001d0086010800e86a30eb4007434f89f6003a1a5d453001d0d2628b800e868f0dec0074345910a003a199d44b001d0c9e883800e8307060c007413f827e003a052c0a5001d0c961f5800e86433c7c007417982f2003a18ec42b001d0c661e1800e862b127c007417582ea003a13cc279001d0c4e214800e861b0f940074307933e003a17bc9b9001d0b9e4d1800e85bb3c2400742cb94ea003a163cde3001d0b06741800e857b53c400742b5acae003a158d33f001d0abe5ac800e8553363400742a7a7d2003a151c931001d0a769dd800e85334f340074297a746003a144d38f001d09de950800e84df4bbc007426d8cca003a12ac691001d093e349800e849b1a9400742418d46003a114c66b001d089e10192e4840b114425190928407094c80741fb8e6a0b1a0f2c2a3023d0616007868f0faa0da20c0c71326160eec19f4177801e199454041598a76003a0a0c0d9001e05040ba817702b2094c6f74177830a05060078df1019e1a4c6ee837102ee03c43b88d970282167c4b98f03053a193c33582bf1872284429381e507d237920a0c227001e1a4c0bb80f10ee2365c6ee86c9152e30e440a808d0cba37bc1b7878b02820ffc6cf4177801e37746f880cf1a5e1a247d08de502ee167c18a93cb057e19a433585271bde30e47c481e50b7905de0078fa11bca06bc0bb8180830b003c6f28175030a067623f80f0830b003c0ba8df10d0a033c69784850d261dc462092a11b2e0afc2c287b306e20aac29394e882ef056407883cd1bb9056600780cf1a5e37c424287f10d2607ac33293cd0b5a093c2c2859d00ea30e41b882bf123214942319287055e02fc0ce8ce8824f2044007409b8226) (ReplayFast.packedGroup 6 0xbcc8194071800e0b0a025c0bf0083001c0fe403d800e007c0bd81550a1d004e05a94790845001e01e8013009614840c78007003e045c79d8041040203c495d891d00e2293c8f08791103e0404839407f8462157a020c01300fe020c06780408107004c06c80e0807b00f4009407f8096004a03ad30b01a9010629081a30081012e0038521041d00f629081a2802f005c23b8196802f425423090988027063c290807f257600f400b801f00960804078801300ea033c0a0823100b609ec5f38c0e80eb005c01e804b040203c40c78521000e097c04192d7026e0dca009c20101e2063c29080070012132c00985cd0546097c0048015003e3db408b40138a42063c00484cb0026133412e820101e208ac120807480ff00f4025801704950106290818f019603c400380410106097a025c0070a42081a020c521031e032c0788007015a05c201ec521007a4c2c00b818f0e3e1acc02084c904950106290930b031e032c163824b23d613341668ed305d500f600b8093061600f4078818f04061acc0038521003e045c02081eb009603e2020c18f0d7a001c00f81171e6a005c049830b007a1acc290807f0e46092c26491eb099a010416682eb07c230a203fc18f0d7a001c00f81171e6a02fc00b8093061600f407882030d660afc290858505b2010426480f9079a250c0a095850c323a24712404182aa16b403a403d831e080c35980070a42007c0d780cb05b2137c08b803d152e05e451f80e3099a01fc19781cd060a08fc02081270445024e0c78017000e148400f8093035e032c16c84df007a2a5c0bc95ad031e001c00f81170a42032c16c84df007a03340a5841705d5024e0c782030d66005c003852101e2024c04a80cf01a2033407c84c91eaa097a07cc0070a420cbc056c25f25ae04da04ac18f04061acc00385211a5e02541978231181e0aa496b813c812b063c29091eb2576293a049c01f067e063c15f80f10126352c697840f0d6614841e68d4501b208e409f8d571aaa1e1423d865f0c460d541188cc90552303a049c52108fd005e00b818f0d66148404991eb055d024e38a87130a42007c0294017802e007c00385210e5a1ba408b92792c56014a020c18f057e16140a08c951be234bc07c8ce8802f005c00f85210302001c39686e920fe1b9c020801f000e045a020c521031e089c11c80cf000e007c06880cd016a050c19183091eaa0d547ee8d110f1604dc0bc808c802f007c2908181031e001c11c82270e5a1ba483f82230645001e120824d000e014435e86b5044a148400b872d0495005e02886bd031e52ec00f81fb00fa0894088852105a24c2c2708063067e0b8400b87d5065e024c04a82bb1e4a04a4020409586a604dc09381e68127148400f930b2311001e290811d0fc2001ca3c805583be091c0784007831e0154003811d0fc20bac01d825301b20b6c1128521003e02d4191816b0ec205dc1b8809301e204dc118847f172e3e4c01040938ec205dc1b8818f057e0bac01d85210b0a077c04a82a90126055c1898e9f0aca0b5c0568356812b04440c78521172e087c130831f031a025447a81a908fa3f720bbc18f003e033c09b82bb03be3fb436b882906cd05ae29082250346059e1218457049104de0c781b10552097a08ec11d01e2001c02a82250222063c290801f065e092c09b92df27aa3ff4153835303ce083409381c6826f1484112824b2616063c16d80f1003e16b42fb82cd007605ac12382cd074a141208ec055044a063c290824b023a16b42fb81df0083105c020803c823b0894125818f0a424b7c2108136800f063c29080068177097c07840558a4201d4002873f0a4201d40f48225031e007c05d824b023a589402a411d803e111c290843503d207ac0c7840101420c04031820d03be46bc4858177023902ee2908075089607b40f481ef044a063c00f87e10fb60bac2eb803b03f2059c2d880bb0c0e4f3c029405580aa0734125930b2b3908ae0f581e904bd0896290822b08a21484472818f297e52cc00f8225040203c411586b500a204020e3c2a903610406290846108fe071c72f8e61208e174c1278155020108ae290818f2966007c11294bf11ca1ad4028820101e2073c7338e69038e412c12085d2844b239435a80510d660e8c95d94bf263627640aa85ad00ea07a421a844706025892100c18f0a42032a0f3c371044a0982080c0210201065624581950d3d0736102921f03c64262041c2a9010503169af9390800f08e480780c505d6532400382c3025a1f5427094790649001e00385a282bb42cc2f490be818b001c3f085a301820b0c1659460800f08e439f801102ba09340e68201018a08ac3f080cb0496079c15d800729920bd4614422b847251740ae873f003e001412081fb00ea080411580c50b6e004412681cd05d6173413940c582ba1cfc0028011047209340e680c528c209ce139824a8457090400d812f17d201d2100c0110472057412681cd01b255ec120873f003e00143ad82a928ba07ec03a82db040216dc166822b0b9a1b94125422b859a47ac06c824b0fc2077c15d835308fe23d406781008403004411c815d049a073439f8005018a1814a3087d50495073639f801f000a1d6c154900f09c24c6c0fd80c50012018c2fa822b03be076420b82f882bb08e400f900f210607340ae8200839b)))) (q (q (ReplayFast.packedGroup 6 0x4d698586b30dee0eec8f0833f09d5013e02786b50e3203643b4404fa28a002400a93d502aa4c2c07a84cf009e4cbc2e38135296a0b3a096c6ef14dd03fe901828b1fd503ce0638441054a3faa063c15f029d025628d812c812303ec88040658846031c809403f8e4a0194161808301f204fc04a8091007e030c07f80f306860a7c00040ff852604fa079d1dd01e603fc892896f21e5019609f8095007e1444032813b0526476209dc725007e0254032813f035e0a4c2848555229204ec8f1406599360194390943710f6500a09fc091010604fc0a69096827f025401f81af0e4a144484986d50a12410c09f84d50dfa1c04850907d19361f1ca1b413f91ee4c7424d84730bc61704a1b909f0277530c8f040958122020c2d1815e812304fc048815f0ab6025422882ce812b024409f815f007e4c2c392813b1ca602548f094250622523a09dc45101231634392803f0122105ca1b9188812304fc25d84bd0e4a0e141d4803f027608e40488c9b00ca1c8418d83f725ea0cd41a687c71ee502461c2808301f20ea411c8091116a050c3f183f50f5a018c35f92f48287020c1c280f926923ebc97b413b827e00fc3928417082a326c09d413f8e4a081409ec385058500fe392824b007e462420b813ba84a478201fc7250182005c1c2803f03be409c7c7403f8e4a092c00b80c1070a04ecad7815503ee3f0427280832a6a174435984d1007e03da09dc7250182092c09d942522720ad209dc08313921c9400091e1053e42542f585e920ae12cc85040a5866a0a2404180f901ed02460418091014a0a241538335271a06e2052c08301ed024606082c30106024400d825b00c606b414481db052d024604189cf01ed020e00f8007007a09e4052811f0122020c16180c11d9e017c012813b0222105c20a87d7027a0e2c0c38324827b001c04182c3014a105ca12803d003e047c060805f082a405c12982791d9e04ec0888def23c21e440d2413b807a007c00380830122047c060805f0336029447487dd064d04de1e5836a8253064c2f690dd24120a148e94127829a049619a817a823b428407d80ef220644dc01d938c822f0734918921f0aaa4262052c01f014a00f202bc43700ad025e16180970181045623f89c881af035c10d806d02461224a8a807504ea4b94125410f8d7e236c1ca40d7839a1b1c05a40ab81ae01c404fc7d503460af40aa801f0fc20d8c1b592830156181407b818d091e02b404f8b63015e3fdc178902301864d7c62740ab803e4c2c93c9479051a084c055407181ae0af406c8011003e01c4125930b06c60dac941810f022a139407b4115803e0dac9418363056e05549ae80e7091e045c04f8b63033e045405784190742011a087c7e3237217f47ac82a726b9035e00f87db00e2092c98582390fba0d8c1b591952986043c52081e1073a035c24782e281430c54199407f81060aec0509417000e094c3ea87e100fe08a4190829d03ae06c401081bd03a206ec2f4917f0bf6491a03fc7e101060aec08e81cf215601fc111411d810615c2050c0d90142038208dcc5b046237c2050c11b05521c3c01e872b05fa001c00f8173023e1f8405083391d2202947a7839a823700f40ba801f0fc2029415d82a9046d045e0708331058104460038229014e075c0884115873205a203bc07708a2064a06ac1c501a901062408041088217b48304113825a0b0c0ef8063121d04467b19382820343e48148293222d03e60f881b281ab25a483740cd827603c2010c0211391032e00f811a815b0ca416040a38426085424790fe8127122c0ca8214807f00fc02182a2810b412c230904680ef416c251906080e301c422881e31f7101c673384a31cb5013e294852b0d9a137c012403986d635ec1b14031809e11dc027803900621204934404f807200c4862845d219d00c601c837300720c8c01c803108ee001ca59910f01f6030a018c03906e61f8485581d101e200e4191837300e2152c73690c5000e00c41388349009d01c61ef82ea80d307d41ef404f8556272201cc04f09560cbc0278039079e078c8674039800e030c38987d5037a013c00385a328f214c41dd808526160a34077906321120f2438590750dc601a486f8acb0b822444973803880d31f7c8cb404f8126028c98580cb00e24814122804f051601a400e8291245e44f41288e3b2c9601348ab911509c24b7c6fb93d511921be48c3913b04b206f41e4812500ee08f2038c0cb00e2024c05680312c5a4c8c00495f30692152c14c40cb8126498c38980a3261647ec39686eb050a46f2038c093015a028c0188071017e120493040bf800e168a038c9d902aa01c40c1800b00124c6c16886b30992172c09f40ad9fe63efc3748a448147024c85c90d70dd258b49918009030a133a049c451217211048678e6d0062024c0de85f9012a1c744648071263600240c14095866a152c08a40938882433c01e872500624c2c0498155055a0072049c9c925be17b483140718146207a025c04b2196118486e404b88ee114493740418882120486e403d800e007c08f8041000e044c0b9804b007a0304a2181ab0336007c3f087db04d650840788a8b06b211740e0404b84da0cd4a5f404180e21f84003809301e2012c0208173028e0702049c0710107001c00f80410fc209aa025c0710096001c1e78481025a) (q (ReplayFast.packedGroup 6 0xc201bc02b0dee39cc0068385000a0304248843d0056000ca12890304ae003c15c8045001a0e1404181af000a074c0188a2314420cfc4e48b55082e06d4019853f24320a3c8f24031841627242c0806a801f003425c802b1206509402286f7066a0e141448003010600149b980df01d60adc06080d30062003c06d92b90072240401b8339002b1ca400a4037810603e420b81dd027200dc72693f91ca100e615b83350ad60c14325832d07560e84af34031801a0e140158903000a03043948ede801b00ac0028049010600e412586eb03464f3c396800d016a00c4a8a81d2801b00341254049a84a44e489e403981060d8c27580b4806b00041ed829b212a17ac82b4033a12a17a48504031810602ca015c0a50056020c00283850062021c01989c91e4a06442f083850156014a019c0050056021c01883850faa00d4084802b070a1f540028031010e00d40ae80830066068c0b387030fc21f6c07b85bb0312178402983630116003422b82c51dbe0a0a01ac2ab03c646dc14d828524764cac8fa40318fc20e14374872d0e2a00340ff402b800a00ac060855b049500ae00280198106030412583850ab200640b0824b0106007200cc019049603042ac83850106006c00ec017037e030a00dc0ad06c50066060838504961564018808301aa11dc230907320421e4416a8017011633fc232846d0556020c060838501aa11dc23090730f22005c0458019009e39ac125854b035e0cd4024815506922d941f88035010a010c25f4005800a0e14052800500ee12ec01c807100560e1400d80750aea05cc18d809e803708e400284dd0e42136438e871900ee12f401c807100560e1419a801b15f23cbc00e80250642019c04591e114e60b4c0764067a32a013c1818337084a0d8c9ae83b11e9e106200dc039066a15bc71f856f000a00e403880770e42013c26e84bd0eea136438c86bd097200ac1c28099003616dc0334099a32a013c25e8385004a02649ae801f0196038c15b8fa525a1026625d824f07a604bc09581310fba506c20c848b013101de0028039070a0c5413740718a263e8c137406780e20f4a01cc039010605fc05380ba8073001403b802b0072019c04fc08b0166478203bc005007200ac045804100cf0c6c2ba404f843a26cc4c64039815202c401c804d849e03da01cc575000900ae00283350006013425e8903009e154c04e802b02aa136c6e0402b809a240c02780a92c96154c0028039005650941cb8e3b097a12ec0018067002a105c76d82e701c214049ae4067813a02a419a84dd0eea030c012841701e2104c03680670845013e0268903000a12ec1c2807509b213740274075866a1b3476f964c809f013400280390056509425e92f50eea105c1c282dd120638ec76d9425072e12f425c8003070a1544027801b0b6e054c038c24f02e64d72027c02508260cd40278067825e069c127864c809f0e140cd8132809b001401c813c805b0cd40164039870a0cd438985130dd61b34016c52924fe00b41a2402b800a0e141618343097612f48c48e7300ce0b7200ac6cd13f6099a002c03d009a00ac002804f26164624161803906d60bc417790110156138c46484e125be005400487e30d6609a467a94c303be527c9ae404f809a00ac00282c30072013c0388077015600e40e680750912074a03bc2651e32098a038c0390006105c2098397074a01c41b581d3039901c62808edb26b9013e001930b09c637dc9ea84e11ffa002463186b306d609a452585011db6105c9ae4039807a0d8c01c404d80560014985803d009a232496f89c900ee04a42f684a308a242fa026c02b000a01c40268719005600149858281007a0734275804f1bf201d415b855d1f49013e0e6803d01650136027803d01b200ac002930b26360eec36682c300c607cc03b80ab039a013453780e10e76042c19d815104125782027c0d90056001498586b309c20eec16192cd0156013601e833f007313ac0e6402b800a4c2cb1687130e5a1bac015803900831f840ff40398dce027a015c0050d8e0282002cfcb007a001401c8719025a0104026804f066a15ac8a2806300564f52027c011258a4c2c73593d502aa0cd40cd864c809b1bdc89e8e73081901068a2800927aa05549858041056a0ab46b788fb1c760132020d36b0a96451400493d5261639ac1a484cf01b24b3201cc00526160104027803911924b7c4e4812908a208b4143854320f500e69858e6b0ab615642a5833502aa0dac19b803919fe10c46fd86b3086e0d2432684cf0592465402183cb2b7a2a5420c404f8082152c0028003056a1bdc022942504ce27ec366871d009e05541a48fc30ee9013e6fb855b02c64c2c1b18039091e44e49ae4041800a010402786f71ce60b72027d30b02ca04ec19a81d680834c2c0a2815b02c9001698580f5009e1cfc2ac855107461bbc0028105008a5094133913d0f563b7c1a4871d018e03cc96f8049008203fa082d30b23c2059453981050185013e985804f026a030c0378feb027e47843c880f320e504fe9859189008a44f447d8e3b009a04ee46492df0082272209ac13526164624a5a813b056a011413388fb1c7622cc16f8327009a18ec6fb92df09ee086412a413b826a52d42a5930b01ea0cd4735830302763ff419f8155265e193426785f701ce56f209dcac323c1) (ReplayFast.packedGroup 6 0xac4040843f2a8e028c0f581af017a076420b816d06c609dc2e9803f264a00da014c017002a001c00580010aea00a4011c0b701ed000e00b800b000215d40018023005300549db82ba804700b400a4003802e0054031800b000215d4011823900560aec05e818d03aa105c13f943725ea1afc359872910ce00bc0148363007e000c28880378fba045a014c017002a001c05b81eb0aea008c160848f061a4b44171802912de015c1724029802a011c28884c102fa1eb40468233020603ec014402f802a001c05b80b906d600fc010402b802a005c00580010aea08e411d803101b200ac6f8400b801600bc01ac05b006300541179390805f001c00581af0219002e00a8055001603c4016c0b7000e03da005c05b002e00540f58063005a0aec96d800b04fe041c97a86bd0e5207848dc85030b9e0b0c02b824d0c9a3cd402882c101d22e5c11a8370805b005c2ba92df031a03c2015c0151bde0afc79f897719d20bdc6974025802e0aec05f92db04ee0bec0894023800e005c2c281268043005404890988017005c005401f818a0aea00eca8b03c1002e6fb92df04250026004800a803315540f1400b801609f200bc00702aa005c0d9804c802f001c127810c8027438c2f490c8800b174c2684003807e48a2000c7e1003e030400b80bf0002007c3f0824b000a001c0014005803e1f841258005056a02fc2ad8018800b007c3f0824b017e156c2a58335098a001420b89c50031001600380bf0002007c3f0824b0007015c160800326b9000600385a3003e1f84125855b0ab200140008045284a1bdc13388b3065a261a000c007003e1f84125855b0ab20064000801d0d6e1b140118cff0652004c235935d01aa1f14176804b033e0082009c007026e1062001c01302aa000a00bc01f0fc2005a011c5591eed005e1b180170436005200fc01f0fc21384011802480530e34824401f8052001c0aa810f003d00a60aa81250fc2025a012c0070b46025a00fc0010b45005600380c2801f093c0f580b5002e01a40174007810603c400a800f000e00d411481d7005a01fc0604015801e00d415480a72ac200549d88318802b001c16e400f810603c400f8007023e048403c8015001e0d9406c81e706a5003e007801f000e047c068812100f200f4041819b01e200dc01887e10fae104c06082c31d9e5094012802900b20664a1d8a4e805300a4015403781060522007c083006e03c43f0800f010603c4018c031042100de0038015010603c401b81550642097a01bc08301e2007c003811f01a2048400a803d034e03041618ecf134a097c00f8007023e048403c8831022100d600a825e805b001c00f81e480571224358401582fe00ac01682b301b2005404182bb006a050408d823118b2282c20281b6806b033c60782310281005601e80071eba0054ac2809a8063001c00f811f028e0482016c007051100ae003829c805350dc18d860280471afc00040218bd22722009c1e90ab60ac4151846702de155a002c01308c20012009ce6708ee3f3a002c4511cbd000e01e819d13910006010800500260e1406080950dd2000c3948001005a008c9a7800500260e14060802101ca02543748729066a000401687e100ea02740158e4113f6038425e821703d6093c014848f14ca00c44e488f1041500c60608e410fde178c2db812f02620b94018402d81820254045890300810006009802101ca00042c689c88003001400983850182025401087e10e52390407284bd005a12cc7988061202e022450f80350116048c0198001053603f403d8383270d00d6009838500c2405c00280c10e5212cc00180950dd200843f084bd00ea008c04e8427269d00b6002800300260e14060809500421f8472080e50056085c01689fb01c20cac01880730c1e03c2018c0c1012a00d401888b9284900b60458123120600d2011c0b100e900860098005070a025425e80c1018639043f78529006e008c3f0802080470cd40aa820b1f5603240308f970049008601b800500260e1404a80c10dd2030c394802d1206000c078817f003e085c01c8a4101821f549d980230fb600840b494072c220f5480b403980924ecc01c81c88093019415082950fb6072c81f4039852a0d7a01bc00500260e1404a80c10dd2030c394802d1206007c020402d815201d2015c2e7002700dc00180f1007a0454009803903460cd40eb85590156035a009c0390faa0014009802b0129004e00280390faa05643228155007a070c009808b024602d403487e12025004e00280390faa05642da864528221814163815500de000c01e81c3005a01247fb80af1e2202740558013034201b2024c7d5058e0554374855b00d20ad41a3872d19fe0d8c1838465033e033402e8419208900e6016803d00060014060824b0ab2156c2a5801d007203c40e1847f139205541a482ad086e33fa00ec24b007a022c00e40398496030415a803d19fe11940b4803700de03340424037807a030a016c05b000600f4086402b858e0564b018eec802b093c049400f881e0882001c005005600341c280030a3200b47204003801a0e1400280c100561bdc481800d00060e143948074800700341738003001a0e14002802b0dee030402280e10029000e015890305d21bdc739800f284a00341c280030106001412b8037268e0d04060897b03a6))) (q (ReplayFast.packedGroup 3 0x2400e8f3300fa513c21f800b0f9a162400b80048017001c00a811d006617a4077912c8013001c00a80210faa047401985e90231000600a8017000e000c1fd800b017a0004073953506c6023c4e44001800e005400580bd016e0004001818d03aa272400f836300360b0418680090fae1f743f0851f0182062c01480130056171448b8ddc8057411c2f490508053005407d81010bd2443414990f4803f06bc01f87d700061f8484c92230a7e48ca005c05b002e00042ba80310575000e00b8007002a002c0008575000600a4109821501ce017c06e842f00f20ac400f8007002a005c10a842f0426017c07380dd00f2) (q (ReplayFast.packedGroup 2 0x140088025001e0d8c1868043049640040064005800e00040f092db139206bc0018005004e010c01d824b00121f6c005815d002617042a392708017005407d800b0bd2442400c91108017446c00c910a801316240ef4005802e001c00a857503c24b6c4e481df017a16ec05b81eb00060c344e78363007e) (ReplayFast.packedGroup 1 0x2a001c0008023000e0432000c001006a03c2000c0150002078405e81af0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40012 : (runProg 6 (evenMask 217) (s40012,get4 s40012 0) p40012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [12] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h68 h80 h84 h96 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s40012 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z6674,(R u1 Z5 1)⟩,⟨(R Z720 u80 80),Z4450,Z7603,(R Z720 u80 80)⟩,⟨Z1416,Z5103,Z1416,Z1416⟩,⟨(R Z2237 u108 108),(R (R Z5784 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,(R Z6808 u68 68),(R u65 Z233 65)⟩,⟨(R u20 Z990 20),Z4739,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1566 29),Z5251,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z6050,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 Z367 16),Z3816,Z6976,(R u16 Z367 16)⟩,⟨Z1143,Z4848,Z1143,Z1143⟩,⟨Z1830,Z5488,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6254,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z537,Z4095,Z7349,Z537⟩,⟨Z1309,Z4974,Z1309,Z1309⟩,⟨(R u39 Z2002 39),(R (R Z5639 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2939 113),Z6474,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,(R Z6725 u68 68),(R u65 Z31 65)⟩,⟨(R u16 Z781 16),(R Z4531 u96 96),Z7652,(R u16 Z781 16)⟩,⟨(R u29 Z1473 29),Z5128,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5843 u56 56) u120 120),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩⟩,⟨⟨Z285,Z3619,(R Z6827 u68 68),Z285⟩,⟨(R u20 Z1006 20),Z4759,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6090,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3873,Z7087,(R (R Z405 u68 68) u80 80)⟩,⟨Z1173,Z4875,Z1173,Z1173⟩,⟨(R (R Z1869 u68 68) u108 108),Z5530,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z558,Z4150,Z7504,Z558⟩,⟨Z1344,Z4995,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5668 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2985 124),Z6514,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R Z6751 u68 68),(R u65 Z69 65)⟩,⟨(R u16 Z797 16),(R (R Z4606 u56 56) u120 120),Z7693,(R u16 Z797 16)⟩,⟨(R u93 Z1493 93),Z5152,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z5962 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z308,Z3675,(R Z6848 u68 68),Z308⟩,⟨(R u93 Z1088 93),Z4783,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1753,Z5422,Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z3978,Z7180,Z478⟩,⟨Z1198,(R Z4910 u96 96),Z1198,Z1198⟩,⟨Z1946,Z5566,Z1946,Z1946⟩,⟨Z2742,Z6396,Z2742,Z2742⟩⟩,⟨⟨(R u44 Z575 44),Z4215,Z7533,(R u44 Z575 44)⟩,⟨Z1368,Z5016,Z1368,Z1368⟩,⟨(R u44 Z2150 44),(R Z5710 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3032 124),Z6554,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R Z6773 u68 68),(R u65 Z128 65)⟩,⟨Z928,(R (R Z4693 u56 56) u120 120),Z7743,Z928⟩,⟨(R u29 Z1509 29),(R Z5211 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),(R Z5996 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3739,(R Z6876 u68 68),(R Z351 u103 103)⟩,⟨Z1121,Z4824,Z1121,Z1121⟩,⟨(R Z1812 u103 103),(R Z5455 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6194,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,(R (R Z4035 u56 56) u120 120),Z7311,Z503⟩,⟨(R (R Z1248 u84 84) u96 96),Z4952,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1968,Z5597,Z1968,Z1968⟩,⟨Z2787,Z6432,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4343,Z7574,(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1396,(R (R Z5053 u56 56) u120 120),Z1396,Z1396⟩,⟨(R Z2188 u108 108),(R Z5737 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6596,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z6682,(R u65 Z19 65)⟩,⟨(R u16 Z729 16),Z4467,Z7621,(R u16 Z729 16)⟩,⟨(R u20 Z1424 20),Z5108,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,Z5800,Z2241,Z2241⟩⟩,⟨⟨Z261,Z3574,(R Z6813 u68 68),Z261⟩,⟨(R u20 Z994 20),Z4744,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1590 93),Z5257,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6060,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u16 Z371 16),Z3843,Z6992,(R u16 Z371 16)⟩,⟨Z1147,(R Z4854 u96 96),Z1147,Z1147⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6270,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z543,(R (R Z4106 u56 56) u120 120),Z7390,Z543⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨(R u39 Z2032 39),(R (R Z5649 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2964,Z6482,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R Z6729 u68 68),(R u1 Z36 1)⟩,⟨(R u16 Z785 16),(R (R (R Z4539 u56 56) u96 96) u120 120),Z7661,(R u16 Z785 16)⟩,⟨(R u29 Z1478 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2299 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z289,Z3635,(R Z6833 u68 68),Z289⟩,⟨(R u20 Z1011 20),Z4766,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6102,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7101,(R u65 Z440 65)⟩,⟨Z1180,Z4888,Z1180,Z1180⟩,⟨(R u109 Z1905 109),(R Z5535 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2662 124),Z6364,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z562,Z4166,Z7510,Z562⟩,⟨Z1349,Z5000,Z1349,Z1349⟩,⟨Z2083,(R (R Z5676 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2990,Z6522,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z88,Z3430,(R Z6756 u68 68),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4649,Z7702,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R Z5974 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z321,Z3682,(R Z6853 u68 68),Z321⟩,⟨Z1098,(R Z4802 u96 96),Z1098,Z1098⟩,⟨Z1759,(R (R Z5427 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z3999,Z7215,Z486⟩,⟨(R u20 Z1202 20),(R (R Z4917 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1950,Z5571,Z1950,Z1950⟩,⟨Z2769,Z6406,Z2769,Z2769⟩⟩,⟨⟨(R u44 Z580 44),Z4231,Z7542,(R u44 Z580 44)⟩,⟨Z1380,(R (R Z5025 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2161,(R Z5715 u96 96),Z2161,Z2161⟩,⟨Z3041,Z6564,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3512,(R Z6794 u68 68),(R u20 Z157 20)⟩,⟨(R Z933 u84 84),Z4706,Z7771,(R Z933 u84 84)⟩,⟨(R u93 Z1533 93),Z5221,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z6008 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3765,Z6896,(R u16 Z355 16)⟩,⟨Z1127,Z4828,Z1127,Z1127⟩,⟨(R Z1817 u103 103),(R (R (R Z5460 u56 56) u96 96) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6210,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,Z4054,Z7321,Z508⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z4957,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z1973,(R Z5603 u96 96),Z1973,Z1973⟩,⟨(R (R Z2834 u103 103) u120 120),Z6440,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4355 u56 56) u120 120),Z7579,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,Z5063,Z1403,Z1403⟩,⟨(R u44 Z2197 44),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6612,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3293 128),Z6694,(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R (R Z4498 u56 56) u120 120),Z7635,(R Z771 u80 80)⟩,⟨Z1442,Z5114,Z1442,Z1442⟩,⟨(R u44 Z2247 44),Z5806,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z273,Z3591,(R Z6818 u68 68),Z273⟩,⟨(R u20 Z998 20),Z4750,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1594 93),(R Z5262 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6068,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z383,Z3852,Z7006,Z383⟩,⟨Z1158,Z4859,Z1158,Z1158⟩,⟨Z1845,(R (R Z5504 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6278,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z547,Z4119,Z7492,Z547⟩,⟨Z1329,Z4985,Z1329,Z1329⟩,⟨(R u39 Z2039 39),(R Z5656 u96 96),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2970 u60 60),Z6494,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R Z6737 u68 68),(R u1 Z40 1)⟩,⟨(R u16 Z789 16),Z4556,Z7675,(R u16 Z789 16)⟩,⟨(R u93 Z1485 93),(R Z5139 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z293,Z3642,(R Z6837 u68 68),Z293⟩,⟨(R u29 Z1051 29),Z4771,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1734,(R (R Z5299 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z6122,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,Z7112,(R u65 Z452 65)⟩,⟨Z1184,Z4897,Z1184,Z1184⟩,⟨Z1924,(R Z5540 u96 96),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6372,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,(R (R Z4175 u56 56) u120 120),Z7517,Z567⟩,⟨Z1354,(R Z5005 u96 96),Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5692,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,Z6534,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R Z6762 u68 68),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4659 u56 56) u120 120),Z7721,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R Z5982 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z332,Z3725,(R Z6859 u68 68),Z332⟩,⟨Z1108,(R (R Z4809 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1763,Z5438,Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6170,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z4011,Z7227,Z492⟩,⟨(R u20 Z1207 20),Z4924,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1956,(R (R Z5577 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2779,Z6412,Z2779,Z2779⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4239 u56 56) u120 120),Z7554,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1384,(R (R Z5038 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2179,(R Z5720 u96 96),Z2179,Z2179⟩,⟨(R u124 Z3080 124),Z6580,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3530,(R Z6798 u68 68),(R u20 Z161 20)⟩,⟨Z962,(R (R Z4718 u56 56) u120 120),Z7789,Z962⟩,⟨(R Z1552 u96 96),(R Z5236 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2362 109),(R Z6016 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z359,Z3793,Z6951,Z359⟩,⟨Z1134,(R (R Z4834 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1822,Z5466,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6222,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z4066,Z7332,Z512⟩,⟨(R u93 Z1281 93),Z4964,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z5610,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6454,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z671,Z4387,Z7584,Z671⟩,⟨Z1408,(R (R Z5069 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2205,(R (R (R Z5749 u56 56) u96 96) u120 120),Z2205,Z2205⟩,⟨Z3158,Z6654,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R Z6718 u68 68),(R u65 Z27 65)⟩,⟨Z776,(R Z4515 u96 96),Z7641,Z776⟩,⟨(R (R Z1460 u84 84) u96 96),Z5121,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u44 Z2255 44),(R (R Z5812 u56 56) u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z281,Z3613,(R Z6823 u68 68),Z281⟩,⟨(R u20 Z1002 20),Z4755,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1628 u64 64),(R Z5267 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2424 109),Z6080,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3857,Z7029,(R (R Z401 u68 68) u80 80)⟩,⟨Z1169,Z4869,Z1169,Z1169⟩,⟨(R Z1865 u108 108),Z5525,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2613 113),Z6352,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,Z4138,Z7498,Z554⟩,⟨Z1336,Z4990,Z1336,Z1336⟩,⟨Z2067,(R Z5661 u96 96),Z2067,Z2067⟩,⟨(R u124 Z2976 124),Z6502,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R Z6743 u68 68),(R u1 Z45 1)⟩,⟨(R u16 Z793 16),Z4593,Z7683,(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z5954 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z297,Z3649,(R Z6843 u68 68),Z297⟩,⟨(R u93 Z1076 93),Z4777,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,(R (R Z5308 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6132,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z466,Z3885,Z7120,Z466⟩,⟨Z1194,Z4904,Z1194,Z1194⟩,⟨Z1937,Z5552,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6386,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4203,Z7523,(R u16 Z571 16)⟩,⟨Z1358,(R Z5010 u96 96),Z1358,Z1358⟩,⟨Z2136,(R (R Z5698 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u124 Z3026 124),Z6546,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R Z6768 u68 68),(R u1 Z104 1)⟩,⟨Z901,(R (R Z4679 u56 56) u120 120),Z7736,Z901⟩,⟨(R u29 Z1505 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z5989 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z347,Z3732,(R Z6870 u68 68),Z347⟩,⟨Z1117,(R Z4815 u96 96),Z1117,Z1117⟩,⟨Z1799,Z5448,Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z6186,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z4023,Z7285,Z499⟩,⟨Z1215,Z4932,Z1215,Z1215⟩,⟨Z1962,Z5586,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6420,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4331,Z7568,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1391,Z5046,Z1391,Z1391⟩,⟨(R Z2184 u108 108),(R Z5732 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3087 124),Z6588,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3540,(R Z6803 u68 68),(R u65 Z221 65)⟩,⟨(R Z984 u84 84),Z4734,Z7844,(R Z984 u84 84)⟩,⟨(R u29 Z1556 29),Z5245,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,(R Z6024 u68 68),Z2382,Z2382⟩⟩,⟨⟨Z363,Z3799,Z6969,Z363⟩,⟨Z1138,Z4839,Z1138,Z1138⟩,⟨(R u44 Z1826 44),Z5475,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2575,Z6246,Z2575,Z2575⟩⟩,⟨⟨Z529,Z4083,Z7341,Z529⟩,⟨(R u93 Z1293 93),(R Z4968 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R (R Z5621 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),Z6462,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,Z4422,Z7591,Z715⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨Z3183,Z6662,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3233 u64 64),Z6676,(R u1 Z6 1)⟩,⟨(R Z721 u80 80),(R (R Z4454 u56 56) u120 120),Z7606,(R Z721 u80 80)⟩,⟨(R u20 Z1418 20),(R Z5104 u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2238 u108 108),(R (R Z5785 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z244,Z3566,(R Z6809 u68 68),Z244⟩,⟨(R u20 Z991 20),(R Z4740 u96 96),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1567 29),Z5253,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6052,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u16 Z368 16),Z3817,Z6980,(R u16 Z368 16)⟩,⟨Z1144,(R Z4849 u96 96),Z1144,Z1144⟩,⟨Z1831,(R (R Z5490 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6256,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z539,Z4098,Z7351,Z539⟩,⟨Z1311,(R (R Z4975 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u39 Z2003 39),(R (R Z5643 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2942,Z6476,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R Z6726 u68 68),(R u65 Z32 65)⟩,⟨(R u16 Z782 16),(R Z4534 u96 96),Z7654,(R u16 Z782 16)⟩,⟨(R u29 Z1474 29),Z5129,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5848 u56 56) u120 120),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨Z286,Z3620,(R Z6829 u68 68),Z286⟩,⟨(R u20 Z1007 20),Z4761,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5281 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2469 128),Z6092,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z406,Z3874,Z7089,Z406⟩,⟨Z1175,Z4884,Z1175,Z1175⟩,⟨(R (R Z1870 u68 68) u108 108),Z5531,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2626,Z6360,Z2626,Z2626⟩⟩,⟨⟨Z559,Z4155,Z7506,Z559⟩,⟨Z1345,Z4996,Z1345,Z1345⟩,⟨(R (R Z2079 u103 103) u120 120),Z5673,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2986 124),Z6516,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R Z6752 u68 68),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4607 u56 56) u120 120),Z7694,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R Z5964 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u39 Z309 39),Z3677,(R Z6850 u68 68),(R u39 Z309 39)⟩,⟨Z1091,Z4799,Z1091,Z1091⟩,⟨Z1755,Z5424,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6150,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z482,Z3982,Z7203,Z482⟩,⟨Z1199,Z4911,Z1199,Z1199⟩,⟨Z1947,Z5567,Z1947,Z1947⟩,⟨Z2754,Z6401,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z576 16),Z4219,Z7537,(R u16 Z576 16)⟩,⟨Z1369,(R (R Z5017 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2151 44),(R Z5711 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3033 124),Z6556,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R Z6774 u68 68),(R u65 Z129 65)⟩,⟨(R Z930 u84 84),(R (R Z4694 u56 56) u120 120),Z7754,(R Z930 u84 84)⟩,⟨(R u29 Z1510 29),Z5213,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R Z5998 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3741,(R Z6881 u68 68),(R Z352 u103 103)⟩,⟨Z1122,Z4825,Z1122,Z1122⟩,⟨(R Z1813 u103 103),(R Z5457 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6198,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,(R (R Z4036 u56 56) u120 120),Z7312,Z504⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z4953,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z1969,(R Z5599 u96 96),Z1969,Z1969⟩,⟨(R u39 Z2807 39),Z6434,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z618,Z4345,Z7575,Z618⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨Z2189,(R Z5738 u96 96),Z2189,Z2189⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6606,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3242 128),Z6684,(R u65 Z20 65)⟩,⟨Z741,(R Z4470 u96 96),Z7625,Z741⟩,⟨Z1425,Z5109,Z1425,Z1425⟩,⟨(R u44 Z2243 44),Z5801,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z263,Z3575,(R Z6814 u68 68),Z263⟩,⟨(R u20 Z995 20),Z4746,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1591 93),(R Z5258 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6062,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z372,Z3847,Z6999,Z372⟩,⟨Z1148,(R (R (R Z4855 u56 56) u96 96) u120 120),Z1148,Z1148⟩,⟨(R u44 Z1835 44),(R (R Z5499 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2590 49),Z6272,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z544,(R (R Z4107 u56 56) u120 120),Z7489,Z544⟩,⟨Z1323,(R Z4980 u96 96),Z1323,Z1323⟩,⟨(R u39 Z2034 39),Z5652,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2965,Z6484,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R Z6734 u68 68),(R u1 Z37 1)⟩,⟨(R u16 Z786 16),(R (R (R Z4540 u56 56) u96 96) u120 120),Z7662,(R u16 Z786 16)⟩,⟨(R u29 Z1480 29),Z5136,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2301 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z290,Z3637,(R Z6834 u68 68),Z290⟩,⟨Z1042,Z4767,Z1042,Z1042⟩,⟨Z1712,(R (R Z5294 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6114,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7107,(R u65 Z441 65)⟩,⟨Z1181,(R (R Z4890 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u109 Z1906 109),(R Z5536 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2668 124),Z6366,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z563,Z4167,Z7512,Z563⟩,⟨Z1350,Z5001,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z5687,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,Z6524,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,(R Z6758 u68 68),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4652,Z7703,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),Z5164,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R Z5976 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z328,Z3684,(R Z6854 u68 68),Z328⟩,⟨Z1099,Z4804,Z1099,Z1099⟩,⟨Z1760,(R Z5432 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6158,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z488,(R Z4006 u96 96),Z7216,Z488⟩,⟨Z1203,Z4919,Z1203,Z1203⟩,⟨Z1951,(R (R Z5573 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2770,Z6408,Z2770,Z2770⟩⟩,⟨⟨(R u44 Z581 44),Z4232,Z7543,(R u44 Z581 44)⟩,⟨Z1381,Z5027,Z1381,Z1381⟩,⟨Z2170,(R Z5716 u96 96),Z2170,Z2170⟩,⟨Z3042,Z6570,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3521,(R Z6795 u68 68),(R u20 Z158 20)⟩,⟨Z934,(R (R Z4714 u56 56) u120 120),Z7774,Z934⟩,⟨(R u93 Z1534 93),(R Z5224 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z6010 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z356,Z3767,Z6897,Z356⟩,⟨Z1128,Z4829,Z1128,Z1128⟩,⟨Z1818,(R Z5462 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z4055,Z7322,Z509⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z4959,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z1974,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1974,Z1974⟩,⟨(R Z2835 u120 120),Z6444,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4356 u56 56) u120 120),Z7580,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1404,Z5066,Z1404,Z1404⟩,⟨(R u44 Z2198 44),(R Z5745 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6616,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3296 124) 128),Z6696,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R (R Z4499 u56 56) u120 120),Z7637,(R Z772 u80 80)⟩,⟨(R u124 Z1443 124),(R Z5116 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2249 44),(R (R Z5807 u56 56) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z275,Z3593,(R Z6819 u68 68),Z275⟩,⟨(R u20 Z999 20),Z4751,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1595 93),(R Z5263 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6070,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z389,Z3854,Z7013,Z389⟩,⟨Z1160,Z4861,Z1160,Z1160⟩,⟨Z1847,(R (R Z5505 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6282,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z548,Z4122,Z7493,Z548⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨Z2041,(R Z5657 u96 96),Z2041,Z2041⟩,⟨(R Z2972 u60 60),Z6496,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R Z6738 u68 68),(R u1 Z42 1)⟩,⟨(R u16 Z790 16),Z4570,Z7676,(R u16 Z790 16)⟩,⟨(R u93 Z1486 93),(R Z5141 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z294,Z3644,(R Z6839 u68 68),Z294⟩,⟨(R u29 Z1057 29),(R Z4773 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,(R (R Z5303 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6124,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z455,Z3882,Z7113,Z455⟩,⟨Z1186,(R (R Z4899 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1931,(R Z5541 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,(R (R Z4176 u56 56) u120 120),Z7518,Z568⟩,⟨Z1355,(R Z5006 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,(R Z6765 u68 68),(R u1 Z99 1)⟩,⟨Z883,(R (R Z4660 u56 56) u120 120),Z7725,Z883⟩,⟨(R u29 Z1502 29),Z5182,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R Z5984 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z334,Z3726,(R Z6860 u68 68),Z334⟩,⟨Z1111,Z4811,Z1111,Z1111⟩,⟨Z1765,(R (R Z5439 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6178,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,Z4012,Z7244,Z496⟩,⟨Z1209,(R Z4926 u96 96),Z1209,Z1209⟩,⟨Z1957,Z5580,Z1957,Z1957⟩,⟨Z2780,Z6414,Z2780,Z2780⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4240 u56 56) u120 120),Z7555,(R u44 Z585 44)⟩,⟨Z1385,Z5041,Z1385,Z1385⟩,⟨Z2180,(R (R (R Z5721 u56 56) u96 96) u120 120),Z2180,Z2180⟩,⟨(R u124 Z3082 124),Z6582,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z163,Z3531,(R Z6800 u68 68),Z163⟩,⟨Z979,(R (R Z4719 u56 56) u120 120),Z7810,Z979⟩,⟨Z1553,Z5238,Z1553,Z1553⟩,⟨(R u109 Z2363 109),(R Z6018 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z360,Z3794,Z6959,Z360⟩,⟨Z1135,Z4836,Z1135,Z1135⟩,⟨(R u44 Z1823 44),(R (R Z5469 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2556 113),Z6226,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,Z4074,Z7334,Z519⟩,⟨(R u93 Z1286 93),Z4965,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),(R (R Z5613 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2839 u103 103),Z6456,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4402,Z7585,(R u16 Z682 16)⟩,⟨Z1409,Z5089,Z1409,Z1409⟩,⟨Z2209,(R Z5752 u96 96),Z2209,Z2209⟩,⟨(R Z3180 u64 64),Z6656,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R Z6719 u68 68),(R u65 Z28 65)⟩,⟨(R u16 Z778 16),(R Z4519 u96 96),Z7643,(R u16 Z778 16)⟩,⟨(R u29 Z1470 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2257 44),(R (R Z5813 u56 56) u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z282,Z3614,(R Z6824 u68 68),Z282⟩,⟨(R u20 Z1003 20),Z4756,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6082,Z2435,Z2435⟩⟩,⟨⟨(R Z402 u68 68),Z3861,Z7034,(R Z402 u68 68)⟩,⟨Z1170,Z4871,Z1170,Z1170⟩,⟨(R (R Z1866 u68 68) u108 108),Z5526,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2614 113),Z6353,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,Z4142,Z7501,Z555⟩,⟨Z1341,(R Z4991 u96 96),Z1341,Z1341⟩,⟨Z2069,(R Z5662 u96 96),Z2069,Z2069⟩,⟨Z2979,Z6504,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z6744 u68 68),(R u65 Z66 65)⟩,⟨(R u16 Z794 16),Z4595,Z7688,(R u16 Z794 16)⟩,⟨(R u93 Z1490 93),(R Z5146 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z5956 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z298,Z3651,(R Z6844 u68 68),Z298⟩,⟨(R u93 Z1077 93),Z4778,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,(R (R Z5309 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6134,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3886,Z7158,Z471⟩,⟨Z1195,Z4907,Z1195,Z1195⟩,⟨Z1940,Z5553,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6388,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4207,Z7525,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1359,(R Z5011 u96 96),Z1359,Z1359⟩,⟨(R u44 Z2138 44),(R (R Z5703 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3028 124),Z6548,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z6769 u68 68),(R u65 Z125 65)⟩,⟨Z908,(R (R Z4680 u56 56) u120 120),Z7737,Z908⟩,⟨(R u29 Z1506 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),(R Z5990 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3733,(R Z6871 u68 68),(R Z348 u103 103)⟩,⟨Z1118,Z4819,Z1118,Z1118⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z6190,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z4027,Z7307,Z500⟩,⟨(R u20 Z1218 20),(R (R Z4933 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1963,(R Z5587 u96 96),Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z6426,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4333,Z7569,(R (R Z614 u80 80) u108 108)⟩,⟨Z1392,(R (R Z5047 u56 56) u120 120),Z1392,Z1392⟩,⟨(R Z2185 u108 108),(R Z5733 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6590,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3543,(R Z6804 u68 68),(R u65 Z226 65)⟩,⟨(R Z985 u84 84),Z4736,Z7846,(R Z985 u84 84)⟩,⟨(R u29 Z1557 29),Z5246,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z6030,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3810,Z6971,(R u16 Z364 16)⟩,⟨Z1139,Z4842,Z1139,Z1139⟩,⟨(R u44 Z1827 44),Z5476,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2576 49),Z6248,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z531,Z4086,Z7344,Z531⟩,⟨(R u93 Z1299 93),Z4970,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1998 39),Z5632,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2928 113),Z6464,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z716,(R Z4426 u96 96),Z7592,Z716⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨Z2233,(R (R Z5770 u56 56) u120 120),Z2233,Z2233⟩,⟨(R u128 Z3195 128),Z6664,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3234 u64 64),Z6678,(R u1 Z12 1)⟩,⟨Z722,(R (R Z4455 u56 56) u120 120),Z7618,Z722⟩,⟨Z1419,Z5105,Z1419,Z1419⟩,⟨(R Z2239 u108 108),Z5796,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z247,Z3570,(R Z6810 u68 68),Z247⟩,⟨(R u20 Z992 20),Z4741,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1568 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6054,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z369,Z3823,Z6984,Z369⟩,⟨Z1145,(R Z4850 u96 96),Z1145,Z1145⟩,⟨(R u44 Z1832 44),Z5493,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2587 49),Z6258,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z541,Z4099,Z7373,Z541⟩,⟨Z1315,Z4977,Z1315,Z1315⟩,⟨Z2030,Z5646,Z2030,Z2030⟩,⟨Z2946,Z6478,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R Z6727 u68 68),(R u65 Z34 65)⟩,⟨(R u16 Z783 16),(R (R (R Z4537 u56 56) u96 96) u120 120),Z7656,(R u16 Z783 16)⟩,⟨(R u29 Z1475 29),Z5132,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5849 u56 56) u120 120),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z287,Z3632,(R Z6830 u68 68),Z287⟩,⟨(R u20 Z1008 20),Z4763,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 Z2475 128),Z6094,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z7095,(R u1 Z408 1)⟩,⟨Z1177,(R (R Z4885 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1871,(R Z5532 u96 96),Z1871,Z1871⟩,⟨Z2628,Z6361,Z2628,Z2628⟩⟩,⟨⟨Z560,Z4162,Z7507,Z560⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨(R (R Z2080 u103 103) u120 120),Z5674,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),Z6518,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R Z6753 u68 68),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4608 u56 56) u120 120),Z7699,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5158,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z5966 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3679,(R Z6851 u68 68),(R u39 Z310 39)⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨Z1756,Z5425,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6152,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3983,Z7207,Z483⟩,⟨Z1200,Z4914,Z1200,Z1200⟩,⟨Z1948,(R (R Z5568 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z6402,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4227,Z7540,(R u16 Z577 16)⟩,⟨Z1370,Z5022,Z1370,Z1370⟩,⟨(R u44 Z2152 44),(R Z5712 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3034 124),Z6558,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R Z6775 u68 68),(R u65 Z130 65)⟩,⟨(R Z931 u84 84),(R (R Z4695 u56 56) u120 120),Z7761,(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),Z5215,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z6000 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z353,Z3756,Z6889,Z353⟩,⟨Z1124,Z4826,Z1124,Z1124⟩,⟨(R Z1814 u103 103),(R Z5458 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,Z4047,Z7314,Z506⟩,⟨(R (R Z1250 u84 84) u120 120),Z4954,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1971,(R Z5601 u96 96),Z1971,Z1971⟩,⟨Z2828,Z6436,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4347,Z7576,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,Z5059,Z1401,Z1401⟩,⟨(R u44 Z2191 44),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6608,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3263,Z6690,(R u65 Z21 65)⟩,⟨Z750,Z4479,Z7633,Z750⟩,⟨(R u20 Z1427 20),Z5110,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2244 44),Z5802,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z267,Z3577,(R Z6815 u68 68),Z267⟩,⟨(R u20 Z996 20),(R (R Z4747 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1592 93),(R Z5259 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6064,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3848,Z7003,(R u16 Z373 16)⟩,⟨Z1154,(R Z4857 u96 96),Z1154,Z1154⟩,⟨(R u44 Z1836 44),Z5501,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2591 49),Z6274,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,(R (R Z4108 u56 56) u120 120),Z7490,Z545⟩,⟨Z1327,Z4982,Z1327,Z1327⟩,⟨(R u39 Z2035 39),(R Z5653 u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2967 u60 60),Z6486,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R Z6735 u68 68),(R u1 Z38 1)⟩,⟨(R u16 Z787 16),(R Z4551 u96 96),Z7663,(R u16 Z787 16)⟩,⟨(R u29 Z1483 29),Z5137,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z291,Z3639,(R Z6835 u68 68),Z291⟩,⟨(R u29 Z1044 29),Z4769,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨(R u49 Z2496 49),Z6118,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7109,(R u65 Z446 65)⟩,⟨Z1182,(R (R Z4894 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u109 Z1917 109),(R Z5537 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6368,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z564,Z4170,Z7514,Z564⟩,⟨Z1352,(R Z5002 u96 96),Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,Z6528,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,(R Z6759 u68 68),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4657 u56 56) u120 120),Z7710,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),(R Z5978 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z329,Z3688,(R Z6857 u68 68),Z329⟩,⟨Z1102,Z4806,Z1102,Z1102⟩,⟨Z1761,Z5436,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6160,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z489,(R Z4007 u96 96),Z7217,Z489⟩,⟨Z1204,Z4920,Z1204,Z1204⟩,⟨Z1953,Z5575,Z1953,Z1953⟩,⟨Z2777,Z6409,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z582 16),Z4234,Z7544,(R u16 Z582 16)⟩,⟨Z1382,Z5028,Z1382,Z1382⟩,⟨Z2171,(R Z5718 u96 96),Z2171,Z2171⟩,⟨Z3051,Z6572,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z159,Z3527,(R Z6796 u68 68),Z159⟩,⟨Z936,(R (R Z4715 u56 56) u120 120),Z7782,Z936⟩,⟨(R u93 Z1535 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z6012 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z357,Z3769,Z6909,Z357⟩,⟨Z1132,Z4831,Z1132,Z1132⟩,⟨(R u44 Z1820 44),(R Z5463 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),Z6214,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z4062,Z7323,Z510⟩,⟨Z1254,Z4960,Z1254,Z1254⟩,⟨Z1975,(R Z5606 u96 96),Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),Z6450,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4367,Z7582,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1406,Z5067,Z1406,Z1406⟩,⟨(R u44 Z2199 44),(R Z5746 u96 96),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6620,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3302 124) 128),Z6702,(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R Z4500 u56 56) u120 120),Z7638,(R Z773 u80 80)⟩,⟨(R u124 Z1449 124),Z5117,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2251 44),Z5809,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨Z276,Z3594,(R Z6820 u68 68),Z276⟩,⟨(R u20 Z1000 20),Z4753,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1604 u96 96),(R (R (R Z5264 u56 56) u96 96) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2420 109),Z6072,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z395,Z3855,Z7022,Z395⟩,⟨Z1164,(R (R Z4864 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1850,(R (R Z5517 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6286,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z550,Z4130,Z7495,Z550⟩,⟨Z1333,(R (R Z4987 u56 56) u120 120),Z1333,Z1333⟩,⟨Z2043,(R Z5658 u96 96),Z2043,Z2043⟩,⟨(R u124 Z2973 124),Z6498,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R Z6740 u68 68),(R u1 Z43 1)⟩,⟨(R u16 Z791 16),(R (R Z4575 u56 56) u120 120),Z7678,(R u16 Z791 16)⟩,⟨(R u93 Z1487 93),(R Z5142 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z5868,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z295,Z3645,(R Z6840 u68 68),Z295⟩,⟨Z1065,Z4774,Z1065,Z1065⟩,⟨Z1736,Z5305,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6126,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3883,Z7114,Z459⟩,⟨Z1190,(R (R Z4900 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1934,Z5544,Z1934,Z1934⟩,⟨(R u113 Z2713 113),Z6380,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4187,Z7519,(R u44 Z569 44)⟩,⟨Z1356,(R Z5007 u96 96),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5696,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3020 u60 60),Z6538,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R Z6766 u68 68),(R u1 Z101 1)⟩,⟨(R u20 Z894 20),Z4671,Z7733,(R u20 Z894 20)⟩,⟨(R u29 Z1503 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R Z5986 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z340,Z3729,(R Z6861 u68 68),Z340⟩,⟨Z1114,Z4812,Z1114,Z1114⟩,⟨(R u39 Z1770 39),Z5441,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),Z6182,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z4015,Z7266,Z497⟩,⟨(R u20 Z1212 20),Z4927,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1960,(R (R Z5582 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2781 u120 120),Z6416,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z594,Z4251,Z7559,Z594⟩,⟨Z1388,(R (R Z5043 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2182,(R Z5723 u96 96),Z2182,Z2182⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6584,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨Z194,Z3534,(R Z6801 u68 68),Z194⟩,⟨Z980,(R (R Z4720 u56 56) u120 120),Z7833,Z980⟩,⟨(R u29 Z1554 29),Z5240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R Z6020 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3795,Z6962,(R u16 Z361 16)⟩,⟨Z1136,Z4837,Z1136,Z1136⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,(R Z4078 u96 96),Z7338,Z522⟩,⟨(R u93 Z1287 93),Z4966,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1987 39),Z5618,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2893,Z6458,Z2893,Z2893⟩⟩,⟨⟨Z696,(R (R Z4406 u56 56) u120 120),Z7588,Z696⟩,⟨Z1410,Z5090,Z1410,Z1410⟩,⟨Z2229,Z5754,Z2229,Z2229⟩,⟨(R Z3181 u64 64),Z6658,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,(R Z6720 u68 68),(R u65 Z29 65)⟩,⟨(R u16 Z779 16),(R Z4527 u96 96),Z7644,(R u16 Z779 16)⟩,⟨(R u29 Z1471 29),Z5126,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2260 44),(R (R Z5839 u56 56) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z283,Z3615,(R Z6825 u68 68),Z283⟩,⟨(R u20 Z1004 20),(R Z4757 u96 96),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5273 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6084,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R Z403 u80 80),Z3866,Z7082,(R Z403 u80 80)⟩,⟨Z1171,(R (R Z4872 u56 56) u120 120),Z1171,Z1171⟩,⟨(R Z1867 u68 68),Z5527,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2615 113),Z6354,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,(R Z4146 u96 96),Z7502,Z556⟩,⟨Z1342,Z4992,Z1342,Z1342⟩,⟨Z2071,Z5666,Z2071,Z2071⟩,⟨(R u124 Z2983 124),Z6510,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R Z6748 u68 68),(R u65 Z67 65)⟩,⟨(R u16 Z795 16),Z4599,Z7691,(R u16 Z795 16)⟩,⟨(R u93 Z1491 93),(R Z5147 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R Z5958 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z299,Z3671,(R Z6845 u68 68),Z299⟩,⟨(R u93 Z1082 93),(R (R Z4780 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,Z5312,Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6136,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3974,Z7165,Z472⟩,⟨Z1196,Z4908,Z1196,Z1196⟩,⟨Z1943,Z5554,Z1943,Z1943⟩,⟨Z2731,Z6392,Z2731,Z2731⟩⟩,⟨⟨Z573,(R Z4210 u96 96),Z7526,Z573⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨(R u44 Z2139 44),(R (R Z5704 u56 56) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3029 124),Z6550,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z6770 u68 68),(R u65 Z126 65)⟩,⟨Z926,Z4689,Z7738,Z926⟩,⟨(R u29 Z1507 29),Z5208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R Z5992 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3735,(R Z6872 u68 68),(R Z349 u103 103)⟩,⟨Z1119,Z4821,Z1119,Z1119⟩,⟨Z1801,(R (R Z5450 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u49 Z2529 49),Z6192,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z4030,Z7308,Z501⟩,⟨(R Z1225 u56 56),Z4935,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1966,Z5593,Z1966,Z1966⟩,⟨Z2785,Z6428,Z2785,Z2785⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4334,Z7570,(R (R Z615 u68 68) u108 108)⟩,⟨Z1394,Z5049,Z1394,Z1394⟩,⟨(R Z2186 u108 108),(R (R (R Z5734 u56 56) u96 96) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6592,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3551,(R Z6806 u68 68),(R u65 Z227 65)⟩,⟨(R Z986 u84 84),Z4737,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5247 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6034,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z365,Z3813,Z6973,Z365⟩,⟨Z1140,(R (R Z4845 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1828,(R (R Z5477 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6250,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z534,Z4087,Z7345,Z534⟩,⟨Z1304,Z4972,Z1304,Z1304⟩,⟨(R u39 Z1999 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2933 113),Z6470,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4427 u96 96),Z7599,(R Z718 u80 80)⟩,⟨Z1414,(R (R Z5098 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2235,(R (R Z5775 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u128 Z3198 128),Z6666,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),Z6680,(R u1 Z18 1)⟩,⟨Z724,(R (R Z4456 u56 56) u120 120),Z7620,Z724⟩,⟨(R u20 Z1421 20),Z5106,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2240 u108 108),(R (R Z5798 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z255,Z3572,(R Z6812 u68 68),Z255⟩,⟨(R u20 Z993 20),Z4742,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1569 29),Z5256,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6058,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3830,Z6988,(R u16 Z370 16)⟩,⟨Z1146,(R Z4852 u96 96),Z1146,Z1146⟩,⟨(R u44 Z1833 44),(R (R Z5495 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2588 49),Z6264,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z542,Z4102,Z7383,Z542⟩,⟨Z1316,Z4978,Z1316,Z1316⟩,⟨(R u39 Z2031 39),(R (R Z5648 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2953,Z6480,Z2953,Z2953⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R Z6728 u68 68),Z35⟩,⟨(R u16 Z784 16),(R (R (R Z4538 u56 56) u96 96) u120 120),Z7658,(R u16 Z784 16)⟩,⟨(R u29 Z1477 29),Z5133,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5852,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨Z288,Z3633,(R Z6831 u68 68),Z288⟩,⟨(R u20 Z1009 20),(R (R Z4764 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5284,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6096,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7097,(R u65 Z434 65)⟩,⟨Z1179,Z4887,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5533 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6362,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z561,Z4165,Z7509,Z561⟩,⟨Z1348,(R (R Z4998 u56 56) u120 120),Z1348,Z1348⟩,⟨(R (R Z2081 u103 103) u120 120),Z5675,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),Z6520,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3427,(R Z6755 u68 68),(R Z87 u68 68)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4619,Z7700,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5159,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R Z5968 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3680,(R Z6852 u68 68),(R u39 Z320 39)⟩,⟨Z1096,Z4801,Z1096,Z1096⟩,⟨Z1758,Z5426,Z1758,Z1758⟩,⟨(R u113 Z2516 113),Z6154,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z485,Z3991,Z7210,Z485⟩,⟨Z1201,Z4916,Z1201,Z1201⟩,⟨Z1949,Z5570,Z1949,Z1949⟩,⟨Z2768,Z6404,Z2768,Z2768⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4229,Z7541,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1375,Z5023,Z1375,Z1375⟩,⟨Z2156,(R (R (R Z5713 u56 56) u96 96) u120 120),Z2156,Z2156⟩,⟨(R u124 Z3035 124),Z6562,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3503,(R Z6793 u68 68),(R Z139 u68 68)⟩,⟨(R Z932 u84 84),(R (R Z4696 u56 56) u120 120),Z7770,(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z6006 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z354,Z3763,Z6893,Z354⟩,⟨Z1125,(R Z4827 u96 96),Z1125,Z1125⟩,⟨Z1815,(R Z5459 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6204,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z507,Z4050,Z7318,Z507⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z4955 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z1972,(R Z5602 u96 96),Z1972,Z1972⟩,⟨Z2831,Z6438,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4354 u56 56) u120 120),Z7578,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,(R Z5062 u96 96),Z1402,Z1402⟩,⟨(R u44 Z2192 44),(R Z5742 u96 96),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6610,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u124 Z3291 124) 128),Z6692,(R u65 Z22 65)⟩,⟨Z767,Z4494,Z7634,Z767⟩,⟨(R u20 Z1430 20),(R (R Z5111 u56 56) u120 120),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2246 44),(R (R Z5803 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z270,Z3589,(R Z6816 u68 68),Z270⟩,⟨(R u20 Z997 20),Z4749,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1593 93),(R Z5261 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6066,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z382,Z3850,Z7004,Z382⟩,⟨Z1155,(R Z4858 u96 96),Z1155,Z1155⟩,⟨(R u44 Z1838 44),Z5502,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2602 113),Z6276,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z4118,Z7491,Z546⟩,⟨Z1328,Z4984,Z1328,Z1328⟩,⟨(R u39 Z2037 39),(R Z5654 u96 96),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2969 u60 60),Z6488,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R Z6736 u68 68),(R u1 Z39 1)⟩,⟨(R u16 Z788 16),Z4553,Z7673,(R u16 Z788 16)⟩,⟨(R u93 Z1484 93),(R Z5138 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z5862,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z292,Z3641,(R Z6836 u68 68),Z292⟩,⟨(R u29 Z1050 29),Z4770,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1733,Z5297,Z1733,Z1733⟩,⟨(R u49 Z2502 49),Z6120,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7110,(R u65 Z447 65)⟩,⟨Z1183,Z4896,Z1183,Z1183⟩,⟨(R Z1920 u103 103),(R (R (R Z5538 u56 56) u96 96) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6370,Z2681,Z2681⟩⟩,⟨⟨Z565,(R (R Z4174 u56 56) u120 120),Z7516,Z565⟩,⟨Z1353,(R Z5003 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z5691,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z6533,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z6760 u68 68),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4658 u56 56) u120 120),Z7718,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R (R Z5174 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2329,(R Z5980 u68 68),Z2329,Z2329⟩⟩,⟨⟨Z331,Z3710,(R Z6858 u68 68),Z331⟩,⟨Z1107,Z4808,Z1107,Z1107⟩,⟨Z1762,Z5437,Z1762,Z1762⟩,⟨Z2522,Z6162,Z2522,Z2522⟩⟩,⟨⟨Z491,Z4010,Z7221,Z491⟩,⟨(R u20 Z1206 20),Z4923,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1954,Z5576,Z1954,Z1954⟩,⟨Z2778,Z6410,Z2778,Z2778⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4238 u56 56) u120 120),Z7552,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1383,Z5036,Z1383,Z1383⟩,⟨Z2172,(R Z5719 u96 96),Z2172,Z2172⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6578,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3528,(R Z6797 u68 68),(R u20 Z160 20)⟩,⟨(R u20 Z941 20),(R (R Z4716 u56 56) u120 120),Z7785,(R u20 Z941 20)⟩,⟨(R u93 Z1536 93),Z5234,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R Z6014 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3773,Z6947,(R u16 Z358 16)⟩,⟨Z1133,Z4833,Z1133,Z1133⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6218,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,Z4063,Z7326,Z511⟩,⟨(R u29 Z1255 29),(R (R Z4962 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5608,Z1976,Z1976⟩,⟨(R (R Z2837 u103 103) u120 120),Z6452,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4378 u96 96),Z7583,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1407,Z5068,Z1407,Z1407⟩,⟨Z2204,(R (R (R Z5748 u56 56) u96 96) u120 120),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6624,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z6713 u68 68),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R Z4514 u96 96),Z7639,(R Z774 u80 80)⟩,⟨(R u124 Z1455 124),Z5118,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2253 44),Z5810,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z277,Z3596,(R Z6821 u68 68),Z277⟩,⟨(R u20 Z1001 20),Z4754,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u16 Z1623 16),(R Z5266 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2421 109),Z6078,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3856,Z7025,(R (R Z400 u68 68) u80 80)⟩,⟨Z1167,Z4866,Z1167,Z1167⟩,⟨Z1856,(R Z5521 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z551,Z4134,Z7496,Z551⟩,⟨Z1335,Z4989,Z1335,Z1335⟩,⟨Z2045,(R (R (R Z5659 u56 56) u96 96) u120 120),Z2045,Z2045⟩,⟨(R u124 Z2975 124),Z6500,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R Z6742 u68 68),(R u1 Z44 1)⟩,⟨(R u16 Z792 16),(R (R Z4576 u56 56) u120 120),Z7680,(R u16 Z792 16)⟩,⟨(R u93 Z1488 93),(R Z5143 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z296,Z3647,(R Z6842 u68 68),Z296⟩,⟨(R u93 Z1070 93),Z4775,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,Z5306,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z460,Z3884,Z7116,Z460⟩,⟨Z1193,Z4903,Z1193,Z1193⟩,⟨Z1936,(R (R Z5547 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6382,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4195,Z7522,(R u16 Z570 16)⟩,⟨Z1357,(R (R (R Z5008 u56 56) u96 96) u120 120),Z1357,Z1357⟩,⟨Z2133,Z5697,Z2133,Z2133⟩,⟨(R Z3023 u60 60),Z6540,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R Z6767 u68 68),(R u1 Z103 1)⟩,⟨Z900,(R (R Z4678 u56 56) u120 120),Z7735,Z900⟩,⟨(R u29 Z1504 29),Z5185,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R Z5988 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z343,Z3730,(R Z6869 u68 68),Z343⟩,⟨Z1116,Z4813,Z1116,Z1116⟩,⟨Z1789,Z5447,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6184,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z4016,Z7278,Z498⟩,⟨(R u20 Z1213 20),Z4931,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1961,(R (R Z5583 u56 56) u120 120),Z1961,Z1961⟩,⟨(R Z2782 u120 120),Z6418,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4327 u96 96),Z7567,(R (R Z612 u68 68) u80 80)⟩,⟨Z1389,Z5045,Z1389,Z1389⟩,⟨(R Z2183 u108 108),(R Z5724 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6586,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3536,(R Z6802 u68 68),(R u1 Z195 1)⟩,⟨(R Z983 u84 84),Z4733,Z7835,(R Z983 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),(R Z6022 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3797,Z6965,(R u16 Z362 16)⟩,⟨Z1137,(R Z4838 u96 96),Z1137,Z1137⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6240,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z524,(R Z4079 u96 96),Z7339,Z524⟩,⟨(R u93 Z1292 93),Z4967,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1993 39),Z5620,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2895 49),Z6460,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z714,(R (R Z4407 u56 56) u120 120),Z7589,Z714⟩,⟨Z1411,(R Z5091 u96 96),Z1411,Z1411⟩,⟨Z2230,(R (R Z5757 u56 56) u120 120),Z2230,Z2230⟩,⟨(R Z3182 u64 64),Z6660,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3320,(R Z6723 u68 68),(R u65 Z30 65)⟩,⟨(R u16 Z780 16),(R Z4530 u96 96),Z7646,(R u16 Z780 16)⟩,⟨(R u29 Z1472 29),(R Z5127 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5841,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨Z284,Z3617,(R Z6826 u68 68),Z284⟩,⟨(R u20 Z1005 20),Z4758,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5278,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6086,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3868,Z7083,(R (R Z404 u68 68) u80 80)⟩,⟨Z1172,Z4874,Z1172,Z1172⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5528 u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2616 113),Z6356,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,(R Z4147 u96 96),Z7503,Z557⟩,⟨Z1343,Z4993,Z1343,Z1343⟩,⟨Z2074,Z5667,Z2074,Z2074⟩,⟨(R u124 Z2984 124),Z6512,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R Z6750 u68 68),(R u65 Z68 65)⟩,⟨(R u16 Z796 16),(R (R Z4605 u56 56) u120 120),Z7692,(R u16 Z796 16)⟩,⟨(R u93 Z1492 93),Z5148,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z5960 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z300,Z3672,(R Z6846 u68 68),Z300⟩,⟨(R u93 Z1083 93),Z4782,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1752,(R Z5420 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3975,Z7176,Z475⟩,⟨Z1197,Z4909,Z1197,Z1197⟩,⟨Z1945,(R (R Z5555 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2734,Z6394,Z2734,Z2734⟩⟩,⟨⟨(R u44 Z574 44),(R Z4211 u96 96),Z7531,(R u44 Z574 44)⟩,⟨Z1362,Z5015,Z1362,Z1362⟩,⟨Z2146,(R Z5708 u96 96),Z2146,Z2146⟩,⟨(R u124 Z3031 124),Z6552,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z6771 u68 68),(R u65 Z127 65)⟩,⟨Z927,Z4691,Z7742,Z927⟩,⟨(R u29 Z1508 29),Z5209,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),(R Z5994 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3738,(R Z6875 u68 68),(R Z350 u103 103)⟩,⟨Z1120,(R (R Z4822 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1811,Z5452,Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6193,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,(R (R Z4034 u56 56) u120 120),Z7309,Z502⟩,⟨Z1230,Z4936,Z1230,Z1230⟩,⟨Z1967,(R (R Z5594 u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6430,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4336,Z7572,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1395,(R (R Z5052 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2187,(R Z5736 u96 96),Z2187,Z2187⟩,⟨(R u124 Z3093 124),Z6594,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3563,(R Z6807 u68 68),(R u65 Z232 65)⟩,⟨Z988,Z4738,Z988,Z988⟩,⟨(R u29 Z1565 29),Z5249,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z6046,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z366,Z3814,Z6974,Z366⟩,⟨Z1142,Z4847,Z1142,Z1142⟩,⟨(R u44 Z1829 44),Z5480,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2578 49),Z6252,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z536,Z4094,Z7348,Z536⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨(R u39 Z2001 39),Z5636,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2934 113),Z6472,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4447,Z7601,(R Z719 u80 80)⟩,⟨(R u20 Z1415 20),Z5101,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2236 u108 108),(R (R Z5779 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,Z6668,Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40012 ok40012)
