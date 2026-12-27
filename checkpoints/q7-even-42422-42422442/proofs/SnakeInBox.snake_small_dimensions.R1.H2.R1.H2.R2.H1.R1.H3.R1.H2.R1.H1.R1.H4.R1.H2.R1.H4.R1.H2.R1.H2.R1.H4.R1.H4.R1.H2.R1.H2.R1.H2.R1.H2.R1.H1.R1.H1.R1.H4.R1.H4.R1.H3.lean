import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s43991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 59930564993069) (lf 130857453863016) (lf 57349)) (node (lf 7896026205551489900678) (lf 3309933) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 7084369458605781860368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854109071898083468) (lf 8265105214304626065460) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 1122313) (lf 974935) (lf 7969885260326791331908) (lf 1122313)) (node (lf 1335331) (lf 900803493190197272) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 7527091320773662916632) (lf 101716973658265) (lf 101716973658265)) (node (lf 65426780905495) (lf 101164197019656) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 86321394720901) (lf 3195149) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 963862690173468712) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028280) (lf 8265060165114212745244) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827027) (lf 6789149493632830849036) (lf 1827027) (lf 1827027))) (node (node (lf 14161191059) (lf 3473723) (lf 14161191059) (lf 14161191059)) (node (lf 131403384971431) (lf 1008918479804039244) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933703852041) (lf 7527136365566029725736) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 9076536757075279380502) (lf 1990891) (lf 1990891)))) (node (node (node (lf 1597579) (lf 1941677) (lf 7231952429390097743908) (lf 1597579)) (node (lf 10330573028832560988168) (lf 3359103) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855638) (lf 6346382606463792283672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209))) (node (node (lf 92919001325703) (lf 7986815065) (lf 9076843033735778336848) (lf 92919001325703)) (node (lf 88255274414894044026257412) (lf 878297595318222876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564861) (lf 6715326497336932417564) (lf 1564861) (lf 1564861)) (node (lf 122609976533143) (lf 8560036922513145774088) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 17043571204107) (lf 3490073) (lf 17043571204107) (lf 17043571204107)) (node (lf 8560118005452542083208) (lf 1008900885470511148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 7895981169550786134046) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 107761669537806) (lf 1810637) (lf 1810637))) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581229) (lf 6198808649475800924176) (lf 1581229) (lf 1581229)) (node (lf 128107132035269) (lf 7084360466799689891884) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 107763280150566) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 9463472261) (lf 17248936173) (lf 9076689887159191650340) (lf 9463472261)) (node (lf 972878684850651272) (lf 756694357259911184) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 7526983234382605828120) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843409) (lf 11007123492) (lf 1843409) (lf 1843409))) (node (node (lf 7379454317793767399558) (lf 140753864851676) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 88859811120685952419553314) (lf 1008892084880957468) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559221) (lf 6641602571436743295004) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 8560262102494514708488) (lf 6510288969) (lf 6510288969))) (node (node (lf 96217938911371) (lf 3227941) (lf 96217938911371) (lf 96217938911371)) (node (lf 11068532865973856059428) (lf 864790088797028387) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12027736550504451858498) (lf 7527091324072197799966) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 9076536752677232869390) (lf 1843297) (lf 1843297))) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (node (lf 16308936883) (lf 7379409277394614468624) (lf 16308936883) (lf 16308936883)) (node (lf 12175328511995280900106) (lf 8265060173910305767468) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986798663) (lf 130854232637496) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 1543626759) (lf 2105553) (lf 9002983976757023670310) (lf 1543626759)) (node (lf 846763051944411276) (lf 918813493921603600) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543157) (lf 8264916047727113371672) (lf 4362543157) (lf 4362543157)) (node (lf 5570600981) (lf 2097179) (lf 5570600981) (lf 5570600981))) (node (node (lf 15944059559941) (lf 3195139) (lf 15944059559941) (lf 15944059559941)) (node (lf 31338833174565) (lf 918821190502998046) (lf 31338833174565) (lf 31338833174565)) (node (lf 516151) (lf 7379508363183486566428) (lf 516151) (lf 516151)) (node (lf 123159866687640) (lf 118756651761676) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 1225023080250851336) (lf 3457327) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 25841409253391) (lf 918839882200645667) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964805) (lf 7084324435803647606824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942040) (lf 90170020102166) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 100615985504407) (lf 3473761) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 7527046280379342618640) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100344827939109294114947084) (lf 7527172397661583638574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258153) (lf 134153707094086) (lf 7047258153) (lf 7047258153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13429720636300764741676) (lf 135255768875116) (lf 77978150488493595035746308)) (node (lf 31337759301653) (lf 3309935) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 8264961079325340647440) (lf 1499191) (lf 1499191)) (node (lf 16040730823) (lf 8265006136212335362102) (lf 16040730823) (lf 16040730823))) (node (node (lf 40133315338245) (lf 7986798679) (lf 7969930296323065118788) (lf 40133315338245)) (node (lf 417827) (lf 963877532842246168) (lf 417827) (lf 417827)) (node (lf 864792845495992472) (lf 7527136356769936703512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748167) (lf 129751499767816) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 112711552868493) (lf 3375377) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637749927) (lf 1008913530189774888) (lf 15637749927) (lf 15637749927)) (node (lf 12953559225) (lf 6641584558137745408030) (lf 12953559225) (lf 12953559225)) (node (lf 1663131) (lf 1153022669072302092) (lf 1663131) (lf 1663131))) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 12953444525) (lf 5829855753602429288464) (lf 12953444525) (lf 12953444525)) (node (lf 99135164195684672269221896) (lf 7896107275837910876200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819)))) (node (node (node (lf 1089541) (lf 15906480301) (lf 8707691955289546227748) (lf 1089541)) (node (lf 119307280507029) (lf 3473791) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957911) (lf 7084252369413516525592) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750363153) (lf 10402988040) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 110510650499205) (lf 7852597305) (lf 110510650499205) (lf 110510650499205)) (node (lf 125906229502117) (lf 864780749122306076) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564843) (lf 7895918118056491204636) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571222) (lf 1153022668803866632) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 25840603766799) (lf 3440925) (lf 25840603766799) (lf 25840603766799)) (node (lf 11611234443) (lf 810743601377476654) (lf 11611234443) (lf 11611234443)) (node (lf 5167947781) (lf 7084333437505344225310) (lf 5167947781) (lf 5167947781)) (node (lf 6510338135) (lf 127552879132686) (lf 6510338135) (lf 6510338135))) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 1384593) (lf 6715317483540607893520) (lf 1384593) (lf 1384593)) (node (lf 128106595131529) (lf 8264952087519248678956) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 127554489745446) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 10000375941) (lf 1958121) (lf 8781623046772594769956) (lf 10000375941)) (node (lf 1286299) (lf 783715955024183312) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 6641584554839210524696) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912724066449) (lf 13153894427) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 5033287691) (lf 134156258083004) (lf 5033287691) (lf 5033287691)) (node (lf 100617059377319) (lf 878296495940796446) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 78074720927756) (lf 5973286937) (lf 5973286937))) (node (node (lf 10671480967) (lf 3260711) (lf 10671480967) (lf 10671480967)) (node (lf 11611234469) (lf 1008905283517022260) (lf 11611234469) (lf 11611234469)) (node (lf 12027736550504384708614) (lf 7527136360068471586846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401457348688) (lf 101165002326036) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 47832447000599) (lf 3539285) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 6346436645261274316816) (lf 1482805) (lf 1482805)) (node (lf 1925323) (lf 7379508373079091216430) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 108864805060676) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 4764917767) (lf 16577896691) (lf 1153056755678101542) (lf 4764917767)) (node (lf 8117414155484147122316) (lf 1008885487810928656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953443865) (lf 7379481339386699038744) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852302357) (lf 891802896575283236) (lf 7852302357) (lf 7852302357))) (node (node (lf 42334217707533) (lf 3293443) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999399) (lf 1008893184392585246) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 7084369465202851627036) (lf 12953575607) (lf 12953575607)) (node (lf 778333) (lf 134149814779916) (lf 778333) (lf 778333))) (node (node (lf 9731956873) (lf 3309875) (lf 9731956873) (lf 9731956873)) (node (lf 11142112669538808283150) (lf 1008911880586788928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874311) (lf 6715398561528040243240) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 108861718052886) (lf 843877) (lf 843877))) (node (node (lf 118209782161559) (lf 3162467) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322573477) (lf 6715398548333900709904) (lf 134702322573477) (lf 134702322573477)) (node (lf 112713566560397) (lf 8265060175009817395246) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 127557308317776) (lf 15638257833) (lf 15638257833))))) (node (node (node (node (lf 1335429) (lf 15906726093) (lf 135256305746036) (lf 1335429)) (node (lf 48932092846103) (lf 3375481) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772698647) (lf 8265006115321614434320) (lf 31339772698647) (lf 31339772698647)) (node (lf 14966907023) (lf 7896125297933001785398) (lf 14966907023) (lf 14966907023))) (node (node (lf 79790579942186610048679940) (lf 135805928259798) (lf 1153040265016705092) (lf 79790579942186610048679940)) (node (lf 1466531) (lf 734173611149213724) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 7896107267041817853976) (lf 516157) (lf 516157)) (node (lf 135804653084887) (lf 17180983304) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 112711552966797) (lf 3522833) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524453) (lf 819749701120606252) (lf 12416524453) (lf 12416524453)) (node (lf 565315) (lf 7527028273677414498334) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 1153040261258608652) (lf 6510321741) (lf 6510321741))) (node (node (lf 29139004497941) (lf 3506497) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433769) (lf 6641512492847125954576) (lf 1433769) (lf 1433769)) (node (lf 110514274869385) (lf 8265105207707556298792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 118758262374436) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 4630585349) (lf 1648378493627318318) (lf 1153022670682914852) (lf 4630585349)) (node (lf 101715094446217) (lf 684626310546522128) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505339063) (lf 8264843990133075312664) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396644407632368042000) (lf 666609712476880908) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 92919001391241) (lf 1693418338862694456) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412490009117514285188) (lf 918823944650850332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295240175770) (lf 6641584557038233780252) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1777753) (lf 8560172030501967134728) (lf 1777753) (lf 1777753))) (node (node (lf 9961448974183116652550) (lf 3359007) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15771984011) (lf 864786796906020910) (lf 15771984011) (lf 15771984011)) (node (lf 125907571875973) (lf 8264925058224903012382) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054815) (lf 17181032462) (lf 6376054815) (lf 6376054815))) (node (node (lf 702645114753925252) (lf 3391821) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691421747) (lf 7895909104260166680592) (lf 3691421747) (lf 3691421747)) (node (lf 128107668906121) (lf 8264961094718503436332) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 135251071254566) (lf 1892455) (lf 1892455)))) (node (node (node (lf 13221666949) (lf 17248919785) (lf 9003056033251550101540) (lf 13221666949)) (node (lf 1286173) (lf 819744752043212816) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 8264898033328603856920) (lf 35737953558569) (lf 35737953558569)) (node (lf 14027399313) (lf 13959913552) (lf 14027399313) (lf 14027399313))) (node (node (lf 11476787339) (lf 210014103650366) (lf 11476787339) (lf 11476787339)) (node (lf 127005875364007) (lf 819744752982736926) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548445) (lf 6715398554930970476572) (lf 1548445) (lf 1548445)) (node (lf 6510288921) (lf 7969660049559096819724) (lf 6510288921) (lf 6510288921))) (node (node (lf 1187857) (lf 3375405) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 878307492667850806) (lf 12684992677) (lf 12684992677)) (node (lf 127008023060679) (lf 7896107270340352737310) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345490649) (lf 17181081620) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 47832447049751) (lf 3359067) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987412517) (lf 7527028265980833103888) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388921925) (lf 7084369475098456277038) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 129755526299716) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 11208302727) (lf 2007157) (lf 8560226100085774745656) (lf 11208302727)) (node (lf 10551960982613777399830) (lf 734172511369134104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719541) (lf 6715425574329711493144) (lf 106115288719541) (lf 106115288719541)) (node (lf 12544308436063285182484) (lf 76974940848136) (lf 12544308436063285182484) (lf 12544308436063285182484))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 783718705078321192) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292319) (lf 7379562406379015110684) (lf 12819292319) (lf 12819292319)) (node (lf 778315) (lf 6789140486433576091660) (lf 778315) (lf 778315))) (node (node (lf 14026940553) (lf 3506485) (lf 14026940553) (lf 14026940553)) (node (lf 11745452175) (lf 963880277192015939) (lf 11745452175) (lf 11745452175)) (node (lf 57729259986953) (lf 8264925063722461151272) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 135249997512726) (lf 1925349) (lf 1925349))) (node (node (lf 100615985488007) (lf 3178857) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859493557) (lf 7895990169053459496976) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306155323533) (lf 7379562419573154644020) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 135253889826896) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 1335431) (lf 1941733) (lf 7305658340891777351716) (lf 1335431)) (node (lf 48932092846089) (lf 3539321) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424633258023) (lf 7896125277042280857616) (lf 65424633258023) (lf 65424633258023)) (node (lf 1071971074081079438) (lf 7896107289032050409536) (lf 1071971074081079438) (lf 1071971074081079438))) (node (node (lf 79791760605869320014209030) (lf 135805122822326) (lf 1153040265150922822) (lf 79791760605869320014209030)) (node (lf 55528894341157) (lf 878294296783290396) (lf 55528894341157) (lf 55528894341157)) (node (lf 516139) (lf 8265105198911463276568) (lf 516139) (lf 516139)) (node (lf 135804250415255) (lf 8560027915313891016712) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 7527046286980976582794) (lf 3211543) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128105521160357) (lf 918828892922937388) (lf 128105521160357) (lf 128105521160357)) (node (lf 1614019) (lf 6641602572536254922782) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 9076473702282449567758) (lf 6241755165) (lf 6241755165))) (node (node (lf 1946329093) (lf 3195205) (lf 1946329093) (lf 1946329093)) (node (lf 12953428137) (lf 7526956208386795044880) (lf 12953428137) (lf 12953428137)) (node (lf 128107668906183) (lf 7527055302971760164908) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 134151425392676) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 2483200005) (lf 16040911023) (lf 9076680879959936892964) (lf 2483200005)) (node (lf 828746454143238280) (lf 734172510832263184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 6641539518842936737816) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432081) (lf 10403037198) (lf 14027432081) (lf 14027432081))) (node (node (lf 6198790635083801870468) (lf 17248985309) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 963856087936163868) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575901) (lf 7527028272577902870556) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 8560181037701221892104) (lf 6510288983) (lf 6510288983))) (node (node (lf 9731956871) (lf 3490079) (lf 9731956871) (lf 9731956871)) (node (lf 59926403964965) (lf 1008901984982138926) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 7527082316872943042590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321375) (lf 7305649321597894688782) (lf 15101321375) (lf 15101321375))) (node (node (lf 810733705035423876) (lf 3211601) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7717969971) (lf 6420178585559972954128) (lf 7717969971) (lf 7717969971)) (node (lf 8560262138234951729288) (lf 8265006130714777223212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 114361557975096) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1006706695) (lf 1941713) (lf 8560118003799113007142) (lf 1006706695)) (node (lf 10478164998020038606860) (lf 878307490117713936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825655849) (lf 7084324427007554584600) (lf 3825655849) (lf 3825655849)) (node (lf 679955) (lf 15838961772) (lf 679955) (lf 679955))) (node (node (lf 15944059559947) (lf 17248821441) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486285992611741450374) (lf 900806791724818462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592287) (lf 7895990175650529263644) (lf 4362592287) (lf 4362592287)) (node (lf 119311441666201) (lf 101164465455116) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 44531361882121) (lf 3506477) (lf 44531361882121) (lf 44531361882121)) (node (lf 15906218125) (lf 1008906378532118582) (lf 15906218125) (lf 15906218125)) (node (lf 14430036103) (lf 8265105202209998159902) (lf 14430036103) (lf 14430036103)) (node (lf 141302345474257) (lf 7969732111551181389844) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987297813) (lf 6641602564839673528336) (lf 64324987297813) (lf 64324987297813)) (node (lf 59928820162573) (lf 7379562416274619760686) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 114362497499206) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13355835527) (lf 134706416615604) (lf 1153049060304551992) (lf 13355835527)) (node (lf 999886538786652302) (lf 774708756306296856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719513) (lf 7896017195049270280216) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106587207) (lf 81372987424776) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 112709673787531) (lf 3211529) (lf 112709673787531) (lf 112709673787531)) (node (lf 10920940896786378440712) (lf 864783498371137576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1441187619047702584) (lf 7527172387765978988572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 8560027917512914272268) (lf 1827037) (lf 1827037))) (node (node (lf 3422740499) (lf 3424567) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 963882483530252364) (lf 16040452263) (lf 16040452263)) (node (lf 57730333745221) (lf 7084369471799921393704) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 7231862349700968775702) (lf 1925351) (lf 1925351))) (node (node (lf 6715326495144419672198) (lf 3342697) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859460773) (lf 7379508356586416799760) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117504253868195217548) (lf 7527172400960118521908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 130856380121176) (lf 16040960235) (lf 16040960235)))))) (node (node (node (node (node (lf 90117) (lf 59930162339885) (lf 135255500439656) (lf 90117)) (node (lf 7896026205551422750854) (lf 3162479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 7379517363785671557136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027415751) (lf 7379562420672666271798) (lf 14027415751) (lf 14027415751))) (node (node (lf 13745036271623) (lf 974903) (lf 8560181070686570725444) (lf 13745036271623)) (node (lf 303139) (lf 900827138058944536) (lf 303139) (lf 303139)) (node (lf 106115288604825) (lf 7896026202248525037592) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038939215151174) (lf 114358336749576) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112709673787525) (lf 3162383) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447402149) (lf 963877533915988008) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223011896) (lf 8265105201110486532124) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827019) (lf 7674674273965792755724) (lf 1827019) (lf 1827019))) (node (node (lf 12013723795) (lf 3506491) (lf 12013723795) (lf 12013723795)) (node (lf 131404458746023) (lf 1008923970718318659) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874249) (lf 7896071247040891846696) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 7969822184643240591382) (lf 1925315) (lf 1925315)))) (node (node (node (lf 1335443) (lf 15906480301) (lf 7305739405685070168100) (lf 1335443)) (node (lf 10330573028832560971784) (lf 3383707) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104703966975552176150) (lf 6420169582758764707864) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 8265060189303468556360) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 110511187370119) (lf 7986815033) (lf 1153051260938453072) (lf 110511187370119)) (node (lf 99517413531813) (lf 810737553593761820) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548467) (lf 7084261378811794538524) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 1153012773199069192) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 25839664226315) (lf 3522841) (lf 25839664226315) (lf 25839664226315)) (node (lf 1400875) (lf 1008900880973979692) (lf 1400875) (lf 1400875)) (node (lf 5167980613) (lf 8264916051025648255006) (lf 5167980613) (lf 5167980613)) (node (lf 14832738461) (lf 108861181181966) (lf 14832738461) (lf 14832738461))) (node (node (lf 99516071190675) (lf 3227975) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417361) (lf 6346382602065745772560) (lf 1417361) (lf 1417361)) (node (lf 114912455598217) (lf 7379508371979579588652) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 108862791794726) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 10000343173) (lf 16040960209) (lf 1153030367264423972) (lf 10000343173)) (node (lf 237595) (lf 878294295977984016) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 7895918115857467949080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206673) (lf 11141341222) (lf 15101206673) (lf 15101206673))) (node (node (lf 7379454317793767399556) (lf 140753864851644) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 88859811084653856798556166) (lf 1008913529384468508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 6715389547731715719196) (lf 12953559197) (lf 12953559197)) (node (lf 794713) (lf 1153040260990173192) (lf 794713) (lf 794713))) (node (node (lf 10671480971) (lf 3309861) (lf 10671480971) (lf 10671480971)) (node (lf 11068532857727317475340) (lf 864790095440904244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027664485213765386246) (lf 7896026205547059920926) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517712) (lf 9076770939857856561166) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17044108140551) (lf 3424597) (lf 17044108140551) (lf 17044108140551)) (node (lf 12282388627) (lf 7526983229984559317008) (lf 12282388627) (lf 12282388627)) (node (lf 1679563) (lf 8265105209906579554348) (lf 1679563) (lf 1679563)) (node (lf 7986798631) (lf 134152767569976) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 2617368583) (lf 1153052362330144976) (lf 9076770953051996094502) (lf 2617368583)) (node (lf 990878240020267148) (lf 918841536031588368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339638497305) (lf 6641611576436974796824) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852466245) (lf 2097307) (lf 7852466245) (lf 7852466245))) (node (node (lf 24740152582149) (lf 3219847) (lf 24740152582149) (lf 24740152582149)) (node (lf 22542605918217) (lf 918841536971112478) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228243487) (lf 7527082315773431414812) (lf 4228243487) (lf 4228243487)) (node (lf 119311374549144) (lf 127552744914956) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 1225023080250834952) (lf 3506479) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 61026049810471) (lf 918839888039215168) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259987013) (lf 7527046293573482151976) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564942032) (lf 91269531746326) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 118208171548823) (lf 3490145) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 7895981161854204739600) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939107644646129676) (lf 7896107279136445759534) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047028777) (lf 135253218738246) (lf 7047028777) (lf 7047028777))))) (node (node (node (node (lf 1106053) (lf 1639370194860736556) (lf 17181802604) (lf 1106053)) (node (lf 48929945346069) (lf 3342703) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772796967) (lf 7379562399781945344016) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027382927) (lf 7527172402059630149686) (lf 14027382927) (lf 14027382927))) (node (node (lf 22541666230281) (lf 7986667575) (lf 8560226106682844512324) (lf 22541666230281)) (node (lf 1351843) (lf 1008889885857439768) (lf 1351843) (lf 1351843)) (node (lf 833265998702641304) (lf 7896071238244798824472) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415315) (lf 130851011411976) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 95118293049477) (lf 3408145) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716168335497) (lf 783720904101576748) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197728441) (lf 6715371534432717832222) (lf 141300197728441) (lf 141300197728441)) (node (lf 999920077649821850) (lf 9076680866765797359628) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 29139004465171) (lf 3408193) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745468561) (lf 6198790635077291409424) (lf 11745468561) (lf 11745468561)) (node (lf 114912455614661) (lf 8265042157312772997160) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 107763145932836) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 872488965) (lf 1957999) (lf 8781478931584518651940) (lf 872488965)) (node (lf 101715094462601) (lf 3506559) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 7379400274593406222360) (lf 135802102669491) (lf 135802102669491)) (node (lf 1513262256791060552) (lf 738675560167014408) (lf 1513262256791060552) (lf 1513262256791060552))) (node (node (lf 92919001325701) (lf 7852466233) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229436549) (lf 878307490923020316) (lf 125906229436549) (lf 125906229436549)) (node (lf 1466539) (lf 8264852999531353325596) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 7305793433487435923464) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 25840603750411) (lf 3473693) (lf 25840603750411) (lf 25840603750411)) (node (lf 15772000427) (lf 819750793317302307) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7379481342685233922078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 129751902421006) (lf 794719) (lf 794719))) (node (node (lf 99516071190661) (lf 3457353) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581201) (lf 7084252365015470014480) (lf 1581201) (lf 1581201)) (node (lf 128107668971721) (lf 7084369473998944649260) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 129753513033766) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 11074117765) (lf 17248936145) (lf 9002983975657512042532) (lf 11074117765)) (node (lf 1302683) (lf 878297594512916496) (lf 1302683) (lf 1302683)) (node (lf 31339772813353) (lf 7084306412609045069848) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101206733) (lf 13154607172) (lf 15101206733) (lf 15101206733))) (node (node (lf 9597722763) (lf 210014640652382) (lf 9597722763) (lf 9597722763)) (node (lf 100616656707719) (lf 783715955963707422) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548469) (lf 7895981168451274506268) (lf 1548469) (lf 1548469)) (node (lf 729113) (lf 6789041407241773760524) (lf 729113) (lf 729113))) (node (node (lf 11745222791) (lf 3309863) (lf 11745222791) (lf 11745222791)) (node (lf 11611234445) (lf 1008905279020490804) (lf 11611234445) (lf 11611234445)) (node (lf 14430052551) (lf 7896071241543333707806) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457315920) (lf 114359142055956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 30238650327059) (lf 3359063) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638579237) (lf 6715371526736136437776) (lf 31339638579237) (lf 31339638579237)) (node (lf 1663115) (lf 7527082325669036064814) (lf 1663115) (lf 1663115)) (node (lf 15638257863) (lf 114362363281476) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4765048839) (lf 16443662547) (lf 7969876246530466807864) (lf 4765048839)) (node (lf 1302559) (lf 1008895936393117712) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 7527055291976643887128) (lf 4362543145) (lf 4362543145)) (node (lf 12544308438262711205956) (lf 828753601303609382) (lf 12544308438262711205956) (lf 12544308438262711205956))) (node (node (lf 24740957888517) (lf 3326211) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727112241161) (lf 1008913529518686238) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575599) (lf 7527091322972686172188) (lf 12953575599) (lf 12953575599)) (node (lf 761939) (lf 135249326424076) (lf 761939) (lf 761939))) (node (node (lf 14026940559) (lf 3375413) (lf 14026940559) (lf 14026940559)) (node (lf 11142328850567594852390) (lf 1008911876090257472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120453641) (lf 7084333443002902364200) (lf 44535120453641) (lf 44535120453641)) (node (lf 876645) (lf 114359276273686) (lf 876645) (lf 876645))) (node (node (lf 100615985488019) (lf 3195235) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573461) (lf 7084333429808762830864) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510062301381) (lf 8265105211006091182126) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 129756331606096) (lf 15638241481) (lf 15638241481))))) (node (node (node (node (lf 1597573) (lf 15906726061) (lf 17181884534) (lf 1597573)) (node (lf 31337759285257) (lf 3408249) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 7527172381168909221904) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040648847) (lf 8265060179407863906358) (lf 16040648847) (lf 16040648847))) (node (node (lf 79791760533807327459983364) (lf 135805928259766) (lf 7969930297422576746566) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 711654507528044572) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 8265042148516679974936) (lf 499763) (lf 499763)) (node (lf 122610110881943) (lf 6125057697579801018376) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 6346382602072256233604) (lf 3490067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11342749833) (lf 864785697394393132) (lf 11342749833) (lf 11342749833)) (node (lf 581699) (lf 7895963155152276619294) (lf 581699) (lf 581699)) (node (lf 6510321693) (lf 1153056753933271052) (lf 6510321693) (lf 6510321693))) (node (node (lf 1946361877) (lf 3522881) (lf 1946361877) (lf 1946361877)) (node (lf 12953444497) (lf 6715299469142098378768) (lf 12953444497) (lf 12953444497)) (node (lf 119311039013063) (lf 6641611587432091074604) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 127554355527716) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1409392645) (lf 1958123) (lf 7305793448880598712356) (lf 1409392645)) (node (lf 119307280490633) (lf 734170311808974864) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 6198817661073102192664) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 9395462156) (lf 14027432137) (lf 14027432137))) (node (node (lf 110511187435657) (lf 1693418338057388088) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412526037914533249156) (lf 918820090991370268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 6715371533333206204444) (lf 1548349) (lf 1548349)) (node (lf 6510288983) (lf 1153029265873731592) (lf 6510288983) (lf 6510288983))) (node (node (lf 87420906365067) (lf 3408159) (lf 87420906365067) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 878307492130979886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 6715425577628246376478) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 6125057700878335901710) (lf 778271) (lf 778271))) (node (node (lf 810733705035423890) (lf 3440973) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3557187603) (lf 8264843985735028801552) (lf 3557187603) (lf 3557187603)) (node (lf 8560262142083443769540) (lf 7379562415175108132908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 17181229094) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 13221798021) (lf 1941737) (lf 9076843009546522525732) (lf 13221798021)) (node (lf 10478020865789331144716) (lf 878301992559493136) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558553) (lf 6420241640352802766872) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101206673) (lf 14496235547) (lf 15101206673) (lf 15101206673))) (node (node (lf 13624270987) (lf 1720439936224313406) (lf 13624270987) (lf 13624270987)) (node (lf 127005875298439) (lf 878301993499017246) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 9076464693983683182604) (lf 5973286937) (lf 5973286937))) (node (node (lf 9346855575561) (lf 3391789) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611185293) (lf 918834390481076278) (lf 11611185293) (lf 11611185293)) (node (lf 118210990497927) (lf 8265042151815214858270) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345490641) (lf 6125057704176870785044) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 84023517438318590189256710) (lf 3391835) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 7895963147455695224848) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928551710789) (lf 7527091332868290822190) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 134153572876356) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 13355786375) (lf 958517) (lf 9076734934150581715000) (lf 13355786375)) (node (lf 10551960982613777399822) (lf 878287699444989976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974313) (lf 7084360455804573614104) (lf 101717107974313) (lf 101717107974313)) (node (lf 12544308438262308438036) (lf 6051162634893771505672) (lf 12544308438262308438036) (lf 12544308438262308438036))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999369) (lf 810740302842593320) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819226783) (lf 7527136358968959959068) (lf 12819226783) (lf 12819226783)) (node (lf 778267) (lf 7231862344203410636812) (lf 778267) (lf 778267))) (node (node (lf 936828446616682632) (lf 3522869) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16040452267) (lf 963880284506996808) (lf 16040452267) (lf 16040452267)) (node (lf 48933703852101) (lf 7084360464600666636328) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990885) (lf 17181098006) (lf 1990885) (lf 1990885))) (node (node (lf 118208171532423) (lf 3211625) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973625493) (lf 8264925050528321617936) (lf 101716973625493) (lf 101716973625493)) (node (lf 121509793800333) (lf 7527136372163099492404) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 17181573200) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 1597575) (lf 15906676941) (lf 7969741127546529169444) (lf 1597575)) (node (lf 10330428896601853558792) (lf 3187075) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424633258007) (lf 8265060158517142978576) (lf 65424633258007) (lf 65424633258007)) (node (lf 1071978771065159822) (lf 8265042170506912530496) (lf 1071978771065159822) (lf 1071978771065159822))) (node (node (lf 79791760605869320014209028) (lf 1112522164304265398) (lf 8560262142076933308496) (lf 79791760605869320014209028)) (node (lf 55528357404677) (lf 774708756574732316) (lf 55528357404677) (lf 55528357404677)) (node (lf 516123) (lf 6346391615862070296604) (lf 516123) (lf 516123)) (node (lf 135804116164807) (lf 1153011673687425032) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 7527046286980775231620) (lf 3277079) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524425) (lf 918841537910636588) (lf 12416524425) (lf 12416524425)) (node (lf 1630403) (lf 6715389548831227346974) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 90169483231246) (lf 15101305037) (lf 15101305037))) (node (node (lf 3557007381) (lf 3227973) (lf 3557007381) (lf 3557007381)) (node (lf 11611218065) (lf 7895891089861657165840) (lf 11611218065) (lf 11611218065)) (node (lf 119310502125705) (lf 7895990184446622285868) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 135250937036836) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 4630683653) (lf 1958063) (lf 7969885242734605287460) (lf 4630683653)) (node (lf 972861642219094152) (lf 878287698908119056) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 6715326495137909162008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 10403086356) (lf 15101206729) (lf 15101206729))) (node (node (lf 7379382255801213173892) (lf 17248985277) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841275035655) (lf 963877533110681628) (lf 25841275035655) (lf 25841275035655)) (node (lf 4094074925) (lf 7895963154052764991516) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348761) (lf 1153030365385375752) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 96217938927759) (lf 3522847) (lf 96217938927759) (lf 96217938927759)) (node (lf 59927477723173) (lf 1008901980485607470) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026930679425286276) (lf 7896017198347805163550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 7969732108252646506510) (lf 1827031) (lf 1827031))) (node (node (lf 1237015) (lf 3244369) (lf 1237015) (lf 1237015)) (node (lf 92487031301390908245950482) (lf 6641539514444890226704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560262142083443769480) (lf 7527172396562072010796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 118759604551736) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 1543577607) (lf 17248886993) (lf 9076626837863919976486) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 900827137522073616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 7379472332187444281368) (lf 3825655833) (lf 3825655833)) (node (lf 16309215443) (lf 15973179502) (lf 16309215443) (lf 16309215443))) (node (node (lf 24740152582155) (lf 17248821441) (lf 24740152582155) (lf 24740152582155)) (node (lf 8486322021408760414342) (lf 900806791725080606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532543) (lf 8264925057125391384604) (lf 532543) (lf 532543)) (node (lf 123709622395033) (lf 107761535320076) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1224988445433233416) (lf 3359023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 130303739076749) (lf 1008913531129298998) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 6420241649148895789096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345441489) (lf 8560027921910960783380) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 100615582834835) (lf 3375457) (lf 100615582834835) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 6715389541134645952528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 59928551661581) (lf 7527136368864564609070) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 118760544075846) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 11208417415) (lf 2023543) (lf 1153055657374416952) (lf 11208417415)) (node (lf 999903581552459926) (lf 878296495538143256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107875993) (lf 8264952076524132401176) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426915254343) (lf 1153002877594271752) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 95118293049483) (lf 3227913) (lf 95118293049483) (lf 95118293049483)) (node (lf 10920940896786378424328) (lf 900812295390167080) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441187619047702584) (lf 7896107269240841109532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643))) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226767) (lf 1008918473160097827) (lf 12819226767) (lf 12819226767)) (node (lf 48933166948361) (lf 7379517376979811090472) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 7305649325995941199894) (lf 1990887) (lf 1990887))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 7527082309176361648144) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707800064226900869260) (lf 8265042163909842763828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 135254426697816) (lf 15906726059) (lf 15906726059)))))) (node (node (node (node (node (lf 286727) (lf 1639370194860933196) (lf 17181769832) (lf 286727)) (node (lf 1253401) (lf 3211631) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7527091316375616405520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027415695) (lf 7527136373262611120182) (lf 14027415695) (lf 14027415695))) (node (node (lf 22541129293831) (lf 7986667575) (lf 9002902928456405270596) (lf 22541129293831)) (node (lf 319523) (lf 918823944382414872) (lf 319523) (lf 319523)) (node (lf 7084382990303170461848) (lf 8264961083723387158552) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 103366625961301253300994070) (lf 118756383326216) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 95118293082253) (lf 3211535) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524455) (lf 1008898686447255592) (lf 12416524455) (lf 12416524455)) (node (lf 12953575609) (lf 6346436652957855711262) (lf 12953575609) (lf 12953575609)) (node (lf 1826971) (lf 8560117989505461846028) (lf 1826971) (lf 1826971))) (node (node (lf 14161207443) (lf 3522875) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333745161) (lf 8265006128515753967656) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 9076770944255903072278) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1597587) (lf 15906676941) (lf 7969822192339821985828) (lf 1597587)) (node (lf 84122774184073) (lf 3408255) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 6641530511643681980440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535388905489) (lf 8265105225299742343240) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 110512261111943) (lf 7986683961) (lf 1153056759033544792) (lf 110512261111943)) (node (lf 99517145063557) (lf 819740898585133084) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548459) (lf 7379409283991684235292) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 7969822176946659196936) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 17043571204103) (lf 3375389) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485291) (lf 1008913530458210348) (lf 3154485291) (lf 3154485291)) (node (lf 4899512325) (lf 6641611579735509680158) (lf 4899512325) (lf 4899512325)) (node (lf 1810589) (lf 114358739402766) (lf 1810589) (lf 1810589))) (node (node (lf 99516339626131) (lf 3260743) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953395345) (lf 6420169578360718196752) (lf 12953395345) (lf 12953395345)) (node (lf 128107668906181) (lf 7527082324569524437036) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 114360350015526) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 11074084997) (lf 1958125) (lf 8560262117887677497380) (lf 11074084997)) (node (lf 253979) (lf 774708755769425936) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 8264852997332330070040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1712273) (lf 12348489755) (lf 1712273) (lf 1712273))) (node (node (lf 1138699) (lf 140753864720572) (lf 1138699) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 756694358199435294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581245) (lf 7084324429206577840156) (lf 1581245) (lf 1581245)) (node (lf 6510288921) (lf 1153049057083326472) (lf 6510288921) (lf 6510288921))) (node (node (lf 11745222795) (lf 3162407) (lf 11745222795) (lf 11745222795)) (node (lf 11068532865973856059404) (lf 878307492533633076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736542807803314182) (lf 8264961087021922041886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 90169885884436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 30238650343447) (lf 3473749) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308953267) (lf 7895918111459421437968) (lf 16308953267) (lf 16308953267)) (node (lf 15772262603) (lf 6715425586424339398702) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 135252279214136) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 4764852231) (lf 1990771) (lf 1153040263003439142) (lf 4764852231)) (node (lf 990895282651873428) (lf 963849490866135056) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825639465) (lf 6715398552731947221016) (lf 3825639465) (lf 3825639465)) (node (lf 5973254165) (lf 747687708499165220) (lf 5973254165) (lf 5973254165))) (node (node (lf 24740957921293) (lf 3227907) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241189) (lf 963877533244899358) (lf 57727112241189) (lf 57727112241189)) (node (lf 516143) (lf 7896017197248293535772) (lf 516143) (lf 516143)) (node (lf 1008925627905540248) (lf 129751768203276) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79724190736521) (lf 3195187) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049810447) (lf 918841539252813888) (lf 61026049810447) (lf 61026049810447)) (node (lf 40136939708425) (lf 7895981175048344272936) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564909264) (lf 101165136543766) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 100615582834823) (lf 3514795) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973740197) (lf 8264916043329066860560) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939109294114897932) (lf 8265042160611307880494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 17181491270) (lf 13282128667113555558440) (lf 13282128667113555558440))))) (node (node (node (node (lf 1138821) (lf 1639370194458083372) (lf 135255903092846) (lf 1138821)) (node (lf 31337759301641) (lf 3482023) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772796951) (lf 7527136352371890192400) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040730767) (lf 7896107283534492270646) (lf 16040730767) (lf 16040730767))) (node (node (lf 40133852274697) (lf 135805995245751) (lf 1153035866970128452) (lf 40133852274697)) (node (lf 1368227) (lf 1008889885857701912) (lf 1368227) (lf 1368227)) (node (lf 864792845495894168) (lf 8265006119719660945432) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441748119) (lf 134149546344456) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 112710479093893) (lf 3440913) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160359) (lf 810742501865848876) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559289) (lf 7084306415907579953182) (lf 17248559289) (lf 17248559289)) (node (lf 1810525) (lf 1153029266142167052) (lf 1810525) (lf 1810525))) (node (node (lf 1946329107) (lf 3440961) (lf 1946329107) (lf 1946329107)) (node (lf 1433773) (lf 6346364587667236257808) (lf 1433773) (lf 1433773)) (node (lf 119310502125765) (lf 7896125290236420390952) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 108862657576996) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 1409359877) (lf 7449960495) (lf 9002839860469435924516) (lf 1409359877)) (node (lf 119307280507017) (lf 3539327) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 7526974227183351070744) (lf 105015777091751) (lf 105015777091751)) (node (lf 1513254010118275088) (lf 747682759421771784) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 110511187370117) (lf 7047159865) (lf 110511187370117) (lf 110511187370117)) (node (lf 6641602578041397330052) (lf 900809546141335580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466523) (lf 6346436651858344083484) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061472918) (lf 7674728314962298044424) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 25840603750407) (lf 3490077) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745452171) (lf 819750800632234030) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 7527055295275178770462) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338079) (lf 130851414065166) (lf 6510338079) (lf 6510338079))) (node (node (lf 99516339626117) (lf 3244363) (lf 99516339626117) (lf 99516339626117)) (node (lf 864786797510852752) (lf 7379400270195359711248) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 119311039013001) (lf 7527091331768779194412) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 130853024677926) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 13221601413) (lf 2105583) (lf 9076770951952484466724) (lf 13221601413)) (node (lf 1269907) (lf 810737552788455440) (lf 1269907) (lf 1269907)) (node (lf 31339772813337) (lf 7379454317788934766616) (lf 31339772813337) (lf 31339772813337)) (node (lf 14027432081) (lf 13288128539) (lf 14027432081) (lf 14027432081))) (node (node (lf 11476770955) (lf 210014640652350) (lf 11476770955) (lf 11476770955)) (node (lf 127005875314855) (lf 878297595452440606) (lf 127005875314855) (lf 127005875314855)) (node (lf 12684992669) (lf 8264916049926136627228) (lf 12684992669) (lf 12684992669)) (node (lf 6510288969) (lf 81373255860236) (lf 6510288969) (lf 6510288969))) (node (node (lf 11745353871) (lf 3326247) (lf 11745353871) (lf 11745353871)) (node (lf 15906218155) (lf 1008913530995081268) (lf 15906218155) (lf 15906218155)) (node (lf 15503794375) (lf 8265006123018195828766) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401323098192) (lf 118757188632596) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 47830836371475) (lf 3424599) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638579221) (lf 7084306408210998558736) (lf 31339638579221) (lf 31339638579221)) (node (lf 15772246155) (lf 7896017207143898185774) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 118760409858116) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 9597689991) (lf 16443662515) (lf 8560172056890246201400) (lf 9597689991)) (node (lf 10551816850382935736334) (lf 1008885487811190800) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543129) (lf 7895990173451506008088) (lf 4362543129) (lf 4362543129)) (node (lf 12544200349672228290580) (lf 1107986671322202139) (lf 12544200349672228290580) (lf 12544200349672228290580))) (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (node (lf 31338833158153) (lf 774711505823563816) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575583) (lf 7896026204447548293148) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 17181016076) (lf 761931) (lf 761931))) (node (node (lf 9731940489) (lf 3391797) (lf 9731940489) (lf 9731940489)) (node (lf 11142328850567594852366) (lf 1008913531800387648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333745223) (lf 7527055300772736909352) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 118757322850326) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 118208171532435) (lf 3260771) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 7379481334988652527632) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323589) (lf 7084369478396991160372) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638012073) (lf 130855843250256) (lf 15638012073) (lf 15638012073))))) (node (node (node (node (lf 1138823) (lf 15906726093) (lf 6789149506826970382372) (lf 1138823)) (node (lf 48929945329673) (lf 3424633) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424767508503) (lf 7896107262643771342864) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071978771065159878) (lf 8265105215404137693238) (lf 1071978771065159878) (lf 1071978771065159878))) (node (node (lf 79791760605864921497911300) (lf 135805928128694) (lf 8560226107782356140102) (lf 79791760605864921497911300)) (node (lf 29140078370853) (lf 878288799225069596) (lf 29140078370853) (lf 29140078370853)) (node (lf 499755) (lf 7896125281440327368728) (lf 499755) (lf 499755)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 7526974222789667537028) (lf 3195157) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637749925) (lf 878307491996762156) (lf 15637749925) (lf 15637749925)) (node (lf 614467) (lf 8264898036627138740254) (lf 614467) (lf 614467)) (node (lf 761933) (lf 81373390077966) (lf 761933) (lf 761933))) (node (node (lf 3556974613) (lf 3547567) (lf 3556974613) (lf 3556974613)) (node (lf 1581231) (lf 7084234350616960499728) (lf 1581231) (lf 1581231)) (node (lf 128107132035271) (lf 6715398563727063498796) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 129753378816036) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 2483134469) (lf 16040943791) (lf 7969876235535350530084) (lf 2483134469)) (node (lf 119309428007061) (lf 684626312694005776) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 6346391613663047041048) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206733) (lf 10403020812) (lf 15101206733) (lf 15101206733))) (node (node (lf 110512261177481) (lf 1693417238545760312) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113556504708) (lf 918841536836894748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 7084306414808068325404) (lf 4362575925) (lf 4362575925)) (node (lf 729175) (lf 7674737322161552801800) (lf 729175) (lf 729175))) (node (node (lf 9731956875) (lf 3440927) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 918829992434565166) (lf 1417261) (lf 1417261)) (node (lf 1026932878649893058) (lf 7084360459103108497438) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321431) (lf 6789140487533087719438) (lf 15101321431) (lf 15101321431))) (node (node (lf 810731505810817156) (lf 3457357) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7717953587) (lf 6198817656675055681552) (lf 7717953587) (lf 7717953587)) (node (lf 7969930299079227113608) (lf 7527136367765052981292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986815079) (lf 107764488110136) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 7231862348606289805445) (lf 17248919761) (lf 1153049058962374692) (lf 7231862348606289805445)) (node (lf 10478164980977407000588) (lf 864770297587589136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543159) (lf 6641602569237720039448) (lf 4362543159) (lf 4362543159)) (node (lf 1728595) (lf 14496784472) (lf 1728595) (lf 1728595))) (node (node (lf 7453250302387237781643) (lf 2105569) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6715398561535624495238) (lf 864780749256523806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592311) (lf 7379481341585722294300) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509769) (lf 90169349013516) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 44531361898509) (lf 3440941) (lf 44531361898509) (lf 44531361898509)) (node (lf 15906218149) (lf 963877534855512118) (lf 15906218149) (lf 15906218149)) (node (lf 127007083520135) (lf 7896125284738862252062) (lf 127007083520135) (lf 127007083520135)) (node (lf 123709890961617) (lf 6789140490831622602772) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 84023517546404981246148614) (lf 3440987) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864357) (lf 8264898028930557345808) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928820162629) (lf 7896026214343152943150) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 135253084520516) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 10134610055) (lf 16443662517) (lf 8560262128882793775160) (lf 10134610055)) (node (lf 105014031999119) (lf 878288798956634136) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107974297) (lf 7379508360984463310872) (lf 101717107974297) (lf 101717107974297)) (node (lf 12544308438262711091220) (lf 1152998479547695112) (lf 12544308438262711091220) (lf 12544308438262711091220))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920724715757726105608) (lf 819747502097350696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 864796144030826654) (lf 7896071240443822080028) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 680011) (lf 7305649320498383061004) (lf 680011) (lf 680011))) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1008916274136809539) (lf 12819226791) (lf 12819226791)) (node (lf 57729796874309) (lf 7379508369780556333096) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 6125057705276382412822) (lf 1876163) (lf 1876163))) (node (node (lf 118209782210711) (lf 3228009) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 6715425569931664982032) (lf 134702591025317) (lf 134702591025317)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 127557845188696) (lf 7315742795) (lf 7315742795))))) (node (node (node (node (lf 1204363) (lf 15906676909) (lf 8560036937906308562980) (lf 1204363)) (node (lf 10330573011789929414664) (lf 3219847) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424633159703) (lf 8265105194513416765456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071978771065127054) (lf 7896125303430559924288) (lf 1071978771065127054) (lf 1071978771065127054))) (node (node (lf 84122371432583) (lf 7986913385) (lf 8707836094666878156880) (lf 84122371432583)) (node (lf 88255274378863047984037892) (lf 878296495806578716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 417835) (lf 6420178592157042720796) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 6789149491433807593480) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7527046286980976582788) (lf 3408153) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 15637881001) (lf 963864889196724268) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 7084324430306089467934) (lf 1663171) (lf 1663171)) (node (lf 1843421) (lf 91268994875406) (lf 1843421) (lf 1843421))) (node (node (lf 3556941829) (lf 3293509) (lf 3556941829) (lf 3556941829)) (node (lf 1417385) (lf 8264825971336519286800) (lf 1417385) (lf 1417385)) (node (lf 128106595147913) (lf 8264925065921484406828) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 17181212708) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 4630814725) (lf 16040943791) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 7969822186296669536392) (lf 734173610343907344) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 7084261376612771282968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1712329) (lf 828743699054944276) (lf 1712329) (lf 1712329))) (node (node (lf 7379454313395251101828) (lf 16443613405) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628003282983) (lf 1008892084880695324) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094074909) (lf 8264898035527627112476) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 7969930263337716285448) (lf 5973401673) (lf 5973401673))) (node (node (lf 10671497359) (lf 3178789) (lf 10671497359) (lf 10671497359)) (node (lf 59926403915789) (lf 1008913530592428078) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878448541828) (lf 8264952079822667284510) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967038111) (lf 8560027918612425900046) (lf 14967038111) (lf 14967038111))) (node (node (lf 17044108140563) (lf 3293521) (lf 17044108140563) (lf 17044108140563)) (node (lf 12282405043) (lf 6715326490739862650896) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443753096) (lf 8265042159511796252716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 127555697705016) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 2617319431) (lf 2105577) (lf 1153022670817132582) (lf 2617319431)) (node (lf 103914386137229) (lf 918813493921341456) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542185) (lf 7527046284777389129752) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134419) (lf 16509747227) (lf 14430134419) (lf 14430134419))) (node (node (lf 24740957888523) (lf 3162371) (lf 24740957888523) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 900827138461597726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 6715425576528734748700) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687688) (lf 108861046964236) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 10035389073414974177288) (lf 3408175) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8707709974640019669132) (lf 900825483422728227) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 6641602578033813061672) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191888) (lf 7969822183543728963604) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 118207768879251) (lf 3408225) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 7084324422609508073488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344237589254090412032012) (lf 7896071250339426730030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 127556637229126) (lf 1908841) (lf 1908841)))) (node (node (node (lf 13355901063) (lf 974963) (lf 1153056756886061112) (lf 13355901063)) (node (lf 999903581552459918) (lf 810737553325326360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703145) (lf 7084369463003828371480) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106488855) (lf 90169080578056) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 112710479093899) (lf 3293449) (lf 112710479093899) (lf 112710479093899)) (node (lf 11342766245) (lf 900812289283219496) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702584) (lf 8265042150715703230492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810635) (lf 9002749775282748817420) (lf 1810635) (lf 1810635))) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 16040452239) (lf 1008918477656555596) (lf 16040452239) (lf 16040452239)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 7969732112650693017622) (lf 1892547) (lf 1892547))) (node (node (lf 7896026205551489900690) (lf 3195245) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 7896017190651223769104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898132620) (lf 7896125296833490157620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458493610) (lf 17181638744) (lf 1071986469458493610) (lf 1071986469458493610)))))) (node (node (node (node (node (lf 548871) (lf 1639370194860933164) (lf 130857722298476) (lf 548871)) (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 7896026197850478526480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14966988999) (lf 7896071254737473241142) (lf 14966988999) (lf 14966988999))) (node (node (lf 40133315338247) (lf 7986896983) (lf 1153030369411907652) (lf 40133315338247)) (node (lf 352291) (lf 918841536568459288) (lf 352291) (lf 352291)) (node (lf 864792845495992488) (lf 7379562404179991855128) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103367511432038939215151126) (lf 127552476479496) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 112710479126669) (lf 3244303) (lf 112710479126669) (lf 112710479126669)) (node (lf 11342766217) (lf 1008898681950724136) (lf 11342766217) (lf 11342766217)) (node (lf 17248559295) (lf 6420223629252828135454) (lf 17248559295) (lf 17248559295)) (node (lf 1728715) (lf 9076626823570268815372) (lf 1728715) (lf 1728715))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 5756068777307456864272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 99135754527527676485877828) (lf 7527172394363048755240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 91270471270436) (lf 1990851) (lf 1990851)))) (node (node (node (lf 7158066364012550996100) (lf 15906676909) (lf 8560118002699601379364) (lf 7158066364012550996100)) (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 6715317487938654404632) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395921) (lf 8265105227498765598796) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 84122371432581) (lf 7852597337) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413499013) (lf 864776894657355804) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564851) (lf 7526983236581629083676) (lf 1564851) (lf 1564851)) (node (lf 8191327264458147414166) (lf 8560117987306438590472) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 25839664226311) (lf 3391773) (lf 25839664226311) (lf 25839664226311)) (node (lf 11745468587) (lf 810743593928343587) (lf 11745468587) (lf 11745468587)) (node (lf 6778626117) (lf 6715398556030482104350) (lf 6778626117) (lf 6778626117)) (node (lf 1826911) (lf 118756785979406) (lf 1826911) (lf 1826911))) (node (node (lf 86321931657349) (lf 3293511) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581225) (lf 6641530507245635469328) (lf 1581225) (lf 1581225)) (node (lf 119310502109321) (lf 7896017206044386557996) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 118758396592166) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 13221568645) (lf 17248936169) (lf 8707836070477622345764) (lf 13221568645)) (node (lf 221203) (lf 878296495001272336) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 6346436649659320827928) (lf 1515577) (lf 1515577)) (node (lf 14027432137) (lf 12349300792) (lf 14027432137) (lf 14027432137))) (node (node (lf 1006739467) (lf 140753327849660) (lf 1006739467) (lf 1006739467)) (node (lf 88859811120685952352403462) (lf 774708756708950046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058221) (lf 7379472334386467536924) (lf 12685058221) (lf 12685058221)) (node (lf 729161) (lf 1153056753664835592) (lf 729161) (lf 729161))) (node (node (lf 96217938911367) (lf 3211559) (lf 96217938911367) (lf 96217938911367)) (node (lf 11068532865973856010252) (lf 900827139937992756) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 98531217821732469624815622) (lf 7379562407478526738462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 91269397528596) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 8264852992934283558928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13758980235) (lf 7084360467899201519662) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 17181376568) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 2617434119) (lf 7986896947) (lf 1153049059096592422) (lf 2617434119)) (node (lf 990895282651873420) (lf 963877532305375248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639449) (lf 7084333434206809341976) (lf 3825639449) (lf 3825639449)) (node (lf 6241689621) (lf 828752501791981604) (lf 6241689621) (lf 6241689621))) (node (node (lf 42333143965709) (lf 3260675) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833174537) (lf 1008895937332641822) (lf 31338833174537) (lf 31338833174537)) (node (lf 516127) (lf 8264952078723155656732) (lf 516127) (lf 516127)) (node (lf 123159866572952) (lf 130851279847436) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 9731956877) (lf 3277107) (lf 9731956877) (lf 9731956877)) (node (lf 61026049777679) (lf 963877535526600768) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852103) (lf 8264916056523206393896) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214430691536) (lf 107762206408726) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 118207768879239) (lf 3539297) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025331) (lf 6641611572038928285712) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724082885) (lf 7896125293534955274286) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 118761215164496) (lf 15638257865) (lf 15638257865))))) (node (node (node (node (lf 1204357) (lf 1941739) (lf 17181818990) (lf 1204357)) (node (lf 48929945346057) (lf 3252619) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638441930791) (lf 7896071233846752313360) (lf 34638441930791) (lf 34638441930791)) (node (lf 13624729743) (lf 8265042165009354391606) (lf 13624729743) (lf 13624729743))) (node (node (lf 40134926016521) (lf 135805189939383) (lf 8560262135479863541828) (lf 40134926016521)) (node (lf 1400995) (lf 1008913529116033048) (lf 1400995) (lf 1400995)) (node (lf 864792845361676440) (lf 7527172385566955733016) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110881991) (lf 135249057988616) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 112711552835717) (lf 3457297) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447402121) (lf 819749693805658147) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 7379454321087469649950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794717) (lf 1153035863212032012) (lf 794717) (lf 794717))) (node (node (lf 3556941843) (lf 3473729) (lf 3556941843) (lf 3556941843)) (node (lf 12953444521) (lf 6420151563962208682000) (lf 12953444521) (lf 12953444521)) (node (lf 128106595147973) (lf 8265060171711282511912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 114360215797796) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 2483101701) (lf 7449927727) (lf 9076626836764408348708) (lf 2483101701)) (node (lf 119309428007063) (lf 92369916026920) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 7895909108658213191704) (lf 105015777091735) (lf 105015777091735)) (node (lf 1513262256791027728) (lf 828747552714588168) (lf 1513262256791027728) (lf 1513262256791027728))) (node (node (lf 110512261111941) (lf 1693418338862825528) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526040113757855906) (lf 900827138327379996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1400987) (lf 6420223628153316507676) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 7969876220142187741192) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9961376916589078724614) (lf 3522845) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15772016811) (lf 864786790262095907) (lf 15772016811) (lf 15772016811)) (node (lf 112713432342661) (lf 7895990176750040891422) (lf 112713432342661) (lf 112713432342661)) (node (lf 778327) (lf 135249460641806) (lf 778327) (lf 778327))) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 7526974222785304559632) (lf 1466419) (lf 1466419)) (node (lf 128107132035209) (lf 7896026213243641315372) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 134151559610406) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 11074183301) (lf 1958097) (lf 1153040262869221412) (lf 11074183301)) (node (lf 1269899) (lf 819734300642795536) (lf 1269899) (lf 1269899)) (node (lf 3825655861) (lf 7895963151853741735960) (lf 3825655861) (lf 3825655861)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729))) (node (node (lf 13624254603) (lf 210014640521278) (lf 13624254603) (lf 13624254603)) (node (lf 100617059360903) (lf 810737553727979550) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548461) (lf 6641611578635998052380) (lf 1548461) (lf 1548461)) (node (lf 53332287234073) (lf 6051198665889813790732) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 6420178585566483398790) (lf 3457321) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739125901) (lf 864791194952532022) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512007) (lf 7527172388865490616350) (lf 13490512007) (lf 13490512007)) (node (lf 123710025179345) (lf 135249863294996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 47830836371463) (lf 3490135) (lf 47830836371463) (lf 47830836371463)) (node (lf 29140480991253) (lf 7379454313390888255504) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 127556503011396) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 10134560903) (lf 1108019665060905138) (lf 7969930289725995352120) (lf 10134560903)) (node (lf 10551960965571011592206) (lf 1008913528579162128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825541145) (lf 8264925054926368129048) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711205908) (lf 972891874627551259) (lf 12544308438262711205908) (lf 12544308438262711205908))) (node (node (lf 42334217674757) (lf 3457285) (lf 42334217674757) (lf 42334217674757)) (node (lf 57728185999397) (lf 878296496611885096) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 8264961085922410414108) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 6125057699778824273932) (lf 778323) (lf 778323))) (node (node (lf 14026940557) (lf 3424565) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 918844288233209928) (lf 11745452199) (lf 11745452199)) (node (lf 48933166964745) (lf 7895990182247599030312) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 134150485868566) (lf 1892581) (lf 1892581))) (node (node (lf 118209782145171) (lf 3309923) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 7527055287578597376016) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 134154378182736) (lf 1049465172316979368) (lf 1049465172316979368))))) (node (node (node (node (lf 1204359) (lf 15906726061) (lf 7231871364596804927524) (lf 1204359)) (node (lf 48932092846101) (lf 3449251) (lf 48932092846101) (lf 48932092846101)) (node (lf 30239992635415) (lf 8265042144118633463824) (lf 30239992635415) (lf 30239992635415)) (node (lf 999913480043151502) (lf 7527172407557188288576) (lf 999913480043151502) (lf 999913480043151502))) (node (node (lf 79791760605869319544422404) (lf 1112522164304265398) (lf 8560262136579375169606) (lf 79791760605869319544422404)) (node (lf 29140078338053) (lf 756694358065217564) (lf 29140078338053) (lf 29140078338053)) (node (lf 516147) (lf 8265060162915189489688) (lf 516147) (lf 516147)) (node (lf 119311441649815) (lf 7969732104954111623176) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7527046280383705464964) (lf 3162391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716168319113) (lf 900827139401121836) (lf 101716168319113) (lf 101716168319113)) (node (lf 680003) (lf 6420241643651337650206) (lf 680003) (lf 680003)) (node (lf 761885) (lf 82472901722126) (lf 761885) (lf 761885))) (node (node (lf 29139004465157) (lf 3178821) (lf 29139004465157) (lf 29139004465157)) (node (lf 1433745) (lf 7379382255796850196496) (lf 1433745) (lf 1433745)) (node (lf 114912455614601) (lf 7084333445201925619756) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 130852890460196) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 4630618117) (lf 1958119) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 119309428007049) (lf 878285499884830736) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642742935) (lf 6420178589958019465240) (lf 105015642742935) (lf 105015642742935)) (node (lf 1712333) (lf 828739301008433164) (lf 1712333) (lf 1712333))) (node (node (lf 110512261243017) (lf 17248985325) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 963859940924637212) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 7379454319987958022172) (lf 4362575917) (lf 4362575917)) (node (lf 5973401625) (lf 7969885227341442498568) (lf 5973401625) (lf 5973401625))) (node (node (lf 87420906365063) (lf 3473695) (lf 87420906365063) (lf 87420906365063)) (node (lf 24741897609229) (lf 918841538044854318) (lf 24741897609229) (lf 24741897609229)) (node (lf 918844288368394372) (lf 7379508364282998194206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843423) (lf 7231862345302922264590) (lf 1843423) (lf 1843423))) (node (node (lf 810733704834072708) (lf 3178833) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405331) (lf 6346391609265000529936) (lf 3691405331) (lf 3691405331)) (node (lf 8560226109437932765320) (lf 7896071249239915102252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 108863999754296) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 1105927) (lf 2105581) (lf 7969822193439333613606) (lf 1105927)) (node (lf 10478164998020038606868) (lf 864780748316999696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772715033) (lf 6715389545532692463640) (lf 31339772715033) (lf 31339772715033)) (node (lf 712787) (lf 15570526312) (lf 712787) (lf 712787))) (node (node (lf 1155085) (lf 2105537) (lf 1155085) (lf 1155085)) (node (lf 8486322024707362447522) (lf 878307491057238046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592303) (lf 7527055294175667142684) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509721) (lf 91268860657676) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 44531361898505) (lf 3457325) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684992653) (lf 1008906383028650038) (lf 12684992653) (lf 12684992653)) (node (lf 15503909063) (lf 8265060166213724373022) (lf 15503909063) (lf 15503909063)) (node (lf 141302345474265) (lf 7231862348601457147924) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 84023517546408279781031942) (lf 3539291) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 64325255864341) (lf 6420241635954756255760) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 17181474884) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11208351879) (lf 16443547829) (lf 9076770962947600744504) (lf 11208351879)) (node (lf 855771350710796430) (lf 756694357796782104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719529) (lf 7527082313574408159256) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761367) (lf 78074452492296) (lf 1761367) (lf 1761367))) (node (node (lf 86321394720907) (lf 3178761) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940896786378440740) (lf 878301994170105896) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 12765570287955020955674) (lf 7969732107153134878732) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 11745419407) (lf 1008916280780783688) (lf 11745419407) (lf 11745419407)) (node (lf 44535120437257) (lf 8264952085320225423400) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 6789140491931134230550) (lf 1876131) (lf 1876131))) (node (node (lf 118209782145159) (lf 3309929) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702591025301) (lf 7084360451406527102992) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 129756868477016) (lf 7449960523) (lf 7449960523))))) (node (node (node (node (lf 1335435) (lf 1941709) (lf 1153012775078117412) (lf 1335435)) (node (lf 10330573028832560988180) (lf 3416479) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407855654) (lf 5829873772398985314328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071978770662473870) (lf 8265060184905422045248) (lf 1071978770662473870) (lf 1071978770662473870))) (node (node (lf 110510650499207) (lf 7986913369) (lf 9076770976141740277840) (lf 110510650499207)) (node (lf 88255274414891845003001860) (lf 783715955829489692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11584834534455200006170) (lf 6641539521041959993372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804653068487) (lf 7969741112153366380552) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1171471) (lf 3424537) (lf 1171471) (lf 1171471)) (node (lf 15637749897) (lf 1008900880973791267) (lf 15637749897) (lf 15637749897)) (node (lf 1728707) (lf 7527046288075924013086) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 101164599672846) (lf 15101304989) (lf 15101304989))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953428113) (lf 5829873768000938803216) (lf 12953428113) (lf 12953428113)) (node (lf 119311039013061) (lf 6715425585324827770924) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 78582687194285503361908741) (lf 16040960233) (lf 9002902910864219226148) (lf 78582687194285503361908741)) (node (lf 972878684850667656) (lf 878288798419763216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 7379409281792660979736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027399313) (lf 10403102742) (lf 14027399313) (lf 14027399313))) (node (node (lf 7379454317793297612932) (lf 16443613373) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 88858040197222780681601030) (lf 1008895937198424092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094009373) (lf 6420241642551826022428) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 8560226073697495678984) (lf 5973401625) (lf 5973401625))) (node (node (lf 11745239183) (lf 3195173) (lf 11745239183) (lf 11745239183)) (node (lf 11068316684945203691532) (lf 819754099167117364) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1630279) (lf 7084369466302363254814) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 9002749776382260445198) (lf 1826975) (lf 1826975))) (node (node (lf 30238247673875) (lf 3375445) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 7084261372214724771856) (lf 12148170899) (lf 12148170899)) (node (lf 1663051) (lf 7896125292435443646508) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 129754720993336) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 4764803079) (lf 1908945) (lf 8560262118987189125158) (lf 4764803079)) (node (lf 121506572181645) (lf 918823943845543952) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953542169) (lf 7895981166252251250712) (lf 35737953542169) (lf 35737953542169)) (node (lf 1089988771729391762) (lf 16510050422) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 1384489) (lf 918823944785068062) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 7084360458003596869660) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905540248) (lf 114358605185036) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1225023080250851340) (lf 3440943) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1433647) (lf 900827140743299136) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 6715389554328785485864) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 9076770943156391444500) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 87421443301511) (lf 3440993) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 7379472327789397770256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827885064449117683724) (lf 8265006131814288850990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274537) (lf 130855172161606) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 13356032135) (lf 974951) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 8191210140077751713934) (lf 878307490654584856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288703129) (lf 7379517368183718068248) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254295) (lf 91268592222216) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 112711552835723) (lf 3326217) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168335525) (lf 918826693899681832) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028284) (lf 7896125283639350624284) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810587) (lf 1153011673955860492) (lf 1810587) (lf 1810587))) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 96218744414351) (lf 1008918473160097859) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333810761) (lf 7379562412976084877352) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892515) (lf 8560027923010472411158) (lf 1892515) (lf 1892515))) (node (node (lf 7896026202252887867526) (lf 3244397) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 8264952072126085890064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 129757942218856) (lf 1941613) (lf 1941613)))))))
set_option maxRecDepth 524288 in
private def p43991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16448ac46ab8d561c0435651c790d21eac3c546818a2201a42b18681237646f40ea51c58dce152c37051c38f56456a8e0c51921a146fe289854703a646f620389a4a3771f043408546a37327dc04b88fd93b223f28dbc22d00de02fa221c7d500e6156a220c441094e110a8dac04102ca22628d9c79f0fdd45161419144920f283c483516d850a0b9c161916d012d25263c4877b06ee01dc16c491b850a05dc1048411058a07544a48407940e246a201c4070946100a8d8c73b0a961a92889c07f222546be0f1873d0d5146b632091ab8e6e1d8a100c0410172005408b41fd8402005c0fe51a9a35246ac7c982ed1f7946ae17882f31f1146a67438e8105de39f28d3c28b00960ab28d2c4d90e5a44f28d1c46f08d631ca8d0c5c30c2d467e00e80fd21b1467638e864f233723543b14957941a255a8ccc61d0c2a034c0a75197864a0db28cac7af0569464e0658112a323050c01342dd89e213cc16e518f89de10ea8c6c789004d462e0be81faa31303a468049f9930e27e28c3c8df13e10a761418035067a0a728c2c17d0369460e065814ea3031cec38548998196045a44ac8950ef62262876c24b21da1c2a3b3c6f90dfa185213dc73f04f51d963b386f90ec92616516849f132a26128bfc421144e25e650b8978a2fb14643b9853ca2f714643d5853c84fb13cc13e42678492099a8bcc0cb022945de1478329004d457e02f915e8827104c162499f91ee237e46f899f0a8945d600c878aa2e71f142a2c5130a8914d628c8534a2e3144c0358546a2df0ef4258516d928a23da8b5c7370c2d45a618587d300e20b628b3c06d2285459604a893f927e287447c5163928a27c24dec9d9137945868a789b6a2bf144c2a2809522bb267c50d88f69443288451189be9387285c4e1515b8a32169c8acc0470a75455e004893d143623728aac4d709f5454e4ee8746a2a312e427e4a15916223b64768a148a57144429545418a2615028a7ca1b133d4536141829ca29714443c885750a5545262e185f8a28f1cdc3af486b90d61c2a8a2c3d30f2600e414f5143864e03440a7514182fa06c208ec1e30e7a09fa08cc119001a047289fc62702bd434e27890d2a27b44dc3a3513b848a137c0e282709197220446551398e9244de27f913193c627944c845e5849609ea2efc5df0dda1792897c70f0d821d0a892c687221a24d218bc721118d06e646288c710d21e943c541b38366003c0dc40c3851601143d683f5062e0aca060c0c30016030284fc0510a6d238e47c88e18012238c470491f8e9216564688439a16e276a186ca17123d0c261468433061a0b6a042c05b00ba017c02c8057010a3c8c7b48fa306ee0a348998fdd06121f5c7f188a31f6e0c1421982d4861344cc7ee828d213e0b747db843911463f8a043c793053902160ac805b00b202147b5860b1e2d02160ac805d00b2015c0428f251f4a0ddc3ec9133222e427c7f484391f72228c7f84085810a020c043805d00b2015c89787d90b2a427c184860b2266449479443098fb2427c2ca83770612449679388ad1e3d427e14691368b2b146c8924309851a1f641bb8f290b2a0c24898909ea26f0c1421982daa26344c416d51358d2a156a899c28d0f9a0c2416c437f81a20dfc0a750a1878a12c284fc51b0b2a1f2c2ad5073877a10f2838c051036941be84f906f20e22284839509fa13e426c45290a0a13f22b4451909ea26307a4626512f8c163c72896c8a11e51280e1f483f90961245650e89148c0f286c50146038c06181c34e870aa2571ebc0298538a253287449f512790d2225a892c6970b26156a891c17f0961035612780d4a2330dd41b784b091eb24ec3a488f513cd24c688c8930a2430dfc258511f851a0b7288ec18303f1446e0be81f8a233288c4ed427d8e7e092c0a6827c933b09244ce5117851a1f6416e40078492001a4ffca0f13fd25ce47a8972a22b28744cc51138fb20b6a888c9ff141e266a4e5ca231395443e49389dc92a7287c4a949cf93ca273a886c8ed139944161249104933b1c8c003c4c304cd0016003800500021e6c295829f133a27644a1510b8e4217fa088c723022144264b78a17125144163929104a20f266450e89f2a20b1344133510389b613946ec51019442288c4b550ff8ede224a87ec46521f70a547c450f9888a12ac1c350f7821a099a87ac28f052212c2879c4cf10522322878c2e51f35435e26a90d691e323c4487815ea1df262c493ca1f124d43b60c2827aa1d70f7c874c98b12db287c4b650e78a3a147c38550e58d6a195c33750e38cae1a1a870c3bd21bf0c9c26384b0a1bb132486dc1a904c943661338263099206d286bc3b10841435623d823ea1a7092c0f0827aa1a31eac29d50cf927a251650d8944a19b42cc28050cb945a432627d899391ea264a4f4c8df13d21db2863ca2912c328344b0495b9446256a862c17d004d430e125827ca1830a9419050bf848a136427f8273217b262485dca23126142e6515893993ca24e285bca23144142d63b689f1143627a2859ca2114462622088c2490222133413350b189ae42be25c824309fe03944c8825911e723cc49650ad8486039412c890b82be140e4938a1f1215099612482648a03140c2488500a157090c38984b904ad1d36122872d09b209c23a5c74d0dd21d2a854c45309aa1402853c5c90c29) (q (ReplayFast.packedGroup 6 0x157c81a51bb8ae6159c819517da0360ba4511cf3b208a406c82680631446026a8b6c1fb03fe4566278873f2185288e3dc80631296269c511903b0ad2151287bc57f0ace40f286cc7d90ab5435e3e5855aa15b451c39b91f294474874451904c830b439c0c24a1f80f649aa50ec3052469286e03491be942f01748b64a0f84924362506c4bf2159281e3de91d893df01ac90149ed801e45f24f2c07724c9278e020926293b301b492c49d7846a47324eac16722b1274e28c91c693a301ac8fa49c78a2646ea043c283010d232e39788ca84af090c12b426d848a09b2139c24504e526ee39190f685430a0c150429f85060a7a12cc24304b1096e121825a84a7090c1294255848609524cac44921ad09c6122827084df091413742c7850a0b1a15fc285057d151e289854685870a1416142c1850a0b022a4c5130a9124ee4ca893a925f26544974923932a248a488c995122105ee4f2817a936b27944f1498793ca271a490c9e5124123ae4c388ea91ff261c47f496993b225a2474c9d911d1269e4ec89a6807f283401f49b1941a26d24d5ca0d1355253e506894e921f2834487496f942e25ba4beca1f12f9244e50f8912935f287c4d8497f944625fa4baca2312e9239e50388e68b83283c2e049ad941e26ea477ca1d11dd240650e890091bb286c46e476d93de1db24c1c9ed0ed91bde4eb86f69303275437b497f93a21bda4bec9d30ded17064d685c092d326bc2e0449f9306127a4b3c97f093d25964c0849e922725f424f43bb92d20eea477c9650775239e4b383ba82f7244c0bd403f91de00fa004c8e700112396472800891bb237400448e991d20022475c8eb001147be03291eea39f08d48e751dd80d64772221c51b08850b7614682dca32b0a2c8ca429d8f2e0a728b9c06b22e50476125811ca28b0bbc8a2509f8a32427a1bfc07706fd061e126818686670a3c19942d9851a0b6216bc28d05ad0986124826084c709241314269849209a215ac28b05690ace14582b2855f0a2c15742b185160ac216ac28d05a914de28c85368a7b146429e455b8a36156a1e3c291078d197e28f865e855b0a2c1564279849609e213fc24b04fd09de12582768a73146429c521d8faa4872184c07b061147b614791eca3f301dc8fc511780fe445a895c519225543ce39090f2a4db01940358f32a4d70a3416a81f5029d49a6013877d05b1499e0ec8026a4cb0c1c0b480bca4c70c6c930c16d0171497e038828d060e0ddc16c525d8dfa186a92dc7ab0d59496618d81690171495e0b4814ea4ab05a48e95253808e16ca928c6f923e71bf430b51698f4e47ca496c7390dc90e0e27790e0870324b424f89e513050b6e1858071051a45a43e9838107060b6a927c3c903694936038830b086925364c3894ca4030ba4900524b818e04ba924c17d2282009c08387230b8e17f216dc2db084f109c2585247829e0eb48c180d1248b215c1ae52438b8617f2920c7cf1121458e8b187e4a47f011c2d391b6923f1cac48f51c9a3921f9291ec8e113411a0620a8680a477245c4f852398e0e1aba91bc73f0b86185291ac28d05b60b642139118a33f1c8c8cf4435851a10d2919c66b246327744e0ca1f1381488e1829222a44b43bc27c51138a2648920c2c86b0e16061432f48bb851a01fc3ec830522260b6421388bb22310b1614282c4a4030a143dc9200a3db1fec8f6522f899612c2916c305086612328ecc28523de0d9c8ec499f8f6e267a915c153012948a63db8544a4470a349115227805a085404b52258cfa151a4e6c6830dee273450b89d4a44710cc889522190d21eac8f244358fae10d24fcc8ff13f21f9290ac1770416075234fc23124291a6e34f869aa43f1844385521d8a3601f4351855a9237019c48d521b89d210fa4feca1d13f9187642486198c321c0c30e521984d607ea481ca1b1205485e1199215808602fa505c94d130e282a8edc7a123b514ee28c804d0a7525ee511897b093d10ae1428409085611c4163921386be0eb2908c8691121478e8f191eea41f150c04952038cfa480a3b4c7690a89150e47f89871352144c2a152038a26480a906c4cb07f9480e17387c5240610448ee520b8466010c05d51d780d6475c8ee5209851a444a903c225017d475e8eb894ca40b146429d5203a396151a8f3c54523c704c448389a28d4b1c1c38186a49333266450e806b23c50c3e3e6830f0b52479a48bca1b122d480620882c4a3e7146402691f2a3ff0f9c1b884b0a3fb170c30d409b850a026a215c42b08620d5a13dc27b230547ee0bb81d4a3f30ddc89951f7885212c28fac513083a46ec8ee91cba396269a8f9c5f50a7147c62f985e90e151a6e34d870aa26b146c3e48599226947be3de8544a3db0dc41a680d1066547ae43684b093d728744f5876ca3d30a3416d51e78f421fba8f2c3f710f1478e4d0917288270a1402e809b8f86104a04cc0990002026a21ac43505b5476e28c91da8d431a8438551e1924e24ca8efc32f0961476e02891daa3bb0a143e282c486131f3418451db8b4a14ea8ecc9a723960b0a8ebc987135245ca8eac3792265474e11b831b01814346005801b21a10d5e1ab834b0961474688a89a0a39f002c00b91cd87ee06d28e5c9d91295237e46f89968d270d642fa81168d1b1a4c346870aa393453c4f8515986ae09748c946ad8a36) (ReplayFast.packedGroup 6 0x26c204902922e6453c4f8927d112a40e2814c89520813d564a58945134e27c48b98f37a4fa40ca56cc123120a04c405280b7016a02bc16f855d15b2378e81e901d23ae10240ff81fd003a1cfc8d0839d022d2b6618d80a5016e02d405782df0aba378c81190150f6e45cc8eb914f081227c40ff801d0d262b648144de38b4e28d42d380a5016e02d405782df0aba40dc456903b22e6475c8a7840913e207fc00e8693208e2b663c687e48247241418d8131014a02dc05a80af0aba166c2c8812324b2409481086651ea9048e16f8f8f1f26048c51ac8ad2035048e14280630f7222b481a85110f2228c420481ff003a05d40be8f59007628d429589971336251446e89ad0c5a048c1614a358b9e175408b8359208d28c63dc82c5128a3cea482c31b0262029405b82df0aba3e3c4828ad91bc63cdc9208a31203246dc80b4a31850a28d451885112065490677a8eef1de6471e3db8f53a2e63cfe8a78f3b93e249f2518c0c700c640dc51a9033006e28c279bc55d05be02dc56c85a7115a2dc26f1d023202a28d47784b71a076406c51a8ef695b340f480e8ef9146b018c063815522e6475c4d18409120e07f4135812e920b0c6c09880a5016e02d47c7859b0b222412518c92d132e251446e82c502ea10240ff4905920a49647a28f89042e3e42482d27522da28c451a817502fa3e2c4828f531d9e3d6c03180c7006e4a02482cf8b146228d401d926b20363bdc822806312092a063f2927d0f1e22b479b8f3f23863cea098c13100e22a0486c91c695030c1c098492d806e49ba3e3c869248104c69428130838307242a341319e363e1c3e38131038203040a8816d1f1a378c7c79173134626b476a86190c5a17644228f94838304c46f1892d06360b7c7b08f8d1f0e49cc7c441319bc61f1c4968f8f00e61f4493280c1017e054401480470082010c8568f6100c204c45408d5115b6070456c80c71da92a060308f931f0e06f40e38ed51f160a145b88905818e4a02098c06115023e1c76a8f97252a031c1b389050261499618d844324c9480e9468130a1ef20ec30c4de38f8e1b8c6f150378f721f1481e4de39f1e480c03990d724ed1f1e6f190f7206e1f1c496861d00824a3c0b6929380e20c1c05e528f846e4a3a948c4c304c949e627682769bc73c6c87b90370f8e24b40b68619215a4a4c93c8129252220ec6f1528b915a3cea941c4f104ed49e69488d50a4e710448eb50f780e6110c86b90f7046e49969328f88a3670efc0c350f780e6435c2219278a06f3e3c81b929b253a3e3a81bd0f7206e1f1c020853723421cdc36e50f7a06e1f1c0208f8f250643da81bc7c7008249ca7c0c72304c51f1e76a8f8f125a4a2c81b8237253e49d47c08f8b252e175c7c782331f1649d430c92510f8e452460980b123663d143348f98a52f3b547c7928b206e49d44968237253e3e047c585d7252d4a06940926ea52f3e3c93a861924a2452460980b1013a3e247c98d87237e0ba47c34f8180e6110c86b90d908823e047c48f93252e3e1a56cc12f15b24a3294fd29b253b3e342af8f8aa53701cc86b8f8b0aea3e4a946c90711c940de942903691bf00dc93787b711bd46ee1838071237d46de3db8065006e237c9375037a37608c47c79275236e4a2c81b892d0c324a4c7c480b1013a46fc9468f86a3774a2c8dd5299935a266a8dbd28b088646da94bc41105d235ec0588c029f033dfc7bb88a31f0146de8dd8231236d46ee7c8926b1e8940de8dd807321ae40dc81a857520894a16942861ca52b018c1428f451daa3d840bb8033018e2382949cc1525233e347c8867d1ec14a2e93d928aa51f3e1c7c4928da51a10447b0528da51a0ba47c9528da3ae3e32945c04724a2481429b87a724854a267c988ad1f114a1e812904505d2406a93dc04724e701cc93d5053a0a649ca942c07321ad4a0e3d09204a4c7171c06a517d880e002287cc4ef21f142b639f82789447175c29547698ed214aa496d263125a01bc8be90d7144601048568f8e925b01bc8be90d71446011c0078f8f237608b40fd81ff09e224b4861528191ba265a8bed17d24c701bc511800f22d945f69318f8f1446003c023804122fa42b611680a7215a49d678d81551da942b660a90ad182e1acc7c852639446003c037916d243a08ac11691b7a4c649d28bec06f206e46dc90e90d922da08ac116902522fa411293fd10724f946de8db903d0aea40ca81bc57f0ae640da648c6b90da2324293ec7910fc91f463e8855aa4f7156c3b79204a2c345843174a23944601bc93d80bf04563e2293dc31b1f1149e67c98f9111423e6a93bcf930afe3e4293ad02524e740bc4509026a397472c8ee526f8bae452a8dbc5690abe40da511c06f144646dc93190d70c32211c7ce526b8cca3e2a511c31f144547368e691729447288c0379263045a02ec935926ea4e31e9c29c526f80de0c1c0b68f1b22da3e347c38ed500ca05d40be8513050a45cc0638f45134200cc470526ba43a49967c988a31f35414e45288ad20a5498e7c888ad1f2549660be916c9447288c11686e2a46b1c0438386169447288c7c752039f22159c7c64a2385be0c7c18390f7243a288c2bf8f92a3eb03dc01351f382fa462c0ff84f123b31ce486150f7a1ee40ec2b49044a39b26a44a682c2a38f18648dfc3790fa60b628ddd1bb2076))) (q (ReplayFast.packedGroup 6 0x3d5a823c60f243d0c6618c87a320870fcc159503f87aa40fa820c79b0a5540fe3cc829e94471e6c511503d8f7a00ac0ac915ea07717143fe5039877a10fa81bc17d0bc940d605a88f68f9701fc50e45998f9616643f7503380f63d5a815d029143a1dbc15982b107ca0d2488c84b1085a0b52814c35107da0ab2812c7d905b1408e1a484b0a04301648f79019a2ba024a80bc071017d3e2e29591070fc9019e0338411058926064e189809eff1eb41594f7d9df627ca7bdc3bd09de10fa7bcc6f90d513dde0ee81869eeb01bc11580be9eb71e8c1584f598f421ab2350c69d0d413d5e3e687a31eab47a416c82b307060ac27a9c7af05613cfe8dd86189e7b0d4c1584f3b80de08ac05c4f398a2648f43fd4f37808a0ab277fd129089e0a7a77ec071060e02e277dd129053d3be6039859d01793bde39f85e49deb011c2d480bc9de706a4767c4c90e460992734c5ef0a6d378e01e87930fca27cc88a91290a5645342e7833523692e2e01e924f053d2dc63dc82eb058528d647c88f72252251414f914d05860b1425d83cf064a13744898a3192ee1082300c05d05d6489a2fdc5fb0dfa1802505c7d9027e0b624dcd1490b8626de37c8614870b0e143e9911e920b49fc49648df89e210fa3fdc0692225000e0018f1a8f8f12c41a7c34f0f831fec450450b806e175c285476992ae2592316c74712fa2772285c62d137226dc88a914f0ed110ae3eb82d882630cbc3c541238e021c1c30d4003800604c47c781230a1610ac42e8f9c885701942ae924d1f361f042a289a1222a0c2c0388f9308563e442d382371f1624b45408ed48a17048c29f800302623e2428585b11f2222ac4528de28a173e247c988a311523e6c5058f9885b747448f74123800604c43e3890511be14843ee81231cd216cc518823706164934820889d207e410c30c82db07e30fc4285848e9463408c45188a9208240fc505c7d72421228606683328f8f1f1c4508f8c91d7076c01348df91be40f42d8903a91bf166c2ce90448247048c098442b88563e4a450c1310b3a3e4a3e3c0030fba10ae94488a1249a3e6a091c59b1f21000e78d81310006167430e409b94160b1a001c09b0262048c00187c711be3e1c7c88f930262169c2ae8f8f22e626a44a689a10f8a019428988eb02a2055493a8f8b1ec228c40208a812402005c7c489d7085523ae09885a70aba3e3c8b989a1222a3e2c49688eb02da3b52475c1310aba3e3c8b989a1222a01944d4894d0b4e3e2c49687c50a2623ac7c48a35008602e48e7842b9c823b547cc889d1f363e74286842a946b3e3c518d115252a3d1401d914b0b9e175479c49038baa452a475c2e923ae116c5c548df9f0e01942ae9173135225347c88237146a3e4a3e3c1310f8e166c7c647c782463e42001c123013604c42ae8f8f00de1f1c5409275146201944758003203a237c7774003826214fc29085b300ca3e3c289806f150249d42ae82850f8a45cc4d089a313524454483894d1df23cdc481812f0006452c2ea8efb0dc247cc76786691dfe22dc77e48eb91d6406c2d3901691d7019429f851300de2a042ae82850f8a45cc4d089a31352241c4a68ef911d6169c7798f37249523ae5b888eb250d28c651890190b36406a518c9050f8e01bc14280631462166c77a903c9463018c142904512063bda482c9050b3628c2482d03b0b2240d23e3c55d045a08ac822901b250e409445487b900c6228c825904d0f8e4124503836720760b0c2c889451e7640d2091cf3d120a04c435885210b663e4c45388a11f36048c7cc4f3d8a7e3e4c45088a71bc7378c30c49059f1604c42c8903d1142229c48290409e733e541ac820088571234215848e9e6f4454031828504d607ec0fe918b02ea1024163812b11c23cdc779803b1d9d3cde49680331ead3bd64818ef491d701bc11589e31dee031c097826b03f6462c0ba88eb1eb13be60378a811df2031c097826b03f6462c0ba8f5b11d700cc4754f33924e42aa6f1cf9b0f8e3e62214c42903fd2b66033920092071444063892d006e240c4cb4a8180824982481c90311ba04bc0ba9218946b3e249008f6081370c7c04d4a318b4e40ca482d03f0f8e1862091c7d52421029636886b91735026e09882df0aba0c6c04d80a5203a409c939903d0b36411482988ab0faa484482840a581360c6c16f81310aba048c7998f350822475c0528f388247026c18d81310246405448287b72032166c51a49058636405448290170f22018416f855d115a406c2cd901913a347242a249058b4e28d2091c31b05be157409189051462408c4e891d7205e102444a4a318b36409482988a70faa484481649058f72018416f855d240210444a58945134e27c48b988ad120a166c79b4905946240d2091c06106360b7c2ae85910b4e048c811902513a2281c8eb902f205610243e788a7224e40b2091c0612402252c4d39173115a40ea04dc31b02620b7c2ae809b1e663cf479a87b9014a3ce49369187150102d68a79172814b166c945409b86360b7c098855d01363dfc7ba8f770f7202d47bd9173229e27c4052927d1ef102962d380a4816b3dfc18d8f770b3602964568f7c81370c6c09880a5016e02d405782df0aba24140918ad91bc60b7c04d9019202e01943db8f3f0a89026e16f90370136408c7a990208137018c16f8f55058a) (q (ReplayFast.packedGroup 6 0x4fb61bb8077237e4fb29ecc2e3012932e665c93d8a7eb1efc2ba82e51209358e21982d49973358c0728cb8a7e71ccc1395257849e092c0369256a7e34a6429553ef8f1a0bac3f253ed8e121c148128614a7d7215c73153e9a17a13f2812c07f20494f9e2c1879305e2452a9f2c957131d4f8e39992d7217244ea81ec56b20794f8620e8d9493df15bc4f753df841e19f493f53dd8a3618529edcc13175a03c45ef53d997422f440788bc8a56f1ccc95b53d78b3e14d29b9c04f26e54f463d393d0a7ab03c45eb53d38b3e4f428f3c06523cd151e02f8546a0330fec0db45398f4e14e24e3d019138d4f462f68534a31b09341278787231914e62f68538a79b017c17693cca79f0b9c9e6c219012d4f2e9e5829c998f2f7c66380e71b754f2e4a188fd24d94f263969386a3f719dc204805b040e47ea3e6c7cd05b14f1e34a843ea78b146c30f53c389b213f29e0c7b722bd3d563ec807f1ea94efe1fa82ae903703c412c48119022206c3c550f78c7a152c0a690f6a77b25e44c653bb8e264ac29dcd10500924d729dbc1ed03e6009a9b9c3fb26e54ed628c851d0bed4ece40c880f0f154ec643a88770f154ebe39592eb08721d1a85ac08b02c52006401880121694eb6278873d03ea17929d5c77b0ede21e29d4d1050e4a134413280490a7a45ec40c88c8a74f13c40f08276a74b1cf40f18278a7471cf40f185e4a74313c40f88276a73f207c2ff539d8b864e342fb539b8e264e049ccd10f0e8d4e5e3899381272b443c3a453938e96057c488c91113cd4e460478162a71f09a482585faa71b1eac82592052717043413453898e0e1c0c354538784e60d1e498874686870d1c24a8342a70b42dc85d84e7267e09cc415811f0c3d48e639d92390c3d4e0e31b91fca70312fc0728258a12b422c75f856521294dfe09c85590c314df61658440a16b42d43f2537ba0a2185a9bcc4d111894dde32b86b70cdd4c36392930ca6bb1c949ae5375896e4c3a9b9c7ad05694dc639290dc8ba31bd42e8866ca6df06840c3533589924cd29b6c81f0bed288639884e70cae1c544398a20a6d721ac32f536990f610f29b3c1e7047d4aae46792ab26cb1184963536391024c029b0c71f21b94d7e0839104a6bb1344132535b8e3a4bf29acc4fb26af42cc4675355820e098a9a9c71d23594cc638e9330a60f4ce4983833ea6a31f5c16b534f8cba061a9a6c55923414d2e26288d9250d4d2626288c6a68f130423f850ea68b01dc16a53438e3a190a9a0c32505720daa99fc4e7267b1ccc468533b92de0f7299cc4bb052a11941f153378b96035299ac1a904c14cce3d482b0a6632364463498591060ec44c288cea65f10cc03d911aa65b1c7446c8642a6571304287532991624aac467532789760ec4225829507b64c1c1a353258f520aba991c96126430ae41b4531f8e3e46b298ec49d07b94c6e358824092b32564479825aa6331c3c3618742a62f1eb43d488c8a62b041c4ce53138d9622c2988c6c30cdd4c3e1928344a61b1344463530b8b8617da984c34507be4c1e4b78954a60b0624336530383764c0632b86b50d0d4bfe39a8762a5fb23548d652fb905623424b9c97314314b962e592e4a5f30b3c8c7481d91d21db2409c81d10261e2a965c72f25954bde44092f589b6233a979c45d22a94bc637386a8a5df273c34352eda16e4bae39592a4a5d3195c510c6b5110219bc51088cea59b133c96652e788ba13ea972c13501a94b8e1de8400a5c31c0c2fe52df8f4e481296ec97313914b6e43d81bb08814b66165843aa5af1ccc95252cd8e3a4b3296ac7d305ad1d7e320875ea5a742dc46852d1925e2722967c99314314b3646a92bea597220446752c9a20a1c941ac88c6820b041488252c790e622c2962c5570f154b0e15c841ea3570ec444182b9083e25e451392a49c1b220c70646438c8646aa960c7350dae1d8295ec71f25794afe41088c6a57b236c8d652bb8e72434a695c4e509ce34aa95cc6b90e954ade27388cf217209ca95ac86b10f14ace85b88cea563064412b52af81ae096a956c8b1255723b451352a98e3e4a42953c88b119d4a962708883119d4a8e1d8897aa54312ec38a80f1253f066c12d529d8f9a0b5a4e7c9cf14554a6e3d682aea52f249c48e5295809e0ab2947c1bb10f610fa3d1c7a3055d4a3615782ad0ede002c16c528b8e3e099a943c4e908f2143a89fc0e9025209cc89f9285921e24da940c4ef084e0e1a93fc05d0ade1f1404b915d0a8d49de112918aa4e701240db824904be1c2a862c075218949be43c922f877a48ba339c9bf0ce50e1603b838496e31e4c01788f911ee44a44a28087053e2dc425d832512c949b604b8085013125963dc805d16e20b141d884dd06da25844b24a03801a034450182b2a4d705448af526587920a7a930c97b12a20d1292cc04b0561493e49f829e8633013c18c4b8b8f362e2a926c73d2185492e43683c69eab1ebc0298f54a4830b641c191e8a47b002c158522b809e1eb41fd82b2a43f1ebc029853ca433262c27e5201866612c28f9c031012d474638581810cbd1e063c0877110f1473e0158059245546de34b858d21b1461e18883f50565452e01587b302b2449e4fc8094a2271ebc0299204a0a7179c2f590518d1e1a243854e69809a39a24e8c7b313a1412e02891c0a093163c9024f578606) (ReplayFast.packedGroup 6 0x546611785e4aa2f1ba44675515865a12c2a89c54b0c3154460f385530d55177e31285230bbd543ea2990b9a17209c2a86d453251e09c2a83c73f1076541aa85c33f0526100aa84c46b0a01541e0a69382aa0b0a44a56550388a22d5aa80c1e3288d4b8637c92e0a9ff13c4a1581e1056e0da408f8276a957091485d895b295625eaa7ec73b270552263999488a9f7256c6668d01064a4e0c415841988320daa864d4492191499e0ef9266a9f301b405e54f7995604a466d434d87920d3479648f191e224da8c8c1492321539e4ba895b05721144a73441f893a0d8c20f54f589c609ca0a0c147028153ce15381ab08054e2e0d6938aa9e3377c7048d85268a53be22b94eaa9db3c7c9a28f9ea9d70ae47cf54e992ae24aaa6ac46b29a9539e961849d06d15396677941f1c25538e66d941f1bd1538622a8ceea9bf535c7e354dda306002c44c54db80f60b62a5cc24f0e12185430d854f029d0d3671c8335098e0d5c2588ec9069a0d2479583fd29723c6c3f98797006a0a844a089ff1012173c2ed94151e4153660d281ad004d535e23684551909535622a8d7ca9a743bc27f54d183c2511aa67d0bd09fd533626c846d27d250eaa65cc61299311b476c54c7a17a09caa62c46b08da3142a61c4d709b234c2a60c46d18dd52fe0e4821ea97b11546a254bb9932074462254b9895612941ff41418282009aa5bc1a3004d4f1628e93c4a96b321470a81c71a8921be1e0886ea9670ffc200804f056152c65908b250f1524864908990a95f17243fe54ad877e009aa55c369082e09b2a54c4b1294a1c2aa53c7070c2952962e285c70665528e37f870927ee17f2a50cfe91f1e0b947d2549f9e3a3c6c1728f28826343d409884b0a93b136426a8d44a937359c6be8d8f197a1354a2c549980963d6aa46c4d72919525e133826500922262a4ad0ef0a01524e7d48fb1113a3ebaa48c2b91e39523e78d8f2905e20b9473b94771e39523626a8dd6a9170f042585489825209caa43c3c108095216a308404a90727fc4a05481896243d4195878aa7bb14749ee547f9b1e507c65e547d898e0f94811547b803a07faa3cc11f037609daa3bc07105a951d60688332a8e70f94258547181ae490aa37c46d1f8d433e14f90cf058951b64c58927283d51ae3199242a8d3264c27f546789e212c279ec04b1e7951960e8873104e1518e4c9943ea8c312ac1ae542d906620dc3c548df877a237aa07c4c904c94fbe39d861a907303a485a4835906a20e43c5538f8e464e3a501c24f140544fe271913ea297160c8a5450b8abe142a815c2ff20554f3e2b4940e8ddb1ee49f745d18dda17429e6c05d279d4f2e2b793cca62300d49e551e38e1e4c423e5c7d90f9540ce03291e293a315a44e84303860640ca482c5751209467e006919ea71b1eac9c654058e5250b29fec79928094e7e02f93fca5931c849cf52b1899e4b22936c4bd25613246015926c8c0316143004a0b80fe282a511c035144510a60c184288d27013434942478d9a32420bdc24702f50eee14483ba91cf0a2447348ef851223ba2e0c5150b8125a628a8968903712fc40d54538e66514a953c4e1254d513e39b944e9c5b01dc7165041807a41029dfc7ad277d4cbe113932ea4ef01bc93b5029862240a28dbc07d236d275602489d4a8bf13b48ec49bb849226eaa23c73f288d492e1f5924aa82b1eaca0a4f5380a63d4a998c4c526614de63929378a1b301fc86c519580a64652a2dc4e7217642dca2d545d89da4e8aa2dc73328a609c443d81bb0d514c7698e833e90371c6440d54598e3213f4877881aa8af1c4c25e86d10e8e443c9dd545584ce4ee408b545389ce233aa28c2c9231d4a9e39792a6a6af1cbc26d888126ae50faa27c5c30c6a186aa26c4b709f14e3629a87232719512e38b9380a8931ccc85d90b704e21054467541f8e32507aa23c4f3029a09faa22c72b0e8d510e4ed8746a8831ca43898746a87f11b4280528383ea4a0a892d12504e1106685b88d1119a1bcc20c897aa87b1144280543b8e62071c1385439827a05caa1bc8db0ec550d639f9433827a430aa18c747285f10e4467542d8d66438aa15c1e109e210eaa0ed41d0c3550a602892dea84f1c8c133542590520c5aa11c8f504e5508631b9242a83f039c12c541da30601e430a541b8e221d22a0cc4d5064a13e424f840b06d1505e0228313280110962e1870b0bd6186a211c425092e108a925c17f24952e2e8948b8aa82b014429e541380de05f411281fea8231a5444a540587b20a7a9e9c7a727a538b6a0283a91c59503e03589d0a81b0c442005163a2c60b0aa05c633234150267258e550ac2393a8e6c06b2399281e0358a06a7db00f43cd914ca2eb006c8ba51cd8f8a47329f5d3eb1722064c5d353eb833606545c34e6b927a245c0ea45f58f4e01342fa853c9ccf1e4429545398b1614e21adc04b06b539969f58e589c5b4fb403b8e2c9c5f01dca024e2d82d65012715ce651c5638b41708e2e9ccb399c17682e71cc9399e73582e31ccd501e3d38534a80b093c1258377029d500e11280b886b71ea41ad82b0a8030d5499951878f5a461a49fc93f22894f5e3d593d6a7ff433c8a653fd8aca15129fdc049022545968b2914ca7f31c24382824f0496053c1be8614a7ef1c2412486ff049e0464089804d0bed0266179820d0131)))) (q (q (ReplayFast.packedGroup 6 0x49c0e9891913d6200c9ba40e1a83e4e046e040d9823a1a44223847509021c842e784db2a4e2634476898b124e26244ad90b721764904265881f11921dec438880101b2336c6668cef29120ae419292cb19560da4681873d023e53ea06cc975216e136c38b95212a764e0412b80e101b236745918b1f031a0ae444188af0846233496194e70fc21f7c030882d2aad1a460a8811d0d222acc08c92410996136c27f8989131642dcaa08d01199a03a455e83bd09de53446558e3528a644649b44abd823a1a44559924109b613fc4c595411a02333407481510232538476c4ab3a482132c26d8721103e232443a887709fe26244c590bb216e249c4008ab315862afca68883519564b2c9f98d03023e53f2559c4ef077a136c27f898b124e262485b8ab328a20b240f0843d29ca21eca294ab389960ef427f898b124e54fc1fe881f0e42232443b82b100965582400c80119de220ca29950719552006a9d888328a6541ca7245df9b8236f407385de8d23047492084db02a213fc4c589270d220464a718ab328e20b7caa08ccd09b613fc4c589531a0203a49ba8ac1157a249caba8989216e53844418f091c6e3c0cab788cd10ba18941dc882f10023c12559c4db248213fc4c490bb2912262c493895b077a54946668cab064a53fa348c11d2482136c27f898912b642dc85d84cb0e42207c464887528fe53541de8ab3077a1c844c58927131242ec265953f2a720ff4a4494e503c250ac27882cd060210fc11e88910d161a4412594a8a9cb512c69154d58996207c39088c910e2490426d84ff131a23b44c490b729aa33bca708883259622c446688cf1a061b1c41587270c6e170c30a854b19f9535626d84ff131a23b44c58927131242dc85d953f2a761c5ca9c92a7216252246918dc308aa220c0f188b10d621b1ca9b823ca8ff0474a38c1510759490625c84b719992ace66d8ccd259652241928d03195650aca979282901b4644861411d823a20341c684750902111c19a84cb09b60814a6a85011312262c4c7898d217642dc4ba8927135e253c476952d29ca51fca7192a711060ae4a8e9489258623342118127075e0a240bc83b9105a20bc0e989191566101443888af0fc227ac5bf941f15812ace4fe94e51106233c37486f1088e0a4c17b82f50fc2054c0ab89eb100e54842f08ab2901b208408e84750902132ca128721071a111c280898b124e26244ba90b72176136ca96877b2a66035ca908cdb19de4b2ca4488831a0632ac46694e70e7a202e415951e8ef735f4ab6863728e104761c6839d101655c41de88210312132caa8811d101a092c0f0942b09e210fc14684b10fae0cac920801b00ee4ec413f86f9119104761de84db0a0226244c590bb216e249c08e84b919b64b2ca448d0319561cf40f1942b09e209fc21f8077111e0b6208ec3bd0996538ca4492cb023a21d443b952b1aae507c655411d877a132c1ff88c905521c3412b8cab1a0650ac278952b023a01dc3bd82d8aaa3202c4108189066a132c26d94250e4243ccabb955109fe262c493863708d6490c65e80d704a555de2e78fbf10c2170c3b58fb90bee280482589bd0aba18aaab8c39d29a9552e9128252a9ab53540d581a30312136c2808989131642dc4ba89272a5a4b2caa5888328a6233c374825715862afc6818cab23224e92aa5d53d19dd54b6a6a84b919b655c4677480b871a132ca9683bd07fa0a8c200887710ea54acabb8821101a1c84405480d88d6136c65e8d711a2a363c25c954b2911202e1a995608ed720343b5880aaaef208426d85011f8e3efc4c4886106a622e485d8fb924863b642ec815527e6355aa96c38d2a5955d667784b929c954b61ce952caadf25d485b897b1106107e20f88ccaa5b54b4a6a85011316249cab78cef2ae712e4a90556fa9aa14044c58927131242dcab7951789b6336c44184b92a2d55bea6a85011316249c4c48975216e132c26d95712ada55bc1fe83af2ae555c626d9574aadf0a4ca6a8501131242dc4c7894f1316249c26d956d05720bd4ab7815706a63c0e78488611e0555be41083532add55b665e88832a2f545c12c552da9aa14044c5892701ae2084a30952d19de12e4ab694e4aa5b2084280898b124e035cab88cdb097254b4a7155718a0226244ba84db2ae255d624984b9197a55ce44192c2aae31404149898f129e262c49380d72ade054cab882b905e955c6ab6947eaadf5474ab6c7212ac154764c589271312136ca8e947e870b0e1430a556b8c7a16f2ab4c73b21b1559e492944aa8c3131ca3083fcaacb07648c855638ffe0d12ab0c5c30bfe51ac889555f8a0213fc22a84b71b61557646493b12ab70cbca5755598c4a4e42aabc3b910395556a5386a6a7cb4f949ba54ab825252aaaa9d4d32895554625c954f88d632f2aa6d4d3283d552e8f0941eaa93013408955479172439c9d85545854a0ff2aa1c29307fd55064939524aa7f0624a9ec71704ad54d62639534aa77512c6d85539a8963672a9bc0b71b7954d61ae88b708054a76a47929d1e3954ce4309242aa630b24a15552f856e047c1b4552d8e425082a95c24b03c250ac27884b1087e1f5c195917505b154a60d583fcaa4f13e4a2684b91999549625c941f2896370218bc81f062d548e25c941eaa431c5c12c551f823e4e0aa8ec88329cd546e6b881291a29) (q (ReplayFast.packedGroup 6 0x56ec1a483ff2b8a3efc4008ed8915f0d341d08821066a11a47df88af1b0a35c46288f050aba3f1c426885d1f823ef43f9882f0f1a201c3f289ff13e922be1d08151069a11a41bf89bd1f8e218442e88af1f723a048d4815906a63b62234c4692b7236121bfc34d137a0e8441084c7066a0f24a4894c51c8e3efc1bf83bd09620d5cadd83491db20ffc400cf89006a1e5c150894113fe1dac2e785db282a3ed21bfc15107420d344de9491298a131c1bf8d7d18a2546c68a81c52a550dfe1d0834d137a5244a62911d222e4b549a294770c322004740434d937a05441d080d91b0a377c1a690231c12116415c951f1f3d0d361d080d926e233dc0a88ddf1b0a26f441084c71a9a04a4ada83bd069a50944638a011c3e1bfc07383571db10d361de8d4d098e21341a695b31c5e0dfa500c151284a231c70f86ff01ce12c41ab83491daa3b2417691671ce126f61d0882129e2560c27894ef298a3efc4de8d7d18a23c14441935728de3f146c8884d10c221749a88fc11f723ef47cf878d0a964f3c7db49bd874253c4ac194ef298a13c441084c7137a1c949ae92b111920fec42e91a91f123ef4a3b95cc937b0e8441094f12b0653bca628fbf09e2134c19a8fc7109a218442e85011f823ee47de898913161fcc3c687b3216e25d4493880713f628048a789bd0fc654b2ae3c717097256ae0c98256aa5b5314a9692cb0c5615042ea941f1f6e3ed43f0859119f953be2788d851bbe56aca775583a9e2134c1d095832b8e35c46288d15287e573e85e9488ab9b0b947cf55c7ab8e05441d094f12b0653144108fbf09a60cd47e3884d10ba14047e08fbd13121fcc3c687b3217642dc40389fb1c6e453c30387e32596022c2a088311d023edca4480c10a963562ae3c3a109e9560e0a88d85191a377cac18d4ca9e30e8406c8d851bbe571c6a695ab09e253c470455c7874203649b88cf70e2e377c6c28b6916da134c2548821098e04a4a448933126e24e4493890f12c228acae38e1f284a213443095412076388439d85c30c2a43cc2ab93b0ab8f134c25384c701ce56c40938ed90312571aadacddf1b0a56d470455cba762009c16981f12b3156061499580ab9331bc36595c294371f8c50d55c786a60ff2ac2cd85191a561470441e583ca4be2ae2d4c51b0a11bc6464127a83e039c24a8126ab87220c45855c183264ddaadfc45b1af956f60098025036154d6276850e915f3bdc457806f0956563405c82a7008654d2addc4c709620d241fe55b988b211bc6425023877a408ca1555b7898e21dc41388c2ab6b0ae422c94ecab671ccc27383bd087a5664a87c87b0376543aad8c0e704a956be38195ad81f60352ad5c4f1268a0b5403d90acab53464485655a791024adaad2c54d0c31200631e88009027204ca57878aab47170cac455a185723ecaacfc8831c1142e6273873321724cfaacec8811c29566e2b18eb4ab330ef421d55979a2a31449f18d7cab2b179403a90c2ab27131c0d6810b04c1564605c958d00860982ac7c24b04f609daac6c0410171562e8c882769407280c0a755898a96561e39d8614aaab010405d4ea3860a36146ef82b702a20b549a2807b04ee35340948e2f28fa4a7274dce9b1d45554639d9554a26701b40a7800d13b1408e1de955104960ef426381e103e222bc89990232351561604584571d0144760a8911d1bae351464295838252022c2378f1f1d0255ee036957d017144760a884592af63e7c15c8c6f011607147408f6500de4474457558183120ff2abfc06d017a55f6006814eaaf753c4698552b9eca3c7c03a911d2a5555e632f870aaaef1cc427392a703a242e2abad57505da0b9c7c355759cfe0b8473e5571aae20ba41738e86aae33ea41798e7eaa831394965551da3220efc25854f185725472a48cddf1a9a04a46c284c702a232340459491056e38bca7883bd2a820dfc73b54f19b0a382422b94eca92332342639491077a10ec4578e771c5212c403a8329029d22be263806f115e02e2a48cd851bbe3824a789490aadf0ef4ab6c1e12aa250aaab2c73f0bca5594861555785de3e1aaa8c43f0fae0b6403b8276aa83131c77e88af854e22baa9dc4c7054e06b41fe54ef991a53bc7044e2f9c5e38e278bc07700f63c5aa9cc08d1c3554de22d8c8c91a721ec469437f86fe12c2a95ce471e3e12c403a9142aa4b01c48f4551f85aa4d1403d8276aa3b11647cf5517802a045296cc1f125b1437e27990dea1c71adc87154ff837609faa7dc1f5087d538e0e28420a9ab06ec2f254a9811a1b4c111549ba5aa3b12a3fc733227551c603d9238a6d31c8c9214f09a46a1a9a762d117268a186274dce9b05ca3b12782c15108d2362c060808d1d013c0e9ab8d029c6f31bca4492cb188a2af69d68c989567039c3b548af80860ff2234c8af08d2114c6be48af990a114462848018116023c64947e1986232f43f0808b1d011f86618845319dd03669b880d88ef7255c49b411d86d207a408e46918de6233a1dbcd2329123672093c15b05ce0da208ec2b7088103864c4850081b3047492084db040a1a44223848108ea549c4c4898b216e249c06c949b2aea220c46794530dd203845608d01199a32ac074812704fa545a093c0e9131242dc4c584db1106233c3799453119a4b2c4a989752ade0ae4a8e882d105e0a241db83b90846) (ReplayFast.packedGroup 6 0x3646188ccd02a256ec08c8d0101d253222efc8d7024e132c4618819069a0ee466688c50e423404074815102322b0c55f83a7108a216465e94b307820ef49d98cef0bbe220c22c8f068bbf1bf437c87d50c290ee62ef81272ba2090c26595bb07721a1aaddc7212b7557462ef834d2a5556ee40f88c8ab7328ac49c943a9de342dca2945df8996049c46b88c30ffe3bc42ef94e9897e0394192944b29d20d122efcef1024e132c46b88c50e1a1bf437c88c31032203c3ff8317069a13942ef89332a6a0eda2efc34d1b822c845928927135e56c42ef8189080218f41e0878b285a153430a4ef189960d346ce944b124a42ec77881270996235c46288c3069a2cf459c86fd0df22064698873309ce09cc08f95b9074e52caadcc3c1285a216430d55b58fda55aaad5c2b708791066272895b0831560e0fa9598aa5b12e4a969542aaa7249c4c5954389b613faa9fc46f0116088a20fc4dd216e25d420f897aaa4f0394a85c325067d532e1d79543067d504603680b8a2b3490c2fb804d23250ee625f832507720ebc272897b01ca12fc49289512a7e542a1dcc0e5097e0ffc20082931d4254fa093c34d10e2049c1dc8cf719b6036426b8c3108da1b2ca938fbb1312263437090bb11da135ca4488b11956220ca08468782a20d3408c8db91b82036407394ca8773049c1a683c92a5654e4343915901ca12fc12183b92895539607284bf048632341dc8ea2a2b354ac25f811f0252554c26b94e522b2560607294d71ec5539662294e521de50faaa9cc8d123a35343658ea30e7e42b449490c303760c34278821f08b63822343c0e5097e090c1e480d9289624941dc89cb023e04a46a6873f21a64e948568e091c4206ec44186570d6a1cbc3435539869a54ac6dc80d90972135c630953389fe54b68778ea2aa57377c6ce95218972136caa949e9aa7232321dcc4e5064a2494495892711e6256c4bd890f12ae262c1b683690512056c1a2833f105e20b402e82e30f2e00bc14f893d128a0b141dc941916d627a2a8fc5d5208153de62884e505c60da2a08d3ad19dd48f627690c2843b020410e521bab020cfa093c4c1024e3bc62768ecb91ae143a501c73f21a5049e093921b10ee21d4260834d09ca0c940a888d7062e0464a0883a72a2e32aca7b8d01197a52240748937121e25840ad836905ce0b8c7658ef1247a280aa8bc31709ca0c9425f80e52896249449590bb12b6243c4ab8345067e1ffc46386f90dfa1bfc87a948915d6355c68a95591aa6545c1b482e302b5545e08f942d0c7a186aa08c151023213a4a088cef1a0203a476c8459074e32f2a08c4e902a204642728325048612fc0728ed92a2e512c492895b06d250446a2840b12f5545e0948d4508b20e9ca8d521b824e336ca258925216e42ec698873309ce09c40dd945310f6220c6eb83bd2435049e1a68ccd0982054446b831702320d3426088d7062e37046ce8d2309c652241d38933124e24dc4b0890f01ce0d346ce8d2309c604a46b381271db153c6a2594ef91e628aa471c8e3012d52aea5589249d4353a419f40d381a617249004e9d8f4a1e7c4314e939d3a3a4c1778ea0a98b18dc30d88370f1620443d585f6a92755c47de94ed05d63a02a48c92509ca504685d9488a53b55c47408f9f05d63ef28b3cc6f0d96088a892c46d151d44761fb935ca15348a47de5023986233bc36590a91106285650a898c9ec712e427e898b124e5482782c6571c6f1cc4892434d873a0d32400d4af27610d361a68a1b1042200250dc4c726ba0fdc1bf4801871a200248ecc8d032633da400c34d088e0e842638a1b091a247487988c90e1a20046c28c8d19ee387c04586cb032656c494b8222923b286c1d0834d088e0fdc48e85011316249c71b8c512b8e32f2751c7172b5538de1d0834d02a2286c1fb891d088e131c75194250a02263c487898b124e262485b90bb10c221341fa848d077a38dc782835704961c14384941c9e0b131ca1288611d8b1c849214e378952134c278835d01ae38dc045815b2ae653da751c3a1069a286c1fb891d091a111c400c5011312262c85d89271002336c61884d729124d5c65593ad1a05200638b8800923b123422381511b0a323467b808b0d961c5c0c982231cf23d3448e80c10dc216b449393ad1e96095489981551e29286e0a883a1069a131c06c84751b0a377c67b8e090572286c87988c91186387c37c86fd109a218442e80e70c2a186c88b8ed7292645e444a94110d4606ac020823a94370e8406c8d851bbe0d3423a8e0905722da45b684c710ee286ca128721109a2184a99834b021e220c81d93b10b8617dc902854d2b12186444a93451f61286e1d080d9069a0f9c1fa887507ee36146ef84751c120ae467b84c71c3e039c50d8ea31dae390c1ab4a1b9b0a377c70482b919ee12a41ae8f631e0a220c4638a1b109a21847624f639b0a377c70482b902a23534094929d1e8f460c00591789e0b1bf437c8d851bbe382415c84f51106286c88b92d5268a187a50dc26b040a3ec47a3889511261f243ea818d0cee078c3d88fa91f46286c7b14e2fab1a0104a8b4a018e4a4d741fb88c893eb077c85649bd823e057a457c4c726ba0fac1bf48018972095ca0f8193192d0dfe392910506b223221a6c38d0742131c19a83c9104226f41a6837f049622bc1de84b106ae))) (q (ReplayFast.packedGroup 6 0x535c704551787220472a74c4fd217a51faa72c83b2705537ea45878aa4c70cb407e9262a997135427c529781ae4a5a99bc54b1e131cec7845299839207146ac5297831209a2942d0cb11a146261969336a0470ff43d682b09d174f8c6d84e7f83e207ac013469d877a54c220dc4e10e66514c20d8270823b0d340a8811d0d3a11c423983ac921b3a1c73f82e51cf91f0676b8ee31ce20bac745469d823a0d341e487c105be0c1418e831b06221a74882890d10c2215c7458ec51ded3a2e76b8ee31ce23b5476f8ee5005e1e4c14f8583225227cc376490da20a132c1a683171dee3bb234ec151069a132c08e918910ae28040a8890d069a04748c4884d10ae218406b87c106220c6c18e82df0d3a132c22383c90232173cadd887107ee3a2c94292972532408c67b529989ca3d8c48e94e502ae3d2a94bd52b19b54a161a6953919993a2e73e8e871d123a2c73c87930fe600e44029483053d4626265911d2531459e77b91338e42207ca1047c18f82243608e850d023a11f423f84cb069a111c88e916729be24349f294cb01ca1414a7487ff118621d443b83f72a2e3b340c99296921b537c2828317121a3bde8c48ccd01ce3702486c44722ce05447389133252e3bdc0dd806f1e76003c021804703fe3b3476d873d2186047c0ad890d061a19941105133a8ee3b5c0a891331d9204a4942951aa9bf054494cc3170231447688e93788c574a6431554cb9862022c65e47c1823a1f0424654c1991a022c6c25479ab1a010400a8112a7cb31840458d66a71701bcac6469d823a0d340a8869ca5df4f94acf518981ca462294bc4e5186231846428c51064a220c15c956712b625d41b494790845459e66d8d9d18de35c4045819328964a5c8b349e98e4613249c5480d924e4e023e0c11d069a054423f869d89020eb2093cc8d0d7e388208ec11d024e1c942648249069a4d7488293b9034a1a741de84f1275a43d425887c1019a232419988750f061de4013889103e210fa34ec9e9024e441406b935d27724dc434e95d5023a1c94264880d09ca0c9497784b72b3e535c4c58e4529962184426887510ee0694124955f0e7e439ca60919129be56fc30c555f8efe2d5c44988831f89530639e919125894bbe5b68b69191a382444186cb08b64bbc7e28fbb0e7a1a64a6f480d9bbe375c26d94c12b3e263442b88ed101a23224f4c12726e2575408e87250d3a13244f45545939e1a0aa7dc65d0e15523e26481ad2a8927a61a68db918c24d5ca1f846d1b86263447689e910f6220c6d883bd09e253ea4f4c9e92627215c46449e990e24c4a406c8712b910ede39f90e710190476aeb83b7064a054409395d5220a0d34392869d099204744f48d4d188a11b49ab86cb1f763564430884d0dce5624a4785cb28a927a627280d72abe04a4192815129124adc49b90bb10f6243c4b0898902b6057c1b4836d0c420adc41584412b3e27a44408e210e7607dc2a59198ab3f12dc27f555f89ca04a4a4492b721762624aaf959e823b139406c8d4d0252522495b893710f6220c44089611c12047471043b7abae13941a695d51b720edc06c90bb18c22624a1f55d782a2049caea9105069a1c941248b39167a36746988ddf09ce1ccc06c84b709fe31bc4c4935d277242ec85b81a527e650ec13888cf267e047c6f581bb10f620ac91c854b0ab2379405d8027011a1b2406790511d09575646b869c84db42ec4ad826d06d206ec15b843aaba724d4186821ea58b186c30c85c925894bbe64686b79c421cbc44592a70d6e195c0e492eeaa1b1eb492c83fca9bf06948c88278a91f18dc2e1873b28391fa639984e7217642dca8647ad87fa1eb4200469da91e1a7406c812726f24c341a684c904921fa49ae910507d61f0425884f129bd537643d86ae8fd3049c2648317291e1a7406c937910ea4c34392834d049205449ae9105277251549b983eb29ba1f0400a801f004212c49d984f5075a05443f482cd0642216442295a50175573e278843c8d3b523c6ef834d1b722da45b6812726f221d498687a50ffe1c94264824902a20c5c9d98e1f01d250b4ae78d4d0e7e4d749b89105277251540d28899002a033c13c916d0e161a7430f55cf864a13940949489126624dc4a9890f12c20d0c0ad83690526020417182b71b0a1fa419055bf80fa07faa7bc9af1382177437a866aa98b170c31b861b1066531296cc4f125b1519e1de9466a997254ca658912a9935324a4454b1ab9e550aa47c127099254d4aea937910ea1c9486e930d04920d3418b880f2962143c986815109d2523c6228d571a8a03a422d8ed9074e214c68a820106b646a2a47c4e909ca4c343ff937902a204a4a7b83a710a64d74882937329ba523cadf8f1ea9ef04a41928c97291203a4499893712a6243c4b0834302b60e9ca7b54b189ca1e940a88d2318c252c41db86cb126a0c34aeb84e924de47b41d3884510b2359c045846f2ba61862aebcc611b62071422d822101160e9c6b355d5824e4de443a930d0e4a43742649535069a367463786cb1a62139c59e8b3902a20c5c9d98de901d20e9c42288591ae2022c23795d30c32047c1dc93f2aba747142a680c11d4957460c4935ca99324e424f54b387fe1ea4a5954a5a94a12c2942c2b91a891a1e09492b68bbf1f0425843b9a50a056a093c34d024e132c1dc85df19ee) (q (ReplayFast.packedGroup 6 0x11a62348d7d1aee11246c2565b8216069c130565989123f1ab2bc22b0bc9595602280b8aca7007400b814ea2eb45d4010814eaca3184c30685b2a53f12f494f564f852a361294fc717253d593616a947700f608e2b1fc243048a32aaa95c723034e58fa0edc1db2a55535686592a6a6571cfca6a447d88fa4caa8d5c44b09ca46aaa59c47f03524cd49a384a72a190f3612194b3079a096aa44c4e52911592e22594eaac930a547ce5647a5364c94461564581ae4412b21ced9234e3e22b20c4b507bd58fe0868262ac0712d425b8da88d2307d4a23441fa16e1a4420f46f3a16e580c37992a4ac7b196c38549f5a32227d4013563b8c4a058ab1cc19526ed58ceb19947eac6f24d44bc94e2ac6724d44bc9632ac6b0c9425d8912ac67220ca71c3b1089a538aadcc4e72b724b2ab18c44d07bd58be006801d0369177e9ae93b903690e66986937909a209242769535220a4d7423b924b071e0e642ef55f5823e57d2a87c4ef0592139c39994512a1e10f2b16c4e908ee143a1e8c95312260f441a055ab926624dc4898961075e56ac1b450ed8e7e092487a87231376170c87683b6a84b133ca12562b899e12c2b14c7ab10f1589e03b9182ac4b12f41b9938aac47007c00c814eac43113421052a389ba4a8aa5fc6bf297d587e02481aeac3b1124a6552d7a1664b5aacbd61d2b2e37dab0ec461089e3822a74c4e729d10f161e2843ca4bb1be492e528589b64a12b0dc01d001e0452b0cc5230b0d585e21096158376511ab09c44d07b5584625a95fcac1f572cafe43e190e20f82b06d59d1265580e1d89602ac1724949c556098a9616eaa36c4bd28da57f2aa6c4b92a99581e22f922524d90dce0cd8372ac0b010408a517f839245fab01c883083d5806ae584fcabff51944c455fd89b654e2460c81f118157ee4c495f9a16e4b2a1c3d0bb216e4fcc99f811f070d57de2b787c5142d4cee99d8966a593146428e95dd259157d60dd887b105643e21c3c82b070d57ce51292caabe321a444955ef8ffe4d22af6d10904a552c627194b0abc7066cae6c87307bd572e4c5959d924e4e2a8acc721103e170c8ac53658d6a4d92acbc4551bdd1da625090c2879b0f4c1e68769067d52ce25d94b2ab0b21a49d58892ab030e0412943cf879e0cfaab8c2c921f154e623084fcaa570f0ca28552789aa5132a59c925125625ec4ab9479893a0f2c19f517f89c2222c8bf92a6a8cb42ec9f953fb852a549a9f2d3bd09f14e2e25e87170336095a8b3c043035d3bde26f94649cf3249c12b491d925225bc1ed446988d237bc22e8e0888d3112c2288df686e744241ef434d801e005c05c411d803e004408a409b82a20d3408e84cb08d20ef4277809b04921c949ae84b1065a51541b9855187ee56ea1b9c11d072205441a684cb01361c9408e846909de0ef412484b1065a5154882937126ba52cc9b985512b8a3e249f2885d22320dcc381d5cd1f7915469ae83bd0e4a52cc9b984cb09de0924258832d28aa06948ef90f5277244149b8911d223256642a883731f123e7c171938b1d011546acc83bd087a578c9d880272b961f2403795712b66345206cc04b00920ff204dc11d08d213bc1de840909960d3477b80d922ce0d7c71a84b110ae2174426911906e23b947718ee71dae3b243dc87f300c6026c41840d9869a04742348ef709de0ef4265815102321c8440f80d9049612c41968113009a21841b885f70e06430a06cc4cb02a20d3408c95bb1dee04741ca80d908d24fec239947907ee24742238501131a23b443b887510e2207caee84ef077a2174426886127ee12c40989119065a0dc4089800f0016013473c84450fb607ec2a886972abe53067f38e8502ae3c9a73cc87b0faa22c42db955e923b2474a608e78a7f7036408e8469069a05449fd9133069a047406c83952a560e44ae253fb872a13bc1de84cb0722571472393faa2430b947714ef7869a132c18b8ef702a2545a06cc11d072a11a427783bd09960d3406c84751b7233dca2589250fd2353412593a7224250aaa8bc1191dd94476265911d0a1d11a608e827d08d15456a77881aa9e3220cace446988d244cca78951529ae11a4882811d069a54e4a9543738b9e132c1af83eb26e622dc88c84b11f123efc7cf837106e61e5c78f8fc100c61fcc3df82c3128e3bc64fe880488d3545c23447e19de22622234d51529e2132c08e834d08d21f84124872526ba12349f2885d1f7a565c42b88c907d64dcc88c95cd1f114f969dc8151261a0c5c42c820111323ee474081571e3d1f86a78951508d20d340a89479091a5614740949d0fc256049f25515872a0472a78d3712a2a03646a68cf729e23822a8ac11d09d6235c9a354f189be1ccc441834d1b7253c446753fbaa2a4feaaf5c4b706815036a068404abd342dc97a55e791064ab2af2c4b706891a76240869ca967132ca5988c8abc72a3c2378b08abc3132c00993b10802013c1ff53fba7f65432aefc0150016045aaeec0210026044aaedc7210b8651ac902910aaa530a94a9455d98e66139c13855d7823e5692a24c4e7289157560209292a7e7139c9f9551b8c7a1f9c2a685b6a9af535ca8d55678992559aae4d0232b7f01141fe55678352543499a555f8d961b1c649553987221232a9bd3e31a99535ea6b9536aa63114ca26552b82a2046477b8ed8aa37) (ReplayFast.packedGroup 6 0x59f426d913d2b3e12e466150578552215c3f682df0c7a15742de86c31fea3f9c7fc8ff70f661fcc3c687e513e627f440285cf0bb24ea408c8ee09efb3fd47428ff71f4e3e443c686ed005e3df27c1cf8320ee107482b46ff930e26421e0c05329090aa68a183a105510d2e4418cec8553450c26383c10c7a0aa43b387411042232443b887510ba16dc2dd948b0dfe14f4358838d0696170ca5786152b121c9c39f86e1248e45d403a80770fb621ec44a83bd08ea10ec269870f2861450e31e82a90ece0f048a1919310ba16dca45c4cb2dd22324a3588770a79516638893aea6d712fca2c5143878218f415487670e82132442e85bb04ce437444c95a30dc10f06154863d0e82002c1e084c7054e21742db85bb009a014492284ab0952450c1fe873f2a321b8428693ad091947fe9d78ba887830aa4008800b002618f442e85b70a5e14c4028805311ae18f42ae811f099647fc1fe840309560f0445b94af0f160eb41af814d06ee4a743ed96c310f64adcb4251ff899618f43b3885727f20eb4464837b23fd47460088013231b132c9d888c8a2f318f43b381ad281d35966af8d652aee3412154c8d705510aae9d78bca85531d0431e851b0c1e184403c854d10ae21749b584cb0556537c1d691d10d6247142c685f722f20aa4923835d049655e425485e48553132c42b828b05520d244098875231a2324a4586fb0e1a134c437950590f653ce3959430a3a318f428d807910ae21749b5854b09960aaca6f91d10b79537e0a2837b071a0dc41bb91931c8652b28e8c4cb10ae01e4308860f0a3640941d686ff248e092c0a1950529be0ff41ff88b910d64742a6fc24b0996217442b94df2af2179411d84a907ee406c92295bb0239537e0a186c3091a5adc278967302291bfe1a982a92bb6487a155c4cb0a9a1844307851b0c7a1d0400894df0b7a17dc8e294f306f60e341b8955b2aba046437f96b329160aac3c554f38356004426583ad1d320a9c02a834b295e4ec4a798405094e5462a6fc0110996013429880532dd60eb41bd837106ee556c72194deadd7132c026948506ba0cac9d8536b8992215c2a5854d0c22183c28d88d70e4a4dac4648023276255743fe832b075955e60a1926704ea43d22fbc7210bed0efe1df9578add3206440f853caaf30f04abc56e78992541420083ff05165362b71c7230bed4dae12496e30e4a4dac46456e589ce4f22b71c2490e4a1c2ab70c28b051a0c82b6ed6dd14ad5b7e58c80e515615b762368a32adb72edc5cf881b17855b660738c9aadaf43641238fdb1d0a3f9c7fc903d1dc15b5606c811aada72b14b3b8af8ada327744f38927132614046a496cf9a3a206c65156cd8206009ab65c4e31ad53dde1df8f76ad932ed45e68ba12d8f12e48d256c59d0615f47e547038e063e22b61cfd91f4a52848e64cb9997252840ac890c9d330034005814e997332e407380e91959361e74c8cb71b0e039c5e756c18c4e385aa40c4c729015a967fa96a50f663fe2b5cc6b12d715afe6c084591c0952de02494b6ad7b249c40d56bb89c6376ab5cd6a9048206ac0d180270d9a2beab5bcff51d0a5a9c1758fa69cb750541ff4e579f120cf47df4e439cb2396c7288e571c8638a471a878d00ba0bac8a556b5a0a21b7248dc91b08d6115468556b383560152b58cf1f1f72055476c56af89ae59aa73bce772d5a3b7c0a98e82ad5b05540ab8e70ad5701cc02280bc9cef3c9476481591ced5a7e7fb8f271fce3b847e68ff50bb205542ba8c12868f1cb41a38270acab03a40728ca6a9f31364a63547385be0c1482fc6c32d4d41665e180f1173d411602294f8a04f0fb4a39501d9b5630049cd8ce8a02b08ec1f9823e9d4f3d4cb2a85bc9d335a7c5e74e939d32405475382e505e23a4a80ace9905e60ba47494ea79d2a0bac80a4e999d323a9c17082ed1d253a9e82c82e31d4d3a66813901d05ce3a6280dc1ab0346464274fc6290c462f4274bd0451d2e0b941788e9e9d2f3a5c175901aa08b411476082e320bd5aa636886cd1899547612584c721ea0d24153951ca90b131c026805129095a9e7708ff51fce3fe47d38ff71d0a1e3402e914aace7092c26390f5021e59cc1ab56a59fea3f3477089051fcd5a8e37085bc81c342ec07056a199f242c46dd569fad1a361ab4ec1e30db21a9ab4dc07500ee5662b4ccbed0c462fba77bcef718015a5e7dd8ff511463fea50aca150a015a562648249295b43d4a5684b0ad2726d43a456918fc622d2b47d3c92cee138c26f8dd0ad1b189c9c9568b820e509ab44c72d09b2508ab43d6872792137cb3ecc011b5659f470256879a3a2efcb3e8d48ad0b34443138bb4ad07138c9e4491b9a1a116469f47bf8f7e246ab40c6290c4e3782b3fc6271b0d59f631380e927254b0e26e92c2acf71bec0c356798d72317ab3bc72d09b24e1ab3ac7070c3d59ce1df9190ace31b3c04686290b1151ee00a947aacdf04f49d2566d827a4e9ab35c81b2cd343bcacf566789b6432c96556658f0e1dd443c566389e250d2b30c4bf1d4557be7a99325234e17ea94dc87b0caa1aba732c6ff2bde399283dd29b20f558964399624ac671384b1954338e7e13b4a19565f90e22312b2ec3b12c6958de16c8440a96b469c94a8260a5334a64a5a557d89be58da8bad62322ea1e2aa5dc06d2afa02ea94cd2992975))))) (q (q (q (ReplayFast.packedGroup 6 0x48f636187c09403034442b885d10c2143492e84cb2d4e21dc91e8a01278a170c2fb853b28414f1608c85350d865a7a91ed25d2d4e132c30c851b2b4a16f4500923d0a5e5084400c113003e0334400523d8996280492e96a710ee5a9408c955b28e60eb2860c81f2b4a43042de481386621ff211ec84d04790f061e0853686571e2c1958812847b03443a0923d297208f274bc11d1d2d08f6068823d2a8d286e84b9486847b034439f923d143608f49e2885d10c20e741c6861b2af2172c856929d00fa4874b5c9696ad871cac89c56b38e56136cad9c4b92271551e4308618a90f3abcad98ec09437218411e8821247a034439f93830c361bf4b5383f510ba0e7450d523d81a21cfc9c1823d0e8218f4ad2861b0c321bf42e485cb0c7a131c39f824b10425a9ca8e91d110ee3a5c29e811510ba4dc48e285bc847b215c11e50c189965ba490f801100a2521c9d9505f84fa0eb211ec0d10e7e48f442688610c36172437e93c510ba417c125874109965a9c43b8875047a4304aa392c52b4a1b72860c24b2dc243d427983ac847b034439f923d109a218430d86fd2d4e21d443b85c90c324e0c9e2885d20be5a94856827d243a0eb411e96e1258a091cb4b423d875a55e4b708321218208f2b53c4cb11915a962de95a523a214f2b49d693145550bea178748ad431cac97a568d8b96185ab43c4a709420ffaabcd1172506436211ec4cb0dfa172c464926707f608f2aaec72b09b612dc89c551d8996547282fc73f01a21d042a8923d04fa213442e8861075a4e0c30c82df09020c1408c91c520bd5476aa388c8a9731b9c9d286dca9271cac26d9138a8cf44c42805431803a003c08b506f8bb63b7a80ac7251191034642680d09e8f136c48f4d0ba75e342a215c07708553a7e313862919f13a5e145828f24892ef69d78bbc9d071c4c3888bae9c1715343ed4c03a8624ebc6014d878afa42225dad3af17b522be12594668f833a5c5da414d94c6188c52d40d1829a0e840684357a9b20992068c14d098e034441083570b8618dc39095bb0bee17f443b853a86af05343a0882101a2047c42e8861073a0e341ab8e990a6e22bc35886e726e21c3c7a387c11fd23a0ca5c8e4305d611d49a28fa4915f047c38786c30f823f9a1abc14d071a0e74430885d0e82131c068811f0e7e050c1ab86b10dce1b74869937127464d1425488af248a035c08a804d1c163fa474194a11f9615f46c348af8e7e4f740a4814305160a9cabc8f77004d0d5e39f93dd0292050c1ab88af14360a2c1539267202922be4578a1b8d863a147fa8fe71f220bc474f48af823e444ca8e84f1091a4d14a4996a92ab90d5e12584c7143622bc1bf935d220a0d5c43a94d907f613c4146877f1d26224c8375685a906201ab3fc51f0f0e1df444986aea9bf12e412c5097a9be423c2b29096ace7249c4c595db89b613f2ad9c5631d6d537e2b8857d21013df69d78e029c87537ca5c4cb9a736328a5dacfe71d0a3fd42c18f7c8f832ed465c8623178259dc60542a98d8a2e520a6c0d10f820aa40a6848105be034489588d726e21c3c08c885710ba21841c894b91c861b0c5f654b99fda3a0c76f8fcb1fd23fac01585db0afa1ecc883d27d220e399a7bbc65d1eed409e25b954297db409c5f68be10c462f7a5f6c4bf2972188c60596af17d952e63088c0ca04f2ebc3118bac9c8718a431396812d42385a65cd6e517852ed631486272dca353a0a6c0d1029a1f0631b94b8829b21840a6442ba68a10ac81c4371ab662ed20a6c2a901a2047c26588d7029a44ac42b885d075a0dec1b8837726e20464721955d0d62576c120414d91ae0aa408f83c908ea215c42e83ad029a0dec1b883772ce61c3c08c8e43204e1f0465c86c323fe5a1cb3ec4b90c2159ce26582490e4a12c41f388c8abb74a742588e9f07d63f2c3318feeab4707a4acc55798e7e4f7480d555da53a3a7c6c396c51fd1529ea5386ae85530344154885710ba2184aae84cb2af20b7c3a086e72256568c08c86c32d49568e2659484aabb218442b80d12aba132cabcc72122b24e74add555d90c2217442b82a90e82034437384cb11ae0eb41bb9485253a0464a82d6a92d4d537e7dc8fe905e63a0a837d06f1d3f3a7cb3f8bcea25744ac29a909f0f56100aa5cc4cb0e424564add881f273952163929496a863188c86dd3af18090aa63a080d10dce436c42b885d10c20c1415491590232503636196b6a7ef1cac3a44e0b9c164fdc311917918094fde60194591825382eb4686291c1645e638793aea287189c31486c5191d436e42b885d10c2143424683ad09960ef41bd837106ee12c49fb8e428aa3132c50042a9899644149dc935d0aa22262068c2a9073a18f415487ed01a216ec8bc8481074e132c35885b70ece047c86d940d0a5e54a438783bd228550368c9948aa1b718f4068917909961d9c86d5247a17a567a8bcc74105520e9c26588570c7a03443b388c910ee1fb42dd86b10b6e0e4408f86e12b12170c29e91791d321c3c9d69142a0af134ca7946118e56136c89e460f8d8a1acc64540d18c1e0aa41c88857074e18f408f874120ae1ac48e2858d0bee4dc4068870f2285034624086b10996153403c86110a360ef48699623029e52e406894af09624ec426988c9281a0ffc386822905fa54142205143a75e1cac3a389e71326) (q (ReplayFast.packedGroup 6 0x1154a654ec38e7213b42f24ebb80de010c9034eb39d663aec843857b21313ace7598ec30aca4242759c5610ade3acaaa3c1070bf5540e582950316d154e657a8af908922bcaa4cc31529314f6601793d8a9330d4ca4c51718f8a45c2a8ecf891f3e0b8c7405505867a3a22a77d4d3215552e6b4992f4a9171caca17541984aa443c3a2540d898a230a9fec6d10e954f2e0e284df068d4eee46c88c4a3c34784138517f876245fa9cec4fd22621d2a9c3c4c511ae0c5a9c2d5ef26f70a547c7503b8e9644c4afe4815902a40ea98ed46725714ba627392caa55712d4a9c52698e521ae43a3523d897a095a8e8c0770f99467ea5c8618a3131394a7950db932614021bfc4cf06fd3dde38c95b09e7300bc9e54e838492467a0edc47b03b5396e0b695d49c5b130ca9a4d6980724ff25f6c4bd277505160a29188907b20f4aad4a35807228d24b2c2eb12c9258e4b1941896e30bac5b8498589764c723e0c7232739141e39d937a88631ccc9c243f58e5e4ba2123c4e1130908f60348f3881b3136c95540d3a38a1f02068c0d10746091c06c80d10c8a1d04426885710ba0ea41cb823d077a132c1fa813902ce034c36196b71caa10b450e84b10ef251d2069c4cb077a471437386e10ece16dc39d95892916429c38480d323a210c42168e0a87eb1d0430c925d238a4094b5383f50a0d08f606883a9047a091c06c848c929313846e848eb89722fb23e0c5b70dcd091e06883a3109a091a2cac70f086f1cac2ca8746848f215c26580d1072e0ea442e80d90c8a1d0412384370c321d9c2dd85b7023e04f40b392430d62396c7a983bd23521c3c475443787921d0481291c50b7a1b0c7a987c0848f0e5c1d4864507921d0437382470c3249740b990252d4e4a7443b96a924b21f02123c7410dce0e5c1d486450272059c123929d2a09091e3a086e71c5a2524812934505b21d9c3b787792d4e51d493784372aa2091cb6b8ff51d0a0bcc7dd4d658efa1dfca6c4d139d5e15d47604d0b8da259e2475c72b1a16139c9c347fd897e096206cc84d01b1040ea7790aa81b30344322823d0996215c42e83a9072e0e8c06c85c30bee1c84add942102063d4c43b8167240a18642c68619204a141e1e4923c81b3141c1de966d08ea1ff439d937f03d20dc49ee9371047e08e438780d90d6206ac08f81351416009c1458e932da51ff628384752cda0ef49b8870f01b2047c09c81350ffa09040d581a314161b0c4754a0b851a49a23fec11f0e821c3c23a966d077a1ac436e87fd141623ae395874713b642ec85b929d27e6344caa08d068ffb132c3b385b72d4e487c47540d98e82132c1e4861924ba05cc28d90252d4e0364b6a88770562007c06694af27621b0c3fe87c08a0f35949bf966f05aa13d42838d6902ce50326b4c73b0996186492e93ef0aae35a2283c7412cde13d49b8870f0d623a0c08f968f12361cac2834e838e76132c92e93ef0ffa35a638485c921ea54726b2d37109960f246b2873f027a50d4a1c90ad0c36186492e84a70b96445cb5396d507ea08bc91e4d65a6e21c3c361872b0e8e276c4ee89e7216e249c4c98f7712363a0c6b48d6509c6567caa08d829eef279c4c989dd124e276c85b850121b63a5c40d8ddb2a82387274bd3af1b553a0e23590db2d7e1164721c81b1b552fb6912825891d750541fe45078e8e5a3cb6840e181c24fca1b8c1a31eed0cc685b954085574bb44ed423d875603463a080d106e221344308619238a213406888610c32215c1b88741047a170c2fb93ef0b1a1b7211ec84d01a2218492e90dd0e8203441b8884d10c2215c15587fd24ba5a9c43a88770996141c30c851b10ba08f474b83ad09020cc23fec6192b4a155c36e43318e1e4974b53887510ee132c30c851b0d620eb408c96e11cee3a0c1de95290a7a390c5f6854d0db2153c8c688910b921ff4254833111d640e2283c391109a215caad838d05560344430925d0c3221741b886b1047a1d04aa495470a0d552692e90dc8a0f146c38781191cee5b24741847523524a7414587d923190aae068884d10c2497430c885d10ae0dc411e8741074214341ca83a70a0e4714358874121ba0aacaa3c5c32616528c2c696b485571c3c08c9025253a39dc1554e5ba38a1b9c2db921f1cb60ff2a7ac72d0e8e276c85b933ea98304a4b41547389b250ea86dcce919ea55dc6514e839d062ef486d872d2731454626c9150a1b72ed48ff881b21b54f1609494f49ad335bcabb8d688dcb163437250c18e821b9a1b8c371071a0e7442680d110c21864812885d10ae0f2436196b706a61f0274bce970655280642d88470c31200639d86a686e3218442680d114020dc442e82410352200492e88572d4e21dc825930b2789200630c851b24ba09040d481ab2b4a16f442b96a71002522a380c7012ce93a9e6d595771b6d0dc642683708557409415543718d86218475342ab86e20aaa753ca0101a20f2430c885d21823a9c30c8395074e4094a609472a9734fbc2ad54739fea3a147f3929d2297160c5e74ea790ae0e541d390251d4d430642e8a0101a23fd47428f271f763f9c2c1815705e65b748608c0b08da2e5a860cf271d0a01647f38ff50c32146c92e95a50a9e16f48a588b72181452e7fc84cb2d4e3fdc9d8878d0b921ff48a583311dc20d5caa44a01909a2802753c54f1d4e) (ReplayFast.packedGroup 6 0x2e16989937897031c5c5bbc87321c92db639284d1261a0c5c5614b5b899e20844614b4d899e4afa59ed67304ad2c263268aeb8e424db2561c82128a92a3e9c592d10cdd1a763738eb2886b10d4561869d170a5ba4547888126e22d34b32970c951f10d456196ff0e7e2a3c34e8b852b722baa47dc87b20711a7621a8ac30e765bfa21acb7711f62db425c8435210e140427f8b5b08d6118426b84d916122d3459e869d15d510d647d8b6d097210d44c589272a792dde47d8b6d151e4494280898b124e23ecae38b6c964b235c537c821269123ee1ca8b3d11f62d3425e8435074e0eac1d09387161229bc5928b8127f6039438c895891f70eac47d49ad9106416a47dc3c92da910d621a89ad0e4a062421a8a8f032a23ea134c723020e09a24e3c4db2bf926b6b7c8ac291f7503c5a6489789825bf2317c72326a915962658400886b5c1cb808b6d2e061ac40c484350aca08e40dd889716ee1b645c286570c5e11545ad81e115d613644408e368c5f5c0cb808b6d2e0e10d40c485650472225c0a882050a3614647da8fb71d0200ec02f809311ee23ec8a789ad21522ddc2d5862f1f71225e2b2851b0a321574b85845516b607a436e45658efa1dd405980b116ee2c243f787e308d63ef221ad703046e1df43ba851b0a3210d45a684811612225c2b28b76912f1df421a8b4d0902006c23a91e916b62c24b81823700261e1c28c86d9170a225c4428fb11d1e3f5417186691f36461c8084435ae0608dc117970702a208143ba851b0036004c3c383c91d0e1574b87887908f621cc0ce8e8d1fc23dbc58482b3138e3e6480882e3086a3eba743c2371fa62dda2b2c7ef0fc63f3c7ee85651d0d3f4e1e487750f0e21e4439851b0a323a347e98fe0ae1f2d6c1e4877d0eea1e1c36c8b85112e21e4442970d90e640427e9c5651fa55c2e7408fb50aca3edaafec4b52bf657f2b84c4590572416ab80c18926ba0eacb805707aba25c02b82c5f702de442ab81c1892e062d340cd935d15855c0e7598b7726e25024b80569d8e7a5a72b80cac303365b52b7fc2490e4a439ab7ec3bd08e21002b7dd10f0e955be60c98a8eadef139421b56f59cc6439ab79c4db29e55bc674882e31f655bb60dd887b0d555b96aba951cad7f189c89c54198c4e1d2213fc193283105760dd820704fe047c0ae55e793ba1d0aa43c4390e85502628d85190ca25bb29eed2cd15394db628e851926d9493632088d50ec9451e38d8635228d3ade38e851d0a3e092c9ee4eb589da4932759c6c71d6a3acc18f8eb71fe94f7639c870aa76b148c5b250978df2099275bceb70ac614647e64eb78a363f6a75ac51b1fb615743be87750fde14647fa85631f993ace28c851b1d6e3ad4849885b1d65424e84b856f0b0a15ec8414eb79d6a424c42d8eb72769424e28c851b1d653ade28d8519212615862b0856d1d613ad675a8eb6a76b146c28c9486a54b2a740738b1aa1273aac840c5791d713ade28d851921023abc75b855f1d79420628d8519212615ac2bb9080a127146c28c90890aca424a727d5e72549392e27990c28eb31c6c9da47578e6e4f723a9c7370e15159e28d85190ace1d4ca048e4f0abe5b223a9ce4b0ace147428f87530eb21d443ab870a8eb3146cb7996f51ed11d4e28e851f0ea61d643854e4b8ace146c7f296f10ac25b247fe4567ad7e146c28c8fd71f92392c2b396e51f995bd642e885f1fe55bce2b9855f1fb55bc628d85191fae157c7f256b983263d3275ad6b90a36146475a559b8afa566a75aceb51d56159c7564eb58ae6158475a56b98af65ae2ad1c4752b455bbe143828912255b26b648e512dca3fcab76c0b30b695bae361874aad7f5bacb5f85190ea61d6472590e6add714647e556e98efa1e1c44856e58eae1d4487356d78a36147439f96d6adbb24a44e1866cadaf04f430b56d594de026c5a64fd18bb23f42b69c6c30e8d2de635c86d116f22a2431380b314cd5b4651f862715c55b263ad8e632d8b1d3c3aa90e6ad7f14647eb56b98a3614642c0856f20fd10b691b9174884f10b421356b780e21a7ab5ac05902ae160c04a420d80b608320e0c945229e0704162516580be00bc8b2551f8f261f92106c02f041a0bb404b5033818e054c81949c780b6271a8dec047238114ae3ca852a9ed3547c7fa8fe70ad23f6a33dc67b1ed219fc7f1467b8cfa19ec7b8515782ee455a0e9c1d3237a1522944d2891f21547ea8f8fe90ada3f62a8fc57f0ace3f724ccc55f1332547ab54c6210c314eee38e93baa80701bca01568f85d601748b145978b2e5a3a285c06502aa142ab52c065245114ae01b852aad3f195c4c09376ad2f017c0168213012d410e027904288270b9c209569382e20302404c7f310110b1e4a682c6ad1f05c4b5553c7a4124f1c86c567980b608348f956758062240a2a1c543012d489e3eb8890837f06fc4705035a06a489a8e5d1cb22e157be02583532bab059c44c501980a64062ad8c02b02b20252295c5db0a554fc62ae9112a3e715f48f94dd5910237525aac88116a918c62ea879527e218c2315d51f0baa18aa9ddc4c527750c060388045060202f22a2c4c304c100062af85d50f2a1514000852aaaf31fcc19e8808a2c71ee48b1555b921a0bc41758f86aa93511489894caa40f1b0c3879444a13313fc24a836ca12313643969138a10f))) (q (ReplayFast.packedGroup 6 0x11b4a3393fc80271b0c3a08251004a004c0d8801b0a3229fc52c81931c763d34370801b0e261cac9d7874728ae4e6c5a889db168a2c549d6838321762b5ca448b3294a73ccc4ee4a3b896a28ea525d0bb216e1d34b7692f4948f006c53f8ad711362d9a51dc45f09f91d5e39e8e4a8d3b18843ab45198a32006c51d84350d3a2d7c54186d108da136c5848b6f0e2251144f3899309fa290c25b8aaf020a2c5a34eca3b0d39290e25c95da9477053432987568a331464328814d0a3605a430c45198ca2053428e95890ca2146428d85b5029a1d5c3704787aa3254d23bec5950e1e10d20fcc4e903f11d6e7d8900d06ce3cba00dc3a100351d6636193ae8ea31caca0c47458e5626da2f8c6d1275d09fea4392ea8043191430c401b8b2a10d43a8862100423dbc00d93871fa609fc51d8a73153a2ad439580e90e92278448790b5074e2a6213fcf6f0b2a10d49c38fd30042006c3a886210efa17c413f874913ba249c9c0875a84ff165421a87510c423dbc00d8021270e3f4c3be85f10e8a2774493938114f61d6413f477d8e5610d23aac62127ed006e3a886392866165421a8f6f0e1e00843a886210d3a5bac4ed89dd217642dc493872b148e006c3aa84e728a609c443d81bb03f218fc5a341f988e240e200dc01b09c2139c569401b803600940fc877d0f0e224c395851b0a3e290c4674a478b2a10d439580210efa146c012801b0f0e147c26984e9119e224c0fc8a4396aa282e39d86ae9137139ca1d480d9d360b8c17890668eeb5bc47ce4429885212c22f8ca3b148e4b24b748a62855720344ee40218be2004c3ba83a705621d44a2e84ed0c42165421a877d0f0e1cfc869889b00360094009802104fa282c5aa82ab1f363ec417082e31f8a595c74742ab96062bdc15592b88be317c41d58a4314762a7454a8595086a1cb41ca88d7257e2a8489f8ab494870eac52195dd074e009400d8013004213141ca88d7257e282c9438a4b14ce1d647764a4b949656845294a6781ca3bb2521c3ab2bba0e9c5778a431532039446b8eec8be3130c1d5875100260084882872526e2045c2f896651191296e12284e7299128fe28d85190fda02dc2db442d885a186251bc1650c3126de36887468f071cac9cd475b8da229ea3acd2a5148d1d461d587508eab2b8c54a881b15911d4628d814d0c32147430a873f0f061df43ba8787072a45d22cac14d0a36147492685950ea21d6c30a4595829a493428d851d0b2a1d544db464b8ad2160c75545958e6e5bd20a6ca3f029a10d498f814d086a165438d864b0eb221048d64595829a10d42ca88cb91b64d4a2cac5950e1a053497e84348b2b053421a924d0efa004c3c3802111962d945558a37022a2964073859514fe2b343128b5f0daa56f45b38891032622047694595a49a1df43c385190dae1b6c5b388910b2a22047854a37919628dc56b814d086a194c52d92cd2e0d296e0a68435124a42ec9f9811f0a3614748b54a37829a10d432996d6919728dc4654a3f829a235421a4a37829a10d446a814d268610d2465c14d086a29d44658a3b097249342b38a5b1d6e1b6c36a8a3f146e533453348cb829a10d4926882b1576232c36b86db150e159c5b74a878972136c312941f16e6249439792d29197053421a8abb097249344158b1b150e1894a0f8a83124a1b5485b88cb15112c6e55d8b1b166f136c23688ea9577053421a924d156a189455786db0daa29cc9ab8aba9637053421a8b37156a03949668b1a966f053421a80e701d24f72566d24d1dbe1d543a78e3521cd05360a68a75909e21347f9493982764a0a2cad3b516bd0536427814d2dae5c3c4158a7512722dbc5718eb309ce1ac42ca493994ea20ec395884f1056146c388862315ba34ac99f843714561ac449c89b504e609c408f81bb1e1249a45b94a75829a5c3c415883b166e2b8c566871109ca10dc35894090da229d259bc14d0e56213c415851b0a3a4cfc2738a2b127209cc08f86170e76165435894091f310536395884f2e1e20ac28d801b0a3a008459b8a630e2220ec52584e511a228ac4da814d029e185c39d926914cd0536415872b166e5c3c531883b149613944688a2b136a1c444279445029a146c00d80130a32147c35885b30b6a1fb405c969d16f12cde395884f2e1e20ac28d851d0c4e20ec59b84e511a228a45158a2d12c224e44c994892da21cfc30b811f2e2242645b257118c4e5c3c41d8b3710561cac27288d1145624e4a4496d10e7e053442784ed0bca146c00d80130a3221241d385b70b6608b405c414d829a189c3148b6eae1f147428c970f0c6e2114b71570f95d6212c95f4e4b8276392ab86c5d70baa3b92b85c4d92b3d5c1e5558b1510362d92b81c4d709fd41be7e5906f1fd55c06387874696ab220c5aa56fd858e26a2b7cc1931eed5ba69ca881aadab124475150bda8e642f49e1567f8e2612e484856738ba618b2afec5711d5954f64d889e08d3b157434e53fba26213f29b6c6dd1d654d560788eeca62703a477652bf9612509496451e98c421c349b68fd2a1531b847fe4b4795062abc5a386d1215144961718f8ea1cb207c98650a98e8a443c5f6493192621d127f0c4710a1d3f4e389871115693ebe85d93c49f331b4435c8a889edf4e1c39284d100420eaca2a4e8789e2078481c4e378a361cf40f193ad2cfd) (q (ReplayFast.packedGroup 6 0xa34008801905220a2c41f951d285602e241fc4f104960b7c0a890f50a12417a2d7c9b91536039c58c82df02a2004400c828b051a55d405e80d7107e0b7c0a8801100320a2c1469575017a035c17082ef0b5e3ea24dcc0e901ca2ac416f815100220064145828d2aea02f406b89b9107f3e1c1748f930b5f3be477a85af107e17ea4dcc2df00220064145828d2aea02f406b82e105de0cf47d48fab1df23bd42d7883f907e26e21bec2df01ae0544146801100320a2c00f87032a3a3be477a80bd1f6a16bcb588fb9029e175c1be89b92dbd2a1654282df02a2004400c80b929023a42542c0d7051a0a2c040808b2aea547423a8a7114f2132413380e90e462a12a40c28d05162174486547795da039454b4a7194e2039453c542d87625882a14c8831811506e04d8c16a833026c5ea4eab8ac23aaaa05c015001604528f6c73b0a96502a214c4ed0e725654761945f0496131499888d90a1e47b421453e9a7d209c2a04c3bd25f110061de847508014ffe38c80e711d51bd62ee86f50cd9205626c94cf27890cbe1978814a48718e492153f78d8a519cb8053dd838e1aec1a353d9827a42b29dbc4f3027609da9dac82b0c314ece4c9959ea763189ca0d537b8c4e1c44848536d8d8e148c38a8674a1733c2430c81bb105642e29a9c87307e94c7e3619700a5fb1b9c7fe49119222058297bc6bb0e8d4b9e31a8762a5a70ab49bd52c98e525c02962c72913ba5c0295fc8730cdd4ae632e81ed0d514a9600e80171cfd499e35d9440a26344c43a3524d89b611b496590b3148549263899444a3eb1cb49e251e989da43b28ecd2310cdd464626d8a3aa31b189c39887110e9245de4ed9175a16e4ba259ec4b916792486111892109f945ae85d874ca2c713648b0d5d304e1457e25c9532a1cf48947514a8f8e2e066c54750c5886651da85ac02f05c601749ff82c4a13302b40518026a077032c0248012a037430c7e9c4a104cd3e66a4a93808ff31c7439c84d104ca4a2c9dc91d90bca032c00947cf8f9e231c3fc81b89edf064422f949504a53bee01c87e513e6065477d4f57840e2b4a7aacff11e5e055c747450382b6140c12c48ef82f21034477891903a93cce3998f0a8bf314bc08685f89e17139c85d90b727e6234408f882b289d3bfe32b87290d0932ee9ae8cba9da71f4c1bc842705ad3ade3c887b30bb63e2a759c04d0bea14f43d588c88027004c862435780260d5a73fc0132dcd399600994808657004c1954e37802646326bdc0132035358e00994ac9a57004cb4a4c49802652da5c5c01329b12de60098e7e93eb004c4fa4b738026499a5b7c0132b512d9e00994c496cb004c9624b5f802650b25aac0132b152d460099564968f004c8c8414180260502098c013026120d60098834968b004c9db4b3380264eca408c01310212c6e00993b0962f004c9244b15802645da0dcc01303711e2e009878a804f004c013494b8f720174176802f12960b1458a845b012d2c563c98eff11f1252e02e879305da00bc4a3894b225223f414f8467012d0d661ac95d4961301745b88aaa96071ee4a8f4af78ad24584b524aef82ae457a575c04f1ead2b9617e8f548b2f0c4c2cb4ae3845e167c9eb86e30bd6179c3464add80d2274256bc071060e485a569c02f00b6025a566c17d044a010c5c54ac98f1a018a55dc79300c52ad610c95f6955f114ca744aab80ba4f62550c3771ac5018e1b3806322c52a760b691d29533220c6bd4a9586365a4a544c4d909721c4c541d4d304b128fe22f90bc9417064c12a460f8bfa50a48a4459591ae3994258451f8aae48e228ec4ab094a0ff21a1c295068503e600980f92d99146e009810123e910d621a8c4b08c2312221ac46708da35ca1e2c5f52c522322093c60f024d053670f8dff138e389a00dc8690789004e2ca84350d86004c0a68595086a146c28e873b240e10c44ed4013829a006c26d8595086a004c28d851f0e1e53cc43d8a8903d2282a4d9c4b520751df623a8f7a829b1df42ca89b3029a4db456e414d95064adc08f8a3f029a165435c8434829b165421a801b0e564bd451589b5029a146cb54874a9507220451fc5950efa4db45b9477d829a146c31e8619023e28fcad38a3f029a147431e95890036136c2ca843515061df435c94f2947f146c0a6863d0c32047c28e9589002628fc00d89b315ca2c0c23580e0951326cc4418ad2950f1cac97b4a83936622045724a7f896a4b9a53dc99314eb12e48434a7389e2078423a90389367092c0a6851b0a3a1cfc30a89b3086a5b1492649b3829a147428d873f0c2a188400990d31c6e1c3c395801b0e92276c85b8b5525e91a7609d93a68acf270c4d9401b803629cc56b84e70ace10d4387801b029a146c36193c9068e53cc08f81bb10f6220434e4a738036004c71b8b670ace10d438786b3288a276c85b8a728acf004c00d924d0db6159c5af4a73a54e280c5a8469da4722d9a009c013086a4934b648013086a053434e40138d86004a523c9892785004e00d8a730e56004c3a3874b0e2218845758b648027004c00d8a731556291cb7f4a73802629d4539846d28ce51148f4874a94eb481c26d89db216e4b2cb7f8a670e762a22533d46313cd298e26d88810e1e53ca523c9db21761cec39f8a4694b311b428cc713288a44c452140138e261b0cb3e8012804b) (ReplayFast.packedGroup 6 0x13bc09884cb08c22bca1c3c14f010a0544008801f06fa044c1248647051a0a441d6918f0022007c089828d05160e1caba940326b90e1e146828b0e0621747e3437d851a0a2c76a8ed705c23b620a7c08502a20a34008801905160b0476a8ed7029e0b941718ee31ce23be477a885f10a63b7476d8edf13323b920a7c085058238d40a784470efe1ddc3c4829115e213bc09884c515f2441454b8eed1f3223543898b0485830544008801f022613440a88011003e044c15f82490efe1ddc3c48291075a13bc09842bf8492191a0a7c08502a200441478291003e0d7c0a7811304920afc27484c309610afe0a89212829f38d428483ac810b05441be808501d20e1c0a794770796130c1d6414f870e0544160826b2c46021407280e9029e035c0088019057e3c7cb58815302523a0459a8a9f07ae16bc05d42bf870e0b0415f808487af03a43198b34857f0544135962301ae0a2c18d8e7710b2218415f81531d210b0604280e501ae0ffc9d6808501ca03a40a7837d01ae0a2c88282c1150a395a1c3c08501ca053c1be80d709de09f41eb838f070e0ffe8828a90870f13bc146828f220a2aa4273838687af03a406b828d051e51dc57f8ac5133a139c57c8387a0be5132160d477156e11dc2398aa9138e2a8a15fcf1b067a3caa137d4f90a0102160a7837d15da02142398477161a2c4c25a826f057e09f45638a47051a0a3c1c342bf829e0df4576808508ee2c4c2398b0d096a2c2c26b84f9131242ec15f93ad138e2c7215fcb0b29122b1a137c4f109de2b1c585822982520382042c14f02a20214585822909e22b1cb1181291e3d08a6146814f1f3e0a2c7c48e4706fa2bb41488409087a10ec87a8229127a44a44a289f323ba3edc90e855d0fda2c0c7de4229806a08a2042c28b029e3e2401a828d1f3e391c1be8aed0efe1ddc3c4829108120d7c2779451026210f40428947225208a614e914d1f7e1e6445f8fc2810b477416082bf1f6e1ee4042921d1f7a1674740414f86fa1dfc3bb878905220a2c223814f15da09bc11484ef071e2c4c2308b0d099604c41ff88b71cc508a60a78447051a0a441148ac7275a13c421e877f0f122242114c14f1616054413581292c460f5c53c822914f238e4008802309d243d426184c1153606bc58681911e290f5e0a78b0b02520544135962304de0df4576844701ae11f41eb84428d0f131487a444385163c6c1468f1d10b221144298f251cee3cb479480b708861e4c9e78f2288fb05441359623161604a414684411e5e07a44408b1c84df053c223837d01ae05441468291051609bca158ac708fa10f42778b0b2c4604a47958f1b053a44144a08a9b13fe2aca23ec14f088e09bc3bf878911220f5e43d828d052250ac56381e9231e1a1c585426f829e0df45768a79088e035c008802305220a2c13784e908ce2c34260847d07fa0ffc45c8267036109be53c822988da2c4a0a7c447029e08a4137828b07ae03944dc43d79c820cf472c426f829e111c114826f051a0a4421d80e502a2004400c802314e2188435e80bb07ae43d41258e3903f6152c9fc4a85903e2a1235ec14f088e08a41488a7102b203941478e290d7929c642c88571fe509be07480e502aa054c13789b9851e0a4435ec4b107af132c26884c5154629c422f8aa884df05440088019049238a47288ab10c6602ea114c0e906fa0544250822902aa054c1e5828d00220064145826f1f0e39f47c7831f017621644278f930aba3e545648f9684df0cf413743cb81ae51dca138afe84df0a340088019051609bc05d83d7064109be146855d0fda09bc7d58fff1fd61e4c031884f200d09be42c88451f4a3fa455d8fec845313c4277962309d20a34008801905163c6c78e833d1e560eb435e8859108a5b847948f251e5a02ec3c993f5279e3c842c88f22829f0394223828d052250acb228a910452053c8c78441153e21ec343414f86fa51dc072828d052250ac5488151051606ec0f48ab70e620f2c1fe82250642053c19e83d702a609bc49a910d0d7a10f443d93008d7b13bcb1188531e550f5e4298e88879703942608aa909b2491c138422986fa5914a3b80e5088e0a34148942b05162a8c11480b7155a0f2c11281e9045a2adc35e8f9107a63d321e5c4bb1522111c0a8828d05220a2c8c79623153e04a41928f1b0796296a114d645088e00440118229036e08e2114c0e306fa5914a3b80e5154608a4145828d088e0c84148942b152206ec0f48ab70e62053c19e83d71d1a3a2445b8e9087af0564429885f10ba428a0a7c0e51522054400c828b003e39f40a98f1b04de053c85d838f13125c2c554422985160a342238291285608140a88019003e0f541eb8f871cfa3d140a981591e363e3c0a7860b06be51447c682292bee3e422d7c28d05221c8c7c08267044a128421d437d81ae0df488285ae8c8f13a426190f486fb0df407280e901ae0a34145864713720564762885f10b2556c7ff833d1f253b16146828b224a3e92323c2df02a2004400c80bd0c8e2a168828ab08c8f191c40f8ec493730a34145890d1cfa214ca82437d85be0544008801913722b1c1be9481017229e40458e290a122a14a4a450989d2142487a549585be123aa40c151051a0a3c23a8479161a0eb458984ef09b212d427c905f870e26221bec0d7220a0df24dcc2df02a2)))) (q (q (ReplayFast.packedGroup 6 0x4c2c91b86ad01a221e21c0c11526b639fc1c09133000a0f5c479889116d22afc04d8b2116ae136c5a4844926d522461468ed705163b54313871116523b7c42788591dce3b941b3833b29262cc21c0ce7f000a04549ad913307ae0e04479889116622a7c59684d52cd523ce59f8b7c912338cc4488abf1552189c388955c91231c6425f881b141a249c479862713162da44b18b5687030f5c5908a9b16322c4c313890b2a450d860a88e891d1a39fc1b0913307ad0d860a88e891d1a39fc0029623022a4d6c1468ed71d9238cc899894706c204a459c8b31153e2c2c596872d2a4622449b5841123c10d8656a8acb15222b1c5689523112212e41b0936b08160e02746c011003e0e740894e8982a2588c008801f1d12044c1c3811d099e1c844268d2a9d13054408a83ad1cff0a3c14584cf10420d72284c28b051a527c42e8f30822b4d6c0a88011051e0a4400f84c50a124e1c1ca962314de0e8408a83d7074e38d476484b1128e14141be8b0515e238e45624e59851a0a2c76a8ed71d923b8c773836705ca2bc2537c8d7270e13143928a6f28a9390625c94ee9c73189c4784ae796922da457384b5296138a625b88149a57207c31b930b062e4d6c3bb87890c321ab41e280d101352e16268872517092d0e429885d26192cfe58c8b6315622cd438990b096532a6c58984db2a992c7625e941e84db09b45a18451167d2c36148828b24192c0e5828af915da2bfc25b87112d8526661fb848887af26641eb4acf88aa2bd2564c4ef08892aee25c8f6e956f1c5c0cd93528a13092c28443d991aa0f62559c4b526f523c68fa812911e12ab6146828b1f5a3e5c1729000954712e438c8256950b42b43bf8019004605cc30c8a8503fe02cc2ad4a85802200640f1854b017d29f6235966694f313c4ac14a718e2e064c59e4a4789b6290c59e89890dd24aca4dcc7171679266607280e71631251e59a8adf0252297a4a0c2431312262c4bd8927066e1ff2486c28d051610f245fc4b921cd224626c84d515a10ffe35f83fe907f1cac468478581ca094a3aec6e92bd11cde36297008d7b1c4c9d746878e4a098a323c4fd259e22ca2d7c381254116762ba8f8a8a1313b4343447d8d8a5ae2221c28d0032008c14881fb2b9e07fa21ed55b121a3ea41718f92885b222ca1643ff8e62071c8b143d98022007c9668317022d0f5e54d80e915610e1e008801f0226509408e42c1896a5802136c44b08ba2d3a0d7c7370c761d720a7c9132431021625e9606800b05440088019003e02140a781af000a21c41c3826d1cfe044c76c831f11523b8a136c28d035e0a441ec843b07ae0e1c040814f010a2c3413693ad285629f416083ff1652056c487898f074e2d0c209c4b709ae11b427c43ff829e06bc1eb83d9010a0e1c0408b0d04fa09b2160c0190046047c8b6426d85222b3ca878acf05222ca4160832509c6056c136890887b30f5c1c38081000a21c40d78085051613c42779687159e0b0459483b9877252221ebc87300090e1e0d7814f02a20a3414883870876463c278962308850e1e145814f051a06bc190800505be021400c8409070e3b5476b8ed91ce21e641ea802f053e24f44a1894511fa47742098edd1dd644d490e8ee10aba4f321c3c151029e06bc145828d0642004400f81170fda0a2c146832102a21dfc00c829110be0e444248387087a13c4b1185c3233d0e1e0a887850efe1ddc3c4921d085900160d7814f010a10241c383d709e213bc0a8962309420f640028777002200643c4801f10f20ffc22180bb0352044c76c8ee1115a0c7c771444382a20a34008828b003e0c8442f885310ba39dc986811287ff0a3414583ff0fda0c821ffc31f003e05440088023016e06c488281172c46128416f828d062e213446a809b07fe11f42218f9f1f4e22b47d4447d8d863c9a221c55d08861b0c7fa44438f26018c7e088ad1ff10ffe1459288800b128416f81510eee0a3400880190f120a2c00f887907920ffc089811704be3bcc2e7844322b6482c2ae85b10b3616b418b884d11aa1b8433b80051f0e472c7c64005800a472c23e8f22800b3ea47d08fa31f4a3eb43c9800513a111f68e58fc91fbe3f743cd80628887007c0a88011022e0a341458321103e217446343ff851a0044011828b220a06c4119832110be39da1ecc1512c460044148828b003e0ff49ae81131daa3b647648ecd07a60b021ebc387010a05443bb8011051e1e2400f83cb022638d493743cb84920a3c14884d109610e1e0a88011003e02147748113022e1344add42c1959e04a459441af82a2004400f8409010a053c239847b035e044c01185de857f44c428041afa20a0a2c76a87770022008c3c481af1d9a00e415f83d910f23ba215fc28d1dae0a2c76a82df063a0c6c7718e710f261ee402e90ce829f02140a8828d00220064145801f029e2bb41608447057e044c76a8ed705c620fc7388ac7290202e215fc151010a053c160844715da00441478019003e0afc41f83ad158e13bca408d2b29290b06576828d00220064145801f06fa044c08b872305821c0ca8e885f1dea214c98542c18022007c089811715da0a3400c828b2aea0afcac68b131de61174586414f810a0a3c1488387058238d40a78af909d21314258414f810a053c1608ed91c6a0e1c0a8877f0eee1e2414884f7075a) (q (ReplayFast.packedGroup 6 0x9d62fa900883ff1f142f98e8f05c607fc2b5926a83ff0cec80185f31d1e0b8c0ff831d1f8a09d42ae856b0b023f8c7fd90d70c26476c34b8677201a3d3c3df8f7084eb0cec80185f31d1e07fc18e8fc504ea0b8c017805d012e23e447b9129207e40441e98f4f2096163c29d43d38676400c0ff831d1f8a17cc747802f00ba0b8c13a809711f244a41e9829f0f2e214c804453b816a3f8a13ac21904263fec8ed8f4e83ff0cec80185f31d1e0b8c017805d0f42166429d858f0b4a3f8c7fd93df1ee21bb47a7805102fa07fc33b91cb22e249fc20489a9040a446c47f82752b623bac4ea853d21da06c20ffc33b200617cc74782e3005e14ec2c78fe30b4a3fec9ef8f710b321bb47a7817d00ba397c44c88f72b62025c77582051d1227548c581ff09e243d244cc33b200617cc747853b0b1e3f8c2cc80b48ddb0cec80185f31d1e0b8c7fd805d206914ee19d90030be63a3c17185990f422f3c0ac853b1dd51a4e6b490108b331e842b585811fc616647fd45f380da05a418f8ef486772c24775804d02ce0cec747806d0be615742bf80bd1ff60c6c8e18f231f8917ce0368167009a0b943dc87930fca27cc4f89129128a02d47f18591017a02ec18d8fc5228a019c78e433b96123bac0b380cb0d26402402682e50f721e4c08f8e5d1cbe0174017858312961bb4b478fc513e627c44fb835f2252251447e8087053e0b1404b833506760ce41d884dd1132259c48989650bd217cc4bc898b279e50b427c8fe30376083c0e4807904f63fec282858d20a23862584c11f1cba3c84747805d0b0605649f38b089e433c841728fe300d61e4c4e8900d109a404a794c31b1f8a22b47fd8f25a3863c8e45490109e43011c0b4806d05ca184c2c8900d017a2e0418d90091f8a1e9c8ad8ee89e3b3d3c1128f709e2b182c7f14eff8c263cba77cc6091fe13bc6304900c93ff4f4c804499b8f660b7c2ba927d13e644543c8859d208200c47cd83131d1d20261798e8e800317543f987b30f2220240008ef1134120263f983f9933627fc40243e9a37640347e2830705de3e6c022941720123ba42d385ad1faa3fc42ea88a9202248ac7bf83f907d23d3cae4803b066a240c88888089dd322b47fd4ee780e2011481548bb9ff6397c45688a720263f1480880c31f360b947d888bb0fba21842d94ee590c2404a76ec31b1d8b22b47e24ec1a0763d3a744c215041e3d3c81d8f709c731c5c0cd866e9c6b134480a4d2b88f222523a7c27904ee1be47e946df8e1641443a786de970317643cb829d290655e25bec7e3011e1b1c7604b7197da443c9334b6996f2511a5b2c4b922792d5e23088f296a712e44c4898b2176249c3a6820b04ad2d3e41589469693207c3269546967f1374a734b398d663bfa321c6fd0c8517e639185f8947f12d451f4a0b8e2e282a598c19b17012cb612590de8ac315bc2b04b2985e659e2404c78d10112c862ba959a84db09b4a9c4b11889a45fa581c72d227d2bce021940295cf1cf495c47f987961fe256fc00f25490c2e18596b695ab15a4b5243d189760f421e6c4bf07992b4602e8b70876f092c1db4ac78e762d92256c4d725dd0f06a0383c086af13241ab432b96be0caa1dfc4ad077d2afe22d94be95370044af04493892651e254bc0e92ab1137e26f94e295231204a9449478b8618e49f749418e765392479d3fb0e8d0dee26c96ca82d70a347d9828b1f3a0d9c79883a3075205a40b3816b1d223bb47f982e300ba4f9c5769005067a214c805411d851a3ecc4268fac822b1c644754005823a441406b83cb022a4d6c1bd8b6911e613c42778ad5166200140888e3916c523ce08a837b169e4d6c5b4865f8d8645e220fc883083d0dee08e935d03120f2c269811526b60dec04d8b49096a13fc4c5896d170a21c42848b5709e213bc5738b388a1311241d8964086f70474268872502a2007c32f826b06f651541c689412c46189c1ce89470a122bfa1bdc11d0796441432f826b09a21c9408a8111062e001427a884d06f634aa32fc11d09a223cc4a0862715220c5c310884d023a0f2c08a8111000a13d440f872504921ddc00880230f12170c39f930b246e1c2c902854b0cbd2a4608e84d107961c940a8877f051a1e24145801f28aa2b7c95884f111262d4c42e839d1106400c57f8a0da1e23ec24a0c11d09a21c940a8828d00220a2c00f894128aa0cd49588821119245ec42e884d10c20e747e594a11fda3e3c7f5879527da2bc4416968492830474088800512822c444b1c4b70e1e524a4a0c455219a4baa479c11d0796134c1c684f309de2b1c568959f07af4bb44c443878e1e42421c0c4b909b21cb4b3f84ff02aa531a1b0c7132d65047608a935b02a200441478291003e04741c6811306c20e1c1eb8e3507220e0426584b109a613cc479862715be2ac45448b6291e70a2c76a828d1dae3b7c581885f2241224638c86272a461cac9ca4387823a0e340a88011003e044c899438185160544008801f02263b540028381090e0df21c0caf9152e2bb457a8af32a7212e438984d507622504a93436182a2004400f811305162afc04d8b491642039476a8391052a2c1208ec11526b605441468011051e0a4400f836104960e040898387023a3a3426788210e4243cc258884d10c213c44488b3901362d5c5829503090e53aa448c7770f12) (ReplayFast.packedGroup 6 0xb4028801702a63f8c03c9071033e427c0d883ef1fe23d54b45914a833f0144838909f03620fbc2f785eb04cd054e00b805d0f7200bc029802d209640443c78571189a015c7f881531e5e01d47b881c1127a49948384153940e40340cf8bcf02a60aca0cfc15102de4594775833d1086402202bc7b9005e14e201ac28300a600b4028830b1eea1a7c1188fb11ee2015c036807301823cbc7f185132d2605b47f88eeb0ad22b540638035189a26840df91d680a700b416f819f1f8a014c7cd82f105ca3a3c1858fb080a71ebc821402d8b32400c0168fc50416014c0cfc2ef0169014e0168fc50b32400c791820b00a63f8c0168fc5033e16648018f4f23863a3c88985712d2e24fc7cd420b80a63f8c0168fc5033e16648018f4f0aba169c74782f300be08f2029c19f0b1a014c05ad1131f35014e0cf802d1f8a166480180531e4a3a3a029c053005a3f142cc9003016a3ec4115894a816b00b47e28f4f042616648019145127a245c0cf858d236e43647b8867700b605dc0ea840924120e4488b4053805a3f140cf859920063d3c72f87b70f721ecc7f18fb1201a163457291b721b246ec1bc8f9b1ee219dc7479117228a016c1038177081239aa016c599200600b401cc7b70cfa3f8a016c19f0b32400c7a78e5f016a3ec418282151d1e00e40168f9b00a61ebc8148ae520563cf41588fe300ee01ec77583490ae23cbc7b88ed302a6081c44c4039833e02d47d88305042a3a3c2cc90030f260bc41058eeb058646fc80682a1007216342cf8fe31fe2017c4e842a18b32400c0cf8305042a3a3c1788f4f0542160c48c8ff1225217bc6b493d7202100e605a8fb1060a067c10a8e8f058646fc806859920060bc41058eeb22d240243f987931e9e00e41418afd2a3e27cc89489eb1ad20a7c4329011079258a2161c59920060bc47a78039033e01dc03f807b1e5e3f8c7b885710f7e3d5c7f888f90b3e44a48688692842b011c2d38237202d082e05a8fb1060a067c7a7820b2022470c74782150a7a3d5c8e78f711e5e3c5c55042158b32400c7a782a10b0624647f891290589082e05a8fb1060a067c2cc90031e9e35a449e891704160a84747804704290a862ae83050ae23f8c911920921b247ec7b8420b9e9e35a44a188fd050602d47d8842f1d1e3d5c64890131ee20814286922c816b16648018f4f050a082c7cd82e5058610bc747805d054201347758601202235a449e894311fa56c48e78ff11e5e02d478a460185420134775828504163e6c2cc900305ca0b0c2178e8f00ba067c7a78e5f0a7a56c47ab8ff115c63dc229ec8f922520a74804853b916e404a150c28504163e6c2cc900305ca0b0c2178e8f00ba3d3c01c819f1cba14f477582a120221eac902858d0b3e3f8c7f8903d0f7e2b44ad842a180ba166480182e51e9e067c6b4893d128623f4ad88ff10b3e0a8429d453d850a082c7cd859920060b94161842f1d1e1e4c7a7853d202235a489489f30fc914f62cc900305ca3d3c01c819f0f5614f490285ef0b1a3fc47f1853986761efc797442f9e9e00e40cf80470b4e470c18d9255046e48fc05f8a9d15fa40447978f7100ae3bac6b480c722ad0b0e1058f9b033e1664801822b1d1e011c18d8214845715742cc900305ca0adc02e85710b063f8c7f882a1009a182477582c5127a251411582c2858b067c14e89fe854314e480482a1067a0ace7348eea8543166480182e51e9e00e415b8087127a251416186090457182c3ad420ba7e2082a10ac55d046e02fcb4980731fe215a47f1420b8f5e067c2cc900304160bac8ad8e8e8417014c3d783110562397c159947d0a0a3cf477591872022067c2cc90031e9e082c74785a70746474a105c78f041627e4648420b840a081c246842f1ee1067e2cc90031ff60a847e2822b0b32400c1058fe305423f1433e8ffb033e3a3c7a7802d1cba1e4c17882151f6201743008a3511f223dc0dd9129128a08ec14f82c507921024244850d202508562cc9003033e3a3c178879304163f8c1508fc50cfa3d3c7fd82150b0a00b491183051ee208ec626902500b6162c1bb89159eaa449a33ec7b90f663ec4806807f0adb0c148df42a18b323ba4801420b9e9e3fec0cf8e8f0b32400c2c2805f04163f14179823d933e5a5a105c59920063d3c7fd819f1d1e082c115cf9b00a6461c47f420b888e017c3db853f042a16140168e5d0f260bc404b88f911ee404c894914f0a1a0a7c2a387fb079219ec51a8fb1060a10cc243419f9ff616648018f4f008e259c7cd87930ada25947f187b7115a3f14809831b15de14344d089a5135224548948407129a2c240cf8f71045648b42468fb108120b948ee419f80720a0c0bb8069041619f490a823d08120314246848701660f24150819f066a037412881131dd52c267fd85992006229c8de901095df166480187b7008e1fec7b88f751e76168c0b489d59fe22b5479749659ff616644b290028adb011c2cc90030aba15b42bf8fe31fe201cc0b88edd0179259e2cc90031ff63b1406188fe92cb496c47fc8a7202109d613a8eea9133408480647bf8ad62bba30ecf590c39024e02c809311ee453c8b990211f62475480646ed9e5e0164040807f10be3f8c33d8f550ade483a2d2c0811ff63cbca4c8eeb02a60f4c355867b1736217c0b9459990ba404a1e9c58f2225))) (q (q (ReplayFast.packedGroup 6 0x3fc49fa80631dd6378c79740658b9e166480180131faa402448185db1fe23bac0b88861261a046202fc2db2019015e009802d1fa9014e8098669006b22dc808402d8cca3d3a015d1bb2019004e0098e8f006a400c015830f1f6100ae01680352006476c7fd80131d1e16a40158fe3056e01ac3e280531d763dc433d85f3109218743ad9693046215247e289a908220b1a029c0352006004c18f8e8e806b00ac7f180131d1e00b401a855d00a63e6c02b805f1346241c0498f2f00ca02d4037822515e62a040a88eeb018e04bc1359277223619dc20480991f620b948e5409980563f8c3db80350aba024c79780131d1e015c01680b515e605442d18ff100de014c7cd822515023bac06391e706be01943c991bb218a026205ac0131d1e00d42d1802b012602d479f8fb0816b00ac0098e8f006a169c7fd867b1ee2017c4d4894d00ae014c7cd855d1fc600b41728ad92396229c7e28409202208c41fb848a813340341f489d08127014c7cd802b1fc6004c74780350b463fc402b8793005a0144036833b02d23ec405c8af3237608c47b8900d07d22b7202fc05700263a3c01a85a31fe2169c7fd855d00563f8c3db802d0ff62b547b88f2f02d22bca02bc0131e523a3a029c03500263a3c0168053202250549b983fb2456044405b81b280a700d40098e8f0b4e082a015c0131d1e3d642c880352005004e029900300ae3e6c00983d31fc5004e01680532006015c7cd83191f8a397c028805f1ee20c0c7d882e700ba0a148ed8ffb04320a2c0c48e5d0a2615bc0498f2f2076004c77580c5005632444718ab524fe23e447b8679120225148ee840f081605ec889921f0b42173c7f8815901e603d425f8325093d024e02b8f9b00a6400c72f802d00a2017c7b883031f621f1418c8fc505ce526442f8eeb1fe200ac3df405f805a014c80191db1ff6015c7cd83191f8a08640408e5f037608fc02f8fe313de3ec457580770b49017e01680532006476c02b8f9b06323fec7e2858f209622ac8084057805a014c80187a100a2015c8248fe280af00bc01680532006476c7fd80810ade015c17182ed1f623f148fc83091e5e217c7b88f55041e1bb40494057805a014c80191db1ff615bc02f853f005e015c7b8867b041e150a02bc0991f6200b4029900323b63fec2b7802f01020c2403d8fc50432015c808904b0b4247e47978f5501250266016805320061e8402880991fe216849024099805e00b4029900323b63fec9ef87c51ee21efc797807503fd015e3cc802f1e720f54176924e80a700b401a8053282a404402b859f0415015e0298ff102fa487c7cd405380ae3ec40298fe3006a1574040802d0a5a054c7f8817d1f3602d40cf807700f63f147978f551ee22b548ae809882fb015c7d880531fc61edc178802f0f7e3cbc03b80b482a700d42ae802d0b3e17bc2f68ffb1dd640240a98f9b05e24c44102820f02fa3dc20a9c5eb0bde00d42cf852d00ae3ec4040802d00a202d40cf801700f608fc50781b080af00d402b852d037e00b40a981c11f35054e0a988fd13ee0bac3dc80350aba547a02bc2eb006a00b4a0a9011114e3fec2c6859f243e3f8c7f880571f35054e02e82eb006a1574040802d041a3e6c0178aab012e081410a859f1ff6083c7b8815302fb05f402885ef0bd6283c8a042159fe20cec7aa420d837e00b43d781c18622410a0dfc2eb006a15740168fc512963e6c0e081bf1dd60d4c9b98f22838300b447b894515b222a47b8901102fa50549b98111203106fe015805d0aba56c49e681be80a701fc02941bf9fe2167c7fd419f85fe410a05ac02d00a2397c05a82f305e23f148158f9a816b014c7f187b7051a00d42ae802d1cbe02d480687d306f246fc2b682fd1f8a3e6c456802f1ff6167c7f887bf1e5e067c0a881591dd640ec13d82dd2305067e01793c0816b014c7f187b7010200d42ae87dd005a014472f80b51ff616ec4568fc5060a40ac7cd819f1dd606fc7b8820f0ff6457456941bf851a00b4028817d265e10cc16a835f028240cc797419f816a3fec01685ef02a7505447f40b580be00d42cf8ff113a240f43c6827480a70a3401a855d005a397c2c6858b1ff63fc4029900d0f662b947cd82f1005e547c4fb88fd2d6a3cbc1bb9025060a3f1410c820d19223dc481d8eea80a7014c2b68fc480a700d42c68ee8806b00b48259011115202d47e2803500a60c147d840539f8a00b48259011041600d418d8e8f00ba1ee40a98053005a014472f8235213e4b7c80481bf033e17bc2f385eb030205f477586df1ee20a749888fe3038224f20a9c035005a397c18d8e8f0b0a15c42c18ffb1fc63fc411a819f213e06042f385eb0dbd00d60168e5f006a3a3c0a98fb1042a16142b885831ff63f8c7f8956921b21a243058609084a427a10ac1531f620a34029802d2096404402882150456427c90292df0ede1dc4373871b10e638dc6ba422b805a412c105901082a700b4825901102a6085611a820a82a700b4825901102a6082e4538ffa82a7054c01a8e8f005a014472f909f240a1dbc10585710b063f8c7f890530ab5082e016805125be402484f80351d1e01743dc80531cbe31340df819f0bde179c2f581811dd61b7c14e8fe3127a07040be8f70837f3a3c02e87b9005e014c016904b20221e3c7f8833b1229054e01a8e8f00a6) (ReplayFast.packedGroup 6 0x28cc1ce84d90e5a1b4452284b70e1e23ca015c7211191004e83088b720c9003e0bb806111b9003603080c7240500060098fd50b32400c000855d0ac615d42be85791fc63fc47478ffb001a02642cb8a0c801b166480180131faa00042be8e8f0aea3fc42b18fe3001a165c7cd400d801a3f14000855d00263f542cc90030aea3fc42b18fe3006a15e47fd857d1d1e003c11682331ee23d3c8a2893d128a019c04c8fb0801f00347e280010aba004c7ea8599200615d47f885631fc600d42be8e8f00e615e47fd809902e23ec490580bb1e9e003c8a2893d128a019c7b886970c1645b2006c5992006004c7ea80010afa3a3c2ba8ff10af23fec2ae8237152900060098fd50b32400c0068e8f00a63fc401b8fc5000223e488a96752012404c45b8f22800300dc7e285990026003401680530b6e3fc47ea8e8f0062000480187912d6a2ca47978f71007201747d8828d0fb20ddca6d802b05fa40347cd87b31336175c3f28eeb13e640ec89491451e9d00e62cc802d0026003402985b70b7a3a3c01b8fc51faa400c5948f710d2e00c40008ff12d6a3cbc04b95b1040a084c77584431d8100de2cc802d0026003402985b71fe23f5474780310002400c01c805700b227cc4fb911511fa399cb3a892d012a173c8048eeb006e3d5202cc599002600e47ea800124fa400a029c63d00590116a1885de8077425c2f2402b80b23bfa006c00100263f542cc90030f2200348048ee51fe2175401587e50b3a24144f88029007600f477589451e9e3e6c0b6835326e60c4c79b901115e60fcc3318f711f8a3fec56c82331dfa3ec2015c59920061ee43d9802b1f610036a0b8f9b001a40348dd80931f6100360098fd5282e3e6c01e8001005a166480187910f663e2c3f285cf13e627c4894914f0c0e4fb419a8ee51fe22414775804102da378caef81171e5e007c8f780631fc63ec42cd87d9060e549477e8ffb05b213bc453866506be40447a788310f4a08c456687f10f1621b421f40018002402400680531d1d00360228fb105be16648018e5f05e60bc47e2800d1f35014e0009009008a3ec401682df0b32400c0098fd500e2014c7cd82ef1f8a22ec2cd85ad046e3f8c7f889e31dd6288c28589971e5e453c1bb9229218a01a47b84053800202d2022c59920060bac1728e8f282e3e6a000c2df005a004c7ea8599200600047d882eb05ca0ba47478f9b1f8a22ec02280c3046e166c2d689d920223f8c7f88f2f0a163bac1a991a70cd20fcc7a74001805a004c7ea85992006014c7cd82f11d1e22ec8dd859b0b5a40347f180011fe1014e016805b05be004c7ea859920061e4472f8053237e40343f9902b00963bac29585db07f1016e2cc90031f8a0fa4404405385be166480180131faa397c00a800b00ee01c403f8f2f1d1e3f8c1798fc52052014c1a983491dd63b4c02f852a80a740a415682b107ca1dbc3b8911905ae0ccc213400d8f520d54a0082af001a002c1f683e5143a44643bc8333084e0b5201bc0131faa1664801879100ae57bc1ac91f31f36012477d8f4e805b3b9401640358b32400c3d98ef0805b404c0168e8f00263f542cc9003006200dc88a8e671fe2175c77589032012014c2e7879100b640343d987e513ee23f4b5a8f2f006a57bc7cd4035a252004c7ea859920061e4414f88730069014e2cc900305be014a02dc0131faa00b47478031006e44542cc90031fe2240c420900880a70bc41ad8f9a806f00b474785992006004c7ea89a1140a00dc16f82f305d60bc43ef8fc51f623e6c0298e5f204a1f2c1af837906a20fb4806932510621fcc804405780ba016c7d892231ee1014e9cf8fe28073166401c9002806f27cc47c80131faa166480187910fca1edc3d98fe3201a004c7ea802d1d1e00c42cc90030c263cbcb5a8ef8805b00b42cc900300ca3ec40098fd52376396c8068eeb006e3adc80480531ff6229c043405380263f542cc900300ca3ec48dd900d005a396c77580371d6e40241838071242e014c7a7402d805a3f8c0328fb10b32400c0098fd505be03cc7cd82ef1f8a396c77580571ff608dc92a9693017d015e0328fb10b32400c0798f9b05de3f14185805681e700b47f180651f620c0402280131faa396c4f281711dd602fe797850b1fe100b60328fb121b255a4038828d00263f541838e5b204a051404c8ffb017e00b2062c3c3269d02fe0218ebb004e060435440999cb60c1c812814506ea0d7c90484090fb2497c79790d90cee01c4146859920062b5c34b8f4f1ee205dc03080991f8a4f1c10483c303aa009c48c8045225245147cd40999cb63bac06380131faa00dc2888e5f1dce474c7cd81510506480a032c599200601947cd804501320b7c1748fc5018640440628fe300e602fc11b820a818b004c7ea80651f3616648018099282e40240628eeb0a56265c8a782df008a0ba47e28f751ee21ee43fd8ffb23a649540b889d4818b01947cd8599200602641748fc50186404454e820a813301947cd8099016b505c804409980ca3e6c2cc90030f72004c7ea87910fca27cc88a852b1dd602647f1831302da5aaa04cc0131faa16648e3900280cb166480187b900263f54172806513e649f2043c53b202101962cc900305ca004c7ea803d2252021c19a91151cce0194049c59920060b943dc80131faa1e444228859201a)) (q (ReplayFast.packedGroup 6 0xf52207c715081717742b3866c87f31c7c39a88db25cd0fce38e88d90ec10fbe37f830a87db21cc18543e991aa43921f2c71d0ebd0f6684f8fcc87ab1ccc4bf40b5881202d21e9c89500010f2e4c0866c876f01cc05d437d834208521bdc9892c210de622988be86ef136c1ab437590e62a3a1adc5110a2e1c5c0c996dd2b8d02d644a80b486af145c289835686b35514965435791024b2c397954486ab152c40095511e12196c32e88472ca207fc29881b686a725f4af943518a965a720e3c73309ce071ca1d434988da290a19dc54b0d4a56220e3c6bf126a44340e34333816605ca195c54b2171071e28b8513038e1a1218cc08b08c6088a187c4c122dd0c2e33886eb0ce90c26236821f251e22c2181c41d21690c06793912d00010bfe1de92e3080a11cc92c414f89b60c9425b814e85fb0ef42b242e785620b968878b1c85bb1bac37488810d050b6e4da8736858f115422d844f18e5021e7da8fbd0ac63eda01cc039010d0b160d082828587041c2688725103e56ec5a492e10bfa4e3c38393890b1a1aba159c4c323d10ac63888750855f2084068930c85431344a42429fa83637ea14ec4cd04cd01ae03596fd22e50a461488195033630aa148cce1032631d2002c00516d10a3e002903a851b001484c428b800a1f3a141c0050a3503e600280f8850300141ab427b800a0caa13ac0051c6d09b60028d7a847b0014624422b800a2e2a10cc00516f1085600289f4842700145b9420f800a2dba106c00516cd082e0028ac683ff00145af41c1800a2d520dfc00516a106e600283b6836f00145a34141800a05020d8c0051069067e0028b4482fb0014599417b800a20420b8c005163505ae0028b1682d300144e94159800a06e20a9c0050f15009e0028026825f47ac462411d852a261208dc26104c6128408bc6f90bc9044e39088c081eb193c3b240f38e22030e25a9492817f1ccc72740b982523b2205ac8850001026639c80978e3a194c8cd40958da244f2049c4c92d15021eb868eda80cf041c391873f027a406a032c6c32791017e31c810726d100e6837970d1fa100660bb80330019004680282e51f650016002828d0516019400c801102da1dd2008d1050021008e1709066803f41e482e82e520610046008913300ca00140b680388023007c00283a30022046c033839700be008c54f406780323bb202fc00507460e5c0118b0b01e22cd2011c01900ca0014146828b1f663e740b582e5201e2124802401980ce019402f80050c8a0eac1d183a9072e0a34145884d10ae217492e808702da490c72c8aad2942527c0118093012a025c04c801906ce17647c3833d16310266585966b1669025e26b84d915950256002839715622a7c2ec801881272c4c55480f116c5008e008802304ce098c25084c9141e0a34148828b044a08c421d826d0e05021e42e890d00c9019e002966300ca017c32283a9051600e40b68a8510562134424811d1f3a0b948024065800a0eac1d183a9072e2bc45768af909ae12dc0328067131213ecb318ace80cf019439f800507520e5c57883a315da0c941d58af9096e017c32290b700ce021c57a8419254e20ac58086192706186c2a5966f15fe190c57d8a77160a1b3c22987112a91021e03296630009019e032800507520e5c578805f11aa2c14aa092eb16024a0c57a406580ce01944c44067800a0ea41d58af907462bb425b83972e062bc2032c00500ca21741d48ac5048a0e5c57883a315da0c941d58af9096e135c85d90b712f61ccc26b88d1105a514c43387bb145e0a34140828b00ce576420d812d06ce04ac0bc8f871f521e4c3b6898311d20a5c4734065800a0ea456283ab15f20e5c57884d707462bb40b5959f131242dc99e405f80ca001409e811f07560e8c1d4839700be2bb4562837b00cf57fcacf4065800a0eac1d4805f15f1018e4068e9b203e0bac82a405f800a05a401cc28d051600e202dc73f23f901663968814806b42dc85d8733006a09c202bc8830001014e4408000805b06eca6e4019851a0a2c7ca8fab1e560b941b38fff1092401a002d35b000a00641c88a49074e295c1ce8a4500a6294402b8a3d09ae0a34acf8989217642dcaec9453037621ec220847b0059015e0028a571492135c0298a5109e20f2c51c8e8d226659ac52f4053896e001422a888322aa262485b96a100a500de97590b314e900d696d9452803300dc0028a410516015c52b8019099e132c5228a4d08ba43ea00cc01900b243d200cc037000a2904146801100320a2c12587051c5600d48ce80bc80b3001402b8a57006e290402c803509e613c45248a51057229443bf828d0f1211ac44989ac806b015c01b800514820a340088019051600d405c96e480b3134c002805714ae290446a92cd07b20c5c522928b08d6297c9b58a3880af00dc0028a410022007c1d0938714de29140898a5f147203c41be4053a6b629aa01bc28f052200dc26285050b2900de9ad800514820a340088019051600dc05c8039887a21743ba4037800a295c223800514d600dc51c870f097214044c5892704b2035c73f8a45103644cc52f40378eee1e2401b4035800a29ac51e8a5709b2001452087770f1200d401bd37110f22e1201ac005147212e401a8a4d161a0624a7740358022008c1e4845d033606dc7a4402d888e001452b8a6b147a) (ReplayFast.packedGroup 6 0x1b0c9d7834729e644f460381bb10f607e460745958d8646922c7c1c706be139c5328389181e12e427f8989131642ec49395d927e655cc00c8c1d1e66306455180ed02ee003200cc1c7003242aa2c6c47f08e22e6c9f18c068b1724cc51294532bb215c643d81bb03f115be9988c1d0e564c7c4ee892710360e845f14517a2fa485228aca7b13cd109626794250a6a501c3d588c287ab1eac29a435b8d6214aa0e3c35b0e56071c38985170a2a090c361862c86b7071c9ad83d516d6109454686cb06b515b606b87ff248515a639f813d0c7247f2212d35b07aa2dac26d81c7084a1ba4399872f15d22e0cb37950114da2cec24d809b16fe2d2c29cc4610a2723ac288c0d7226510969ad83d516d6071c25c84db0486145c28a84ff13121c5c4bf43d5a6b6071c28885170e2e1094546819307aa29b404d8b4b271624a44e1851287ab071c9ad8425151a064c38b85110a2e0f544df85138d9619b21ead35b07aa50cc5744425a6b6071c38b8425124a4e2c5a5809b075629b2212d35b038e090c1ea8ae9084a51745c144df8cb621ba24dc4d72a9910462a585c30c66561a0e3d35b082215a45748ac1038e1b2c35a8a8d17064d749b884df031206845a5849b10e614e42b644df88224d6c0e386c716ea1ad45c186cb151a15a457484e70e662b04358910526ba4dc40c481a1169621cc2b68539022210cc26f8b230aa608fc25d86ab088e21ec4678a2512da144c1ef888d07622d62289d35b08222d2c43981c70d8e2dd456084d10e4a1ac42888513078a16e4842841d10f115b6288851707aa19ca2b4c41126b62b040e386cb0d6a2a345c1935d03c6069c0d0820e826b1c8c32482490b861cec8f685f90e1604d409c865d004d0f5612283d48acf035c2b2c1890d0d156e39e82490c66170c8f6870b0bf219740db4549a1d2142229dc559086514ae9c493ee881f17bc9d4425d89a209749c6840f0d0d126e0f3849a89bf028c24dd105086703f40868026885f0a0c882441d8f3e1e7471a44118d86071a08dc11b274a069c0d084428677233c468887b10560cea08dc1e327464e9408d84a7094204dc132967b05050b7632682c284bb014482592df1c69071e0e382dd26ba1cac0c485110a2e10ca0e3c2dd038e09721d2c73d06ed097e26f8979083909769ad8b8304ba097c546846d08de119c5b58b071696026c1d28a6c84bf1c9412e935b04be43745a5425fa6b611842328b6b074e2c1a12ed35b08222dac280935b04ba2ba426887250e66091428b8515131225fc29c826726b60974574841116d6139c0838a6d01364d745a5818904bd10469ad82490a22130c2088a8d0e4a4d74882842f1f9a3eec2fa850d261910be2888513046a3edc7da86890d1e47c47594411a6ba4d6c12e8ae903124d6c2888517082219b429c931514da026c1f68b4a88231ccc122935b0a2e14544df89c9217625fc491853904464c54536948901162cec1c78b0684bb0974882425f8a220fba12ed35b26ba4eb45ac873d0a22144c12e8fbb1fb63f349ad93ad16b2012412f873d0492220c00087d50d36488435188930bd238d413c89ed1042110c150425d84ba097c124935b08223acc2fa935f23e238d4536865b0f56026c43c44118a22144c7e4869500ad103e2fa8e3487df12d443983ef09f90f2e39e8eb509da44149ae828f0bc90dde392813d04f2406c9dc80f7033d0d6632e81ed034a46ca16ed35b15821c3c9ad8ac10e56145c28a849b038e2ae49ad8ac115264eb49d78aa4838f0b741bb8a93038e0d645018aa486ef0b741bb826b085d0dde16e935b0e1e2b0216ec2dd079614e49ad8b7f06ee1c9428885152522001c20780d7138a26c42f187ff0a55103e288851726090f2e0e382dd07964d7439485110a2e144c0c481a7034214e433689bf13961a140dd85170a2a083c570824512fd0f2e16e83cb08221ca428885150c4e1c4420791048823298438885110a2e4d740c4866d13824b121acc72f0a2e144c1ac440f81ae10421e5c1c705ba0f2c9d485390a764d7488282c5013a062406b85110a2e145433689c51362150c570840f0bc6188431187ff15b604e4986854f140216da2a1d35d220a03dc29ed3b906f914ee9ae81a103124ee49ad85110a2e144c574866d0a3626fc5ac89cb0e5e222c3414539a6b61c3c38a8b7e8a63110c3a7452b91ae4c321e5c2dd07961c3c16e83cb0e62510c39882450a2e14544bf43cb8e6209149ad85110a2e14545bf935d0e2a06241e54443826e110a28dd3a7093e110e0998026837f13b40df435789e6050413b42dd838e1c8c86e935d03120d5c16e44338e1e110c33642dda6b614442898b4b10e60b74219437786ee2daa285d35d220a4ee407e837c838f071c9ad8a8d06af1c3c1ab449f826e4e8224dc2450c5910463a1953d0bb9071e9ad81c708222b04574849b26b6144439284d12752099488281890bea00ac438830b137e42dc9538b5909e243b224dc67726b614443708fcc8823104433b849a88231c3c208449ba6b614442898e531c9a1b9472444238572108a221c9c122a50fb60ca83ec881f144428b8515081d0b7618589bf13960b7221fc9c1061510ce35a83578822126c1ab442f95260914208435989c2222c1ac44258a2e1454397897e883b289ca2944118a2e144c28a872f110227321eac5170a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ba3a7c72d0e6347d4382d0bb0dff276c98f406589c604a403246ed91063752375c8611dd91b964418e108dbf1b7c07480e719951b7e6df80e519fd1a8e39688f523e91a7e094846d01c11a5e0ca821e80af015c64141c788a64ffa007c1c7001d00360e3800c8d27071c4724009838e0022347c1c70ed91a160e388e88cfb071c470467b967e262233cc4d909ae34ba339c8db1dd919c63658e38807300e483746699e662492332c08d2c75198e290866a8ca71ab4068464f8116190e1ce8d828c67172cad6461d90564a122f6c72b0bd918261d892c28c03015c70a45f98e5617a22facffd0be721847f345efab3e0b6c4c8438187022a222f6c4db01290f0e85b945310f642ecaec81bb08820b3c3f483c3086517ae361939a8bd31b149cd45e789ce0914a448129064a4adc43d95aa8bb7220c6a145d99106169615c906880f74d1416a807b24f116668809452851f4d741479104822f564c86e933503521bec07d8213022e129c0c382148b1f03ec1be44298e4a2c921ddd57d227505e60ca92be814b02940bc8bc50e5630742c780a50e5630740bc8bc508522ec41dd952d181d10a621487f88b1f2e6c95d8598885313c42cc43bb814a05e45e283490e563072052c0a526b630721a4c73909da131446c84290f0e0fca159c4ed0e7e0acc15090c2814b0d240bc8bc50b1e303c38783bb173602942d0ca672889163e3928179178a13b446b8399164a4a449bc911d17a648ac5f1964917f913ae26b91388777280c2cc434987762ec446b8c0f06921c3c27585db17c50d2626d84b902f22f144ed89e7216e264c97592f509fa0d24b088c0710f6111c5cd8e8717f91636410873f049643cc39091330b8618dc2fb886b0f56043c0ff827b240a153491b44eb89b605e45e284eb183203c4b57936b166e2fc422a8b9b29a2301a275d13301ae59a43fe43bb877613ac1c68bf089d70eeca128c19176213ac3108623182a145c5fe856fa7160d9649383648a2f2d6c41095b710ea07fc13d87e710c513ae27283bb1042509460c870f176215bcad98c0e87770eec6078be30e1e2ec426d84eb18324dac40d8925124e42dc4ee92f5114a1d1a275c3bb181e136c5d8831709962ff4256c19b1c810eee9c38be30b4a2ec21b2c9dd263d0a6e4c889b5263d05e60bc92cd183a0a6c60783650222306438883bb17fa11de25a8594877705e41b288211c6a0a6c607873309ce17642ed887510ee301c4ed89e704f642ec85b89932bb2233c28081bb10f6111c2358441059a2f4a1b2c1c70536303c0bc92cd183a13ac5f8873309ce29945d8870f0972390489e84ff1312262c85d90b7124e57649f988d104b205dc096812b06ca00cc20d851685370e840bcc1c709d62fc439984e7048a29945f1832508ee303c25b959f1312262c85d90b712f6106c4a995d927e6233c4688179023e04b409587bb10ce20ac416858d0e4a134414d83bb183a2354a2788c718321ffc256834101de0a6440e43bb97c611dc2d0429b838e29941dd88e711d2260c14d8341067e200c06b9133183116360e3959f132226d44c58927096e29945d896af1832513c60e8e410e1e492490a8259123203ac470447789d62fc45f183250e6609142c692bd183a163c5fe84bb0bce2f8c2c684eb17e24af460e858f17fa12ec46b930d0ffe0c9423b895106820a541d38bd288ef235c2c6937909d62fc495e8c1d0b1e13a45f18bfd09760c94273824512f60ebc3f4847708f24efc5e980a5052a1b84827458fa70e3064388872521ba163a2c6d3871832235c5f1858d1761106e2738245217642dc20d897a8bcf091c60345dba59a4c7c60e45d9a59a197c60e45d7877a11cca8745a59832163608c935489d71ccc273858d17fa13ac2d28c0f096a13fc4c4898b131e42ec85b895312da253caec93f3119e23440dd811f10f620ac39284d10bae30742308883180e55c487c8bd3056e16a49668be28baf163427585a5181e1ccc2738bfd096a13fc4c490b711a220ac85d93f3023e57640dd88cf131e253c4c5896d12a61344392887b08c24bac603839121f22f4c15b85a9071a2f8a2d4c29505ee227499c929713091696275858d0b4a0e242618bfd17c614341c794b521fa2f4a2d2c4c317fa0e242d28be289d7071c2c68bfd06be139c5328bb1097a13ac60e85a9181e13fc4c4898b2176249caec93f31e66306438c8aa329be062c0cb800c8b5313ac60e858d11b20e245f184c517fa16961c78bd30b47591cb2444eb8b1a2ff45d884bd06be139c532871309d6303c27f8989131642ec49395d927e6006600c94de89d716345fe8bb109d616666038057912a015a275c73328ae2e6c275838f08f22f4c232960b0fd20ebcb12458d8e66139c2c682490992166460e871f26c22e6c9f18c0709de0ef41c191df09622f8c191832d0b46303ca1f846d096e26244c580e1250a4fa485b8953023e20ac0dd88cf10f643e416882cf04ea05c411587ff080a0a4caf545a391b244722ccc5990b191686607859d89ce166e2cb959e8b3309242738395181e165c280959f08aa2f8c1c18c068b2f26444da92068b1f02942cc458d8e66139c5d8858f17c6165c60e858d181e59acacf8c191e1626222c6c4cb09d623642c6850e8b2f2ec42c78be3097e1c4c2cb459989ce4ebc1a394f30ae2301a2cbc73309ce) (q (ReplayFast.packedGroup 6 0x69c6e185e91bd620ec399864f08c2584407093e91312262c4c7811f037642dc4b6894f25ea21ec4418e15072243e46c882b70b51193e26c84b512a6262c27c845d0c870e446c845e9834e370c26c809b1c0204a423095ff28990d863bd9488834f026c70084b50e6620541c68dea821b09f426d8e27014a026c70084b51bd604346e181a701d20c9464c845f289a262c4c78953121e4dd419f8665052a38946c887ed06c217542cdc45f0d9606541f743618c7a058c04093a92d4504360528deb09b61cfc04d8e01096a13fc2308989220a042c07d86f31c2a13c410c95952b1d03ce2e1886b0419016608680f306c2016405284db0b361ea202cc36101e60164086872b0857136c40f87210c6e508439f930b009a464c9c1882b106e20cc4688275145a1f4ca3443618bd2043402c80f306c210ac40f883d1076207c71a87210c6e4c2c3d5942109b613443e0859b1a421c3c36183472cee06ec08f8619024656942a78153086621b49b7442b821a03cc395842b263d17a602c950706c3029408680f300b2055426d870f0e560d842f481611b3517a609486c32ced0d866908161896e1dfa0aac81f1c6a439426882490e4218dca1085c30e7e4c2c43587ab03fe0f14329923681e7016408680a5071a136c088881f0e4250842c680d70e1e03cc25c8a8281e71cac66c85e91951016608680a502c2136c02c80f30f3e0d84313815486c336fc8578cfe82ab55741b040f3814a069c321870f09b61cac07986271b7e355425b959f227a26244c590bb216e254c4b682730e9a5a840aa81bb10f61b94452889f0efa0e446fe811d1b1903ce39587492aba276c4f380f31a4242ec85b89930e9a5a8428081bb10f61e843ad46438e56193c38886270c85193e3e58d548c871f3caae8d20834f1c94124935d0e7e069c1be910505420a8e85680cf030a2e1202cc10d02c20a8c052838d0f3e016426d872b0c86189c67f84b90efd190e39587492926276c4f384b90fa642dc4c996a10a0221ec1a584471d0d0a8e052838d0e1e163c39582a30c4e379c6aa85e982524adcb3b88a504dd0a8e2c788211c6a133c26d872b29261d2425a89db13ce42ec85b89932d42140422382a329123734376846b10ee21d401a8d6f059a09ea151c44704a234ec2ed81a908d60ef41fe82a31975177625b913c80b319e43138cff1aaa379c25c805882c30584086872b014a10ac1588737192910ae26d89e71326567c280846d18bd03ce6df80f31b4d0f0e3688a5882c30434052872b02c2189c64a82af8da250fc4c889b52e0105860b082b10e961b4464a416193ce264c012850108d60e74627410d814a05840868cf50786387439582af0bd636da157c7130b1a352c27386c3279204a415743c382c2043467a80a50c4e1cac15882e7272e276c4ee8df51b6e42ec85b89270996507c7bb849103124bac7038475077a10043d683fd10ea09ec15183c31a96522401a82d11bb90f0e1de8475165a4e9c0f084f1085650aa086c0a50bba207c268872b022217a42858d4b09ce1c941248637284220ec08686430c523864361870f263e4ebc1a394f32792276c70381bb10f6047c27790f9078656941678a1c8c87139c361870f275e0d1ca798e07037621ec1c8877d0ebd17a628587308bbb1c9426880a51c3a17746db82b113b627744f090bb216e254c4b6894f0bd2352c58193f32bb24cfca298ddd023e06ec415887b1106381c1c8877d21f2360c6fa82b708ca16a22f4c0a51c3a177415889db216e1c942689497274e4bac70345dd8562276c85d858f1a965224157c38d1bb905860528c8b0e5605846db82af0bd233d2157c4d1055e56ec4388c8b0da2207c392872b0c6e4c2c290935d03121c3c33a92310e6d0abe0528e1d0c4e322c0b08db70562278448788391b060e440528627191605846db82b113c2243c41c8d8313ba26bc07487111bba1e64332816302be139439f8e190102047c48f863d0fda20ac30d85bf0bba1484b5141618e56322c052816119ea1c4c368874713be0c340c9953f0c850586088838d014a387415889df13c2243c4ed90bb19161b4438893af1c0e189c4108e3510e237742729489086e352c41581611bea322c9d486e111da0c342338195295222d41118e190fba0204ab54161904238d42678c8b014a0abc194887510ee193c060827b02c218f4aeb43cf92a612d426b8325079e58d23eac10b004d1f4e25c84b519c91efe168907285330a5c14c86848b1f4d740d3858f220919e633c879f0f7e59fcaa68d548f7f33643df8ca885370a6c27f47cfad12424409484b71b351f2e6df8e291bcd1efe09496888f770754203c40700111cc66a5872d0e6237720bcc6cb02f11ebe26d8713215d0d861b08cca8f5334841c08cca8f43111c7bd479f8e261c4467f479d904e205c0a94799814a59143cc432988e60a8c1de8329115d1e666ee88f11a950ca628e92d92a760ca40d2802689e721cc0ca964086af1f8453a43279106381a0a0c3b1089e589201dc4f3064e13343b2803b06ae050410995af218500ee0ec81a100751e4e26d859a8f1f12f412c478ba3ea42ec4ed872d27611e2625c87878e561dfe361913c8ef3225437680008eef02943bac1190dbe3bb23b6c46502391d96266965a8ebf37d46db92d31b051a3e219899c8d0b1a14347475b9106) (ReplayFast.packedGroup 6 0x47242a341ed8db21fb405b9608821711b42308c7081230b1c63e84671bd901fe3688b9880ef03ec882400f8d8607b4088870f001e51144f38993012201dc03f829d021607a4387944513ce264c4f089ab09b610dc41596f310f658445dd8bfb2792047c2809239114614fc2a5889f0c46586214ec8832de501fea2289e713265844a1f8b9080ef4dc43a0837f10ea003c0f681110e1e51144f389932de621ec9d48725099a099414e81a507ee03ec441807703ee110403882d300fe1e74355930d0dce217443085b68123163c00781ed0e1e51144f389932de6024444193ad021758445fa4091801e07b4387944513ce264cb798359110601dc94184f1036e0524085885a80ef50fc5c9400f83da21bc5df84e700ee2fdc0888c0d0e222954395837f10e21b0c98f93c9068e10dca7989dd13c2047c03081bb105621ec1c689c113562fac91c812b0a7e152c60586230a460fb418585870b12067400787e311ee0242437c73d03da01dc5fb8111181a1c44395872504920e3436193af263e229460089dd0b1e21ec94181f513822e5440b865502f101de0f68077177e139c0888c0d0e220dfc43a88770d864f241a394f3086e047c0dd887b1056147c13d407783da0444606871126e20aa41ac824906fe21d443b93af18024a0c27881f510de40e422283f700ee03ec34348a989b6276c86489e6914f1bec7bc4445877a1112452d6f323122faa44fcc0b2c222fe244cc65b0d5d21be1de888f1cc921b6488874a90b7092442d868690cf425459095fd20fd219626d885f89ca252242dc1ad06fe2c541f5962a908718a4b6040d58dfa03523a8c8010e021d4491a483d80861a1a41ad0471001209e8e2852a9003200435786b1103b21ecb794817a08e1aba408c701100120360f4877c8fab1b0ca2247658cb646c23afc4b52c391d564f3899325551d4641586211e8d03ee07d87d483db07b43aa87650ea21c3cac984e70e5a1d0436196770e8e53cc21b8347023e276c43d882b037648e48e2875e8ea31c3c39d84e70e5a1d043a886c30e8e53cc1a389db10f606eca2d91c50d5d1d963aa81ed09ce1d043b295930d861c3ca798437068e4f2443d882b0376047c91c91c50ab2152c2a980bb01a11d9638784e702221d0436187510fbe53cc21b83472792276c43d882b0376047c39d9239238a516a3aac75503d91d7e39d872d28b6292c37d865d0ab21d7a3aac76509ce1c3c9ae9105034203ec01381e70ab21d5435894f3086e4f2443d882b023e48e23aac73b0d56200443d8707256e10c408f89db0eaa3c223a8c4cd0df6197414e8265021606d21bec5232ce107b60f6837d0ea22034361870f288a27844f3890f132650fc0888c410c4e441406b92b102c60204068480d8ea21b0c387944513ce264cb08943f18711d460888249187a352438887510da24ebc4ef8d3f061a2034ac9935d220a0e0c0c481a501f634a4a9f8027231234340fb82cb10f611cc220480d82223524388875113be23b418689dd138230f436893af0cee34d4233935d031254fc10f82232952020c61e8d3508ce1b442ef887307da05d445a88b103ae1ed491d927c83db0df431993ad0e7a092439285df0cba07b413c90470d5e56141bf4809a2f237b23fdc45f0d8a23ca3fcd04729b91f7e39582b10e8e1b146444675841e129c9a745538d863ff21bec37d0aa61f7c9b88765022234e438887510d862774b7989c110f64d7488288210312068407d8e35004e21c433a85231a6e1fc636c95108fbf0df42a993711a69154e2a987d98b2e58422a9c72b0eca04446a4870f0d8621cc98f86270e4a4d7488293a913ba2d340c481a101f6270433a80270a46351c36c828d0aa63f9c42d85b88fa7188c89747cf8aa616d23e5c8730f534bac441844f25591e8636c8027051a4d9a3ccd19903ce55423afc02701f60a72376c72b263221cc4ed89dd216e2704467929b23c51b9631e833a8c670d64ac9820f036e07cc0cf8b150c650df63b28215a746129c9d281e3028608541be934e86ab18f41aa45db8742016221cd2eb08724ff2003c059098a0294392875f000e4374180934926f24a1c3d2887910d20e549c38b25235a180400085db0eb61bb458186e48603235c02c40078e4a092402c84c5000e4d7446b8b6d26924de40668819060213a485091e50a1d0c063928059164a235c3af938726920a841ca80a50f321d04370885306011e668d686008603225400083010bb604a4376400b802e002c0da477fa5d6320a00ec01d02fe48023bdc7e913b51d7e392805909da4a449dc81b88e631b0c3658c9883731cfc81b81b88cf30ef41688ac88ca7123c3f44059a6b601622a6c87502e207fca8d95a50a9a46d403686150d0e172c115464f88be0644aa5464389b642ba2f4c6c7085721cc45a41a7907a09d2086c4610d8e148c1f74059821a0164052809b1c0238840d38d590856340c2f4838d1b86118438b8f988bd302946ac809b1c0212d4a588dea8857207c390942101ae026c7008e35022217a44388dc31bd61184b08898b0c9e25b44c282950c85069e0868059014a026c71095070b1a37ac6e181a71a0642c4374842a834f1cfc125881f0e4218dc98585c31c6a21acb14410d80b2389c052809b1c023884086946d1a05043602c8e21014a026c70084b509a21c940868d5909b2))) (q (ReplayFast.packedGroup 6 0x1c3c19a867701a218f42a588210a82189c6ed87df275e276c4ee8e052176249c9d691f50d4915062ae8fe71fd63f642d385b11f963fa43c887b70a8226844d389fd13ee1dac3f2803905be38ba352cca3187a5be46a445b38b66011c2dd41f7871a07dc06186a5284a1c262e186371046034487991c30bed1a960fb870f01860cd439d86a50e121b641e08fd7104256dc5ad8b4d201621d437d879504f607fc3d88557201e3f943f9880713f6453c9cf8e91045a2002384c6a501861c2431e85168e1343040fb46a5818607dc39d870f098e034441086a50db208b411b8233073a0ff42fd957f0ea117ee2ac85fa87fb4e8c9d284a7208a0ff2352c82101a21cec358870f0e821b9c8e2863d0b62136c21b94f3105621ec85387670c2a18641ce82750e0e1c242e58e0b143e205a0fbc0c303ee43cc43a88770e7609ec0ff8557078917d672a90f310ee21d4390873b0c6e16342e180d103fe03ccac494ba83ef154c35281f70ba7030c39d80d1015a2304426854683ef1a940fb870f01861b0c40e86c310421cec2fa81e9114e1aac2e986a88beb1c3c60185f48d4b1c3c361881d0d863ff443680c30e76152c31e91b10d4a1bec32d88210c2a5a9c43b81fe90db030c41ac0d1073a0302404c54b01a218f492988c08f8711d453c43c18a6a1eac1e045fb817a5aac02094608ba7196cb53855710ee09ea2c3c54b2aa11256377931e854f12e4aa187130ba6264214ec5210bf507de0fb84b909b644dc0fb87130fa907de14e81f701861cec1c686370b8643cc899887710ea07fca0e429d8b1a07de007829d0e1e481c4ed90b721760a9c31e838d0a961cec361872b09b623449d7882b092a466430c95890ece07dc38387091069125665091f519a10a9e007829d240e279c4c989e11356276c85b90bb01860e343618e9f0e761c3c3a096a1054e335c64e8cd5275e1d34b44852319a206ec08f87510bea14fc8e2858708ea228c8958fb4854f522428082a7088e228c8958fcf10ba3f5a153cca50a46329a14ec00f0e1e481c4f3899313b6256c85b80c304fa0a749d682a70eb23342153c4db0c7a152c39e84ff092a1cac46896a1105621ec30c90a70ece047c410836904ea0adc3f38e0a853b003c061920713ce264c3a086c31d3e19dc280829d06e20a9c9d2429d8f86218414e42a7823e09b40db82a70a024e4c436844701ae020489580548f871b9c7f345ab8e4209d2257d38b1945109639594b8878b170c31b861486a31b3460540c38e76030c2e188230c6e0d44212854b082247b441d8833106e133c89990f30e4217dc8c183c502d201d444c4425818618dc41185c30e7612bc87991c10bed0d462c680c3801e1c3c06183510c7a1cac361874713b627744f390b7124e264c42d84db0676584436c8bfb174e4fac551435186a2030e00780c30e1e109431e838d0d861f0c395874713b6277485d89270b551f0e2a5870f0e76136c21b882b2b1246643b386190e0e1c2403a88348ba726d43ea4425801e030c38784250d86210c3a589db13ba42ec493838d0b5716ac4558ca32912334a2d5cd352912371a212c00f01861b0c2e9838d0e96277449389db21761c3c4d984252912524c25c8c9e884b372ca918cce8187003c06183510a9610940f186d92d3a0d5437d8b4c884b06cc9f593ad0912042c7a44351801e1b0c1a88c0d17ee2eac60586232df64e2a1a8c6c30e1e51144ee89e7124e264c437961117f62e9c31196b28187030c5a686fb0f860d4400780c30f86078c5a686fb071a1c3c39d84250b561b0c421874b13b6277485b8927101222ac6698cf119e64bac8c4852319d221ec84692830c161aba3e1d3ad0912042c7e345ab8e1e1d0436185d30e965bcc4ed89e71366256c4c98ffd0dce078c3e140c3801e030c31e88e10d8616ac36c93ad0912042c7dc862719e637cc0a08e048b570d540fa81e30b55238631e854b04961c3c39d88e10e56136ca22843713b6279c41590b713261d9c30c958906761c1c36c883503ea042c28048e18c7a1ac41aa81f503c6136c244810b1f721cac313833b145a264c27e8a43096a338a061c00f0e1e030c36188430e96276c4ee90b7124e202445592eb275a33a2455c19b2479202636193ad1011030e1c6800f0e1e1d0436185d30e96276c4f380c312b6264cb7986e703c626cc3e1c7c32d6621ec26d8ccf1106524c66e8495250654bc22040c3801e1b0c2e980c31155174e313862919f237e423085188187078c26788210e1e1d2c4ee96f310f646bc45386550cb6232443c87ab10c21cac844909d1cde25f4a4980c30ba612e467145478db2151a46ec6270d45230631e854b0e760d540cf81432d1922ee85d90b710174fcc405933e9157218445548ad8c4e353a455c1b31e9a3f9c3148290913f21cc5d3486f975a4e2c5fc485b97564e2c5fb47c3888e1402257c10f0b86133c41490f30e42442cab0853306ba21e4257886a8f3b0934a7d47998e56440ca1744eb897213aa2d6c4d92555156e391855a8b5712240858fba8b3f1cb4a114303a46a1aba0eec7c30f360c0a03bc1e703ba01da2c9c10b09123ee20bcc9c102f116263c08e348217042c04845478c7a152c3cc42c7a75a1222085c2c702150c2e0fb81ef004d0a767fe8ff30dce16ac2cf85ad0b2615748028fd71d223f943c882f30f6e) (q (ReplayFast.packedGroup 6 0x20ac6a4872b0e92278448789dd124e16bc68e881b19461c9426881ef177e515415080e90b96199430f854b1a8d07be3a489df061a1dcc368891f105619149bf8d490dfa34d423381ef0e76522c43d8741275206543ed86a90dd907be0dd81ef043e0a0c2b246fd8c8a4dfc39282490e764ea43ed870b0b96100c11580c505050dde387837702be1bf426b872d0e92276c85d82710376279c4c990272d12047c35187410b5e2e3439d86451e8e10943a8882b10f6209a37ecc410e221cac3a489e71326409c2d78c3486ef057c3958c89187a1cec38884e5123e1d242cf86a31056276c08f8b950c8a0ddc09190c128b516be1d1800e88731cb4388874913ba249c4ed90bb14163a8c07684910b3e09c40de800c86ef18fca89422d994649b469a415f887208b41bb86a509b6057c5eb8b8f096e204a1bbc73d027a0ddc94184db0b5e1b4452c8cd728b233422d7cc2318ca1c4c3db415fa75a057a21cc439045a4eb4352815f0b5e1c4438445af8e56135c37e44eb98421e646134439827a4a0c39e8377045a009421c8c2d184e220c388842488731c4c01b872b09d509fe19285ae845b09fc6ed87110e561d244ee89e1124e243c21c8d971036334c1d2822d17d510e66ed87110e561d244ed90b7001e04f494192eb1ba109fe13f93ad08711f6e32d87070caa561c2ab868902fa39bc84496732139173626888af080603441a7930c8873057c6008c0d09ba173213fc13d25061cf41bb87db087204f4941873d06ee1f6c13f86d10e261d2c4ed89dd216e249c41193af1c09208e975881c8fb709fc6448c590e221cac3a489dd13c2249c487881b18520e945ca822d82be03a4116443999e61c4421c427f801e04f49418823100e1f6c6798e050e2609fa3edc00f027a4a0c403871108721b0c3a589df061a4f64361800f027a4a0c0dd81930fb5208e644871109ca1ef4a45481d9c8633a2409c6d108da4e72404d55d18a513ae2758c26900f04140074801a75a37423edc21f08b611bc1cd8d788f33115497590b304c114c60cf85e484c312dc8aa40d58e7a0d6406a810101ee110c0cf827881ab1cf41ac82610a62067c22180d48b5f12fc12183b10b5d098626481ad04c116ce2a58645027a230450085b28ee709fc69f443999d209fe36881d38e5609fa0afc6a50ee61e6421c80e910be1c44158948b123e2784415890f02be047c3de866503a618f4a8947bd910631f23dbc883291510e63b98e05087232223cccc591b5636d436894588ee71a944b187730562276c85b80250f2b4bac62b4773804a3172384c02517311c0e6cb80e91bb51bf689c8749096e279ca318b8c8b9b220c388948a8b27206c5eb40d5a18612a406a901a8a3b173440943b786260eda201c22b0d0d0ad639284d104961cec18991b5036e1a1c3ce85c90039012e15a804f00961a1a022c4d10e4a01141334313808220f20fbc73b256902be373852a80471cec35283ad10ae2134430885d03ee164c06891b506260c1c03692570636132c20190a70ece18548cc94752d4e09d42e580230fb621ec28e870f00721bf440480af0d62415c6b146fd8e1e1d043738f6919f2074c6098dbb2162378228ecd650d0d100e2a585570176010c201851d295e05c22c9c48902161a941d682df10ba218442688570dfa04642c98fbd1f7e3f0476c87b3170224147c491951f691bf60fb86a505411aa68e286a883ef213443086190aae1cec30d85c924ba215c13a884d10c2186488b9513021612240fb8f9f1f723f041b396812d311a961d0800e8d0320aca89460d8dce1cec8e2863d23325624a89876700ea1c1c40b45fb886e4cfc2728bb88beb13a47f045f383663d422e9cbbb27162e7a2a3c5470d5516c69a781b68ac70b442b145a78ee643fa2c2c6b1086d15e68c2935c8ac7223c22045478cb6224a177d62708810ba6938904b11910b862a59250818b07bc06240478e06011c1749556808f3e4c1708fa88047011c8bd401f803e008c17482ef203d008e01190548a83093489144c7a22e4d1496a82d526a251c21fec72d126247d21e0c6c118d10aa696f914884f7594c74c81b4845b26f494141f78216122478f40c387620644b1840698b0a15e4756400f83ee01a4361800f018608b45df872d2e02276cadb8b5b169a21d437c86fd177e09ec2ab8430845b07dc03486c30e1e4eb49d78c0080d30e34007942500d1074e3618f7c80d307dc387806903a6189c6ed80651a91074e034873b001e07dc0618ff30c7a1b0c1e0874b1fae276cadb8b5b169a21d437e827b0aae10c46a385231a9101a6387800f03ee030c9d680691fe6189c3ac8e0480d309ac33b87410c7a1b0c7fe86e7040a4e940f1826d0c1a182c7b98f51201e3f940bb80690f7a074a007c38d0186034439d800f06e207dc154870f045a2fac27286c3114a4ebc21b887b180220ac9d6839d03d211d42208547204a55fc91c42a9904218dc2e1913321e617dc08780ff051a4702116c0c3001e2084068820503ee131c38782a90db208dc116823310860f041ce85fb07fa55fc50088611e963dac7dc8fcb1fb23fa40bb85630d021e62154c00f03ee174c36188430be5003e00781f7018615043878bab172a0aa40c980d101021cac3a389df061a088c1ce846f1799150606186c30a821c242fa4541801e030c0fb86c3106a) (ReplayFast.packedGroup 6 0x20aca8995890ece429ca3a8707118e231409784b1102e20649378183078e0f9c28744318c7a003c46b8ff2805b42dc85d873b08625764a298707005916462c98ba489e713cc07380e9197d13ce9ea8ba4899b139461b433b8676450a104c20914a50ca62668328891b11b4279443990e619c2216c71316a5030e25e80c2883f1acc96443ed8d960fb2159d433056501ae3e2806a861f13a418740b58cee02d2011c4e100450df635285da856b164493d40af89ba107a01bc4d927d1008e0e4842c801f02bc007846d28ce481a00dc4cf10422322007c023006e006c007862118d6323c62086cd0871008e00780af006e006c15a84db0da2008c40383a50e561234314837d17c112366dd837d8e1e1772011c2b50c42008c31486d109b61d04373870f0786335c2d99189275e2ebc415887b19d604f40fa852a856b323c31486cd173204f41d29283185a320422a851880470f0c67c401b801e188405780370b42006c01186810e1e1cac04a84b70b5e347a0f7c3c3194d008e26b84d91a59006e057800f0c420df4246872503de092c9d4801b26f24c3440c81f70b962db200dc4d10e4a07bc352854b0e76003c310802309e24a0c15a951b0b6e1fb43f5884710a2123c8e890a71192006c0a9448d801e188405785a106fa1a9426d854b02324eb4011846d1fca3bb47e3870f091a0b7c2d9903d06363a421bec70f06f9168601b80af001e18842d08c410d031c3c1aa45a1815e00dc00786210b421a943c98c5c8b430e941be8713185900de01b80af0da21c442d0428f88da1cb415f41ef8d4a003c31081ef0046034427882b5250500de388800f0c46188401b868118d230fc361828e867742dc19d4681801e188405786270e2200dc340835517111a06057800f0c420d54361872b0e8e279c4c99509075230ca1aac4db06a90df62a584db0e7604f4a8986170ea220ac2e5819f086e02a435888490b7500de00786270c4602bc1be8b97027a0e949418c2b006e31fa1bec711001e189c05786210e560df45c7813d074a4a0ca898c2318ca20ac25c845525090df639584db06fa1a940b08b8c86fb1cac26d813d25060b84a89882b106620dc1be88d10b0a28b408590da8b9b1a945f04565896e02522a6d10f0e6d145e38984b911e50d6e42b8fbe845b1cb4512893313ba514c99f95d927e61d1c43d882b0376047c1ad41499912189c5ca40d389ce08b2057c0d3001e18840578ddb191235240a48e170d9e10e6387828f89ca1d048c4843727920a3c1a343038e760c0a0a4c439001e188406980af19121b443878148887302bc007862101a632246a48cf30e26145a057c711001e188c0698621015e351c6ec84e7190e1d0436885b327920d1c8c4828f9056047c0dd887b104e1862057c71101a6003c31084390da202bc007862101a61c440a4843883df4c3440788190e4a2d349bc873b275215320a4c1ef09ce05220f7c54b0e7634a427291890b6621ec41595132b121c1c14786ae815f1c44007862301a6188405781ef190e1d0436892fc83df003c31080d30c461c44057872b087207bc28bc4e70da20522116c54b0e7642ec85b827304e2047c0dd9513246a20ac46986ae83df1c4465186d128ae1d1c69a89dd0a2e249c0f740af8e8208b46a38dd9190e138c36885b329e64f241a3882b10f6047c0dd80ae845b1cac21c86d1043a13942738d28843b152c39d8747086e53cc4ed89dd13be20ac43d90bb124e0c34a899587023e1c1c13986af194608b40dd8193043a034221ccc67187a13941aac6c302934f2421b811f0d01034e21c872b1912003c31086d10aca1a946068db510864e6c67980d3261a0a84422951281a710e464486d10aca303439586a51b6a4e6c679800f108618843a0802309e207d494183550286052415a870f0fbe4ea42e689df01a637cc47687dd08ce10aa2b2c13d074a4a0c67986bd1c0910e600786210c46189c21c87110e7a15945f58c0b09ca1b449d7854b0b662294600882b10f607d4a534565801e1884311862708721c4409e92830aca04f4941800f0c42188c31384390e22544c415885f0b671b4421b4585899605c446245658be2380a1bec4e506f910e63888c67172a321c272813d074a4a0c1709513185231f4415837d169a316440d92ed12490df62c285b286ef0b6c51542e98e1e4f2a0f7c81b1a39003e0f78025001d07be00781ef18d61c442d7880882bf1c4c3888cd6801f07bc633815f1a52139c3958ddb0e221d244ed90bb04e206ec4ee89c1291621ec48f882b0b3e047c368800f1b8e48e42a58dd90a460fb2007c1ef02be376c0078cd31a52139c388948b18ce1b44395874913c226ac4ed90bb04e244ec6e881bb10f6247c415859f023e48e42b2853f0a962fac1be8dd8801f319c694872b0e221d244ee8927165e206c6cb800f02a210e20f7c377004a1c3c1bb81ef09c61cac3a489db217609c40de81bb0b3e04ac096811f0d462774493891f291620ac416882f06ce21ec91c854b0d521a941a88c0d14aa2f7443e881b1756092439284d1220a4d749dc9455019e0ba482885271f991aa691c86451f4a0ea481245278a52149c342461f908238d2111c4bb08ce21cc0ca83ed116222d41f18223267200f429385230f6a449a2b2c7250dfa20dc419827502e221049bc41ef86ee139439d815f123e)))) (q (q (ReplayFast.packedGroup 6 0x3dc10c93b68b132114426930c8af34a9c321430fa77215e2009c397001e0c3c3688013020a1c442a888950d01154688280f726ba1344392824909e2127c1418281003a203c2c440138e22003c1d5872b0da21d1c4f0894f13ba25b44a989db216e0c3c3a087b71a9637749d784e72d06514c99f8e07023e20ac1b3864524ba18641d18db709a20ea45c28d83204a21c423785a9006a37d42a886e100251ede35495411a511dce44a8052861f0e5c187475199ea328c354c4e727b90c3e388800f0d521b441d5830e8d531c44007872b0da21d1c4ed89dd216e249c35496d525951aa640d86a88e130e8c6db46a987460eac6db4681a75e014ca198e068c875504693430f99ea009466942118d7e00964409188801f1c3c0a48709001e322434086a518ba12dc5cc84db09fe262485b872b227a557435886290dca323a007c30f0d021a94108800f0d021a943a88024885b12dc25a8da484230524108842d0c86347c6a084b707af0f5c843464382920844236874127c636b425b95db10262624310821c885b135426c8d4084df1c3c2f64211801e09f438481490da2352413787090d0205246068211004a0924007872509a244141c8945501ae360419683c1085909be1748e04842319dc354837c804b084434081490c862ebc007846d004a188474f827d1076329ca89872d023e09ba321c1490d020844007820904fa1c4c3528bc30c86347a108c7090d021a940a4800f181a36d467987132702249c4ee827d0ee63522104c4b90e261cb426c82110e8e23cc10483468f6b49b46f945dd99e636d439585dc8f4f12dc25c8cc88f2b17c470247738e5a26da0f7c1ef1a911d2e5d7926d17f50aae155874a8d2f113434b46ed896e12d45ec437988b612ec1d881952b990c3e13e800e8293003c13e8148834f13541bc4149834e05241878c3d0e221a043528b89186a17ee313955c861f003c0a481a70e221cac2fd86a5171230d43139397183e130c3929455065a1b0c18781d3187518364ee87d28b3f1e9c3d5940c8acb1e742ef4355896e4dea0a4c1a70e1215943528711001e167c31086230292189c1aa8b968b3f139c39687110e92247ca45859f1056047c306875113b642ecaec81bb13ce264c85b887b0dda5c2c3de475189a21c94a2a832d220a50c412483c10bbd1bb63ca8c592ae25424623460d93ce264c4ee89270c1a206cb858c288c1b2e34610838118b1159639687110e821594310821d13b65b4a2b2c72d0e221d043678748885b123c045860d1d02080476c43f183663b3210ed0b728a621ec99f882b21764fcc08f95d9037610b20d3c701043a092434086a50e22003c4f089e7121e264c0d387090e4a13448829455019a0fc421ac6270e2210d40128772886b189c1e0843510720e440128d0c886b1bb468e43f1977e1cac5db84db0ac9069e34081a704390f06277916e834f276c85d90b728a621ec99f882b2bb206ec39286a50542003c3a083f10782147c0d343f18d4a01121e0c3c1238a00b210ec7010d021a9408c89dd124e0874b6d86270b42164c1b7c8611dbd087653386810e12276c85d872d2276277449390b70d4a1c44007881d09ce4cfca2995d927e613bc368882b10f606ec08f839121f20dbc21a886107e2188c313821d181510d6731922f08690fc61c8886110ba39447f488a3113a3ee47f783f125011c261ca800e8e031c443ea46fd896e11b4aed46eda322346217fc24909a213bc1de84b1065a477c39282d1059e09d40b884030456206417f46cf93b61b3685b945310f64cfc41590bb2bb206ec9f9811f0c8a10b6413802c842312e4366842d27862494108916a8d9b42ac25c842d042e4f0a354c38b001d1a061cb800e8ce312dc64d4435891e3f1c21a860d88c6468a2fdc393001d176e54d80268a8313749a0430fa6ba130c12484e9061e15042ef45b38e7607dc435870b0b0a07fc2ab870088af1b0c0e943e788b2108a1e5c1c508b6458219dc6230c4e2f7a159c457084501fe272965c80eb0a5419f400f8e1e1cac03a83e70d4a01fc6cc8bef18d6003c3a086d127361d1c9d78cd713b6374c26193ad1a5a00b48e2872511ae0f04463407f8e1e01d41f386a500fe2e6400786c318ba139419d8c2d29820acc620433b8e564e049cd9397124a1ac4310833a80ff1b44007807507ce176c03f84e50e561a943a0918929821d1c21b887b13b620ac85b82b30492183437283a71686353c68880c116f901fe272872b001e01d41f385db04921d0403f85b323121d1c46b83cb261a20ac43d89db178618341e045db801e0f9c03a85da8bbb16bc39b45db8bb61cac2ee85f90da24ebc3a38ceb13b642ec9e293ad194d177639586a51992131446b86d1275e515c6d685f51b49176e2e6807f175e1cac3a385af93ba249cb3045a19dda164e07496d88a1f152c01644318c7e4cda05dc313017503160fa80c503810f1e2798eec80eb1b0c00788d700ea1d0497e43c18e7600b4a2d85570cb605f20c1c6d1078101d636181830862189c31e854b0e761c4400783c707ce1cac3a389db13ba42dc49385fb005a20ac5dc96db2a2656243b391992312092438380750ff10f9e1d5800e878f19dc1cf837c830710c400786c328661a941e584ed0496189c31e88d70a961cec26287110e561d1c4ee89270b2213948c4843710f6) (q (ReplayFast.packedGroup 6 0x25ea41ed38b1c01181639a871d107a18141f944cd89ce133241ec71d286d002647380089073148c786483588d613ea413c98b04c114c639e8530904744143ff80d72bc9204e90d825a9013220463640df88d6037a08ac45109f1037e38c84db022a03b406f8a43167a2624403d0bb216e1ed6aa087b4865b1294196945485074ecc51642678992503c0d2828304cd0d4e32b8352808b4d6c02247f98de626223f6d38b08ba48923eec4db26d5011602283a1008a0e5402287dd188a1fb463d809b28662e723f6cc6118de0c943ee8c45008a12ec64b83a718a20a54348839918611f766308045192e1f7463d809b07562e723eecc6f0976235c19283a718a20a543488c31261a0eac3ff8b9d06c20d02348c0f11d42206a346c11f2769053e22483b1029d01163ee8c8d192e1a345ce809b18f6118402284db138e584464c898912ea1a4464283b11106585a022c7dd192e1a340228c8c8fd74b5cb084045988a0e3426c8b9d013631ec2308c9718c24dac0228c308fbb325c3468b9d013631ec64684b518de135c23084f913121f743798c848fbb323464b868d173a026c63d84b518de135c23084f9131242eca448c45216e550455e468d872e1a343ee47df991a271c55e468d98de323434684d70fbe3214a6b936b186202d41d28c988fbf1774b578c308d1b311434687dd87463182346cc6f191a409c4c48645216e0874aa08c988c0b181434647db8892309a3dec71929bd1ed6aec93f328a605dc09688830f751e5629187e320d90d5e44183568eeb4fac7a4457ba116426c2bd8ebe8e97286c8498eaa8e8b114c9f282b28b23257c4bc82b28ae351ccb5d943a857f1b4423682be837313b40dc41ef8e261aa20aec70f03de15c40ae85908bbb041410c459183de15c4009800f000e17b425b83a31b7d15c63958013001e15c423989db216e272c2c883991102550498096151bb5164623989db216e1aa46a49541072a34b21ccc8d708520e622b8c007075638720f7c70f03de004c007857102ba33fa2b8c3c303df1c3c0f7428f980a03946d641ef802607bc2b8828f08e6276c85b85910f2a55041de8ddb165a17722c8c00f0ee90a3e23989dd124e0a3c3da8cf2851f11cc4ed90b72a8227744e089270d761ca41d5874b0b220a3c6714591a4da4e6c6e5838d1b4915c6009800f1c3a003c0098cff0e561b443a389dd124e0eac052837d0dbe282a0f7c571002607bc38995b9194d07be2b886bb001e004c3a085910d5207ba2b8c00f0e56004c3cf8cff1c3a003c0098d5509ce1b449d7945729e60d1c70885711bf908ae09e864527b2497430c947b281e01f411547038392222c87146fd852a0ae47c3439989a21c9412484ed075638b41cc911d05425154882848b24f203348fb45a9852a3b52239c72925ed10d60b39104884b135c51d43c1801e001c2d443318922507a194c193032a3392147c8732c71084619683c08027004c27b8711001e0844009871102ba0cc4009800f014a0a3c38883290e221bf43ad8d0b2de50a3e009800f0e220ca438890272cc63484685828e8663004c388800f02ba0e8c0524329932226d43a2421182a2189c02c88810849057635d88812de5024624e83da8027024400782110e56004c02c83290f7a10d40ae82b113b6272c440961526010576009821101220ca43de8703086a0ac44f0890f13ba27044ed89cb216e189c00780590d761cac38887db09e20ef43ee80e910721cfc1988d6b11024c0432b8473291e06ec0ae81c123c621c456f433186620ac23eed5411b2d1f1624996348e07003c009821100b21ef415889e1121e189c19480910e061f146d088390fab0e446b947c585621ede4ef88ed0d76220423392c68e070ac44ed90b70faa0ac44ef88ed13ba254c4ed90b70d762204aa092cb08ce1c0c6cb8499092222c443895631c6910d626887250562279c4c989e1121e276c85b82490e22003c02c86a90f6e4414a2a80cd08691ef600780130422016439587110d522efc35d874713b6272c44093012c2a2292194c0910e22003c009821100b21aec39581190e8e276c4ee90b7124e190c35d800f0e824b2c248941f0651190e5ee881b17550ca666280e90dc23b82048c7bd0562277c47689db216e190c00780130422016435d87110f8a02441c687db06fe0ca443888812a8222c42378d6a8fb7220443294f28123003c009821100b21ef415889df11da190c35d837f10e21f6c440809111611f6e00787110562276c85b87510f891f56aa08dc68f8b01641c687b68f7b1c4400780130422016439588810d522efc1c68beb2a821cfc513910d260206ec0e485e509e230023a8c4f10371190e007801304220164388872b0d761d1c4ed90b7254e277449386430ea255049658491283e0e34669475184961aec5d58c0124da13c44408bf721c22292321c7110e56016435d874713ba249c4ed90b70d521d443218bbe83731c949dc81b926b908460098211001e001c3bac6bb0e82164646b90a88423004c3ba83a104221ef4108811911ae4c4c388872b0d761d1c4ed90b72a820e5465f42118e221cac35d874713ba249c10883950b210cc619889da8f7b1c4439586bb0e8e276c85b89dd124e190a3bac00f0b511a066cd881b19b1190ea0f8491259516a6052830106fa1dd22a8c88b29e5086688293b90aa2) (ReplayFast.packedGroup 6 0x33bcb12833707522432111cc31028232120b7ccef26d6384a01ec16d007a31846d48db1044605bc3ab8b111b8505be0b6816e844700f46d4816d1b72146c6ce416f9b6236a46dc87eb1a4500f60b6835b072e00f40b7816d1bee31ec6f78d771b9e34f4a4684b7038a220c3a2403d82da05bc0258631170a1224a6b815127560b5c7e394d710ba011c01e416f82da0d6c0b78df718f637bc69e84b7155d05be0b694d706b60b7c0a88631007b05bc25d84db09fa262c4b6803d06f2351201ec4bb09fa2634476830d131627044b68989216e42ecaec9453038621fc43981950d96166c215822307c6248401e857d220d18c66468c850fd631121adc3a511a505bea9b8e0882db0eac1cb816d02de33dc6dc8df7075236146468463091e211a0b7c16d1b7237dc1d48d85052a377c19284bb170a4d7488288710312035c983416d875257140b6924102de20f43ef416f82da0ea424795c502a2136c3ef924109f226241ad816f1a450d6e92084f913120d6c0b7d46f10ba21847de816f1f710d6e68a8cab108e34f20b7c0e1006a2bdc44e416d8752134424795c502a22e149ae91052d1624b40b7816d008a3ed47dc8e81006215dc318835b28dd24b602887ab230a21e49d5800b10d258da491ccf710be1c6412d47df808a318463d8c6f0fbe09844e38c451312326448fd0bb216e1cec405483d89b613f44c490b72596262c49393ad107a3c0a3efc7df18f524766f589178d9a262248ad35f008924462e19704921b35dc1d88d7c920f1c84921442b8d9610aa482cd571c26091e1228733048d240e05890d48c3706ec0c495c904710cde439819b2716442499c41f1aa2a514a09ac13504d107ae35f8730828b572cb08413b89aa12dc27c898b04860cda002c13b25061cfca2385c30c72186c0f881eb234203e43e88145229214bc002433783220ec419b484783220a544238f4892030a5468a48ff995642f468145719aae15c471345ffa32a4c942ff456dabd615b419f48a796624b7445348fd823e2d3a47cc2d124210f461e88d0287b713641e8d5fb2b3d0cf60c687ba866f25b4493825307b60f7c19e833707a1211e94a8f888c1f118442343ff88da0ffa09ac1070b8618e409a860e904b20942d548f78eae336a47ac45f21d628ea478d379074a4d7444a899920f923be5578e1491d322fc666404b89a21c9498b804a8b6b1b642da48e7874602ba472c881255a5502471d2a103362472469c89529e2000245ac4b72cce3562437c4b71a8a5404b338e14848308e434c82408c0309f469e42659106136c25a90cb28a502be1cb80ae81df03bc34240af815e21ba08dcd9d1bae136c22a86011106136c39284d104ca4dc40c48dcf0e2a21cc28483f512d637ac85b811b28a634c2437cd9d008a037c6e7937119b61f7423583a91ae1037e26d8d9d08c2037c300d36b19b5037e6ce84b70e4a1344132818910e60ea46b8883521d24ce2057c04501be02bc1d786011b6212e444184552cce45544c490b728a6234c6914601808a037c05796af075d0f3eb338600875f23941d783cf102712dca7088832cce09846818989216e514cb378caa879f4dc4acb84b71106599c1308e011312046c85b94531a790ebe67793711bdd0dee1218989131625ec4938953075e204a057c0df079e36c422483b1096a02bc1bd451b8e4a134413281891b6211241d884b5015e25ac43743cf81be135c02283250a361c6407883ce8f2b0a546be451b896a11844e382611312262c85b851b0de63854b378d448a37091499f945300fe20aca788cef0e4a134413291050c8a4dfc16240df808a146cb578795163e037c1d48d66904f04cc05881a304711e56b368d22879f0f3441384b90486249c1e7825a8a3701143ca88e7116a238c392937109a24ee4132851b1a79239e6668d230e4a13449dc82650a37068428d48b5916a238eb368caa916b0c9425a84d70e4a13449dc8265220a068406b851b0752345414a88e3067d1e5602288b50f2a239666693711b511e5602288930f2a339a3e6c245216e25eca29887d11dd1e5623a8733096e135c32288e51a0607a41d48cbd2a9e20d44c490b711a2514c415887b26fe161c2208cfd22561f343ca48e594fa2392449c72526e213441329105058a0ea444948e392a6262c41a48939aee1ccc25b84d7112611acb3389890c8a380485b92fb26fd22d625a88b5199a1ccc39284d104ca441416283a91ace117426b91551312599c85b88e31b8522d645a8733096a135c23082612cce26244c68d03216e23b40f488d11056161c67e85e90fc623961d48cbc916b1c942688265220a0b141d488b508c2135c1308989216e1ccc471c8d1105619149bf48b5a20a035c19284b508c209844c58953067e0a5445a48e1903221e244cc4751131234eb378dc2918304e401348b5acce3642455c4db29a91806b378e14816b32ac6779501016a18023f6c4b90fd9229e25e95e286e712f494f887306e5229671088a3a53e4b44598489da04a3eda44cc3bd2acd224e41a8d76910b21b4884929e8c7f22149b2897310d9161e31f86d90b0d21b60cd886c8347068c0d5802690df36c4436c8730a110cce31f833290d734c46e78461271643bc8a844318db210c242fcdb901e233da428d3c309fa135c69848498cae1ad41ba484788d635da144c2870512))) (q (q (ReplayFast.packedGroup 6 0x1ed2064c4db01aa00f426580af2b7621c440f85cf188a032448b902681931c5c3998a8b0486326437088810d6a0fd41a992b71e0a3fdc0c6819901921fd40e785c10d250356057938701aa4d7c67b40d5807a02bc06a937119560864111d027123e262210cc4db007a03549b883d082df264c81340d5922a30c2057c3ab01aa02bc6dc816f1d16348c26d846d04ca23a20b7c0d51b7202bc26d846d02de0864474416f81aa348c06a803d015e36e4adc8dc309b611b445f81bd199902be06a8dc1075602bc6dc416d8e5e1c0a06ac3ab01a9037ea7881fd25321b8444a8f850d7e05b206ac16f007a037c11182051c3e0d6c70494d709c2220c1b380d519ee12fc13a8193124509d601e80d519ee1c6442f8925125624a485b89b111da233c46686f1105604f4322951327de497430c8e1b0b92155c369827511661ffc2f085750bc50d9e35b8e0886b7598c06f4267a7b2526c82d822f20c505be1b3820504ce535c1ad80df06e6136c01e84b7099613f40b78989131a220c85b88ed119a20ac365813d0c8a22c492e965e86e7535c1d294f111e10d9e06f803d0996011405781331c26115425b88ab2cde389a099c3bd274e078424f84750266068c058435b81be088c102826729ae099425b84db09fa262485b816f110623341ad882b007a04f432293ef0c3249742e4855710ae09d2133c0df04460994133435b89b612dc23684fd1312262c85b89272596389c40d8d0284cf136c2369357275a3c0c9b58e2684cb00f42ee80d511a5088e06f804503e359b4b3788d281bf037c1118e091a9a220c70f81f127c601120f8c03d26e207c467b422381be3534132822319ee387c40d89252176226c71087330c8a034c70d86d3040a064c29186e707b23d32132c53d044633dc022803d097e132c1af847509ce1ccc1de8e1f04ca38841b881e9016206240d58923124a42dc99f88cf105621ec32283a926fe110481c8027204a12a497280cf2b0d02c611c80b12b91099670f88812a8228945138927221a0ea4491861b2601088e01e9371008a087601e95b91c4206f610e8e35103206f444684de843b21dc43a81bc81bf00f406f820526e202bc6808d57043a0d5c111421d89b200f49b88205015e34045bd84b7099611d438b821d08d6363c2eb8de9064a554c813837b04ae262407580dd100d087639984d916f612dc27e88eb167a0d6c01b898901d6037443d81bb217642dc3da8f7b1bd1082e1cb8d3127c6375a08dc413131242dc25b9541064a00f4322811b1a8a356420c882b170a10d443b88750415046e10e88ee81bf037c02284b7023503be40180ee82370e5c698846d299a247442840df808a104c4c4898b124e037cb308cab0d9a3c0a06fc045007a136c209898921760d7c9d483a92b8a037c71a887710ea06f408d8570837b1c9432281ff26fe099a08dc413131242dc85d898b06be12dc45a824527e6514c99f95d92dde047c030812b06ce21f443f882b105a06f432286190a4e40947d040df808a104c4c58953064a208a01ec3ab01be00f4102811b26be33346d481451b71046e6dc80af1b81037e1d580df06e6565c08d8df71bde339c1328dcf110618041adc7e11485099638b83ed1bed046e1b9959701be00f425d8265023633dc70488730336090c1d883df114e25ac71093a30eae134c6ef832512f5046e01e826506e6565c06f835b075e136c1e7811b103e193425d888510da035c4b692e10752262c72588351ae1046e10280af023618fca808e26879f09ac4378dd686b7099425d83732b2e00f41ad83ce84cb12ec1b9959701be09946a68cf71c1221cc0cd83b1110616641ef426586e6037c0a2959719de0994655456d902633ba1b9c0df06e637dc673871707da0e5c6e743ed896e554cb5787fd0a2237fa1b9c0df007a0dcc1f6869d275a336c6ef8deb09b62ada1f6c37301be0fb429ec3971bbd0fb61d7839710d50ebe1cb8cda86e7037c01e8205075e4e9c86993ad06e6207c326816725c10ebe06f803d09ca0ebc390864d07da353467b88730e2e066c1fa8e212266035c94f8925216e4cfc415937f0b86146e39d879d01f10fb6b1f83ed1956066c439846104c2262c4b69339075234521f6c721064a12ec27f8989131642ec85b897b12a65bbc9f9933f076a0ecc096812b105e20b414c856c875f12ec102837303d20ebc70f8d4d19ee21cc950819b124a24a485b89c3267e20ac2c3936d1c350ebe057960f1a010dce1b988e719ee217c45243739a02212471340df875600f412880df06e637dc1cb83af1b9d0dce01e935f01be0e5c08d803d040a4d7c06f8223097644149ae80f726be081419282470a7a24144738d4c8237377c08d8de881bf086406f42239c1202bc70940df807a0e5c06f8df71a7a224c6e740df840a4d7c882935d0752088c1cb80d7031212ec06f8325052a119419f895512de0f8c14ec8711709088e6c280af1b1d037e6ef80df1bd105b639886e129e24a647c2403d875605b401e82231b7231846668db109aa36a4b08888313121d740424223807a05b41118df718f6339c0d38dee8447088c0b68489191a00f467b81911c120ec422681b30d960de41b98f5d12e2035c42f86e7130e387c32883ed103e0a721adc4bb0ff20982111c03d02da1224111845f0366065471e835b029e0e5c0a08cda86b7) (ReplayFast.packedGroup 6 0x862115c6d10d7230ba06fc81b18bd02c6115837b01be02c406a966f06e60e8c6658cc32a82220422a8a2712f24f641d481bb084632b21b9c4b70f3233b453e8372816302c444a80011106220470896af07461d6a058c3a301610dee27883bd274e11d40f0956d093e209a1b9c3a91965037e07b822a8163037c9d181e304ca06ac25384a101621ac4223851884570e8c115436b944e443498193d88457085c0ae836b001e4f64b3184eb0e4a08ac9ae8833106e504c068858486d70dac00786b91a165abc64a436b8e56135c10e42178996085a199c4b72a15085e39095bb049604f439f80f282031c8407995ba81ef59bc09e873f27b207640ef821681ab437499a810101ee0352132c0df0356037c0f180a70475085e31c91a101f247f419987d082071c4c3958437250a20fc10b81028433099410c84db0b2e567c6c9837d0d722204b7987130e22333c0888dca8433099410c8373171e0dac0ae83c3096e2e940888bd686e713dc387837307ea01621b9d371174a1c3c39584db03c61b0cb798517275e21ec22388df17d10dae39584db171e1c3c04a421984ca086215fc3732881086610c837d057e4dc42c6815f07e90afe10c837d0d721a942c6815d101231ac38896f284330afc9b8879318a60afc9b884f702ba086416dd35700b10afe15f8793197d0afe39f824b0f5e0f444488d9885471ae4531426584ca0afc15182db0b1e280c5ec879917e90b6e1b58ba68547099415f84d709ee2e440ae82a302222f64209959f00b2264439482da8547457c5d34265857e13dc13282a306fa04442c7815d18ee189c98e875102150a8e15f826509a21c9439f824b06f6142c88293b928aa525c10a82a286f70afc13284d709ee104c02c8729086a057462a837b18ed10d615f815504c9104e0aa800e84cb135c132837d0e521ae410e858d19c61c441fac37324d10996132879319810dce1b989da87db1c3c10e913d096e2e8a1ecc6b900b10e960dd936286cf1c3c1d742bf857e0df420f84d707490afe15f93710e1e135c1b386c307b253cc9d7887b14e6330a1ecc4d7096e1cac89e436789720d9a1e8c72109960c5c89995bb01a203cc0209192857f135c15f870f001e13dc1e7c059075f49a41d2d5f913b50dee25b87112d7d0afe0aa870f0e560d9c15f84b9096e30821b9d0b7150d08664f48359001e06dc31b94fd108a08621b5c4b90e260d9e26b878685ef222c95389cf28090af622888aa84cb1c4c24d84b921623694b81823d9316249c28894de84474a9c661421d8e262d9210cc7230e7a170c0db94210a76185a109c3b109ba58d4518420ba34e17fa0b9c63925ca23040b941f189de1fa20f5c2bd06d61ecc17b41cf839e01a60f580690af507ae2b9857f0b023ac20e7cd131d7902a669189011a79027e054809f004d01c68189079003e0bc416c80711d5106f639980d2830f08140f54137876223d201ec3a3007904ce04e86510db21f3a08dc9730bd1037e9d283710885035610986fb0df2179413c84a7026e110c11e8186816b04244148906815f04244149242807b02bc9c380b5007a36e426d846d117e4d7c666403d816a081401e84cb015e56ec4388721103e19349c380d529ae037c70486cb09c2220cae18a11142642dc4e088cf0dd21bbc33585212615037e01e80af270e02d410280d529ae132cadd887109b6037c9af88bf026633bc36595c31432264c13088f681bf136c25b80af270e02d410280d529ae13f44c589272b8e02d406a820b09b612dc0579387016a081406a94d709fa262406f811b0d9a32aa06ac0b5007a132c05795bb10e2207c3268721270e03540de935f275a33dc7108243097e064c38b872f26ee5a7c4e485bf125e4abc2fe41bd815e4e1c06a80b5040a353410e95b919ee3884b3086cd1249035605a803d099602bcadd887101aa4d7c9d6952d0267136c68188810d7e4b2c23692ac81ab0354a9680b481ab035425b8133016a11b40de83971a6106f626d80af09fa262485b864d0e6600dca2981bb10f60b0c1d7413381aa02d42098989026600f40de8caa826702d410286cc81ab02d4a9680b5015e207c25b846d00be23fa05ac0b5015e00f426595bb10ee21d440f864d10e231849b88ccd04864e1c6dc84db0e2e09d40e78dc28193029c10940b5815e4e1c06480b503e2323205ac0af01924d7c01e84cb016a07c412184db007a132c05795bb10e2207c32693870e2e09d464c93ad29ae144a05ac26b186204cc05a856d19b5032601e84cb015e56ec43a887710e2207c326938701aa090c0648d4d191a1ccc2738717043238840e7c3710c9a44cc0ff937f01f1032606a803d015e136c06481cf04461c5c13294bd0a25099638b84db097e132c23a81e906ce09946984283897e0c94813898908360a0a111c223015d0d9e26595bb10ea21dc40f81b10ac60d6e19785aa85071c5c25f8989131642ec49393f32bb2537c12b806101d6037419e41cf8192136c06a803d099602bcadd8871103e19341ad81cf29e20a0ca2941cf807a11d40e7435b8486356438b82758e5e0862132c325204e14441bd41cf8e2e1ccc26d8243007a132c05795bb10e2193440f81cf04320e5c6f542198d6a195c9658353144a16fc4e086630bed073e26d84bf04860c9481395531312262c1bd8257217642dcb7780eb01ba)) (q (ReplayFast.packedGroup 6 0x153208bd70b197d02c66338d972cc2334a049c05b01620df404982a301f1024e058882106fa024c3a086a50dc23fdc85483350b9e1dac4fd860710ba21347fa8ff90fe61ecc41840d589960c5a058c0b109960c5c42680d5030610441b940d5875a0b7c265831710c22174add8877103e1c84068930b060e1ab48e18fa71fb63da48e640b181f2057461b8b8f18a60d5463540938cee0dca02dc05b0162024c08b821528660e8c1bd8dd101aa334c389966f1bba1ae40e98621112a4bac5128927110621946cb84bf0486132c0df8ddb01e2188c12d8dd9286a4f64064818901660ea425380d12a1a08bc85241bf8996057a08bc0b100b6024c08b81bf1b8d045e08b81bfa8ba06a65018778822f1cac5f581bf1bb6189c38881a90d4a016435c874313b6277485b8927022e4b2c1988cd283531cac5f581bf1bb6189c6cb93970352334a0dfc26509da517423f81bf2ade1de20dfc72128ba130439f81bf0b860efc548426597d63bcc669871304961cac361939b275e365c6e890f309e20ef423a8a73285621dc43a87d71cc90856a198dc681f3319c0098dda812703e4a1980f90162016c6e38c6702ba08546ee809319a61c4c23989dd1382132c40f802b10e2570210ac09319a61c4c36893af100103e605880f9270e05746358b8f0c4e0854611872b272e0e8462941d98be2365207cc0b100b62fac633815d01f216346cb40f98da21cac9cd815519a502c60ec83a303b250cc0ec80f90162016c6d0854319be1c4c25f80f71be603c4b378df511025504512892704b60624b3683a91bda22546b984872c9a5c2207cc1d928660764058805b18e6057407c8df52a8228ac4da926726be337a07cc0b100b631cc0ae80f903b309941be81d90d4a280c3b9426584ca0764058805b17ee51740528bd904ce2e9c440938711ae13145fd81192a6a03c46958f1284cf517405284ed09862204aa08a27221a50140dd85e524f21be49c3949684cb0764132945d016209d49c388d7098a04641339535250e0e9c6728cdd1a5601ec65888810b4909d60ec826509da130c9ae88d716da4414a9a8015044e563a133ceed01ce03946d2426583b202c402d872b0e7e09946f987110c4e434c22b8dec84cb142c3618da12736337a0ecc1d904570df40efc70f03bd08660e08cde83b302c402d81d90456057410c938717ed08ae6398c25270e1394389800f075e31e210cc15d270e36842fc8cde83b302c402d81d9042b4e1c1cc41d9843231ca081d6611b5502c602d8103016250cc1bd966f27b20ea40dd81d909ca1cac4678a2712f24434a028e0707ce360a0ecc881064d057e40f95bb10e209d2058c10300b602c40af84ed268e5174012830082bf02c438984e502be1a941e7415f82be139439580b10e26090c5ee84bf064a076402c88810d7255045128a271456244c88689b50e86188439f90d3112a30041d684810e7e195c9b183530d0606ec20684170b7e14fc13c838520b507665ee832509ca0dc40f193a3274a4eb410784a70942047c6008a9125d62f349918a2882bf02c4272815f03820df20afc4e50162057c02c81c18e260eba0afc0b109ca1c4c1b881e3075a12040af84f1274e3a1c0e0826d10f602ac98d94f282bf1cac0af86c30d79057e2f58daa816302c4276934728ba076418040b1842a2eac39580b119e61c44313815f0d4a099c67a415f8c4e1c443958cc5064a057c22b8ce882bf11d40af40b18162085608b81a98352503c37c90d3042a1dcc02c421589924e8c10a84a715220eb20afc4e5077a4e9c743942b023e21ec15b88cf218e0da2081c05b02be040c02d82bd04ca1cac0dc8b87270e003c6168c2f0e22189caa0822b290d0af613282a7a70e0572132c265185205543958b95001e322402c87110c4e099e35c94872a8109960ae80b1043305540ae421788b6570a0ecc4e50e564b2c513910d0e7e0e942f241038206016c0afc15f0e56132c1259433027a1cfc080800f191622041b5954082bf085c0ae410382060574007871302be077c052415f8e56003c012837d192a317c313939682070944058c73f049616341e840258d721c4c012405b8162057c0818dcb0e22076410c966f00b507661fa8dcc8207086407b805b82be02c410c8c6302ba016c0338cce80b712e410c815f0162318c0ae864d09b6040c415813d00b5057e058821902be0764389826482bf02c410c84f702be099c007815d184a31e4aa08a2d0bba04144c9810b04c23152133c64d04964d7c612846d0e5604f439f91fd020220ac259928482bf02c4389815f001e057463c81df8d7200920ecd66f2cda4f640ec81df075210bc1d18cb119ca337466084b70579099625c84d70c8a032406b8a82819350d425493d928724b94064415f89ae057c0588219027a1cfc31c91fd105612e43898103086e1acc63c415f843203e6390873d027a170c31c91a10f3a156407c91328163086405882a7057e104c06a837b02be335c668845501aa0dec668872b25d6220c5138a2b11da26d41328cd9112a1ae40e988b30c42188c66a80b307520344657826705d63b1a132c0d504ca1b643e98cd488270a9c007815d18da1ca4440836b150d0afe15382bf06f659bc3bc42bf801e05741b982bf18d90a9e07b8093054e308c38785ed096e0e8c65f43738d8a1acc63640b18162) (ReplayFast.packedGroup 6 0x4e1c5e18d1f0e564dc42f58ca682c304249c3800e8027004c621410984d20164084801900b60ad415f82cd05a60e8c9b8871102c2332c25c859482c31cb426b871102c10b4e26b871126e21e2465442cd8026310c388805905860e8c62f42c3896e165215fc269056a016c6a58109057e1cb402c937119ea4c7c4ee892710361c2215fc01319150ad6134810900b6355470e82b519fe12e43cf8594856b4dc4141c15d192909a615a82bf00320424141826905861c4446e82cd0d861c44396874713ce264ca84872d0e221d1c4f38993204e0b4c25c83a919590b4e38891a4859b1b0c271872d07d90a0e15a82bf00320424134828307461c3c3d3859485071cb400782050d4a1e9c40a8baf0b9a297414142bf8212006415a82690e1e003c15f82c30e5a237416686c309c61cb41b893c9068e1d1c08f81bb13b627744938645005a10c49d784370ab2155c40e882b233e0ef423a85c90b96176a166c3650c850afe38784e30e5a003c1028b6119e61b0c98f94c127920d1c4ed89dd275e53cc21b8c0d023e04b40dd89271c0a21ec41581d90c8a11d401a851f1b6a4dfc1cd82d8856b016c00c8109056a1b0c13482bf07461cac134870f09ae0af215fc70f057d0ad602d81091a9209a4395931f13ba249c16196ce84d34dc400741098212016432684cb01aa207cadd887710ea44cc068891103fe0ad451b409f899656ec390881f0c9a3bcc13481070dc206942fe938f0b8e171404f84030b5615543f385ba85970c9499042a98e46017c08382a8841b18a41fe4109821204d639d872d0e1e5b4c45d89da80db170c31b873b0996035440f8721226617dcadd80d10f3a013443a820d00da032c01341098032016c09a80591a96135c361870f103e44cc02f81090e560af2161c3a306f90afe26b86a50e561b0c15ed13d043a19c2157c637261504d6361870f2dee0354415873b226618dca7e80d10b860594a0e411782ba310a076c6c301d904160ae8c8a81db1c4cb6340b181da066412a40938e7618e49a64019822e00641cf8092803302c46e38093022e0414667805b1a4a0544593872d00324c7a049c0b1026a333c6c9871300b602c469281cb01621c4c02d8d250e5a2c9c04982050d864c7c4ed89dd2176249c9d795d927e601840ec427589b21c4c39686c3263e59dc28b834713ba018422a826f924e076209ac0b1012609bc6e386c30e1e130c09a426f8162364c25b805b1a4a08be26c872d0535045e058805b1a4a2f9c08b8d9306fa08bc66782678e26072a117c05b01623494088918d1b95072e8bb9268822f02c408b8dc701261b0c38784c5026b4ebc6e288d7250d045e02d80b10b3a349200cc71309b21cb44ed89dd2176249c3a6801904e502c6049805b0162045c3619371040a0eac9c3870f0e5a1d1c4ee892713b642dc09a81cb25d2099a0e5d2e906f904d6387872d0e8e277449389db217619dc35284e7275e53cc9f995d910f601840dd81f919a22cac0ec8d94822f1b0c08b8d2f0e524dc464e871308fe49a44ed89dd216e272c49383af0af2134c248825703124d8c44b81bb10ea07e49139598822f4dc464e83ab17721a943c18d1681631b0c05840af8e5a42eca24874d04e623ac59e81cb015d02c602d80b1026a1c3c117809326e213641d7872d09b2045a133c6811bcd08be6ee8215a2ea054e4ed841e826b34a41518d2e8163024c02d81350126054c9b880b10746024c39684d9043a13649b8870f0e5a1d1c4f389932b3e32fa058c70f0d4a1364396874713ce264c05841538e5a19dc1028b2f0e1e4c7c27393af27920d1c4ee8061124e4dc4669815303b20e8c6cb41d9897e1ff406e825700660cf20a9c6a517d64e6c6cb413586e234a426584db0e1e1cac9d7920729e610dc69389dd10f620ac1de847503d2249c2209371193a145c855846b0312341c20087ad15220b2c1668875004e05f428e8152822f087466c40b1843a045a049c093016237340498c6300b656e469240b18126318c368815d0162016c69284e7026a4c54667871302bd04d60498c6300b634940ae87210da21cb43528be71b264e6c66785c30e76159205ac72309a204d2058c09318c6016c6928dc70412333c0ae846d09a2207cadd95b91b9a02c4326810704d22d249c7852f0f5621e48c28869058502c60498c6300b634941048ccf02ba136439686a51b2651344c4863701a61f02057c0330019024e02d8093015e30dc05884cd016a308c38983af18da003c361815fa9ea23f49e440b5a62a003c38783af18d902be058815d016a057439080af262a1b440af84e9077a11c4396877b2e01057e39686d102be1c4c3a385af03b1057e9f18cd0816b4c5464e87130da21cac3a389dd124e4c5464e9661073e345a058c0b1270e05741e08b8f231a31aa058c2a7186d024e02d8093016202d4007821481f31cb415740b58e82193405884cb016a136c36180f9186e0914396870f02be5c043678c6c81f3136c07c822f041232fc132c4b704dd08be8af8c9c81f3132c26d95bb103e1c843268249020e09a49c785fd034a0fac1fb93730b8e1714a528403013e16ac27a83a90fce0b4c749872b0bde356a058cc670da234a439680f9099602d4add887101625c041348b4913ba0624290843e842b05741518c6c837f12dc38791a4816334a463380b10e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc40d8803304fa0e5468e84db0e1e1b0c9d783af1a3600a469040338d8600ca063c1cb1b6d00ce01981b10e1e01b427394f3075e058443d880d199500ce0d884cb01a212e439687130e8e279c4c993c3088e277449390ab29be00ccb3b80c713b642ec3a68177031206ec030838109b20d7c1e4806d040a14540ec867703fa04c20ecc1d5123219f414387cc82632c3c0d140d18e5a1c4c3a389db036201b406881d903e23a9a068c1b10e2601b406881f11d2d034626583bd08ea13bc09880d1101a572412041b183621c3c12786c304fa0e540758ca2849f09f40d8870f049e1b0c13a402980da13bc0688397005109d625f8610849f1b0c1ca872b27360e5c5df42118e1e03aa0fec3bd09de10043be88f9087506c62ce81b0815f1c4c1c084d9015e0a1c20d41b18e1e06c40f8806d0d86139ca7993af068e21ec67481bb0ef907c61c9838f005106c6361871300da081427393af075e06c20ecc3bd08ea07c20d8c72d0e261d1c4ee8927097e09149e4834700c25bbc0ec418da5d20292075c72b03f90026396874713ba276c122834727925bbc4bd80610011034eb8589890e761cb4aae86210c5222ec0698cf881a30b24ad1402980da4dc436180d100da00a4265821104fa1c3c5de806d0e1e132c10891ff00da132c108872d0e8e2ed44ee892713b642ec18b87fd01d64ebc1af8a4f031a068eaec800d27e5042642c886126190346361806d26e20e54068872d049e4e6c0368029099608440d881090e1e068a127c0d100da00a42658211049e45e4661424f8e5a0e0435e901c81a301b401484cb042209f41ca891b01a106c60d8846b08b24072108c3bd08ea04c4ae441fd89b60af20d5c5932caa347a014c6c300da00a423f937103fa1c3c0d584750e5a068a0fec1ab0052111c036847f08ea4dc436181098e5a136438785170e8e23cc4f384b713260424a1e8cc2835701b49b8802908fe111c13e86c301a1068e9d7901c81a31cac387874713ce264c2808d1d19722efa014c02901a2154a098c3bd03ca07ec0d140298d6209f41ca8029026206ec0688fc70e1e07f448d413180da09f4358839500524dc411c8189035603447488fc70e1e246c396874713ba279c49389930262042418b81b083fb139c1a3413185e60bb48028f5b1f3900a63a0835f00da081427783bd03ca132c0fd81a304720bf43d6902303d221d401486dd0aba03447318e911f8e44640988fb30f62285a0fdc24f042106c66598455196905c6387841f0cae48ca093c643181904266b08d5f14ea32b2081c8c510aa232207cc86110b2230a06ad2eb179501f6073828e80cb019435283c9002601f41c187410dc21b0c72a407d80ca0c9c1be406d80ca0f241c6801280cb01940ae83c900260b4c00786c305d2040c036872b0e1e136c037807d05fe027e21b94f3279257d41a3407d801e0424388874729e6276c44090b70efd01be0078367022d01b603282d306a9019636180650792004c3a084cb270e56ec06a836510ea06c4197817100da1b8408180f91d9e027c1fb83fb06023eec7c88281064e5024167806f00fa218442e8fa71d0a3fd47b4894a81f31d0437082d30792004c07c812705a23e9c14281fb09b20d9a0fdcc5f04ea30ba093c1fd112a0c9c7b6800119061054198410385a630f410a8c8a81f30b4c1e48013183e1c3c9d796f30a3230ec43d844709de1efa032c6d100ca4f8c08180f900c9040e03282e902061c3c76781a513d2139c1e48013068e4f24a7981bb023e21ec931802703f601b409341fb89de0b3c222410380ca139c39682e90792004c387881f0e8e0d1c21b94f313ba06ec415887b124e0cbc08186790b550256168844480cb1c3c395806505d20b4c1e480130e8e4ebc4ef89e7061a23b44c984c92b763b3c1f583f710e203540d2818913d23a0c140809509de4be4184839110ba0c2c0fd8d0c812b34fc8138d1a80cb0ba4169872b0e1e1d1c4ee892700ca136c3958095078619c2174c3c9072a004a084c15d001e042414141278e82049c1748e070e1e1aa2081c10319d1015e193805686ab05741aa872b0e8e05744ed89dd216e249c1b592e901bf003c14180df185d0dae6208c1f103630d212ac713273209521b2c76f0ee220920fdc1fb059e01bc94e42818e463a0c14043558e261c4461643539cf2277219eca1b0e96424c2b09080866330bc28c8c8a864f19dc3b94317897e1c4c12b43078e4a061471a42d98a8e1a9a169c3c904fa004a166c4c10be90afe644826f8e220eba009c01303be00620fcd43b2176054a084d5771901019668e96611945004e08483a100ca042400993710756235c9c3877680270424032805b00324e1c141815d0026317c58183ab0149052698a800680cb042403283ab029105863ac8cc28293016c00c86a502c2173c0a4937109c61c4446e826f057e1b0c1a39189275e06ec43d81f917b50afe3968365103509be27186c3068e46249d781bb10f607e45d44269a732206a0b0c5cf02924dc41d588d70d4a046438089dd124e1684b6d4135924e2774b69406582120eac134801902c204d410284e30e5a4dc438782bf00ca173452e86c3263e4f241a393af13ba04b413742bf8e1e01945d7426984d2058215ac5c30c6e1cec1e2941d0aae05ee0bd942084d304d400741618212016c0b083ab0d4a) (q (ReplayFast.packedGroup 6 0x29c05781190052034c39680ed01ca4e5c76488430c4e5ab46f980b7015a360415685a881db1cb43898127124a249c85b89dd0e921d1c31086b106a24ba4195805881a700a469a8bbf05ce3522057c0a70e26003401080290c6e02bc68e8da101a6567411640d38e26031a057c021001a1cac31b80a70e26002405780d327024e6c493822d07b1034e0108009001a029c05786370e2600a41338059045a249c42d40af8e562efc9cd93970c5202bc6a340c9ab3a2772057d1ed07b1029e006800917563314053811919e6189c07481a2814f00840068ca30e5a00a466f8cc5097600245d58637014e334c19293c50252296c4998f3110ae21341d683b112a64e0c67492e108f6035c2498f1e814f18dc2e18cc519be2eac41d894124ba0e4465a820b01da0a5478d800302ae39f2006c0a7001a00843d7803389b60e0401484ad1a31003605387130012034c396816f005200345ec81990e8e1ac45f0803301920292006c00902de034c0538029001a1cb43898bfb027a206c31080ae82df034c053800909721c4c0b740af8e5a249449390bb216e2774116874d2d4202bc3a3416f89b2469427f8989217642dc45d874d2d421cec057c67f0149003626c872d09721c4c12191a51c8213fc0578197031626244c590bb0512249c3a68273001a537a069c0a7001205ba053c009004205dc0538119035600a40df84b726f61c3c06941bf99822acc66441ab994e06ac31381a386de3bb2053c17700122ebc0148021173e1bb41c386210c462eb405380590db20caa0bbc1bf0e5a05dc004802903ca330425a8815197e25040d140d38e5a12dc26c913d2e16262485d874d216e5a8406981da83cb16740df41db8cfe01620dfc021193600a464f80090e56136cacf8989216e234441594fd0347271c02c4177804200245cf872d00521bb45d380a700b2118430e94fc82df0084014812d80fe2eea030c061003103762738289034501864e38cd880131b0c06e8009005203bc396870f0e8e277449381cd13b642dc85d806109ce576499f94f3037620ac43d86450a564b2c67a400981ba03bc396870f0e8e2774493812d27160374077872d0e1e1d1c4ee892713b60084004412d8e5a1c3c3a389db216e139c99f882b02ed03be010802903c903b666281fb19bd037607780ed02dd02be05784b90e2613643968245204e554c4c48e4104b242ec85b8289032e062c06e874d04e6233c33f812d080e4852057c245029e12e43af80af131105be387816f0d8600a40ed8cc0830b1cb45ab416f8e5a05bc0cc931e82df061426c872d02de06ec382827082df00a4671872d037e05bc4f341bf8fa6107c670843119c90616396931f030a066626c8754830b1cb401486ff217642dc0df86b310161cec67240ef80421b0c10840eb8d86008401481f1193d018601080290d6203ac387818500c20664396874713ba249c0e64061830a03ac38786b1004200a46798cdf198a2a9c65184bb048a1cb43a389dd12a60e5c669832509c60d1c9e4806102565bdcb1a882f105a0ed41d98299068203bc19f41cd839a4e2c6d041cd90360c5c0cd8df2830b1c3c35881cd0e5a13643a389e713264aac3588021043a06120fdd38519690796651819980fe34d20bbc70f128e0792004d0b721761c3c0a880291a6a337c6d08b41267e4fccaec83170ffa12fc4158177033200344a383251bea106c00441f18e1e078625a872b09b62d5a0dfc029037e3302075c6b1004203ac0f0870f0e561d1c4ee8927095e4e2c273870f0d62057c0f2c3af19e907860e686b10e1e076e25a91a4839b1ac4010821081d700a401086b101d634d438784e7086e20ac4a382191be903ae3588021030a1c4c25c91a501d506160148cc1037e327a0b0c2e50e9104f69cb871317f62fdc07893950f79048e5438da081ef541c02d40c9938e2f72053cba7138e2eaa010c021014e032415093a5220a13443929455019e4d740d093b9049600a439f820f030a0c1c93993791082215409140c98a160082059c9c116ed029e2a1802080ff4e2c49389dd0d8612541ba402180421cac2b781608043280c053802128ba197c67440218e7e029c13e805b0e1e008439580b309da1b0c2f287470376276c4ee90b7139607349b1830119b233b4730807e81671c3c674805910ca1acc2a840a78e5609f402d84db096a0a6a010c70f04fa016c010938b097a249449390b71316277407b80c9083e016c38780a709b604f427e90d303c2111c22e87270e8e1ac436080b2814f4e8c26981e3274a13f4223872b25ea511443d86b115ce08fc05384428167240c11f80b31b1104f63af90271b5d0086a19827d0e1e59bcb31802119ea3364665879919d90326a198029019204f413e94352cde598c2698e1d1b6e377413f8e06827b016ca808df48193090c39486b30cae05840cd966327b206ec17b8e051b564a844928929124e25fc4e189dd0ba21d0a010c1610e521acc09e943527b2134c0dd802112a2276c3a186210192035c17b8cc319a233a41d48cb3052a0cca010d0b7139620fc59c882b0a7e00820ecd3ad00b107361118cca8363074c701416184fa016a004c4e3068e07349e4812b00124622014c3c90052004a098c1292b4d0026443800881a3120426483bd03b607ec0f2948f004d00ce39687490c420cac19d402980da) (ReplayFast.packedGroup 6 0x243c9c883a7270e0e546b6411b801200fc9ae8189220a035c09e802100520e9c9c38d3902363442059c0b32bcd031e43d937c8113002401f870f013a008401486c301122f045fc872d10e61d1c4ee896d26ba062499c83a7179d0226004803f013a00a49ae91050312035c09e83a7270e2fec08d8bd0807f1b0c387809d00120084014803f01124e1c063939b05561cb445640c7a70e32941ca813281131c3c5d68bc117f212fc0c7403f80121c3c04e802111ae4e1c08c81ab02ce18a415581b10c521c3c396874313ba27044ed90b72176278412282ab013a002401082050052031c25d81bf0cee139c9f995d92dde0484092816f03a6075448c867d052e06742928089007d06fe08c87410dba3c4497486de8363595441c8ca6818f031c0bbc3950031059e0049387004200a400684bb02ce06640bb41aba70e235c2cf853483331c3c0c7c19b014d05de014802100124e1c00688d7098a227c3d48ba908f20e9c5d0964702e70a54232903082cf2e7c82c8bc3033604f201fc0e3007d00360068ba6826b2eec03f8b9e8267335474f86a2801b2eec0068bfa818f2e9c64f88dd19c5029e39683530e8d02761d58008806b1f2c6a0400d8e5a1c441344009806a008404e8d1d0e5a00346da8711005236843618873018e00245ee862711ba4c646cb89db13be23b474b84e7013e0b240168d610a961194b488db28013031c01a809d00423474396800d1b6a00240538133138218346d940c7806a02740108d1d001a36d438880c6814f00d4006809d1b6a1c440148da100124d74882818901ae2ddc09e8db7026636ca04ec6c3014e00a40108009006a0274006870f026a4ea410286770e5605dc36c818f0e8e27744ed90b702e603a436c896d12a634d443981670eda34320c7c72b177e1d1c4ed90b702e505de3a389e1121e27744ed90bb02ee189c07489c1031e0664439816f29ee14a42918b5d03621024aec93f3024204943dd419991ba37c400c8a970fa9063e69a8d4710e6148ca7b417793822fdc60588730c46148c9b6856729ed05be4398659031e478a09ac0350e1e00840b7874713b642dc04e805900524ba40b7874713be23b402c8d3510e6077c6948881072222c42328d0c814f003401a809d00423524396931f13ba270400484d10e4a003401a80291be621cc387935d220a51540c481a1019e029a04ec6c3035600d4006870f00120084014935d220a062406b809d026604d4396874713ba25b409e8df110e64ce41d48d7e813b00249ae9105058a027400693a9035600d43878021005205bc3a389dd138206649ae818902ee37c45bb8e188357002401a800d004200a46a48df30e5a21cc98f89dd26ba25b40c4933907523602053c0a70cdd046e43984650fc6046c99c41998ca2153c0c2cb430b6d05de9ae91050312035c09e417389ce1b920b7c7290e5a352a09ac13d1a8d03b62be82f1224d00d60b981350e5a1c4401a81992da500d6388816f026a136439680ed00522f6431388dd0e9200644ed89e7216e264ca848d5d25d6367c23d82c9006905ce09a80ed001a05ca0b7c13501da00340b9871108ee00340768135001205cc9ae910501ae06243968029263e05bc4ed8133216e048c6d34173805210b40938da482df00a409e8da2826b03b4010800d1a3e1c44361802903c23462076c59d01da04d4010802902de58444c889b50e0105be38885fb1775059e05b95b48123024419f416187ba125cacf40ed826a03b438882c281db00249ae910501da035c0c48135001a008401481330e2212dc09e8d3708c21b0c0694133a6ba441416293a9026504f638886230a461b0409e89dd0e861bc4377840a827b26bc4e086f4826b167409a41278d861c3c0934135801a008401487d91a7104b62a4961c824f13640c240ed804212dc014822f0e561c3c361874713ce264c1fa96111a7502be3fb883112d22822006c0290012003405780ef083e0162057c0af001a03b2077c4d12b76207c39182490b8618dc07587c10a5a5b8a057c72b263e02bc004802109a256ec40f800d0e46092401480ef00b218dc98587ab01d503be4ed90b713be23b40148d3510e21ae44409541116234a423283911a1903b627389db217642dc9f9933f2596047c41594fd00b102be057920681d7170c0fb40af8f2600844ed89e7132602bc85d872d09b209cc08f8793001a002412484d102021cec02c84d9216e00a49558122815f279c4c980ae81a71cac26d88f2814f195432b92730e760162006c0092d16129431781a12a56041c31c92e502e60a3415440098012029c00680d30e5a1c4c01481350399002600480ad0012059c89940d3801a03ba053c00d0012008465180a71756047c9f990bb13b60ac467980ad8c6e4562053c021001a328c3968009023e04fc66984e301590036004811f001a12e4053872d217d029e01080a70052346400695cb004202be01496111a31029e053800d0e26008401484db215e04b2053c009014e1cb408f84d9015b09cc85d89db0e5a4c7a053c021001a029c004813f028a00a468c8d392d5e0062053c00d0e26008401484db014e14e468c40a7801a1c4c11e9026801b002408f802901d61cb426c827321762624b8592ab198100260108029001200340538713015e02b468e8bdd1b6a3684396862702c102b60108009001a))) (q (ReplayFast.packedGroup 6 0x15c0298cd90d8a057a029c05703b602d400c81271bb9007e00e80250272014c611801900ae04e4106801f271631b40c189250c9206f2029c0190272076c0298c66803b009408b801d002601fc09c81b300ae04e43a080710dc211f203fc05f00ae04e4038807f18f1007608b8025002604e402b805f026a138c02b881f270e017c03889110652339467a86d10a42007209ac071185d049e25a87fa820f1934083881f1692134434395bb001601449d5878102d605a416e411782ba0092037c45f27ed014e25a8126804b014c012806f0012345c61b811b0f2634a2037c053004a00641be89c71a5210a44248c9c804b0854009806f00a613940ef802500664e1c10c40338236307a012c05300de085400984e503be1cac0128033022e016409a86c30e264e6c15e8d1c826b328c60f8c9f1936083c25b845f0c3900ce0ef81350e2608748578032843b30f45b88d34804b0df40128134843300d462082e7187104d660f8135193d077e3878b9f17122eec08d8085177d01be029821500de077c00386c30e1e1c8c2728249086e20ac044406f89ca01ba10ac22b0011083e05694fc839700d41378b988113170c39d963d0569014e0448053041e072c004938709ce1cb43a7870f015a0d9c02c873b23da22ec0c19442841f02243a0805309ce1c3c0e5802900124fac0d986c3279210dc7a6811f105653f437041cb8e1e072a029c0890e42207c124820f1c6a4eac08880090bbe594c10a86772422014a10ac00701e71cec0794089806a07bc10a821900260874111878b01120352111c035003231ac1738c22843b02945c8820d170d086638780090397072c1be4089806a022435994c0842b07bc10a800682431c3c1d7837c815f139c39682450e1e1acc32b94f3279210dc3168889024202ba108cef7177d083e0888028841b1acc00f420b8e1e107c32b86b323b107f62c7800883f730a458e8c8883df003c352800883cb0df400441dba62a015a0eac07f183d01960328b9080d7071403541d3852a0d0c19f87ff093a0f84a0641cd8e421cfc05680f2837f0c9475041b1924e1e3a0d5c32525450676485878e833312d4979418f896a532a0c6d1a7252a098a038c7212266170c038851a827f04fc4a0417787620c9414a844b267505c625d829502e10496192812482e30ec422588e281ef195c35c837480c34d7c01a405f80be018407b803f00ae05c498a82a32b7234d20b8c05f0236017c03080f7007e05c469a81ef19bd05c602f806101ee00fc92695b9193d03de02b806101ed05be35d87290e8e279c4c98b710d5246446514061872e01820b3c7290f6e1cda030c05f023601840aed35f00ad018602f8b7100c104d6adc89c71945018633b81df00c2334a02fc3ab00be015c40f8b491c6a1484438813480bf04e4036805f18e6136c0e08c2480bf041402b8139138e1ae461e888109ce53cc40f871300be30a2082d663064d019e0338057875604e402b803509ce041409c806d001e00d40ae8c77138e32520aec13900da003c01a816702ba31e20b3c71108ee015a0aec7110396015a082cc8904de041202bc15d072604e402b803518821c440078c43099a0eba0aec13900ae00d40368c39187a003c4e38c4280af04e400780352cc6015a09ec9c718cd04e61d18008826b1acc0b8407d82a201f208bc00f022d041600781048267119c2154125897e1a4208dc205054d03560078282818b137416540b38e2e5702058c715016101a63588068813b13c406240938d86557a044c70f008901c609c809280c700646e7403f840a01b2009c3c9002500d6102815c803b11841f740118e76205a006c24d0039002604e80110e5a1c3c00680090052131446b9387006a09249ae9105074e0e549869379250e492caef834f05aa12c426995850d8600fc03194c11f6600049f0834680c72f5c5e491ab17b500fe0148bd92982006201ac009013a0044387800d0d8600fc1ca8034807f0024014812517b100d6396870f0e8e2774493938b1746530465f401f897a0662008c0110012130c010800d00523464025935d11ae0e9c9869379072a4a1c68288532756119416b80710462018a008c021001a00a468c807f1935003604e8009004200a426288d7270e0034124872500964d7488283a7072a2db49869379250e0a840c495df05aa033c40c880f0022007c79881290b661de200fc24926f21c94014930d10325614407801f0d8600d431380b30b66001a00fcd090032176469940118e1e1b0c46b84c5250e00449d78bf48023092488288d716da0334262937926ba4a1c92584b110e20e541d384bb00220c94282910511ae4c343ff80d716860d1400f8951216e0352008c7a917d10036008809d011200fc361800d097600249c3811911ae1c3c0cc94c1072a0f1c66b4089813a00249c3811911ae008404496551dd90036004938711ae1c3c0108029023600343618125a98205da006c6c30019046e08c80291776595469c863d0c4e3c3a01fc09d01120044396931f13b642dc01f818c811302740108029026900fe28789da80230224004803f0986027401487250096441446b83a7270e0e549869379250e3e74aef8819101e4eac16a81590fde004454c800081671c3c39480b28113022431486c1001200fc387935d220a062406b813d02361cb4106874313c2) (q (ReplayFast.packedGroup 6 0x1402d8021004a016401a800f003e004a012c72b000a1aec933939b13b642dc091402198e61ebc62a401d8032016c002806507862fda00cc005001e337c004c72b09b60014007805b184a00cc2f78cc0800b1b0c004801307260064389872b0e8e27744938bed000a00249d7813918fa042c28c40198012001400c80210e1e004c00785f119421d5c3b98cec803300240a880190e5a0914009835f0e2612f40538747032e062c4ed89dd004a06c200cc009000a0074396800f2b7200ec3878018807733b41a583ba803b004c09c800f184e00741c98c28803b04e400780130716308425d872d11525c02002c72b003a0012012d0bb01b9008609c800f0026307c02f8757185d001600280130726002200cc4e702be015a002c00500421cac004800f0026009449c8cf509b60062012c00f001204e40d98021004a003c38781e11945009623384e700261c3c0ca8025013e38ec7a484a30956109a00cc00f003233d2002c00900260e4c004802100ae1c840098005001e1c3c0b740218012015c09c800f0e1e07849c38c28803f20ec1074009801e1cac00483270042007400f84b500761c3c069403b88be1f6a00fc70f00120c9c010872b003a0df400f803b0e561d1c4ef830d13ba249c4ed90bb001e0024193802103660074009803f0e561d1c4ef830d032a0c6400780131ea20e3c2868cb3089e3d2201fcba928fe1a5cb0a85d280771d1c4ee896d001e33141bc901c803f003c9d78c2680131cac00e81f10011007638980c90e8d0026387801d0e5600243a3801f270e1cac3a389df061a27744938021001e004c02c8c29275a0654257831909ce027c1648cb4803f27744938009001e4e1c42d401d938e03dc02d801d270e002200ec00f00261c3c614827d02dd0026387872b0e8e2774493801d138e1c3c395874713ba249c004801d806a003c010837d01bd002600481ef0ee5002600e80090e1e1cac3a389db216e00ec01a800f25d20752004c00900250076007870f0e561d1c4ee892713b642dc01a801310b607eca6892e9095d003e00780610076004c007838d003a00fc033801f04ca3462033c00f003a00fc00f811b1a69007e0078035002656e400f40538b86460200ec01d001e1cac037401f800e092441d8066803b1b0c387800f006a1c8c12485c3003a059c0a4873b0e161954395801e803b003c01a84d12b76014c0a8801d000e003c01a803f01dd0076438801c80a7003c01a84d12b7621c4009838d0e560e5c5ee81950e6e27744b6933907222f32012c4e7002613bc395803f040a1c3c39b809f13b60b24329400f80b601b40078013071a165c26d959f004a13fa007c05302aa003c02d8053270e30f49ae87250e5601b412480130bbe4c7c0c089db1282411c016400f80b6014c9c3800f02a230f400985cf06be02bc003405380a60e540094053801e016c64482b113ba254c0a881ef000e01b46398013057e1264248838d18b203a402980751895014e1c88012807709f40094033871a004a004c3890011009625a8c54801f0574007801300ca002401080250076014a012c24900260024010803b02a6004c85d90b7004a0e0c9748bba801f0574009800f072a00ca007c0131076092401080a5001e019e39d94fd02960212019c03300b7004c1c6800880a71c3c93489db216e014c00492e91711014e1c480128067271c5ca4025950e0842010c00902720df2009c0210236019c010803500a600cc009805b004a01c6038810680cf01fc010c0530066004c03380d5286602d41be8021270e088a06ac0530066004c06a815106fa0412033c11700a7004c02981550069014e00981b90026019c0fe80530026016c019813c803f065439b801f13b901fe03f8012804b377466c84db0049045e01980130cee06a4019801300b603dc61141058042314c61187af18cd035601980b50272015c0388c6c816b00cc0f28b8e810b0f1439185c30f3a155c38584330cb605ea03fc16700b500ce019803509ca1cac009807f0ad220ac1bb883e80ff01fc0198035020e004a03fc033010a00d2019c0b5020a01fc01984e50026016c0a8811705ce07049c380d4822f1c3c36183af086e0df4617882b041e07ba082c07f0066004c02d9433016a2e1c07b80a5270e07ba05ac07f002650cc10a407f816a01fc00981510066041a03fc01300b602d4082807e820f1cfc125858d020302b43b48100820b00cc05a810500121634009410582a200241be801300b6271c0a8800906fa13940e0826f19e502d605a872b0026016c0828107096a045c2b4882b08c24a1208bc01300b600cc2728b870e1e16348998b8d01ae0c941e688ea820f2e5402f807119150416272805703de072c05240b589ca04e409080088067004c0dc8033010b05540094033802607f4019805b00ff05440f7805909ca271c15f40338026019c0198053800e05540f7403389ca004c08281fd02aa072a012c7130109007e4e092be803b065410540198e1e049a009c025027200740098019186e1cac08b94571939004e00f872b003a009409c801300ae045c01986c50326144412a40338e1e13943958c9f024e00cc651401f803a009400981391872015c00f8c1f2716249c4ee841f00e2310a00fc13900ae017c0838c42803b007400c872d003e515c012801d003e1c3c27381f90e5a) (ReplayFast.packedGroup 6 0x4b60028db0824f00146914123800a3702090c0051b7104760028c50823700146bb4117800a35c2086c0051acd04160028d1481fb00146be40fb800a361207bc005199903d60028cf681df001467e40e1800a340206fc00519cd03760028bb281ab001465e40d3800a363a068c00517a9033e0028d8a819700145ce40c9800a37a2063c00519b502fe0028dea817b00146ef40b7800a388a05ac005182d02be0028dfa815300146f240a7800a36f2050c7350dae0fca04fc4bf0f09026e12583491d861814a2f408781960594b0240858e32039c2814079a472212c181406f83661dd201ec005007901a6002935b0079019e034808480cb006400380270e6a1b5c1f24027804e007400c800704921c94882841d00ce4de43c0806480cf2174013c019000e092439284d126ba009c11a822700ce4de498693ab0f021e940534067a6ba009c1188227046a02a412e910501ae068400e84d10032001c04395bb08664eac03393ad0e7a4e9403c82d880cf56ec438844700ce01bc04d4087a6ba009c1188235088e02a412e910501ae007402584d10e4a00640038249054251549d280cd00ce01bc2438427010a01a4081887101350216002843d1b1501be23d809f0145019e223807f010a11ec03740278032001c00e802726f24c343d28781220a1c941248065a1ca00ce5b682a1019e16ca013c0a904ba441406b93b9003a012c26880650102009c02f80bd016a01ccaef84db2b76021c0334027a20a4ee49ae81a100ca028401380cf003a10cc1508225046602a43928019000e092401980af0d362134430852a815f134439286ab2b0a040c78440338032001c12480330d364a4c2204065800a02a412e801d00961c9400c8007049202bc11f81e703d2565c05f80b700ca180c19e40bf86422e141c893ab223d02be00c8007003a02a405740b7800a46a46c540af89a2218442b8b850f824414268872504920a84a2a80cf0a0d02a626887250032001c36c80a926f24c349d587810f4a05643b288788153006400386d926ba4414057855d220a035c9ae81a1277200740258019000e1e8407e93a90152020405b805f016a136c5c2806780be21c445b800500c23efc7c48fb509fa262c4c78067121e18ac0b140b580ee3e22054d10527724d740d087a1019e1b643928249047e1a8405440af8462152c054c5bb081e16e2053c159271207da051c0051bf6354c3f58e0e80df00146a68e1b00de382204dc08500c2136c27e898b12a625b404d809f90c201a204dc0051b7a37ec08e8d8a810b00146088e1b16fa3612034c1cf00d202142bd8577211d02162c18d8680ff00144398df680ef00146dc964f1bed01be36380be80db00140544067800a25b44a98bff17ca04745ea4065839e01a483a857d20d50186002960280bf00143078df708ca361202dc00517fe1184608401d88520072019c811109e3c2200ed2cd071a001402f805b26ba068488280fb031204449d48019000e01dc2c794c3006600746f28063021a37a200ec0050066530c00e8d3d1aae04346a940338ab218f405185b4803b15640948033005a03844c484470039017e0028df710e6044470f8ddf00b64d740d0910501f6062400c80070b1e353409480050ab200b495b89bf10f64db43f88e1a80b700145f9800517fe21cc608846109ae12d40888c1b26ba068488280fb03120064003858f178e13ec0028989131642dc4e0945326da21ec3f88c1680af12d40964033800a565c114800500c61fac6eb401d800a54242d680631aee04a406392b68033002413e803326c20074004801901a2226201fc6db01e900ce1938009006613bc38f824909a24b341f488d5065a04bc9bc88e1261900ce002803300120e546fb80050066002413e8d3d003a0f6c6d4403b800a234a019c033072a002201ac461052a0582019c9c7000a007402580090cee36e4440935d0d6a00141c88b851b0a4eac23282952422413411a902e8053136c9ac401d871a00269ad800500120074031802517e500760148005003900a60049371000a2ffc0988d3c804b001404d401f800a4dc46fb4019800a026c5e39577181100260048019003d008622786f2803f0014004801d8cee280c4694019a5760c9a009c0050025003e00294f08013271c00484c3220a4d7446b83a70852035c0c4930d250e1ffc00792bd000a35c46ce93271bad003e9ae84c311ae4a1c9bc924b04924414986834f0962134c95e800526ba068426188d7250e19dc88293870852577c101930d0ffe062406b83a7001e348c6a293271a29003e46b937910e24e1c21487250986525c1e493b9074e0ab49438245001e04a4002867729e2225478c8f4103a2004e3ca8db0801f00145f28c0917aa12ec0bb400980120fa40028009022235346ef8db9048a139c26891052b76035c97488710d6a239451289530f8900269ad800526ba06246a68a211c3d001600280330051001600c8057270e0064009800f0012001400e875700be0f0c6fa401d8026001400c805f001e002409c8c7318f212e449c83d718e1003e009801900ae001409c800900be04fc69d8c79041237d2004c005001e006400980090726337a00cc01d0e5600cc00c805b000a007c08d8c55270e4e5c3138c76803f006402d80050236019200ec01900b60014007811b1849006600c8033003a)))) (q (q (ReplayFast.packedGroup 6 0x5404b3781430dae1b649d6817d274612a425093a503c6077401380870156014410c804f062208e2028d45d2a0259bc0a186d70db24eb49d293a3094212a40be814103ba009c04380ab09a60864028839d004e0014add811900aa501c464870d04821404030898b124e08f411f80c680a3001411a805103850866a2e95012cde050c36b86d9275a4e949d184a1095205f40a081dd004e021c05584a7000a078c0db934f046a00ac0e1c0f91f6a3ee42bb8e8081574e8c25393a50286078c05582330b61021e0028487045a023cadd8e81010e41141d6924516b50506a2e95012cde050c36b93ad02fa4e8c26984a1094e4e9408f81cb02820dc4136840526e206dc152824c8283050c36b966f28ba4eb4013814082fb4e8c25093a5275a078c39e81c30c1607749d595850d5e1bec32d817d10c2231a0eec1432746134c25084a7274a047c9d686d72cde5404a2e837126e206dc5488025049a072a0e1c1430dae59bca2e81c326e2009a0e1c1430db259bc12581cd07aa59bc12581cd03864e949d6945d02861b5c00286d92a02078c10c85570d12184c8239117117a22e44318e9d0fde0c5418f831d073a046476c8fb51eca3e7c7c480011d02395c0ee421983864e8c25081e30e7a1abc37d87070cb6185441b817d109a231a0e1d3a309424e949d681430db21b5cb37824b0b4e561434a95f104da4dc40e687c9043214d411b81c3004a02d20a1d35b28ba59bc0a18027049e4eb4120424f8286540412b824f00c6051412bd45d2cde050c01380052a02037c26d80c7096a13f44c4802104ab4eb40d4424f89ae12e40a1945d2cde001427e898b124e093c9c5814a849f135c12780d71ec5093e26b84b909fa262c4939133048f1c5c11e423b800a26e406e41438286078c9d2826d0475050e9d2808106e259bca808143036e0a340558246849b00140ed80dd01a2077c10184b90cf613ea123d45d07920014012820b0412072c0ed95090fc6263c4a782f9056e0ae43e181de828303740ef81410295090609e80f50282060a11fc5011312262c493823f045708ac0d4423f9106008401480df02aa1ba4857423d8972548c12b819b02a507362c681cc846305740a98449032d08be22484b50ebe39147cf8fc113120d8c951422d81f603f406a811b2716063e877818e8457548c0cb42298c124ef40cc42278566046a0e1c1c310ce2c8432541c390ce070c2bb855f1d71070e758856b210500ae96f8537238200aa0dac4b90c9d045626a811481db39b410940d98cba06d2018c6cb032a21cc22f84d9096a1cccb0880d922c2262c4c6859b124221fc0e1896d11da00c41f181330f3603b2112c025007a04ba07bd35b01ed01061ca8040844703540dc8104812309f40b04073897e25641a2406b925624a44ab896f0121010601e83a711ae0e8411184c3008252cc11184c311ae010494381b1074207541d3811700c652d414a844b00d6018c0d88873110640b4ac2902e80d7088c1d383a10065019e26194b500663e22020c223037207440ed83a103aa019c26183a7022e073c045802500c652d414a84631daa3e2473e958d0182010479d8efd00e615747b08f8700d63e32111c1db004a0e840ea80c7074e045c19b806283f30644af681f8843b031c0ed8117039e022c01280630322118c100cf491d020d348b3406781ae03a44ce80c8809313cc0728cd680674e1c46b83ab00924d749c384c30e4a235c46294150066231c40783ab009609249dc910528622284100848b13ae109c5a188590b7a019a019c4c30e4a235c463880f118a1e941d59387049200648828033000d01262618725118a4aa494580492862177c4eb80190ec21cd4003404380860e540ed40438296010c0978325097606e40b0824703bd010e0a581df0372058400e80cb0406097a020c043008215120fcc3b10322584a02fc02502c9016e1c881ce803f00f4002c01f000a07e422a802503bd001600f8223000a032c23080250291001600f805f00b60014013821d08c254841ce8154843b118406f405fa6e2007c01280dd08d6034426d8a0302c2175c0ed839d025e409cb578989037a42dc45d92cb0e76029200fc1cb003e009402f401f803e08740fc401f8722088c0af81cb003e009409e82250446280c0af4225817a03d40e581632c1a522200fc0650792007a111c46d08ce04f401e821d804a072a10cc371274a4e8c12081b7094e56fa10ac1f103f213f2108ce3509a21f1c882409589de223c04a4005800a183a106c0051219011600280448417001414f4209800a5062101c00528510536002814c83fb001423441fb800a58fa0fcc0052b2d07de00294d683e30014a4e41ef800a52320f4c0051c29079e0028c4483cb001463041e1800a29a20efc0051811076e0028bf283ab00146ce41d1800a34c20e7c00518dd072e0028c10838300145bd41bd800a306a0d8c0051bad06a60028cee834300146f74197800a384a0c5c0051c1d060e0028e08830300146e1417b800a38920bbc0051a0505be0028d5282d700146554169800a355a0b3c0051a8905960028d3c82c700146a64161800a2f1a0afc005191905760028e1e82b3001470d4155800a36a20a9c0051bfd052e0028bfe8293001463d413f800a380209ec0051bed04e60028c84826b00146184131800a324a097c00517c9) (q (ReplayFast.packedGroup 6 0xb49c3803d014606e408c8023064a0102011c1b9097611341d8820500461ffca0688710366065471883df018625aa011c4bb00464c3c0204023a70e06e4070895112ea008a061c4e112f5008e0dc8103004605da051c0bb270e0e54051407d805a02ec9c3824300fa049c0b2816702d212fc58e8395124a06ac0e8407d8176030c0d0938700fa003445181e8818702ec9c380c302aa048c58e892512ea003401181808187030c9c38153103624a41868193157e003409f40c3807a4e1c1288071023208140c883f081774e1c01e81df037a010c0a580dd076211340c884bd0e3248f4494896f07be21c45ad8379025d028e093816b02ca059c0b481d1064a03a425d930d26f24d741d8844d0ffe21c40c49308805b00b41d5839501460e9c06180bb03bd030e399913b126a25e40e296331106089c03140bb836203f40d09489032a1b2c49a830d2a7d028e1ca8733004a077c0ed81c5227624d44bc820305660e9c104402d807a4f8c0168183040a077c01281a108be5962016c26b040a235c01e93e30306077c0f88025021612240d0803b147626244c590bb216e249c016850f0e76202c051822b011a0edc740409d801a0162049c08b040101ce039846708ca0472039c11b08de0522035c71b0b861d4a01ac07302a2019401a813d0126037a01ac87302a20194039806b0126035425d809d12aa254c4b7898b006902760a8806500e601ac04980d5052a12ec074833f093229fc4c5896d10e62612049c7191f3101ae19a815100ca01cc074807701ea1c640cd84bb00d6096a039c151000901c603781bd01e20372037c0e901ca038202ac33500aa4f6c0728cf880ab021c9ed405389b6139405e4011826202bc22f8158801b00340298055004e0c3a006c05300e618f42a5807127520614049806f00a601cc87b872509a2054402a80270e7a092c18981b7282219743ce80110b922e14ac284f1013a0e74006409380a601cc31e854b0e4a134402a92830606544cac2861f051501ce0298b85004e024c373805300e201140dc801f00de054402a93ab00e64eb4ac29077018607cc062808d01763a92062c8830315030e0138071008a014c0dc801f00de054439e944705b20edc88b8ea51f0602340c5407380aa009c02981b9058d01c6029855b0b86014c31b881f04ba17da029c07100e60384125872100a61954013813500aa037c12a86cb10e6119c2708883042e4ca450986e902f101c606183a100e1030e01393ad04fa01c403980550186035c07580c502a503ae013810f01fe14c40cf81b30ce90316022815d03de06d2061c027275a09f40398055018601140ae823103de22fa061c07100aa092c2e184cf0e4243cc414946b221600ac29980ea80e301cc0378055004e092c03880e502aa0794091872100a61954062938a80e301cc02a8027049601c40aa81e502461c8425e80f880e3009c06180710089030e03880c281f3064402982530caa031649489c30871030e25f807300aa054c0c88253125624a4493895712de262c061827d275a057443282312899030e46b81d3074e034a043c0e701d203da039c0270b9e0114037805500e6037c043838d275a018c0d084e50742071c09e408780aa021c9d681a0810f015406f80270b9e01140aa881b124e262c27080872a6204f2043c05501be009c2e7804500de055440d892b121e24944ad80e702a20e9c02086650236082c2a080c50a9618f43464073810e040c06193ad0b9e01bc0138045097a507c495890f124a1c64073824300e619940ce811f04fa03e446b81170c7a0b84a8988452691045e05480a70356062a039c27d0b9e01bc0138045097a507c494830d124a064412180f909da01cc08f815704ee06ec10d844d08c60e9c07e40f9830602f40d5812080e7173c0378027008a235c26283a70c4a1884a0f892512b61c6407380850116045c08680cf09ca0c941b680730a9620ac3ff8767118d030e9d6838d00de009c2e78045020612f4a0f892912de24940738243010e05441d08183017a133c41081f92546030c149832310e20d745ad80f9073a502c540885d293610f407d4103810e03d41d093ad00de03dc07485cf02a2046402a826b0352010446b83a706be131411184c72c8e0ae414a8eee810f009c2e7804500de054402a84f704fa4eb40f780870352031c081839d01ee04640a780e91c65040e06381a9090a0354055c4c72c95021e22f93fe80df021c02a803d0296009c065846701564eb4244806e810f00f404340ab807a06e40e584db004e032c02a814b08be02ac0dd81f503be080c1d8842112ee25b424640ab807a06e40e58055029612d401380cb288e076c9d681df004226242124055807a009402a808789da009c39e80cb1d6a09f49d685e5023e076c0ef81bb0406021c1d0812e810f021c1d380d0810f1644062405584fa007c02a8189004a072c04393ad01ba080c5234087804e007c02a80250396136c065818909920d640d681b72506077c10187250c66072c36581db025e140450a84b7064a26244c588710c8e00a449084191382040c37486ef105619b4a89857d0169015601281cb09b6009c065801f117e4d7406e4051839608ec06e819b0295009ea2e966f02861b5c36c9501274612840be8141004e02a40ac95bb016e126c077804fa6e20192013c14128ba) (ReplayFast.packedGroup 6 0x14423a80ca8027006c0b088d70396136400280dd0972004c0ed84fd1316249c4c490b72176078497480590e76202c9f981bd047604ac05895c70f69004e015814b11ae001400d81610396136406e84b909fa262485b90bb0e660d5c97492852bb2077c02c882b037602541c68013103e0d6a015c8d7000a006c0b081cb09b20b0406e4027898a3b2a00dc02701ba006c0e584b9000a01bc014888103b1009e06e801b039612e4002807680470cd40a580d108ca41ec0b9401b81ba006c0a584bd00820e841d3812f01a20a540108a2512a6542c9c3807080371304276801b1d950086aa080a2803711c40164013825e03740e587dd0379003e011802d001e0094022938702be052409c881f002604d471a88712ba2015a009c045270e057c09c814908920ec425a84d5103e0544121825109f226244c584891f7e244c00981e501ca053c19c805b2c85004e022938702be12d41ce838d00420872007c02d003600ac00783a1005a054400d802b004a003c00e8013002b005409e84b901bd005625a84bd01e9004e00d802d005600940a8800f003a004c00a819702ba03840a984d50fd90056016801b005600940a8800f003a004c00a81a1027a037ca9190ef02290056016801b0056003c0128151003a004c1c681fd005e009c1c680c701ea00bc0a881150452262485d9489111600540b5402f830608ac0d8892713160662013c3b1283e249449390bb12ea262c08a80bd25860544a44888b02c600560138058802707f408d80fd01a6035407d818f283d003e01280130236043410680fd01a612ec074803511ae010419284dd001e094498682230ffe0914930400f821a0c9426280d3097603f406a8243002a54d4a2e84ed088e003c9958212802b035426e81052956507a009c025002a004c0fe84870085004e012801500c2054408c88d7098a0e5402096471daa00bc0098ed6805f01ec9a280b900d900560a8806500962d0c46b839516da00cc00a82d5008d004e15c8013034100ae0168151270e013c00d9387005a00ac01281fd02a21c840179425090e00ec723838d109a0222017c02d02a200ec017884d041d00be0a8807c805705449c3802b00ca041a015c24b103e1c840a89371039a5a9a00dc02d005e006c02e824b02a2163439f8100803700bc01691330e42207c157804d0c6e05449c3802500ca07ec01d873b048207b48e0802b003612cc1c8821500be22ec4c4407d8c6e207c3909425022602b4a5180f30075017e0b3812702c605940a781d080bb05441d3804e805f008c016805f09060544240806505be0e7408c8061063a0c4418d83051dc63b547388ed700ba1ee40178583034500be01791b92a3d017e01683a700bd01860a880c280bf0544002802500ca0e74021c1510232030c76c402d804600b41d0803d270e032c0978043072a4dc423f811900e20e9c01e81df03b6034415c820308b23c049a88f06808700f40979387037a077c0a5804301ba0e9c0b880d0805b00f40ef80230196072c26a8005040600b406e84b906ae05840379358805b00f40274023805a008c01e805f02c200f40e5806101ba12e40ef845300ef072c101806f0051018601e81cb03be1354229872500de080c03092f510e228b400d8993289a04ba037c72f01450186365932880bf008c016805f00de1c94055820500c2060c0b18077027a1b2c9ae93b91106069400681b7112a1b847a140778792012c0c1844d02c60484268803d040a122403e80bd0722081403b80fb1e6a022c0a395911d2901f60c18883040a0f24244844d001a016444a81c901d901860498061053a03aa030c45f004a00f4102848900c201f41508f1e80fb136c51d898f121e26244ba84d12b7621c402b81890d0e035c0ad820711062652030c45f004a0184b33807c81270094087406f80be00f4011802d004a024c05d806f01be05940aa81a108a613549b5810702a501be05d806f035204b40728aba80df02ec01e80c501ee05ac083845f040a009408c806f1db238cc24283910215031605d84d508be22fa05dc0250306048407a813d076212ec072819103f201dc1c880bd09ba02ea049c205004a00f4062818301ea04f42268191073a121404980fa818b009406280df034e0682062c205004a00f422f839d071a1214a7681ef043a0adc51d898b124e25b4062884d007608bc0068166818b2d6ca1288710456065428440ab803621c4062816302ce07c49ae80250312059428490e91475017e011802d01fe02ac07880f900bd03c641080ab1c6a047c1e4887126ba03c40c4816300ae059a055c205004a1224012803d073a0e3410e810f007600340b380ab020903fe011802d040a03fc01281f7091206cc7a481950205043e06281648217053c09d80c6820704f453880de81ff2e1443880eb01f3047c01280f1807a0014102848901e2016400788950dc21afc83b40f18e7a0c3c13c40eb824e058c0b381f1096e4d740128189026e0592062c00d0075030e04380710245008e46b80228177090c07283252b01008e016803d004600940ef8161037203741d082252cc224944e5816d0147003405240238742008a03ec00d03d1008e016807d0146008c0b381b90351028e09381b901ed008e016807d018602ec9c3803d0146008a061c1650372037a051c07101d206e40b4402380fa))) (q (q (ReplayFast.packedGroup 6 0x241d38041004a01b4271812900220b8c01380f702aa524458e4027864a0a541b480df2d7a2572008c3a1074e00940368009008204a40038087077100261d592bd00360e841d3839500224af40074007a6b6001c022803307420e9c1d5812301a60704192808b09ca00240dc8169048a04a4a44801b126624dc0a989532c6a243c4a7896108c60a5425d834107660ed40ad81eb05f60bd48cb878d01c6036c15d805c8013048c03080e1097e009c0c88295037e027a003c03307420e9c9ad80250246034c0a98325052a12ec003806101c2542c12189512546065c501802f02d1001e0a983a701a60e8409183950756130c00494b5000e019c0cb84c70df9019e1d083a7072a0042019c395008200cc95e8cd6806709440194065897e04a40ad850312121ba47d7403387420eac08c8395006619cc020405f83a242f405f405d905a1a1202dc04f1dbd015eb33813c80ab03d4424813c80a315743f24001811e0002027c625000100ce0a88032809713dc032400986be0022024c15100c9011e3648000807718ec92881ae806b023400040338092021c6cc4031a6b60092016c03d0035009e013802504a20814016816509da4e1c0a983a70e32046c039808b001a1cfc09f86bf110200c40aa84bf270224a4042830d023e53fc110403191ae2d6c02181b30dc24eac9088f5e805b009c012800f270e131446b839502a60e84b16806302aa046c09484bf01160212013c025004e059409e84d922bd009e012813d001e49349d6813e8047037c4e380f480431d44007401b804a004a00bc5230001004e00980230196006c00b80210396136c002802710e200cc0068006804f005c016801b0026132445784f1077a0dfcadd872504920cb4108401780362e140108161005a009c065801b00261b2c0e584db000a005c0c49161037600c427791052b72001c43883f710ee21d49948fbb03fe21ec8e282ef247100c600d91050042072c26d8017000a004c01683bd0992092425880cd006221c41fb88fb265100c600d8725002613241bf95bb28a9009e9ae801a80474dc400d4021802600b423884e9004d005e39980308027008c01080130036019418785df220a00b41c6801709e2563a011c0130396052c00d80650046032a019c72f11021afc99440218026072c0a5801b00ca032c22f84b5004200cc05290bd012100ce00981cb0296006c03280cb08be12d426d802109fa262c4a98989216e42ec268812f049200340b09453267e2abc9f9830f0bbe44149ae887b1056077c08f817f01ae13bcab884b101a20c8c03a4021804204ba018c06f02c1008600981cb0296006c03280cb08be076c1308989216e0084011c03102c1004e1d0812f072a006c46b9379074e21c40198022802313a4019802680030044000935b02b100060288035009e004c46c803b009600040228b97284a512c62d403b806a012c0008a0b270e013c02592cd007500d602780350136004c61f93bb10e224a44e1830d009600040c986cb0166354439a8097178254fc1d38d0e806b0e5402389252176014401a8bf929123722028d32d009d00d6493801300a200d402240518cd2013a023c04f11b20f24009804b0366013c0238f50809f012c02788d7002604c40258001015e064401e9387074e02d405b80cf0182039c0458e751cf6586cb0f404f875600aa017c3612a15004e00980a100264d2c0174013802601362629287001d004e00988d9001d004e025800111b20e8405384bf08f213a401e80130082179c501816e80970134027805126960144026804f0096451c371873509d2130c4dd92a90e46092431a85c300d61e7428380d90d1e11c4b4d40518096013402783f9005d013e02683a7009a0e54025804d262a082c0678465016a0094028801d009e019a028c04b009a4c5405a80cf0262022c060802504161c8c088818d1cfa013e14a80a6809b00440ac83e900974d6c0088159008200440ac81b902de02dc02580b5041604a41d383a1019e029c14a80e909760c9419f946512a1012e00883ab02b100d69f1858b006900469ad803d041600444e3804a802300f410584f7016a009402680650262136c51d8989216e42ec008816f291257649f9933f28a651fc05481bb023e20ac43d80352ae2033c060808b091e3a02026c001007a0514105404b801a05ea023c18925520a42021c043026a066c0a44043832a064c06f403b80aa331a000c0ef11aa010c67880ef00024d2c1668046800300ec65280ef008633c427387330e3a4d241228035005e220c39a80a125fe00043b08c2b27a21a6434586b1227607141e58f671c7e1c2c49d86610cce16fc37b404380763294077871d0096010c01a802f27c64b04615404b81de1c7467089c719f64b04023c2910be5010e01d80431f8e3294077871d099611d44638c2b2b7233ec42c92fe808700ec65280ef0e3a11b422a846b08c230ac01a8cb719c24b042eb8cfb19aa220495b812926862eb201dc0ef11aa03bc96680ef0e721c743b1803b01ee010c08c80551dd9010e31a80ee8077026407740358316235438e803503164bfc01740358c82062a017c3d311023832015c0250037003c00d8013005600bc09784c5029658b42d180d0805f0e8400d402b8036004c166401b800a072c06e8a431316249c00d816106ae077c0098fc72b8e) (ReplayFast.packedGroup 5 0x2a00bc13d02c64e2c399892521760e449e280bc8007004402c80130092005c0b1815f09ce1ccc9ae830f00fe0014b1786cb16da0064001932906be04a443d827b00f24714793401780260124008935d0bbe003c00281892c5e05d420480190006005c0b2869f0291005e26d84b509fa262485d9489002d00662688725103e2b0a00bc4db096a13f44c688ed061a079c439859b0d9654fc0998921043e22c43c88035010621fc028923b03ad00460088019002e4d740c489c702ca0ffc0a4401782c656e40af401180aa005400289c700ad002e9c58164801300f40008013004a00240b5800d004605da004c7330002004c0128015001203dc07a8815071a031a004c009005a037a004c03d000203d426d8009035212dc19a8005138e13ec0bb8989275a004c0b5850f0e7622ec070801100c2046402d40098812003a001c013261a000c00488d7000a441406b93b9005a4c3446b80491c6a21742c481090722123cb218fbf1f7a3f047dc87970f661fcc4188a0513fa20142e785d522f63ed2004c003261a00b403181d50976074400988d7000a012405e81cf2e16017c39993b926ba262406c8029006e143c39d887b03764bc2001ce350e4a00b40098335003a2c9400f910527724d74088917b008a000c1c6806303a202f425a93c3147e262402c850f00161b9caaa80088007000c0ae40118026018408c86ea801300d402380171d5d001e42480f48007000c01681530746004c27b84db000e03840258045147605344c490bb001a0e340b494890191001e01681530746004cb08898b124e091a001d35b024500061d580011196004a000d387004e00041d080070012021c1d58119005a235c026800f008a010c0d993ad030e1b84768400187420e9c008802b11b6000401c803f007600bc0198031000500ee320802a807300ac32080110742001c0048087075604641d3803b00723d4c76a403b80220e84003800907560e541d38087023239dc74c93331da9000601583a1000e002404383ab0232000473883a7074200ec018c0311e6d00ee015800100220e840038009010e0eac08c8e73007600fe46d8395074e0eacabd803f2afd00ee00883a100120eac08c802b24ea19047c7402b80220e840038009010e0eac08c8395074e010401d802b1daa4a343d18f371dae3b8c1758e7080770354092810c80230044004800707420e9c9ad804101aa0434082871929224e02019c6d50a9600ea017c3a7074200240038087010200bc46d83ab0232013c787402f8082035408680650209004600880278742001c004808711b60e841d595168003236c0458001007e0112008c3a1000e)) (q (ReplayFast.packedGroup 2 0xa004c003138e0272002c00f0036004c024801500060044002800701390016001801b0026012400a800b0022001402996010011004600280570139002ea6880038036000c00a8009002201640098005001604f40b18017271603ec492833721760484a44838d0179002e26d84f91312262c4938247123e) (ReplayFast.packedGroup 1 0x4d6c00080690006006c0038005029204f400682da800f002400780030016001c0ec400b8042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43991 : (runProg 6 (evenMask 217) (s43991,get4 s43991 0) p43991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h63 h64 h80 h88 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s43991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2744,(R (R Z7475 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z563,Z3816,Z563,Z563⟩,⟨Z1356,Z4838,Z1356,Z1356⟩,⟨Z1976,Z5638,Z1976,Z1976⟩⟩,⟨⟨Z141,(R u63 (R u60 Z3005 60) 63),Z7734,Z141⟩,⟨Z830,Z4083,Z830,Z830⟩,⟨Z1453,Z4993,Z1453,Z1453⟩,⟨Z2209,(R (R Z6782 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z284,Z3373,Z284,Z284⟩,⟨Z1018,Z4290,Z1018,Z1018⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5160,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3594,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1187,Z4604,Z1187,Z1187⟩,⟨Z1836,Z5364,Z1836,Z1836⟩,⟨(R u113 Z2515 113),Z7318,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u120 Z2775 120) 126),Z7512,(R u65 Z30 65)⟩,⟨(R Z590 u16 16),Z3880,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1383,Z4906,Z1383,Z1383⟩,⟨Z2030,Z5738,Z2030,Z2030⟩⟩,⟨⟨Z175,(R u60 Z3060 60),Z7806,Z175⟩,⟨Z908,Z4136,Z908,Z908⟩,⟨(R u93 Z1484 93),Z5061,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2233,Z6812,Z2233,Z2233⟩⟩,⟨⟨Z302,Z3437,Z302,Z302⟩,⟨Z1039,Z4350,Z1039,Z1039⟩,⟨Z1712,Z5216,Z1712,Z1712⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7072 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z486,Z3644,Z486,Z486⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4752,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1856,Z5432,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z2868 120),Z7537,(R u65 Z62 65)⟩,⟨(R Z617 u80 80),Z3986,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,Z4928,Z1410,Z1410⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z6294 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩⟩,⟨⟨Z192,(R u126 (R Z3205 u125 125) 126),Z192,Z192⟩,⟨Z958,Z4171,Z958,Z958⟩,⟨(R u93 Z1527 93),Z5089,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u42 Z2253 42),Z6863,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z340,Z3491,Z340,Z340⟩,⟨(R Z1117 u24 24),Z4425,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1786 u39 39),Z5249,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,Z7093,Z2435,Z2435⟩⟩,⟨⟨Z516,Z3708,Z516,Z516⟩,⟨(R u93 Z1287 93),Z4774,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1894 u39 39),Z5476,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u120 (R u88 Z2886 88) 120),Z7615,(R u1 Z99 1)⟩,⟨(R Z718 u80 80),Z4015,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1426 60),Z4961,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u42 Z2145 42),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩⟩,⟨⟨Z258,Z3319,Z258,Z258⟩,⟨Z991,Z4219,Z991,Z991⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5117,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6939 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3540,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1160,Z4517,Z1160,Z1160⟩,⟨Z1820,Z5316,Z1820,Z1820⟩,⟨(R Z2484 u80 80),(R (R Z7293 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z544,Z3761,Z544,Z544⟩,⟨Z1332,Z4804,Z1332,Z1332⟩,⟨Z1948,Z5542,Z1948,Z1948⟩,⟨(R u60 Z2643 60),(R (R Z7458 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2757 u56 56),(R (R Z7481 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z568,Z3824,Z568,Z568⟩,⟨Z1360,Z4844,Z1360,Z1360⟩,⟨(R u103 Z2009 103),Z5658,(R u103 Z2009 103),(R u103 Z2009 103)⟩⟩,⟨⟨Z154,(R u63 Z3016 63),Z7741,Z154⟩,⟨(R u49 (R u1 Z850 1) 49),Z4100,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1462 u124 124),Z5003,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2217,(R (R Z6788 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z289,Z3392,Z289,Z289⟩,⟨(R u88 Z1022 88),Z4296,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1643 88),Z5195,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2326 109),(R Z6991 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,⟨(R u88 Z1229 88),Z4734,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1840,Z5376,Z1840,Z1840⟩,⟨(R u113 Z2519 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z2780 126),Z7517,Z35⟩,⟨Z595,Z3884,Z595,Z595⟩,⟨Z1389,Z4910,Z1389,Z1389⟩,⟨Z2048,(R (R Z5970 u16 16) u80 80),Z2048,Z2048⟩⟩,⟨⟨Z180,(R u60 Z3067 60),Z180,Z180⟩,⟨Z927,Z4146,Z927,Z927⟩,⟨(R u93 Z1490 93),Z5067,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2238,(R Z6838 u64 64),Z2238,Z2238⟩⟩,⟨⟨Z308,Z3454,Z308,Z308⟩,⟨(R u93 Z1076 93),Z4370,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u42 Z1730 42),Z5224,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u45 Z2383 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z497,Z3651,Z497,Z497⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4756,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1860,Z5438,Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 (R u88 Z2873 88) 120),Z7548,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3994,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z4939,Z1414,Z1414⟩,⟨Z2069,(R (R Z6309 u16 16) u80 80),Z2069,Z2069⟩⟩,⟨⟨(R u1 Z207 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z967,Z4196,Z967,Z967⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u42 Z2257 42),(R (R Z6886 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨(R u103 Z344 103),Z3503,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1122 88),Z4450,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1791 u39 39),Z5259,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7191 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,⟨Z1307,Z4784,Z1307,Z1307⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5511,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2921 113),(R Z7632 u64 64),(R u1 Z103 1)⟩,⟨Z722,Z4029,Z722,Z722⟩,⟨Z1430,Z4969,Z1430,Z1430⟩,⟨(R u42 Z2156 42),Z6366,(R u42 Z2156 42),(R u42 Z2156 42)⟩⟩,⟨⟨Z263,Z3325,Z263,Z263⟩,⟨Z998,Z4235,Z998,Z998⟩,⟨(R u93 Z1580 93),Z5127,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2297 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u88 Z385 88),Z3560,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1169 u24 24),Z4534,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1824,Z5328,Z1824,Z1824⟩,⟨(R u49 Z2490 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z548,Z3765,Z548,Z548⟩,⟨Z1342,Z4814,Z1342,Z1342⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨(R u120 Z2661 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2763 120),(R (R Z7486 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z575,Z3858,Z575,Z575⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨(R u103 Z2021 103),Z5674,(R u103 Z2021 103),(R u103 Z2021 103)⟩⟩,⟨⟨Z162,(R (R Z3046 u124 124) u127 127),(R Z7753 u64 64),Z162⟩,⟨(R u113 (R u65 Z876 65) 113),Z4122,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),Z5015,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2221,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2221,Z2221⟩⟩,⟨⟨Z293,Z3399,Z293,Z293⟩,⟨(R u88 Z1026 88),Z4322,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5199,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2331 45),(R Z7021 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z471,Z3618,Z471,Z471⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4738,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1848,Z5403,Z1848,Z1848⟩,⟨(R u49 Z2525 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2810 u39 39) u56 56),(R Z7521 u64 64),(R u1 Z39 1)⟩,⟨Z605,Z3973,Z605,Z605⟩,⟨Z1393,Z4916,Z1393,Z1393⟩,⟨(R Z2056 u56 56),Z6033,(R Z2056 u56 56),(R Z2056 u56 56)⟩⟩,⟨⟨Z184,(R (R u60 Z3075 60) u64 64),Z184,Z184⟩,⟨Z932,Z4154,Z932,Z932⟩,⟨(R (R u93 Z1499 93) u125 125),Z5075,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2242,Z6842,Z2242,Z2242⟩⟩,⟨⟨(R Z323 u39 39),Z3460,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1088 93),Z4378,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1754,Z5230,Z1754,Z1754⟩,⟨(R u45 Z2395 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z507 u106 106),Z3672,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1255 29),Z4762,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1864,Z5449,Z1864,Z1864⟩,⟨Z2575,(R (R Z7421 u16 16) u80 80),Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z2877 120),Z7554,(R u65 Z70 65)⟩,⟨Z671,Z4002,Z671,Z671⟩,⟨Z1418,Z4947,Z1418,Z1418⟩,⟨(R u120 Z2075 120),(R (R Z6318 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z980,Z4206,Z980,Z980⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5103,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u60 Z2261 60),Z6910,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z353,Z3527,Z353,Z353⟩,⟨(R u88 Z1132 88),Z4472,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1799,Z5271,Z1799,Z1799⟩,⟨Z2467,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z531,Z3733,Z531,Z531⟩,⟨Z1316,Z4790,Z1316,Z1316⟩,⟨Z1925,Z5521,Z1925,Z1925⟩,⟨(R u113 Z2613 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2946,Z7706,(R u65 Z117 65)⟩,⟨(R Z747 u16 16),Z4050,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1440,Z4979,Z1440,Z1440⟩,⟨(R u42 Z2160 42),(R (R Z6716 u16 16) u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩⟩,⟨⟨Z267,Z3335,Z267,Z267⟩,⟨Z1005,Z4258,Z1005,Z1005⟩,⟨(R u93 Z1591 93),Z5138,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2303 45),Z6948,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u88 Z398 88),Z3569,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u88 Z1177 88),Z4567,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1828,Z5335,Z1828,Z1828⟩,⟨(R u113 Z2507 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z555,Z3793,Z555,Z555⟩,⟨Z1346,Z4820,Z1346,Z1346⟩,⟨Z1966,Z5598,Z1966,Z1966⟩,⟨Z2681,(R (R Z7466 u16 16) u80 80),Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R u120 Z2771 120) 126),Z7492,(R u65 Z26 65)⟩,⟨Z585,Z3864,Z585,Z585⟩,⟨Z1375,Z4870,Z1375,Z1375⟩,⟨(R u103 Z2026 103),Z5711,(R u103 Z2026 103),(R u103 Z2026 103)⟩⟩,⟨⟨Z166,(R (R Z3050 u124 124) u127 127),(R Z7781 u64 64),Z166⟩,⟨Z901,Z4128,Z901,Z901⟩,⟨(R u29 Z1474 29),Z5042,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2225,Z6800,Z2225,Z2225⟩⟩,⟨⟨Z297,Z3424,Z297,Z297⟩,⟨Z1030,Z4334,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5209,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2338 45),Z7066,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u42 Z477 42),Z3633,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u88 Z1238 88),Z4742,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1852,Z5422,Z1852,Z1852⟩,⟨(R u49 Z2531 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z2820 120),Z7529,(R u1 Z43 1)⟩,⟨(R Z612 u80 80),Z3978,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1406,Z4924,Z1406,Z1406⟩,⟨(R u103 Z2060 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩⟩,⟨⟨Z188,(R u126 Z3196 126),Z188,Z188⟩,⟨Z941,Z4167,Z941,Z941⟩,⟨(R u29 Z1503 29),Z5079,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2248 60),Z6850,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3465,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1102,Z4402,Z1102,Z1102⟩,⟨Z1761,Z5238,Z1761,Z1761⟩,⟨(R u109 Z2412 109),Z7086,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z511 u106 106),Z3690,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1267 29),Z4770,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1868,Z5459,Z1868,Z1868⟩,⟨(R u49 Z2579 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u120 (R u88 Z2882 88) 120),Z7582,(R u1 Z89 1)⟩,⟨(R Z695 u16 16),Z4008,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1422 60),Z4955,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩⟩,⟨⟨Z249,(R u126 Z3306 126),Z249,Z249⟩,⟨Z985,Z4213,Z985,Z985⟩,⟨(R u29 Z1556 29),Z5109,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2277,(R (R Z6935 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z366,Z3533,Z366,Z366⟩,⟨(R u88 Z1137 88),Z4495,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z1809 103),Z5298,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2475,Z7208,Z2475,Z2475⟩⟩,⟨⟨Z539,Z3756,Z539,Z539⟩,⟨Z1327,Z4800,Z1327,Z1327⟩,⟨Z1940,Z5532,Z1940,Z1940⟩,⟨(R u113 Z2617 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2996 u106 106) u124 124),(R Z7722 u64 64),(R u65 Z127 65)⟩,⟨(R Z772 u80 80),Z4062,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1445,Z4985,Z1445,Z1445⟩,⟨Z2191,(R (R Z6749 u16 16) u80 80),Z2191,Z2191⟩⟩,⟨⟨Z277,Z3352,Z277,Z277⟩,⟨(R Z1014 u24 24),Z4270,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5148,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2313 109),Z6953,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3575,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 Z1181 88),Z4600,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1832,Z5352,Z1832,Z1832⟩,⟨(R u113 Z2511 113),Z7310,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z559,Z3800,Z559,Z559⟩,⟨Z1351,Z4828,Z1351,Z1351⟩,⟨Z1972,Z5608,Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2753,(R (R Z7477 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z564,Z3818,Z564,Z564⟩,⟨Z1357,Z4839,Z1357,Z1357⟩,⟨(R u103 Z2004 103),Z5653,(R u103 Z2004 103),(R u103 Z2004 103)⟩⟩,⟨⟨Z146,(R u63 (R u60 Z3006 60) 63),Z7735,Z146⟩,⟨(R u49 (R u1 Z840 1) 49),Z4084,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1456,Z4996,Z1456,Z1456⟩,⟨Z2210,(R (R Z6785 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z286,Z3382,Z286,Z286⟩,⟨Z1019,Z4292,Z1019,Z1019⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5178,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2319 109),Z6984,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3595,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1192,Z4675,Z1192,Z1192⟩,⟨Z1837,Z5367,Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z7346,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z2776 120),Z7513,(R u65 Z31 65)⟩,⟨(R Z591 u16 16),Z3881,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1384,Z4907,Z1384,Z1384⟩,⟨Z2041,Z5756,Z2041,Z2041⟩⟩,⟨⟨Z176,(R u60 Z3061 60),(R Z7811 u64 64),Z176⟩,⟨Z920,Z4138,Z920,Z920⟩,⟨(R u93 Z1485 93),Z5062,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,(R Z6817 u64 64),Z2235,Z2235⟩⟩,⟨⟨Z303,Z3439,Z303,Z303⟩,⟨Z1042,Z4351,Z1042,Z1042⟩,⟨(R u42 Z1723 42),Z5217,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u109 Z2364 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z488,Z3645,Z488,Z488⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4753,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1857,Z5433,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z2869 120),(R Z7538 u64 64),(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3988,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z4931,Z1411,Z1411⟩,⟨(R u103 Z2065 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z193,(R u126 (R Z3206 u125 125) 126),Z193,Z193⟩,⟨Z959,Z4172,Z959,Z959⟩,⟨(R u93 Z1529 93),Z5090,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z6868 u64 64),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3495,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1118 u24 24),Z4426,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1787 u39 39),Z5252,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2456 u64 64),Z7156,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z517,Z3710,Z517,Z517⟩,⟨(R u93 Z1292 93),Z4775,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5494,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2590 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u120 Z2887 120),Z7616,(R u1 Z100 1)⟩,⟨(R Z719 u80 80),Z4016,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1427,Z4966,Z1427,Z1427⟩,⟨(R u42 Z2150 42),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩⟩,⟨⟨Z259,Z3320,Z259,Z259⟩,⟨Z992,Z4220,Z992,Z992⟩,⟨(R u29 Z1567 29),Z5118,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6940 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3542,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1161,Z4518,Z1161,Z1161⟩,⟨Z1821,Z5318,Z1821,Z1821⟩,⟨(R Z2485 u80 80),(R (R Z7294 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z545,Z3762,Z545,Z545⟩,⟨Z1333,Z4807,Z1333,Z1333⟩,⟨Z1949,Z5545,Z1949,Z1949⟩,⟨(R u60 Z2648 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2758 u56 56) u62 62),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z569,Z3825,Z569,Z569⟩,⟨Z1362,Z4849,Z1362,Z1362⟩,⟨(R u103 Z2010 103),Z5663,(R u103 Z2010 103),(R u103 Z2010 103)⟩⟩,⟨⟨Z158,(R u63 Z3018 63),Z7742,Z158⟩,⟨(R u113 (R u65 Z866 65) 113),Z4101,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1463 u124 124),Z5006,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2218,(R (R Z6789 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨Z290,Z3393,Z290,Z290⟩,⟨Z1023,Z4314,Z1023,Z1023⟩,⟨Z1645,Z5196,Z1645,Z1645⟩,⟨(R (R u109 Z2328 109) u125 125),Z6999,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z465,Z3615,Z465,Z465⟩,⟨(R u88 Z1230 88),Z4735,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1845,Z5377,Z1845,Z1845⟩,⟨(R u113 Z2521 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2787,Z7518,(R u1 Z36 1)⟩,⟨Z599,Z3885,Z599,Z599⟩,⟨Z1390,Z4911,Z1390,Z1390⟩,⟨(R (R Z2051 u39 39) u56 56),Z5974,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩⟩,⟨⟨Z181,(R u60 Z3068 60),Z181,Z181⟩,⟨Z929,Z4148,Z929,Z929⟩,⟨(R u93 Z1493 93),Z5068,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,Z6839,Z2239,Z2239⟩⟩,⟨⟨Z314,Z3455,Z314,Z314⟩,⟨(R u93 Z1077 93),Z4373,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5225,Z1735,Z1735⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7077 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z499,Z3656,Z499,Z499⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4757,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1861,Z5443,Z1861,Z1861⟩,⟨(R u113 Z2556 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z2874 120),Z7549,(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3996,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1415,Z4941,Z1415,Z1415⟩,⟨(R u120 Z2070 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z970,Z4198,Z970,Z970⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5096,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6890,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3505,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1124 88),Z4451,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z1796 103),Z5262,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7194 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z524,Z3716,Z524,Z524⟩,⟨Z1309,Z4787,Z1309,Z1309⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5512,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2604 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2927 113),Z7690,(R u1 Z104 1)⟩,⟨Z724,Z4030,Z724,Z724⟩,⟨(R u60 Z1431 60),Z4970,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u42 Z2157 42),Z6406,(R u42 Z2157 42),(R u42 Z2157 42)⟩⟩,⟨⟨Z264,Z3327,Z264,Z264⟩,⟨Z999,Z4236,Z999,Z999⟩,⟨(R u93 Z1581 93),Z5129,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2298 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u88 Z389 88),Z3563,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1170 u24 24),Z4535,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1825,Z5329,Z1825,Z1825⟩,⟨(R u49 Z2491 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z550,Z3767,Z550,Z550⟩,⟨Z1343,Z4815,Z1343,Z1343⟩,⟨Z1961,Z5572,Z1961,Z1961⟩,⟨(R u120 Z2666 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2764 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z579,Z3859,Z579,Z579⟩,⟨Z1369,Z4859,Z1369,Z1369⟩,⟨(R u103 Z2022 103),Z5675,(R u103 Z2022 103),(R u103 Z2022 103)⟩⟩,⟨⟨Z163,(R (R Z3047 u124 124) u127 127),Z7769,Z163⟩,⟨Z883,Z4123,Z883,Z883⟩,⟨(R u29 Z1469 29),Z5016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2222,Z6793,Z2222,Z2222⟩⟩,⟨⟨Z294,Z3408,Z294,Z294⟩,⟨(R u88 Z1027 88),Z4326,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2333 45),(R Z7036 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u42 Z472 42),Z3619,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u88 Z1235 88),Z4739,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1849,Z5418,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 (R u103 Z2816 103) 120),Z7522,(R u1 Z40 1)⟩,⟨Z606,Z3974,Z606,Z606⟩,⟨Z1394,Z4921,Z1394,Z1394⟩,⟨(R u103 Z2057 103),(R (R Z6041 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨Z185,(R (R u60 Z3077 60) u64 64),Z185,Z185⟩,⟨Z933,Z4155,Z933,Z933⟩,⟨Z1500,Z5076,Z1500,Z1500⟩,⟨(R u42 Z2243 42),(R Z6847 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z328,Z3462,Z328,Z328⟩,⟨Z1091,Z4380,Z1091,Z1091⟩,⟨Z1757,Z5235,Z1757,Z1757⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7082,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R Z508 u106 106),Z3674,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1260 29),Z4763,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1865,Z5454,Z1865,Z1865⟩,⟨(R u49 Z2576 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 (R u88 Z2879 88) 120),Z7555,(R u65 Z71 65)⟩,⟨(R Z692 u16 16),Z4004,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1419,Z4952,Z1419,Z1419⟩,⟨(R u120 Z2076 120),(R (R Z6321 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R Z3237 u61 61) 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z982,Z4208,Z982,Z982⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨(R u60 Z2262 60),Z6915,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z354,Z3528,Z354,Z354⟩,⟨(R u88 Z1133 88),Z4478,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1800,Z5272,Z1800,Z1800⟩,⟨Z2469,Z7202,Z2469,Z2469⟩⟩,⟨⟨Z534,Z3735,Z534,Z534⟩,⟨Z1321,Z4793,Z1321,Z1321⟩,⟨Z1930,Z5523,Z1930,Z1930⟩,⟨(R u113 Z2614 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u60 (R u42 Z2962 42) 60),Z7710,(R u65 Z118 65)⟩,⟨(R Z748 u16 16),Z4052,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1441,Z4980,Z1441,Z1441⟩,⟨(R u42 Z2161 42),Z6717,(R u42 Z2161 42),(R u42 Z2161 42)⟩⟩,⟨⟨Z269,Z3337,Z269,Z269⟩,⟨Z1009,Z4262,Z1009,Z1009⟩,⟨(R u93 Z1593 93),Z5139,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2305 45),Z6949,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3570,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u88 Z1178 88),Z4568,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1829,Z5341,Z1829,Z1829⟩,⟨(R u113 Z2508 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z556,Z3794,Z556,Z556⟩,⟨Z1347,Z4821,Z1347,Z1347⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2772 120),Z7494,(R u65 Z27 65)⟩,⟨(R Z586 u16 16),Z3866,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1376,Z4871,Z1376,Z1376⟩,⟨(R u103 Z2027 103),Z5712,(R u103 Z2027 103),(R u103 Z2027 103)⟩⟩,⟨⟨Z167,(R Z3051 u127 127),Z7797,Z167⟩,⟨Z902,Z4130,Z902,Z902⟩,⟨(R u29 Z1475 29),Z5058,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2229,(R Z6805 u64 64),Z2229,Z2229⟩⟩,⟨⟨Z298,Z3427,Z298,Z298⟩,⟨(R u88 Z1032 88),Z4336,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u42 Z478 42),Z3635,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u88 Z1239 88),Z4745,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1853,Z5425,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 (R u103 Z2823 103) 120),Z7532,(R u1 Z44 1)⟩,⟨(R Z613 u80 80),Z3980,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,Z4925,Z1407,Z1407⟩,⟨(R u103 Z2061 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z189,(R u126 Z3197 126),Z189,Z189⟩,⟨Z942,Z4168,Z942,Z942⟩,⟨(R u29 Z1505 29),Z5082,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2249,(R Z6855 u64 64),Z2249,Z2249⟩⟩,⟨⟨Z334,Z3467,Z334,Z334⟩,⟨Z1113,Z4403,Z1113,Z1113⟩,⟨(R Z1762 u106 106),Z5241,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7088,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z512,Z3691,Z512,Z512⟩,⟨Z1278,Z4771,Z1278,Z1278⟩,⟨Z1869,Z5464,Z1869,Z1869⟩,⟨(R u49 Z2586 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u120 Z2883 120),Z7586,(R u1 Z90 1)⟩,⟨Z696,Z4012,Z696,Z696⟩,⟨(R u60 Z1423 60),Z4956,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2121 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z250,(R u120 Z3310 120),Z250,Z250⟩,⟨Z986,Z4215,Z986,Z986⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5110,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2286,(R (R Z6936 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3536,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1140,Z4496,Z1140,Z1140⟩,⟨Z1815,Z5313,Z1815,Z1815⟩,⟨Z2478,Z7209,Z2478,Z2478⟩⟩,⟨⟨Z541,Z3758,Z541,Z541⟩,⟨Z1328,Z4801,Z1328,Z1328⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨Z2626,(R (R Z7454 u16 16) u80 80),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2999,(R Z7731 u64 64),(R u65 Z128 65)⟩,⟨(R Z773 u80 80),Z4064,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1447,Z4986,Z1447,Z1447⟩,⟨Z2197,(R Z6763 u64 64),Z2197,Z2197⟩⟩,⟨⟨Z281,Z3353,Z281,Z281⟩,⟨(R Z1015 u24 24),Z4274,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5151,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2314 109),Z6954,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z429,Z3589,Z429,Z429⟩,⟨(R u88 Z1182 88),Z4601,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1833,Z5353,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z7311,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,⟨Z1353,Z4829,Z1353,Z1353⟩,⟨Z1973,Z5612,Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2755 u56 56) u62 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z10 1)⟩,⟨Z565,Z3820,Z565,Z565⟩,⟨Z1358,Z4840,Z1358,Z1358⟩,⟨(R u103 Z2007 103),Z5654,(R u103 Z2007 103),(R u103 Z2007 103)⟩⟩,⟨⟨Z147,(R u60 Z3009 60),Z7738,Z147⟩,⟨(R u49 (R u1 Z846 1) 49),Z4086,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1460,Z4997,Z1460,Z1460⟩,⟨Z2211,(R (R Z6786 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z287,Z3384,Z287,Z287⟩,⟨(R u88 Z1020 88),Z4294,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1637 88),Z5193,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2321 109),Z6986,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3596,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1193,Z4676,Z1193,Z1193⟩,⟨Z1838,Z5368,Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z7381,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z2777 126),Z7515,(R u65 Z32 65)⟩,⟨Z593,Z3882,Z593,Z593⟩,⟨Z1385,Z4908,Z1385,Z1385⟩,⟨Z2043,Z5774,Z2043,Z2043⟩⟩,⟨⟨Z177,(R u60 Z3062 60),(R Z7832 u64 64),Z177⟩,⟨Z923,Z4143,Z923,Z923⟩,⟨(R u93 Z1486 93),Z5063,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,Z6832,Z2236,Z2236⟩⟩,⟨⟨Z305,Z3451,Z305,Z305⟩,⟨(R u29 Z1044 29),Z4352,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u42 Z1727 42),Z5222,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7074 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z491,Z3647,Z491,Z491⟩,⟨(R u88 Z1244 88),Z4754,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1858,Z5434,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 (R u88 Z2870 88) 120),Z7546,(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3990,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z4932,Z1412,Z1412⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6305 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩⟩,⟨⟨Z194,(R u126 (R Z3207 u125 125) 126),Z194,Z194⟩,⟨Z960,Z4190,Z960,Z960⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5091,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u42 Z2255 42),(R Z6873 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨(R u103 Z342 103),Z3498,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1119 u24 24),Z4428,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1788 u39 39),Z5253,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2457 u16 16),(R (R Z7188 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z518,Z3712,Z518,Z518⟩,⟨(R u93 Z1293 93),Z4778,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1905 109),Z5509,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2893,(R Z7617 u64 64),(R u1 Z101 1)⟩,⟨(R Z720 u80 80),Z4025,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1428 60),Z4967,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u42 Z2151 42),Z6350,(R u42 Z2151 42),(R u42 Z2151 42)⟩⟩,⟨⟨Z261,Z3321,Z261,Z261⟩,⟨Z993,Z4232,Z993,Z993⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5121,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2293 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z380,Z3555,Z380,Z380⟩,⟨Z1164,Z4520,Z1164,Z1164⟩,⟨Z1822,Z5321,Z1822,Z1822⟩,⟨(R Z2486 u80 80),(R (R Z7296 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z546,Z3763,Z546,Z546⟩,⟨Z1335,Z4808,Z1335,Z1335⟩,⟨Z1950,Z5546,Z1950,Z1950⟩,⟨(R Z2651 u56 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2760 u56 56) u62 62),(R (R Z7484 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z573,Z3830,Z573,Z573⟩,⟨Z1363,Z4850,Z1363,Z1363⟩,⟨(R u103 Z2013 103),Z5666,(R u103 Z2013 103),(R u103 Z2013 103)⟩⟩,⟨⟨Z159,Z3041,(R Z7747 u64 64),Z159⟩,⟨(R u113 (R u65 Z872 65) 113),Z4103,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1464 u124 124),Z5007,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2219,(R (R Z6790 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z291,Z3394,Z291,Z291⟩,⟨Z1024,Z4318,Z1024,Z1024⟩,⟨(R u88 Z1650 88),Z5197,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2329,(R Z7000 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u42 Z466 42),Z3616,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4736,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1846,Z5384,Z1846,Z1846⟩,⟨(R u49 Z2523 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z2802 63),Z7519,(R u1 Z37 1)⟩,⟨Z600,Z3886,Z600,Z600⟩,⟨Z1391,Z4912,Z1391,Z1391⟩,⟨(R (R Z2053 u39 39) u56 56),Z5978,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩⟩,⟨⟨Z182,(R u60 Z3072 60),Z182,Z182⟩,⟨Z930,Z4150,Z930,Z930⟩,⟨(R u93 Z1494 93),Z5073,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2240,Z6840,Z2240,Z2240⟩⟩,⟨⟨Z317,Z3456,Z317,Z317⟩,⟨(R u93 Z1082 93),Z4374,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z5226,Z1750,Z1750⟩,⟨(R u45 Z2386 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z502,Z3665,Z502,Z502⟩,⟨(R u88 Z1248 88),Z4758,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1862,Z5445,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 (R u88 Z2875 88) 120),Z7550,(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3998,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,Z4942,Z1416,Z1416⟩,⟨(R u120 Z2072 120),(R (R Z6313 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z971,Z4200,Z971,Z971⟩,⟨(R u93 Z1534 93),Z5097,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2259 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3506,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1125 88),Z4452,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z1797 103),Z5263,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7195 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z525,Z3719,Z525,Z525⟩,⟨Z1310,Z4788,Z1310,Z1310⟩,⟨(R u109 Z1917 109),Z5515,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2605 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2928 113),Z7691,(R u65 Z115 65)⟩,⟨(R Z745 u16 16),Z4031,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1432 60),Z4973,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u42 Z2158 42),Z6525,(R u42 Z2158 42),(R u42 Z2158 42)⟩⟩,⟨⟨Z265,Z3333,Z265,Z265⟩,⟨Z1003,Z4254,Z1003,Z1003⟩,⟨(R u93 Z1582 93),Z5132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u88 Z391 88),Z3564,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1172 u24 24),Z4536,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1826,Z5331,Z1826,Z1826⟩,⟨(R u49 Z2505 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z551,Z3771,Z551,Z551⟩,⟨Z1344,Z4816,Z1344,Z1344⟩,⟨Z1962,Z5587,Z1962,Z1962⟩,⟨(R u120 Z2673 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z2768 126),Z7490,(R u65 Z24 65)⟩,⟨Z580,Z3860,Z580,Z580⟩,⟨Z1370,Z4862,Z1370,Z1370⟩,⟨(R u103 Z2024 103),Z5693,(R u103 Z2024 103),(R u103 Z2024 103)⟩⟩,⟨⟨Z164,(R (R Z3048 u124 124) u127 127),Z7770,Z164⟩,⟨Z894,Z4124,Z894,Z894⟩,⟨(R u29 Z1470 29),Z5023,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2223,Z6795,Z2223,Z2223⟩⟩,⟨⟨Z295,Z3413,Z295,Z295⟩,⟨(R u88 Z1028 88),Z4328,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5203,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7038 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨(R u42 Z475 42),Z3620,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4740,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1850,Z5419,Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z2817 120),Z7524,(R u1 Z41 1)⟩,⟨Z607,Z3975,Z607,Z607⟩,⟨Z1395,Z4922,Z1395,Z1395⟩,⟨(R u103 Z2058 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨Z186,(R (R u60 Z3078 60) u64 64),Z186,Z186⟩,⟨Z934,Z4156,Z934,Z934⟩,⟨(R u29 Z1501 29),Z5077,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6848,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3463,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1095,Z4386,Z1095,Z1095⟩,⟨(R Z1759 u106 106),Z5236,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2409 109),Z7084,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z509 u106 106),Z3675,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1261 29),Z4768,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1866,Z5455,Z1866,Z1866⟩,⟨(R u49 Z2577 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨Z87,(R u120 Z2880 120),(R Z7556 u64 64),Z87⟩,⟨(R Z693 u16 16),Z4005,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1420 60),Z4953,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2083,(R (R Z6322 u16 16) u80 80),Z2083,Z2083⟩⟩,⟨⟨Z244,(R u126 (R u120 Z3304 120) 126),Z244,Z244⟩,⟨Z983,Z4210,Z983,Z983⟩,⟨(R u29 Z1554 29),Z5105,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2273,(R (R Z6932 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z357,Z3530,Z357,Z357⟩,⟨(R u88 Z1134 88),Z4492,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1801,Z5279,Z1801,Z1801⟩,⟨Z2472,Z7204,Z2472,Z2472⟩⟩,⟨⟨Z536,Z3737,Z536,Z536⟩,⟨Z1322,Z4794,Z1322,Z1322⟩,⟨Z1936,Z5526,Z1936,Z1936⟩,⟨(R u113 Z2615 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2979 126),Z7712,(R u65 Z125 65)⟩,⟨Z767,Z4056,Z767,Z767⟩,⟨Z1442,Z4981,Z1442,Z1442⟩,⟨(R u42 Z2162 42),(R Z6730 u64 64),(R u42 Z2162 42),(R u42 Z2162 42)⟩⟩,⟨⟨Z270,Z3339,Z270,Z270⟩,⟨(R Z1010 u24 24),Z4266,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1604 u127 127),Z5142,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2306 45),Z6950,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z406,Z3572,Z406,Z406⟩,⟨(R u88 Z1179 88),Z4571,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1830,Z5342,Z1830,Z1830⟩,⟨(R u113 Z2509 113),Z7307,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z557,Z3795,Z557,Z557⟩,⟨Z1348,Z4826,Z1348,Z1348⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z2773 120),Z7495,(R u65 Z28 65)⟩,⟨(R Z587 u16 16),Z3868,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1380,Z4889,Z1380,Z1380⟩,⟨(R u103 Z2028 103),Z5719,(R u103 Z2028 103),(R u103 Z2028 103)⟩⟩,⟨⟨Z172,(R u60 Z3054 60),Z7798,Z172⟩,⟨Z906,Z4132,Z906,Z906⟩,⟨(R u29 Z1477 29),Z5059,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6807,Z2230,Z2230⟩⟩,⟨⟨Z299,Z3433,Z299,Z299⟩,⟨(R u88 Z1033 88),Z4346,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7069 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u42 Z479 42),Z3639,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4746,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1854,Z5426,Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u103 Z2829 103),Z7533,(R u1 Z45 1)⟩,⟨Z615,Z3982,Z615,Z615⟩,⟨Z1408,Z4926,Z1408,Z1408⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6189,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩⟩,⟨⟨Z190,(R u126 Z3201 126),Z190,Z190⟩,⟨Z943,Z4169,Z943,Z943⟩,⟨(R u29 Z1506 29),Z5083,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2250 60),Z6856,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u103 Z335 103),Z3488,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1114,Z4404,Z1114,Z1114⟩,⟨(R Z1763 u106 106),Z5242,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 Z2421 109),Z7089,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z513,Z3694,Z513,Z513⟩,⟨(R u93 Z1281 93),Z4772,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1870,Z5468,Z1870,Z1870⟩,⟨(R u49 Z2587 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u120 (R u88 Z2884 88) 120),(R Z7587 u64 64),(R u1 Z91 1)⟩,⟨Z714,Z4013,Z714,Z714⟩,⟨Z1424,Z4957,Z1424,Z1424⟩,⟨(R u109 Z2122 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z255,Z3317,Z255,Z255⟩,⟨Z988,Z4216,Z988,Z988⟩,⟨(R u29 Z1564 29),Z5115,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6937 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3538,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1146,Z4513,Z1146,Z1146⟩,⟨Z1818,Z5314,Z1818,Z1818⟩,⟨Z2482,Z7241,Z2482,Z2482⟩⟩,⟨⟨Z542,Z3759,Z542,Z542⟩,⟨Z1329,Z4802,Z1329,Z1329⟩,⟨Z1946,Z5536,Z1946,Z1946⟩,⟨Z2628,(R (R Z7455 u16 16) u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 (R u60 Z3000 60) 63),(R Z7732 u64 64),(R u65 Z129 65)⟩,⟨(R Z774 u80 80),Z4070,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1450,Z4991,Z1450,Z1450⟩,⟨Z2198,(R (R Z6779 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z282,Z3357,Z282,Z282⟩,⟨(R u88 Z1016 88),Z4275,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5152,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2315 109),Z6956,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3591,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1184 88),Z4602,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u113 Z2513 113),Z7313,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,⟨Z1354,Z4832,Z1354,Z1354⟩,⟨Z1974,Z5619,Z1974,Z1974⟩,⟨(R Z2731 u125 125),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2756 u56 56) u62 62),(R (R Z7479 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z567,Z3823,Z567,Z567⟩,⟨Z1359,Z4843,Z1359,Z1359⟩,⟨(R u103 Z2008 103),Z5657,(R u103 Z2008 103),(R u103 Z2008 103)⟩⟩,⟨⟨Z148,(R u63 Z3011 63),(R Z7740 u64 64),Z148⟩,⟨(R u49 (R u1 Z849 1) 49),Z4088,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1461 u124 124),Z5002,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2212,(R (R Z6787 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z288,Z3385,Z288,Z288⟩,⟨(R u88 Z1021 88),Z4295,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1641 88),Z5194,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2322 109),Z6990,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z455,Z3613,Z455,Z455⟩,⟨Z1200,Z4733,Z1200,Z1200⟩,⟨Z1839,Z5373,Z1839,Z1839⟩,⟨(R u113 Z2518 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2778 126),Z7516,(R u65 Z34 65)⟩,⟨Z594,Z3883,Z594,Z594⟩,⟨Z1388,Z4909,Z1388,Z1388⟩,⟨Z2045,Z5802,Z2045,Z2045⟩⟩,⟨⟨Z178,(R u60 Z3066 60),Z178,Z178⟩,⟨Z926,Z4145,Z926,Z926⟩,⟨(R u93 Z1489 93),Z5064,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2237,Z6833,Z2237,Z2237⟩⟩,⟨⟨Z306,Z3452,Z306,Z306⟩,⟨(R u93 Z1070 93),Z4369,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u42 Z1729 42),Z5223,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2382,(R (R Z7075 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z496,Z3649,Z496,Z496⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4755,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1859,Z5437,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z2871 120),Z7547,(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z3992,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,Z4937,Z1413,Z1413⟩,⟨(R u120 Z2068 120),(R (R Z6306 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3208 u125 125) 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z962,Z4194,Z962,Z962⟩,⟨(R u93 Z1531 93),Z5092,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z6883 u64 64),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z343,Z3500,Z343,Z343⟩,⟨(R Z1121 u24 24),Z4432,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1789,Z5258,Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7189 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z519,Z3713,Z519,Z519⟩,⟨Z1304,Z4779,Z1304,Z1304⟩,⟨(R u109 Z1906 109),Z5510,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2908 49),(R Z7622 u64 64),(R u1 Z102 1)⟩,⟨(R Z721 u80 80),Z4028,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1429 60),Z4968,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u42 Z2154 42),Z6358,(R u42 Z2154 42),(R u42 Z2154 42)⟩⟩,⟨⟨Z262,Z3323,Z262,Z262⟩,⟨Z997,Z4234,Z997,Z997⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5122,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6942 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z382 88),Z3559,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1167,Z4532,Z1167,Z1167⟩,⟨Z1823,Z5322,Z1823,Z1823⟩,⟨(R Z2487 u80 80),(R (R Z7297 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z547,Z3764,Z547,Z547⟩,⟨Z1337,Z4813,Z1337,Z1337⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨(R u120 Z2660 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u120 Z2762 120) 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z574,Z3854,Z574,Z574⟩,⟨Z1365,Z4853,Z1365,Z1365⟩,⟨(R u103 Z2016 103),Z5667,(R u103 Z2016 103),(R u103 Z2016 103)⟩⟩,⟨⟨Z160,Z3045,Z7748,Z160⟩,⟨(R u113 (R u65 Z875 65) 113),Z4104,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1465 u124 124),Z5012,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2220,(R (R Z6791 u16 16) u80 80),Z2220,Z2220⟩⟩,⟨⟨Z292,Z3395,Z292,Z292⟩,⟨Z1025,Z4321,Z1025,Z1025⟩,⟨(R Z1655 u80 80),Z5198,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7015 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨(R u42 Z469 42),Z3617,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u88 Z1232 88),Z4737,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1847,Z5385,Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z2805 63),Z7520,(R u1 Z38 1)⟩,⟨Z601,Z3911,Z601,Z601⟩,⟨Z1392,Z4915,Z1392,Z1392⟩,⟨(R (R Z2055 u39 39) u56 56),Z5986,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩⟩,⟨⟨Z183,(R (R u60 Z3074 60) u64 64),Z183,Z183⟩,⟨Z931,Z4152,Z931,Z931⟩,⟨(R u93 Z1496 93),Z5074,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩⟩,⟨⟨(R Z322 u39 39),Z3458,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1083 93),Z4377,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1751,Z5229,Z1751,Z1751⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7080 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z506,Z3668,Z506,Z506⟩,⟨Z1254,Z4759,Z1254,Z1254⟩,⟨Z1863,Z5448,Z1863,Z1863⟩,⟨(R u113 Z2558 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 (R u88 Z2876 88) 120),(R Z7551 u64 64),(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4001,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),Z4946,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u120 Z2073 120),(R (R Z6314 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z979,Z4202,Z979,Z979⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5102,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2260,Z6903,Z2260,Z2260⟩⟩,⟨⟨Z347,Z3512,Z347,Z347⟩,⟨Z1131,Z4470,Z1131,Z1131⟩,⟨(R u103 Z1798 103),Z5268,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2466,(R (R Z7200 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z530,Z3722,Z530,Z530⟩,⟨Z1315,Z4789,Z1315,Z1315⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2942 u125 125),Z7705,(R u65 Z116 65)⟩,⟨(R Z746 u16 16),Z4032,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1433 60),Z4974,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u42 Z2159 42),Z6601,(R u42 Z2159 42),(R u42 Z2159 42)⟩⟩,⟨⟨Z266,Z3334,Z266,Z266⟩,⟨Z1004,Z4256,Z1004,Z1004⟩,⟨(R u93 Z1590 93),Z5133,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),Z6946,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u88 Z395 88),Z3566,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u88 Z1175 88),Z4556,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1827,Z5334,Z1827,Z1827⟩,⟨(R u113 Z2506 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,⟨Z1345,Z4817,Z1345,Z1345⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R Z2678 u124 124),(R (R Z7465 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2769 126),Z7491,(R u65 Z25 65)⟩,⟨Z581,Z3861,Z581,Z581⟩,⟨Z1374,Z4863,Z1374,Z1374⟩,⟨(R u103 Z2025 103),Z5708,(R u103 Z2025 103),(R u103 Z2025 103)⟩⟩,⟨⟨Z165,(R Z3049 u124 124),Z7776,Z165⟩,⟨Z900,Z4126,Z900,Z900⟩,⟨(R u29 Z1473 29),Z5024,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2224,Z6799,Z2224,Z2224⟩⟩,⟨⟨Z296,Z3422,Z296,Z296⟩,⟨Z1029,Z4332,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5208,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z7053 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z476,Z3632,Z476,Z476⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4741,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1851,Z5420,Z1851,Z1851⟩,⟨(R u49 Z2529 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 (R u103 Z2819 103) 120),Z7525,(R u1 Z42 1)⟩,⟨Z611,Z3976,Z611,Z611⟩,⟨Z1403,Z4923,Z1403,Z1403⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6057,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩⟩,⟨⟨Z187,(R u126 Z3195 126),Z187,Z187⟩,⟨Z936,Z4166,Z936,Z936⟩,⟨(R u29 Z1502 29),Z5078,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u42 Z2246 42),Z6849,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z331,Z3464,Z331,Z331⟩,⟨Z1101,Z4388,Z1101,Z1101⟩,⟨(R Z1760 u106 106),Z5237,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7085,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z510 u106 106),Z3689,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1266 29),Z4769,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1867,Z5458,Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨Z88,(R u120 (R u88 Z2881 88) 120),Z7581,Z88⟩,⟨(R Z694 u16 16),Z4006,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1421,Z4954,Z1421,Z1421⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩⟩,⟨⟨Z247,(R u126 (R u120 Z3305 120) 126),Z247,Z247⟩,⟨Z984,Z4212,Z984,Z984⟩,⟨(R u29 Z1555 29),Z5106,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2275,(R (R Z6933 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z360,Z3531,Z360,Z360⟩,⟨(R u88 Z1135 88),Z4494,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z1808 103),Z5280,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2473,Z7205,Z2473,Z2473⟩⟩,⟨⟨Z538,Z3741,Z538,Z538⟩,⟨Z1323,Z4799,Z1323,Z1323⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z2990 126),Z7716,(R u65 Z126 65)⟩,⟨(R Z771 u80 80),Z4058,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1444,Z4982,Z1444,Z1444⟩,⟨Z2189,(R (R Z6733 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z275,Z3351,Z275,Z275⟩,⟨(R Z1011 u24 24),Z4268,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1606,Z5143,Z1606,Z1606⟩,⟨(R (R u45 Z2312 45) u61 61),Z6952,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u1 Z408 1),Z3574,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1180 88),Z4572,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1831,Z5347,Z1831,Z1831⟩,⟨(R u113 Z2510 113),Z7309,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z558,Z3799,Z558,Z558⟩,⟨Z1349,Z4827,Z1349,Z1349⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨(R u49 Z2693 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 (R u120 Z2774 120) 126),(R Z7500 u64 64),(R u65 Z29 65)⟩,⟨(R Z588 u16 16),Z3875,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1382,Z4904,Z1382,Z1382⟩,⟨(R u103 Z2029 103),Z5720,(R u103 Z2029 103),(R u103 Z2029 103)⟩⟩,⟨⟨Z174,(R u60 Z3055 60),Z7801,Z174⟩,⟨Z907,Z4134,Z907,Z907⟩,⟨(R (R u29 Z1483 29) u61 61),Z5060,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2232,Z6811,Z2232,Z2232⟩⟩,⟨⟨Z300,Z3434,Z300,Z300⟩,⟨(R u88 Z1034 88),Z4349,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5213,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R u88 Z1241 88),Z4751,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1855,Z5431,Z1855,Z1855⟩,⟨(R u113 Z2550 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨Z61,(R u120 Z2867 120),Z7536,Z61⟩,⟨(R Z616 u80 80),Z3984,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,Z4927,Z1409,Z1409⟩,⟨(R u103 Z2063 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨Z191,(R u126 Z3202 126),Z191,Z191⟩,⟨Z957,Z4170,Z957,Z957⟩,⟨(R u29 Z1508 29),Z5088,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2252 60),Z6857,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3489,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1116 u24 24),Z4422,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7092,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z515,Z3707,Z515,Z515⟩,⟨(R u93 Z1286 93),Z4773,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1871,Z5475,Z1871,Z1871⟩,⟨(R u49 Z2588 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u120 (R u88 Z2885 88) 120),Z7612,(R u1 Z92 1)⟩,⟨Z715,Z4014,Z715,Z715⟩,⟨Z1425,Z4960,Z1425,Z1425⟩,⟨(R Z2133 u106 106),(R (R Z6342 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z256,Z3318,Z256,Z256⟩,⟨Z989,Z4218,Z989,Z989⟩,⟨(R u29 Z1565 29),Z5116,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2290 u106 106),(R (R Z6938 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3539,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1148,Z4516,Z1148,Z1148⟩,⟨Z1819,Z5315,Z1819,Z1819⟩,⟨(R Z2483 u80 80),Z7276,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z543,Z3760,Z543,Z543⟩,⟨Z1330,Z4803,Z1330,Z1330⟩,⟨Z1947,Z5537,Z1947,Z1947⟩,⟨(R u60 Z2637 60),(R (R Z7457 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 (R u60 Z3004 60) 63),Z7733,(R u65 Z130 65)⟩,⟨Z776,Z4080,Z776,Z776⟩,⟨Z1451,Z4992,Z1451,Z1451⟩,⟨Z2199,(R (R Z6780 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z283,Z3359,Z283,Z283⟩,⟨Z1017,Z4278,Z1017,Z1017⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5159,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2317 109),(R Z6958 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3593,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1186,Z4603,Z1186,Z1186⟩,⟨Z1835,Z5363,Z1835,Z1835⟩,⟨(R u113 Z2514 113),Z7314,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z562,Z3813,Z562,Z562⟩,⟨Z1355,Z4833,Z1355,Z1355⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨Z2734,(R (R Z7474 u16 16) u80 80),Z2734,Z2734⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43991 ok43991)
