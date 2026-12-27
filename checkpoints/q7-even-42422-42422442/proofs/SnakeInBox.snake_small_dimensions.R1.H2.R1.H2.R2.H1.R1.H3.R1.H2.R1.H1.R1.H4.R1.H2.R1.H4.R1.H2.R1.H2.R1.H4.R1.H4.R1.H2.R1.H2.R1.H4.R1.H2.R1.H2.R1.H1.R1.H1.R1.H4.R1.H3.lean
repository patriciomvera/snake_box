import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s20889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92365419511838) (lf 57349) (lf 57349)) (node (lf 66524279136297) (lf 17046683712) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 891802890870915108) (lf 16443580645) (lf 16443580645)) (lf 141304359002353)) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 9298122900026426048596) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3457321)) (node (node (lf 30239724199943) (lf 7822320301741961707564) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040845511) (lf 137999715794980) (lf 16040845511) (lf 16040845511)) (lf 16577880275) (lf 3244397)) (node (node (lf 1433769) (lf 900818886352961588) (lf 1433769) (lf 1433769)) (node (lf 1827037) (lf 17179967496) (lf 1827037) (lf 1827037)) (lf 9372063017957968363702) (lf 819754092724666420))) (node (node (node (lf 1089541) (lf 1116988373152940062) (lf 1089541) (lf 1089541)) (node (lf 1564851) (lf 1135043453861691456) (lf 1564851) (lf 1564851)) (node (lf 7449927751) (lf 1153049058962374692) (lf 7449927751) (lf 7449927751)) (lf 3318163)) (node (node (lf 47830836371475) (lf 109962437656616) (lf 47830836371475) (lf 47830836371475)) (node (lf 1026937276696404162) (lf 16844439560) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104396091565) (lf 3522875)) (node (node (lf 57727112241189) (lf 9371900847131911159852) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 138001997414456) (lf 1744981) (lf 1744981)) (lf 139104933028083) (lf 3375485)) (node (node (lf 16308936883) (lf 139650057355316) (lf 16308936883) (lf 16308936883)) (node (lf 8389402717) (lf 127550328602632) (lf 8389402717) (lf 8389402717)) (lf 13872496543863466164280) (lf 136347495456832))) (node (node (node (lf 1006706695) (lf 6442975262) (lf 1006706695) (lf 1006706695)) (node (lf 4094074925) (lf 9298122893429356281928) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 1044943972181000248) (lf 1908841) (lf 1908841)) (lf 3326221)) (node (node (lf 156136825651220) (lf 963862685677174824) (lf 156136825651220) (lf 156136825651220)) (node (lf 15503777927) (lf 138004682096648) (lf 15503777927) (lf 15503777927)) (lf 16175194343) (lf 3227975)) (node (node (lf 3154485291) (lf 954858784151830574) (lf 3154485291) (lf 3154485291)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (lf 9298276040563618513076) (lf 286750)) (node (node (lf 1098981675319574692) (lf 7896107283534492270646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 843877) (lf 140753863868424) (lf 843877) (lf 843877)) (lf 2056435) (lf 14227767331))) (node (node (node (lf 9740205152082650513412) (lf 963886874261880862) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228309023) (lf 131955757547606) (lf 4228309023) (lf 4228309023)) (node (lf 136904835899593) (lf 9076861041537218084932) (lf 136904835899593) (lf 136904835899593)) (lf 3408159)) (node (node (lf 88255274378863047984037892) (lf 9150395803058917769260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899512329) (lf 138005219033102) (lf 4899512329) (lf 4899512329)) (lf 62129722695761) (lf 3408225)) (node (node (lf 11611234469) (lf 138550143057966) (lf 11611234469) (lf 11611234469)) (node (lf 6510272597) (lf 1130534363923857512) (lf 6510272597) (lf 6510272597)) (lf 113038991888536552793096246) (lf 1144006675268616232)) (node (node (lf 93696104703966975552176150) (lf 1144014369366736950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892515) (lf 17180524558) (lf 1892515) (lf 1892515)) (lf 2089087) (lf 17046683715)))) (node (node (node (node (lf 548871) (lf 900814488306286622) (lf 548871) (lf 548871)) (node (lf 66524816023593) (lf 1117009263874179136) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676933) (lf 1098968476816965668) (lf 15906676933) (lf 15906676933)) (lf 141304291885304)) (node (node (lf 3556941829) (lf 95668786282536) (lf 3556941829) (lf 3556941829)) (node (lf 1630403) (lf 9150666041026793046100) (lf 1630403) (lf 1630403)) (lf 62129722712109) (lf 3277107)) (node (node (lf 88859811120682653817520134) (lf 9298059827641410191404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15973728458) (lf 1130511269750145062) (lf 15973728458) (lf 15973728458)) (lf 68727597867123) (lf 3457393)) (node (node (lf 16174653609) (lf 98962489475124) (lf 16174653609) (lf 16174653609)) (node (lf 1810587) (lf 747687700647411720) (lf 1810587) (lf 1810587)) (lf 9372058511608756486326) (lf 12080930868))) (node (node (node (lf 4630585349) (lf 1080962874132037662) (lf 4630585349) (lf 4630585349)) (node (lf 1466539) (lf 117661166649416) (lf 1466539) (lf 1466539)) (node (lf 6912794663) (lf 1044926379994841126) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 12282159251) (lf 8855337967672552390696) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276495052932) (lf 137999849668616) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1080994218402152620) (lf 3440961)) (node (node (lf 31338833158153) (lf 1116987273641721900) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852433429) (lf 129750627352632) (lf 7852433429) (lf 7852433429)) (lf 139104664576181) (lf 3506557)) (node (node (lf 29140480991253) (lf 1080962874132398132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1024093) (lf 891820483057057800) (lf 1024093) (lf 1024093)) (lf 141303956283625) (lf 13422362659))) (node (node (node (lf 1543626759) (lf 139646432968734) (lf 1543626759) (lf 1543626759)) (node (lf 8389107757) (lf 9150666034429723279432) (lf 8389107757) (lf 8389107757)) (node (lf 66527500509225) (lf 1062977062656868408) (lf 66527500509225) (lf 66527500509225)) (lf 3178773)) (node (node (lf 1288081174635470870) (lf 1134999473396383784) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259987013) (lf 17180876808) (lf 57729259987013) (lf 57729259987013)) (lf 17114718443) (lf 3195211)) (node (node (lf 11611234443) (lf 1135002771931004974) (lf 11611234443) (lf 11611234443)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (lf 9298276040562678857908) (lf 139648916504606)) (node (node (lf 1098981675319459988) (lf 9371846809433940754486) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 942183) (lf 129749620293644) (lf 942183) (lf 942183)) (lf 14020088513050675216444) (lf 14362632278))) (node (node (node (lf 111062084173963) (lf 1135023662652096542) (lf 111062084173963) (lf 111062084173963)) (node (lf 8523341855) (lf 16107044960) (lf 8523341855) (lf 8523341855)) (node (lf 136904835670185) (lf 9076861042636729712710) (lf 136904835670185) (lf 136904835670185)) (lf 3522847)) (node (node (lf 125906229469349) (lf 8855256905078282829868) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 1130494776001740822) (lf 57729796874249) (lf 57729796874249)) (lf 16175194349) (lf 3539297)) (node (node (lf 25841409253391) (lf 8855392014166615818286) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967255) (lf 1130534364192292972) (lf 8120967255) (lf 8120967255)) (lf 140204444672231) (lf 11544059948)) (node (node (lf 135801968320663) (lf 954873077803057216) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929278100447367282850) (lf 9076861015148939018260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 115457101795695841518534718) (lf 1117009263874179139)))) (node (node (node (node (lf 1204357) (lf 1135001672419213342) (lf 1204357) (lf 1204357)) (node (lf 516157) (lf 1117010363385823296) (lf 516157) (lf 516157)) (node (lf 15369543845) (lf 891802891542118436) (lf 15369543845) (lf 15369543845)) (lf 3162371)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (node (lf 11953940565910847266882) (lf 9372081013107238862932) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 68726792429613) (lf 3359031)) (node (node (lf 6715398561535624495238) (lf 11543511084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271053890756680) (lf 1130531060959739942) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 66528305913909) (lf 3342709)) (node (node (lf 1466419) (lf 9298059832039456702516) (lf 1466419) (lf 1466419)) (node (lf 1826971) (lf 1062939679260966920) (lf 1826971) (lf 1826971)) (lf 66528440393785) (lf 1116992771199623222))) (node (node (node (lf 2483200005) (lf 963870381587218462) (lf 2483200005) (lf 2483200005)) (node (lf 2056363) (lf 138551887888456) (lf 2056363) (lf 2056363)) (node (lf 15638257831) (lf 1153049059096592422) (lf 15638257831) (lf 15638257831)) (lf 3211529)) (node (node (lf 14429905047) (lf 11275075624) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 138001863180296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999) (lf 3547567)) (node (node (lf 10920940896786378440740) (lf 98967723868206) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 121510330671253) (lf 138005084799032) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028021) (lf 3408255)) (node (node (lf 64325255864357) (lf 900819985864589366) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338079) (lf 108857020432392) (lf 6510338079) (lf 6510338079)) (lf 136905708437736) (lf 954873083104755784))) (node (node (node (lf 4764917767) (lf 1144024264971190302) (lf 4764917767) (lf 4764917767)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 108807751456828358694338600) (lf 1108015258624950328) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277079)) (node (node (lf 352291) (lf 7895990184446622285868) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 16844783628) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452463) (lf 3211609)) (node (node (lf 8633859947400709554314) (lf 7896107279136445759534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122609976533143) (lf 140750776918086) (lf 122609976533143) (lf 122609976533143)) (lf 66528440279095) (lf 819747502097350696)) (node (node (lf 65424767508519) (lf 139650191573046) (lf 65424767508519) (lf 65424767508519)) (node (lf 942147) (lf 17180524556) (lf 942147) (lf 942147)) (lf 141304224719037) (lf 786499))) (node (node (node (lf 25840603750411) (lf 1135024762163740702) (lf 25840603750411) (lf 25840603750411)) (node (lf 139650796011694) (lf 136355548954736) (lf 139650796011694) (lf 139650796011694)) (node (lf 9150634525732254580904) (lf 9076861061328427384936) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260709)) (node (node (lf 6641602578041397330052) (lf 954857684640202796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839325892) (lf 1130531059885998102) (lf 127556839325892) (lf 127556839325892)) (lf 141303419347177) (lf 3309923)) (node (node (lf 11142328850567594852390) (lf 8855401021365870575662) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120868937) (lf 1130538762238869612) (lf 8120868937) (lf 8120868937)) (lf 136905775440055) (lf 819750793317302307)) (node (node (lf 1107986125593821334) (lf 1135017065582231616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047258181) (lf 140747555143702) (lf 7047258181) (lf 7047258181)) (lf 141304358887615) (lf 1144031961552699459)))) (node (node (node (node (lf 1335431) (lf 11677319198) (lf 1335431) (lf 1335431)) (node (lf 1564861) (lf 138546787385408) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 1098968476817162276) (lf 7986815079) (lf 7986815079)) (lf 3227907)) (node (node (lf 14295670933) (lf 819747497601056808) (lf 14295670933) (lf 14295670933)) (node (lf 11953940565910645915652) (lf 1135043453861691488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507057873069) (lf 3277113)) (node (node (lf 8486322024707295297670) (lf 139649520484396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 1130538757541249062) (lf 14430150867) (lf 14430150867)) (lf 112434676557187077582389300) (lf 3424633)) (node (node (lf 7717969971) (lf 12080382004) (lf 7717969971) (lf 7717969971)) (node (lf 2056395) (lf 1044926379994693640) (lf 2056395) (lf 2056395)) (lf 8121131113) (lf 116553870213155))) (node (node (node (lf 13221666949) (lf 109955995140126) (lf 13221666949) (lf 13221666949)) (node (lf 4362575925) (lf 9298113886230101524552) (lf 4362575925) (lf 4362575925)) (node (lf 16577781959) (lf 891820483057057848) (lf 16577781959) (lf 16577781959)) (lf 3326217)) (node (node (lf 1269907) (lf 139649252048936) (lf 1269907) (lf 1269907)) (node (lf 127008023060679) (lf 138004279394312) (lf 127008023060679) (lf 127008023060679)) (lf 69826572574767) (lf 3260741)) (node (node (lf 128104447402149) (lf 7896026214343152943150) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269653364884) (lf 1130512371275055172) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664461525) (lf 92369915805726)) (node (node (lf 93091568025198314593337364) (lf 1080963973643763766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827031) (lf 140753058463752) (lf 1827031) (lf 1827031)) (lf 1040507) (lf 1117002666804314147))) (node (node (node (lf 13356032135) (lf 16107044894) (lf 13356032135) (lf 13356032135)) (node (lf 4362592303) (lf 136353669906516) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404873) (lf 891820483728162884) (lf 132506789404873) (lf 132506789404873)) (lf 3440925)) (node (node (lf 1400995) (lf 7379508371979579588652) (lf 1400995) (lf 1400995)) (node (lf 5436416069) (lf 138005084798988) (lf 5436416069) (lf 5436416069)) (lf 1974385) (lf 3391835)) (node (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951382) (lf 138004682096720) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69826975162455) (lf 92369916264488)) (node (node (lf 65424633159703) (lf 8855401025763917086774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 140753326931980) (lf 1990885) (lf 1990885)) (lf 9445872513900345131196) (lf 16912769148))) (node (node (node (lf 1204243) (lf 1135039055815114782) (lf 1204243) (lf 1204243)) (node (lf 175926223028284) (lf 139654620758136) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040960235) (lf 1153055660864077932) (lf 16040960235) (lf 16040960235)) (lf 3260711)) (node (node (lf 8412526040113556504708) (lf 1116987273641459756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246156182241290) (lf 747687708499165220) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1153054011731837160) (lf 3228009)) (node (node (lf 16040583343) (lf 1135002771931267118) (lf 16040583343) (lf 16040583343)) (node (lf 778333) (lf 140753863925876) (lf 778333) (lf 778333)) (lf 140204310323415) (lf 954858784151683107)) (node (node (lf 31339772813353) (lf 786496) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564549) (lf 747687703466000420) (lf 7852564549) (lf 7852564549)) (lf 9445881521099733975230) (lf 783718697226534942))))) (node (node (node (node (node (lf 90117) (lf 1116985074618007582) (lf 90117) (lf 90117)) (node (lf 35737953542185) (lf 963886874261880896) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638241477) (lf 90165322645540) (lf 15638241477) (lf 15638241477)) (lf 141304358969585)) (node (node (lf 1220629) (lf 774711501327269928) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 1117009263874277460) (lf 614467) (lf 614467)) (lf 9224444023324234301610) (lf 3391789)) (node (node (lf 56628540203047) (lf 7896107278036934131756) (lf 56628540203047) (lf 56628540203047)) (node (lf 130856783528134) (lf 140748495216676) (lf 130856783528134) (lf 130856783528134)) (lf 16577880243) (lf 3285391)) (node (node (lf 16174669993) (lf 12080119860) (lf 16174669993) (lf 16174669993)) (node (lf 1810643) (lf 17179983880) (lf 1810643) (lf 1810643)) (lf 9372063017957968232630) (lf 98960543318068))) (node (node (node (lf 872488965) (lf 1144009971319816222) (lf 872488965) (lf 872488965)) (node (lf 1564843) (lf 1144050653250650176) (lf 1564843) (lf 1564843)) (node (lf 7449927719) (lf 9076861023945032040484) (lf 7449927719) (lf 7449927719)) (lf 3326211)) (node (node (lf 30238650327047) (lf 7822320299542938452008) (lf 30238650327047) (lf 30238650327047)) (node (lf 954873085387358340) (lf 137998775795720) (lf 954873085387358340) (lf 954873085387358340)) (lf 139104127590573) (lf 3350935)) (node (node (lf 31338833174537) (lf 9298122878036193493036) (lf 31338833174537) (lf 31338833174537)) (node (lf 5704933397) (lf 16844980280) (lf 5704933397) (lf 5704933397)) (lf 136905641320661) (lf 3391869)) (node (node (lf 16308953267) (lf 954862083492184116) (lf 16308953267) (lf 16308953267)) (node (lf 794717) (lf 129749620293640) (lf 794717) (lf 794717)) (lf 141303956300021) (lf 138546787147840))) (node (node (node (lf 1543577607) (lf 131948912050206) (lf 1543577607) (lf 1543577607)) (node (lf 499765) (lf 9371909869724328706120) (lf 499765) (lf 499765)) (node (lf 66528037642313) (lf 140750776483896) (lf 66528037642313) (lf 66528037642313)) (lf 3162383)) (node (node (lf 156136825651212) (lf 8855401018067335692328) (lf 156136825651212) (lf 156136825651212)) (node (lf 8486466154191170060422) (lf 134148673929224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114734831) (lf 3260743)) (node (node (lf 3020251147) (lf 963865983540789294) (lf 3020251147) (lf 3020251147)) (node (lf 7986667591) (lf 140750642700356) (lf 7986667591) (lf 7986667591)) (lf 9298276040563618382004) (lf 1335326)) (node (node (lf 1098981675319574676) (lf 8855337975369133785142) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 942181) (lf 90165322481676) (lf 942181) (lf 942181)) (lf 2056427) (lf 14228414548))) (node (node (node (lf 1188989886728839174) (lf 116554675683358) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8523341879) (lf 136353804124246) (lf 8523341879) (lf 8523341879)) (node (lf 136904835899561) (lf 1153051260133146692) (lf 136904835899561) (lf 136904835899561)) (lf 3440927)) (node (node (lf 88255274414891845003001860) (lf 100067101294636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 1130494775867523092) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662171752) (lf 3473761)) (node (node (lf 15906218149) (lf 139649654702126) (lf 15906218149) (lf 15906218149)) (node (lf 5839167561) (lf 1130537662458789992) (lf 5839167561) (lf 5839167561)) (lf 140204444672243) (lf 783720904101576748)) (node (node (lf 93696104730989123407757334) (lf 9150666024534118629430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 1108015258624950286) (lf 1990891) (lf 1990891)) (lf 14093884496544902529086) (lf 963886874261880867)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11511308765289750364200) (lf 1135023662652096576) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15906676901) (lf 140748494667812) (lf 15906676901) (lf 15906676901)) (lf 141304291885296)) (node (node (lf 5704425477) (lf 7822203205952626606120) (lf 5704425477) (lf 5704425477)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (lf 68726792478765) (lf 3375413)) (node (node (lf 100617059377319) (lf 9371846803936382615596) (lf 100617059377319) (lf 100617059377319)) (node (lf 15973728454) (lf 1130512369261789222) (lf 15973728454) (lf 15973728454)) (lf 68727329415221) (lf 3482023)) (node (node (lf 1974445) (lf 1144013269854847028) (lf 1974445) (lf 1974445)) (node (lf 1827027) (lf 90163711868936) (lf 1827027) (lf 1827027)) (lf 2039929) (lf 12215148598))) (node (node (node (lf 1409392645) (lf 1144013269854748702) (lf 1409392645) (lf 1409392645)) (node (lf 1466523) (lf 13422559304) (lf 1466523) (lf 1466523)) (node (lf 16040927463) (lf 140748628885542) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 14429642899) (lf 9150485872852442087464) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 10402332680) (lf 1630279) (lf 1630279)) (lf 1135039063399415980) (lf 3473729)) (node (node (lf 57728185999397) (lf 1135001672419639340) (lf 57728185999397) (lf 57728185999397)) (node (lf 134704470319301) (lf 138004547862584) (lf 134704470319301) (lf 134704470319301)) (lf 134706483601589) (lf 3539325)) (node (node (lf 64324987412517) (lf 1116991671688233012) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353237) (lf 107757508788232) (lf 16980353237) (lf 16980353237)) (lf 1153058410315284712) (lf 13423108168))) (node (node (node (lf 2617368583) (lf 13422362654) (lf 2617368583) (lf 2617368583)) (node (lf 1024061) (lf 9372026963314640552008) (lf 1024061) (lf 1024061)) (node (lf 108807751488355205487820872) (lf 1099005860212703288) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195157)) (node (node (lf 1288081174635470862) (lf 7379481350381815316524) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 40136939708425) (lf 17181925384) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485231) (lf 3178833)) (node (node (lf 15772000427) (lf 1144009971319963694) (lf 15772000427) (lf 15772000427)) (node (lf 135804116164807) (lf 1130534361642156102) (lf 135804116164807) (lf 135804116164807)) (lf 2023543) (lf 783718697226534947)) (node (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 843843) (lf 17180327948) (lf 843843) (lf 843843)) (lf 14020088513050138345532) (lf 14362001475))) (node (node (node (lf 3020005387) (lf 1144030862041055262) (lf 3020005387) (lf 3020005387)) (node (lf 12819292335) (lf 16643981408) (lf 12819292335) (lf 12819292335)) (node (lf 9150666052579048063176) (lf 1108015258624950352) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178789)) (node (node (lf 99517413499013) (lf 9297978762848117375020) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028745) (lf 137998776074262) (lf 7047028745) (lf 7047028745)) (lf 141303419363561) (lf 3162467)) (node (node (lf 34637770711055) (lf 9150539919346505515054) (lf 34637770711055) (lf 34637770711055)) (node (lf 8120885321) (lf 1130537662727225452) (lf 8120885321) (lf 8120885321)) (lf 140204444672215) (lf 954857684640038947)) (node (node (lf 855784546461073558) (lf 963880277192015936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 1153051256911921172) (lf 1876069) (lf 1876069)) (lf 141304358953199) (lf 1144030862041055299)))) (node (node (node (node (lf 1335429) (lf 1144008871808172062) (lf 1335429) (lf 1335429)) (node (lf 516147) (lf 1135024762163740736) (lf 516147) (lf 516147)) (node (lf 9003074085041038983332) (lf 1044925280483409956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3187075)) (node (node (lf 14295408787) (lf 810740298346299432) (lf 14295408787) (lf 14295408787)) (node (lf 11953868501719538221060) (lf 9150666042126304673878) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13429734148749317144620) (lf 3424567)) (node (node (lf 8486322024707362447522) (lf 131952938975276) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 184725470322760) (lf 1130533259983028262) (lf 184725470322760) (lf 184725470322760)) (lf 68727329300533) (lf 3252619)) (node (node (lf 3691421747) (lf 9371846808334429126708) (lf 3691421747) (lf 3691421747)) (node (lf 1728715) (lf 140748494503944) (lf 1728715) (lf 1728715)) (lf 8121147497) (lf 524323))) (node (node (node (lf 4630683653) (lf 100062001020958) (lf 4630683653) (lf 4630683653)) (node (lf 2056347) (lf 139651399532616) (lf 2056347) (lf 2056347)) (node (lf 16577847527) (lf 9076861025044543668262) (lf 16577847527) (lf 16577847527)) (lf 3227913)) (node (node (lf 963870385950048390) (lf 131952670539816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14430052551) (lf 138001997414408) (lf 14430052551) (lf 14430052551)) (lf 69826572574827) (lf 3178821)) (node (node (lf 89464347826474012186542088) (lf 819750793988456494) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 134704470204565) (lf 138005219033144) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973) (lf 3473791)) (node (node (lf 64325255864341) (lf 12214337590) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523604055) (lf 140750776483848) (lf 8523604055) (lf 8523604055)) (lf 140754200477928) (lf 954873077803057219))) (node (node (node (lf 4765048839) (lf 14227767326) (lf 4765048839) (lf 4765048839)) (node (lf 138551150149804) (lf 117661971955796) (lf 138551150149804) (lf 138551150149804)) (node (lf 108807751488355205487591464) (lf 140753326932024) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326231)) (node (node (lf 417827) (lf 8855220876281263800364) (lf 417827) (lf 417827)) (node (lf 7047028807) (lf 16844980236) (lf 7047028807) (lf 7047028807)) (lf 16040911023) (lf 3277145)) (node (node (lf 1417261) (lf 8855337970971087274030) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 140754334302278) (lf 135804116066455) (lf 135804116066455)) (lf 66528440148023) (lf 92369916002344)) (node (node (lf 65424767508503) (lf 954863183003811894) (lf 65424767508503) (lf 65424767508503)) (node (lf 106994141370981130044981282) (lf 1062977062656868364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224522429) (lf 16107462768))) (node (node (node (lf 25840603750407) (lf 1144031961552699422) (lf 25840603750407) (lf 25840603750407)) (node (lf 1441187619047702584) (lf 138554572243056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052579047833768) (lf 1153051262549065832) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 963864884029161516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15570903238) (lf 1130537656955863062) (lf 15570903238) (lf 15570903238)) (lf 16175177961) (lf 3342691)) (node (node (lf 11142328850567594852366) (lf 9150548926545760272430) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967241) (lf 140754334613612) (lf 8120967241) (lf 8120967241)) (lf 136905775308983) (lf 95668450885678)) (node (node (lf 1107989974220062870) (lf 1144024264971190336) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047258149) (lf 1153029266813255702) (lf 7047258149) (lf 7047258149)) (lf 141304358756543) (lf 131952334995552)))) (node (node (node (node (lf 1597575) (lf 954858784151683102) (lf 1597575) (lf 1597575)) (node (lf 1548467) (lf 139646433230912) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 1107975676206120996) (lf 7047274567) (lf 7047274567)) (lf 3260675)) (node (node (lf 954862087049461892) (lf 8855256902879259574312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377215173) (lf 1144050653250650208) (lf 125908377215173) (lf 125908377215173)) (lf 139104127639725) (lf 3309881)) (node (node (lf 1384489) (lf 954857685445673004) (lf 1384489) (lf 1384489)) (node (lf 16309199059) (lf 140748629434406) (lf 16309199059) (lf 16309199059)) (lf 112434676557187077582258228) (lf 3449251)) (node (node (lf 92487031301390908245950482) (lf 131953475846196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663131) (lf 140748628738056) (lf 1663131) (lf 1663131)) (lf 66528306077753) (lf 116553870237760))) (node (node (node (lf 13221798021) (lf 524318) (lf 13221798021) (lf 13221798021)) (node (lf 4362575917) (lf 9371900862525073948744) (lf 4362575917) (lf 4362575917)) (node (lf 16577781927) (lf 1044942872669356088) (lf 16577781927) (lf 16577781927)) (lf 3178765)) (node (node (lf 1269899) (lf 7896161319033439420456) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 129750627352584) (lf 118210990497927) (lf 118210990497927)) (lf 140203907735787) (lf 3293509)) (node (node (lf 15637749927) (lf 819750796135940142) (lf 15637749927) (lf 15637749927)) (node (lf 1098995421161226388) (lf 138001863278660) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664461493) (lf 95660598911006)) (node (node (lf 99517816152213) (lf 1116992771199598646) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587351) (lf 1108015258624950280) (lf 17114587351) (lf 17114587351)) (lf 1007731) (lf 1117002669690388552))) (node (node (node (lf 1188972292462395396) (lf 16643981342) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362592287) (lf 138552693194836) (lf 4362592287) (lf 4362592287)) (node (lf 136904835915977) (lf 8560181070686570725444) (lf 136904835915977) (lf 136904835915977)) (lf 3490077)) (node (node (lf 1466531) (lf 98967589650476) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 16844783630) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946281) (lf 3539291)) (node (node (lf 11068316684945203691532) (lf 11677728814) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1108003719927611542) (lf 138005084799056) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 69826975031351) (lf 1080956280485314600)) (node (node (lf 93694038668630720082395158) (lf 9371909859828724056118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876131) (lf 90165322481678) (lf 1876131) (lf 1876131)) (lf 9445872513900345000124) (lf 16912449603))) (node (node (node (lf 1543675923) (lf 1135043453861691422) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028280) (lf 139654889193596) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906726091) (lf 1153056760375722092) (lf 15906726091) (lf 15906726091)) (lf 3309863)) (node (node (lf 1368103) (lf 1135001672419377196) (lf 1368103) (lf 1368103)) (node (lf 1925323) (lf 90170355810340) (lf 1925323) (lf 1925323)) (lf 7986913395) (lf 3260777)) (node (node (lf 1071961176664260774) (lf 9150666020136072118318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1007709) (lf 140753998143606) (lf 1007709) (lf 1007709)) (lf 140204310323383) (lf 963865983540641827)) (node (node (lf 66524279136309) (lf 16107044928) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517)) (lf 9445881521099197104318) (lf 819747494782369822))))) (node (node (node (node (node (lf 155653) (lf 783720896249823262) (lf 155653) (lf 155653)) (node (lf 66524816023605) (lf 116554675683392) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638241445) (lf 1044925280483213348) (lf 15638241445) (lf 15638241445)) (lf 141304224751857)) (node (node (lf 3556941843) (lf 8855211866882985787432) (lf 3556941843) (lf 3556941843)) (node (lf 680003) (lf 1135023662652194900) (lf 680003) (lf 680003)) (lf 1941613) (lf 3457325)) (node (node (lf 88858040197222780681601030) (lf 8855337969871575646252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14899822790) (lf 91269867438118) (lf 14899822790) (lf 14899822790)) (lf 9224480056519836713138) (lf 3375473)) (node (node (lf 1974447) (lf 954862082686713908) (lf 1974447) (lf 1974447)) (node (lf 1810635) (lf 747680004065902600) (lf 1810635) (lf 1810635)) (lf 9150697582724241866934) (lf 900818886352863267))) (node (node (node (lf 1409359877) (lf 98960341893150) (lf 1409359877) (lf 1409359877)) (node (lf 1564827) (lf 1144052852273938496) (lf 1564827) (lf 1564827)) (node (lf 7986798663) (lf 1153051257985663012) (lf 7986798663) (lf 7986798663)) (lf 3449251)) (node (node (lf 47832447049751) (lf 7896107275837910876200) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026930679425286276) (lf 90170355646472) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1135039063399416036) (lf 3375425)) (node (node (lf 57728185999399) (lf 9371909854331165917228) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852433477) (lf 127553751547960) (lf 7852433477) (lf 7852433477)) (lf 136905641320629) (lf 3416479)) (node (node (lf 8929043885775664726162) (lf 8855392017465150701620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 134148203675656) (lf 8389369941) (lf 8389369941)) (lf 136905775554793) (lf 139648916504640))) (node (node (node (lf 2617319431) (lf 136347495432222) (lf 2617319431) (lf 2617319431)) (node (lf 8389107765) (lf 1080973869248675912) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642281) (lf 134148203872312) (lf 66528037642281) (lf 66528037642281)) (lf 3211535)) (node (node (lf 1279072875734794252) (lf 1080956277062631464) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1646665) (lf 138005084798984) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 3293511)) (node (node (lf 3154468875) (lf 95663954591790) (lf 3154468875) (lf 3154468875)) (node (lf 5839052823) (lf 138001997496390) (lf 5839052823) (lf 5839052823)) (lf 9150688575524852891828) (lf 548894)) (node (node (lf 1098977826827436180) (lf 9150485880549023481910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 827459) (lf 1062939679260966924) (lf 827459) (lf 827459)) (lf 2072701) (lf 14227767363))) (node (node (node (lf 1188989886728839172) (lf 1080980466318344222) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 4228243487) (lf 138552827412566) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803273) (lf 1153055658179723332) (lf 136905372803273) (lf 136905372803273)) (lf 3473695)) (node (node (lf 88255274414894044026257412) (lf 7822239236948668891180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047094345) (lf 137998641856532) (lf 7047094345) (lf 7047094345)) (lf 1657386792662138960) (lf 3490145)) (node (node (lf 1062952877763674276) (lf 7896161322331974303790) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8120885333) (lf 1130538761970434152) (lf 8120885333) (lf 8120885333)) (lf 136905775538391) (lf 94562295316515)) (node (node (lf 135801968418983) (lf 9372026953419035902006) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 140753326931982) (lf 1925283) (lf 1925283)) (lf 14093884496544902398014) (lf 1080980469741125716)))) (node (node (node (node (lf 1106053) (lf 954857684640038942) (lf 1106053) (lf 1106053)) (node (lf 11511308769138242404392) (lf 1144030862041055296) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16443547845) (lf 882795692287361060) (lf 16443547845) (lf 16443547845)) (lf 141304291852528)) (node (node (lf 5704687637) (lf 783718700582027304) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 9372026969911710318676) (lf 1728707) (lf 1728707)) (lf 62129722662957) (lf 3391797)) (node (node (lf 100617059360903) (lf 116559775957036) (lf 100617059360903) (lf 100617059360903)) (node (lf 130856783528134) (lf 137999850012710) (lf 130856783528134) (lf 130856783528134)) (lf 68727597867093) (lf 3277173)) (node (node (lf 1974441) (lf 109963242962996) (lf 1974441) (lf 1974441)) (node (lf 1827019) (lf 90165322481672) (lf 1827019) (lf 1827019)) (lf 66528440393833) (lf 100062001020963))) (node (node (node (lf 2483134469) (lf 100059853537310) (lf 2483134469) (lf 2483134469)) (node (lf 2056371) (lf 131954818023496) (lf 2056371) (lf 2056371)) (node (lf 16577798375) (lf 1153029267886997542) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 12282159239) (lf 9298059825442386935848) (lf 12282159239) (lf 12282159239)) (node (lf 12027664485213765386246) (lf 8254849032) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1135037413930598572) (lf 3506497)) (node (node (lf 57727112224777) (lf 9298276000423524368428) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 138004682096696) (lf 117112149942421) (lf 117112149942421)) (lf 139104933028069) (lf 3359103)) (node (node (lf 64324987412501) (lf 1135006070466150452) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 1044942872669356040) (lf 6510338135) (lf 6510338135)) (lf 1153058410315284712) (lf 13423370312))) (node (node (node (lf 4764852231) (lf 954873077803057182) (lf 4764852231) (lf 4764852231)) (node (lf 12685058221) (lf 9298276015816687157320) (lf 12685058221) (lf 12685058221)) (node (lf 108807751488355205487820840) (lf 140753058463800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277077)) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 5436416071) (lf 137998641561612) (lf 5436416071) (lf 5436416071)) (lf 16040943791) (lf 3211601)) (node (node (lf 11745452171) (lf 109962840309806) (lf 11745452171) (lf 11745452171)) (node (lf 118211661586583) (lf 1130537660177088582) (lf 118211661586583) (lf 118211661586583)) (lf 69827109511255) (lf 783718705078321192)) (node (node (lf 31339772796967) (lf 12214599734) (lf 31339772796967) (lf 31339772796967)) (node (lf 843811) (lf 1062957271447273484) (lf 843811) (lf 843811)) (lf 141304224719085) (lf 786467))) (node (node (node (lf 3020005381) (lf 1080981565829988382) (lf 3020005381) (lf 3020005381)) (node (lf 17114325175) (lf 16912449632) (lf 17114325175) (lf 17114325175)) (node (lf 9150666052579048063144) (lf 140753326932048) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195173)) (node (node (lf 125906229502117) (lf 900814488306450476) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 1130511268676403222) (lf 128106595147973) (lf 128106595147973)) (lf 16175194345) (lf 3195235)) (node (node (lf 61026049777679) (lf 9298113871936450363438) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510256201) (lf 1108015261108060268) (lf 6510256201) (lf 6510256201)) (lf 140204444672183) (lf 1116987273641295907)) (node (node (lf 1107989974220161190) (lf 1080973869248479296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315726437) (lf 738672807629848598) (lf 7315726437) (lf 7315726437)) (lf 141304358953183) (lf 1080981569252753494)))) (node (node (node (node (lf 1597573) (lf 819750793317302302) (lf 1597573) (lf 1597573)) (node (lf 516139) (lf 1144031961552699456) (lf 516139) (lf 516139)) (node (lf 1892455) (lf 1062939679261327396) (lf 1892455) (lf 1892455)) (lf 3195139)) (node (node (lf 12147925125) (lf 7379517376979811090472) (lf 12147925125) (lf 12147925125)) (node (lf 11953940559313576148996) (lf 9298276023513268551766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13429788191944845590572) (lf 3178809)) (node (node (lf 8486285992611741450374) (lf 136350985551916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756680) (lf 1130534359494672422) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 68727329169461) (lf 3277175)) (node (node (lf 7717953587) (lf 116560312827956) (lf 7717953587) (lf 7717953587)) (node (lf 2056403) (lf 91263223513096) (lf 2056403) (lf 2056403)) (lf 66528440295481) (lf 1335360))) (node (node (node (lf 4630814725) (lf 1116992771199516702) (lf 4630814725) (lf 4630814725)) (node (lf 9224227824150015983770) (lf 7896161336625625464904) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911047) (lf 1153051258119880742) (lf 16040911047) (lf 16040911047)) (lf 3260681)) (node (node (lf 1237141) (lf 136350717116456) (lf 1237141) (lf 1237141)) (node (lf 15503794375) (lf 16844980232) (lf 15503794375) (lf 15503794375)) (lf 69826572574823) (lf 3195205)) (node (node (lf 10920940896786378424328) (lf 100067235512366) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1098999269653364932) (lf 17180876856) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641205941) (lf 3506559)) (node (node (lf 64324987297813) (lf 954863182198341686) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054815) (lf 17180524552) (lf 6376054815) (lf 6376054815)) (lf 140754200461544) (lf 963880277192015907))) (node (node (node (lf 11208417415) (lf 14362001438) (lf 11208417415) (lf 11208417415)) (node (lf 1564735) (lf 14227865684) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205353373736) (lf 140753461166136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375389)) (node (node (lf 1351843) (lf 9297942734051098345516) (lf 1351843) (lf 1351843)) (node (lf 4899528713) (lf 138004279394316) (lf 4899528713) (lf 4899528713)) (lf 17114718383) (lf 3342681)) (node (node (lf 24741897609229) (lf 9150485876150976970798) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951430) (lf 138004279394384) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69826975260759) (lf 11275624488)) (node (node (lf 30239992635415) (lf 8855392018564662329398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892581) (lf 1099008059235991564) (lf 1892581) (lf 1892581)) (lf 139104664527069) (lf 16644333688))) (node (node (node (lf 1215988393071165446) (lf 136347495694366) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1441187619047702584) (lf 139654083887216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052578913616040) (lf 9076870070726705397868) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 94564442964012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15570903236) (lf 1130538756467507222) (lf 15570903236) (lf 15570903236)) (lf 17248952557) (lf 3178857)) (node (node (lf 12819226791) (lf 9371909855430677545006) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248285167688) (lf 1130538762373087342) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 140204310421719) (lf 11677319203)) (node (node (lf 9076653868811560468630) (lf 14227767360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 9076861016248450646038) (lf 7852630117) (lf 7852630117)) (lf 9445881521099734106334) (lf 131954482479200)))) (node (node (node (node (lf 1335443) (lf 963865983540641822) (lf 1335443) (lf 1335443)) (node (lf 1548459) (lf 1117024657037197376) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 140748494864420) (lf 7047274535) (lf 7047274535)) (lf 3285391)) (node (node (lf 1237015) (lf 11274813480) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 9298276037806919712880) (lf 117111478853765) (lf 117111478853765)) (lf 139104396091621) (lf 3359035)) (node (node (lf 31338833174565) (lf 8855392013067104190508) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309215443) (lf 140754334040102) (lf 16309215443) (lf 16309215443)) (lf 112434528969722038816768052) (lf 3187075)) (node (node (lf 12282405043) (lf 136351522422836) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956932425629850) (lf 107756703383560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8121131065) (lf 131952334995520))) (node (node (node (lf 107763146588293) (lf 116553870213150) (lf 107763146588293) (lf 107763146588293)) (node (lf 532541) (lf 8855401035659521736776) (lf 532541) (lf 532541)) (node (lf 15503777959) (lf 1098986069003108408) (lf 15503777959) (lf 15503777959)) (lf 3195149)) (node (node (lf 4093812749) (lf 954855486422417448) (lf 4093812749) (lf 4093812749)) (node (lf 15503909063) (lf 138004547862536) (lf 15503909063) (lf 15503909063)) (lf 16175194347) (lf 3342661)) (node (node (lf 15637749925) (lf 9150404811357684154414) (lf 15637749925) (lf 15637749925)) (node (lf 9003002017000365523092) (lf 1130531062973005892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664330421) (lf 95668450738206)) (node (node (lf 134702322458773) (lf 1144014369366474806) (lf 134702322458773) (lf 134702322458773)) (node (lf 2089183) (lf 140753326931976) (lf 2089183) (lf 2089183)) (lf 2072827) (lf 1117002666804314179))) (node (node (node (lf 1188989884648439812) (lf 16912449566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915945) (lf 1153030369411907652) (lf 136904835915945) (lf 136904835915945)) (lf 3522845)) (node (node (lf 1351717) (lf 7822230229749414133804) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 138001997414414) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946257) (lf 3318163)) (node (node (lf 11068532865973856059428) (lf 131953073193006) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1108007568553853078) (lf 138005219033168) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 113039213253971786519593046) (lf 1116985077504344104)) (node (node (lf 93696104730989123407855654) (lf 1116992771199860790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925351) (lf 140748494503950) (lf 1925351) (lf 1925351)) (lf 9445872513899808129212) (lf 17046683683))) (node (node (node (lf 3422724115) (lf 1144050653250650142) (lf 3422724115) (lf 3422724115)) (node (lf 175926223011896) (lf 963886874932985940) (lf 175926223011896) (lf 175926223011896)) (lf 15906726059) (lf 3326247)) (node (node (lf 30239724216359) (lf 1144008871808335916) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663115) (lf 137999715598372) (lf 1663115) (lf 1663115)) (lf 16577896691) (lf 3309929)) (node (node (lf 11745468585) (lf 7379517383576880857140) (lf 11745468585) (lf 11745468585)) (node (lf 1007711) (lf 140754334695542) (lf 1007711) (lf 1007711)) (lf 140204310192311) (lf 1116988373152940067)) (node (node (lf 35737953558569) (lf 16643981376) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 1153012775078117412) (lf 6778560549) (lf 6778560549)) (lf 9408965512754617893054) (lf 92363272028190))))) (node (node (node (node (node (lf 548869) (lf 819749693805658142) (lf 548869) (lf 548869)) (node (lf 66524279119913) (lf 1080980466318344256) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443613413) (lf 1062939679261130788) (lf 16443613413) (lf 16443613413)) (lf 1157564759124410608)) (node (node (lf 5704425491) (lf 9297933724652820332584) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 1144030862041153620) (lf 1614019) (lf 1614019)) (lf 68727060930667) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 9150485875051465343020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15973564614) (lf 137999849816102) (lf 15973564614) (lf 15973564614)) (lf 2007157) (lf 3408241)) (node (node (lf 1417385) (lf 963869282075672628) (lf 1417385) (lf 1417385)) (node (lf 2056413) (lf 891795194289242120) (lf 2056413) (lf 2056413)) (lf 9372063017957162926262) (lf 12080021539))) (node (node (node (lf 2483101701) (lf 12080021534) (lf 2483101701) (lf 2483101701)) (node (lf 2056383) (lf 116561655005256) (lf 2056383) (lf 2056383)) (node (lf 7986798631) (lf 1153052357497307172) (lf 7986798631) (lf 7986798631)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 900812290893873192) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670170696942895236) (lf 91269867290632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007368016167084) (lf 3408193)) (node (node (lf 57727112241161) (lf 1080958476085887020) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704818709) (lf 138004279394360) (lf 5704818709) (lf 5704818709)) (lf 139104664576213) (lf 3473789)) (node (node (lf 1482805) (lf 963869282746941492) (lf 1482805) (lf 1482805)) (node (lf 761941) (lf 17180327944) (lf 761941) (lf 761941)) (lf 141303956300009) (lf 139646432993344))) (node (node (node (lf 4764803079) (lf 138546787123230) (lf 4764803079) (lf 4764803079)) (node (lf 499757) (lf 1117002666804510792) (lf 499757) (lf 499757)) (node (lf 62129453998121) (lf 17180524600) (lf 62129453998121) (lf 62129453998121)) (lf 3244303)) (node (node (lf 1288063580368977934) (lf 1116985074618466344) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4899528773) (lf 138005219033096) (lf 4899528773) (lf 4899528773)) (lf 16175194287) (lf 3342663)) (node (node (lf 11745468587) (lf 1116988373153087534) (lf 11745468587) (lf 11745468587)) (node (lf 7986667543) (lf 1130531063107223622) (lf 7986667543) (lf 7986667543)) (lf 9298262528114529304756) (lf 10939531294)) (node (node (lf 9002857884217955877012) (lf 9298059833138968330294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 827427) (lf 140748494503948) (lf 827427) (lf 827427)) (lf 14020088513050675347516) (lf 14362001443))) (node (node (node (lf 1006739467) (lf 1117009263874179102) (lf 1006739467) (lf 1006739467)) (node (lf 8523341871) (lf 139652339056726) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 140750776565830) (lf 136905372803241) (lf 136905372803241)) (lf 3490079)) (node (node (lf 99517413531813) (lf 7896026213243641315372) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416009) (lf 137998642053140) (lf 5436416009) (lf 5436416009)) (lf 132507192107241) (lf 3514795)) (node (node (lf 1433647) (lf 954858784957300782) (lf 1433647) (lf 1433647)) (node (lf 6510272585) (lf 140754334580840) (lf 6510272585) (lf 6510272585)) (lf 136905775538359) (lf 11543085091)) (node (node (lf 135802505322663) (lf 13422362688) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990819) (lf 738671708118220820) (lf 1990819) (lf 1990819)) (lf 14093884496544365527102) (lf 1117009266760155220)))) (node (node (node (node (lf 1138821) (lf 1116987273641295902) (lf 1138821) (lf 1138821)) (node (lf 11511308769138242388008) (lf 1080981565829988416) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16443547813) (lf 1153029267752779812) (lf 16443547813) (lf 16443547813)) (lf 141304157634800)) (node (node (lf 10182981059645083369476) (lf 7379508369780556333096) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 9372062998708729348180) (lf 1613893) (lf 1613893)) (lf 68727060930605) (lf 3424565)) (node (node (lf 127005875364007) (lf 117659287601196) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192777) (lf 1044926383417786406) (lf 62128917192777) (lf 62128917192777)) (lf 68727597867061) (lf 3309941)) (node (node (lf 131953073684648) (lf 7896107282434980642868) (lf 131953073684648) (lf 131953073684648)) (node (lf 2056415) (lf 1044925280483049480) (lf 2056415) (lf 2056415)) (lf 8121147509) (lf 1080963973643788342))) (node (node (node (lf 4630618117) (lf 12214255646) (lf 4630618117) (lf 4630618117)) (node (lf 1400987) (lf 136352864600136) (lf 1400987) (lf 1400987)) (node (lf 15638257863) (lf 140748629082150) (lf 15638257863) (lf 15638257863)) (lf 3178761)) (node (node (lf 14429642887) (lf 117659019165736) (lf 14429642887) (lf 14429642887)) (node (lf 12027736542807803314182) (lf 16844783624) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1135039063399366828) (lf 3522881)) (node (node (lf 57728185999369) (lf 9372080991117006307372) (lf 57728185999369) (lf 57728185999369)) (node (lf 134705007206597) (lf 134148673929272) (lf 134705007206597) (lf 134705007206597)) (lf 139104933028053) (lf 3383707)) (node (node (lf 31339638464533) (lf 9150666023434607001652) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523620447) (lf 140750642249736) (lf 8523620447) (lf 8523620447)) (lf 140754200477940) (lf 954873077803057187))) (node (node (node (lf 2617434119) (lf 1135017065582231582) (lf 2617434119) (lf 2617434119)) (node (lf 16980091061) (lf 9372062992111659581512) (lf 16980091061) (lf 16980091061)) (node (lf 108807456308923179341512744) (lf 1099008059235991608) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162391)) (node (node (lf 319523) (lf 7822203208151649861676) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 137999849668620) (lf 57729796874311) (lf 57729796874311)) (lf 17114718439) (lf 3244369)) (node (node (lf 15772016811) (lf 7822320302841473335342) (lf 15772016811) (lf 15772016811)) (node (lf 135804653068487) (lf 1130538759688732742) (lf 135804653068487) (lf 135804653068487)) (lf 69827109511223) (lf 810740302842593320)) (node (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (node (lf 942187) (lf 140750642249740) (lf 942187) (lf 942187)) (lf 141304224719069) (lf 1335392))) (node (node (node (lf 1206988890263601156) (lf 1117010363385823262) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 17114325167) (lf 17046683744) (lf 17114325167) (lf 17114325167)) (node (lf 8855486620552901755048) (lf 140753863868496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227941)) (node (node (lf 125906229436549) (lf 11543248940) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490503876) (lf 1130512368188047382) (lf 13490503876) (lf 13490503876)) (lf 17248952559) (lf 3260771)) (node (node (lf 11142112669538808283150) (lf 9371900848231422787630) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120967253) (lf 1108015258960576620) (lf 8120967253) (lf 8120967253)) (lf 136905775440087) (lf 1135001672419213347)) (node (node (lf 1107989974220161174) (lf 1117002666804314176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852597349) (lf 7305658333195195957270) (lf 7852597349) (lf 7852597349)) (lf 141304358953151) (lf 1117010363385823267)))) (node (node (node (node (lf 1138823) (lf 95661806960670) (lf 1138823) (lf 1138823)) (node (lf 11585104751533025017898) (lf 136347495694400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7449944167) (lf 1071946878650286116) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 14295408773) (lf 100066832859176) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 1117024657037197408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091627) (lf 3211577)) (node (node (lf 8486322021408760414342) (lf 138550008840236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (lf 112434676557187077582389332) (lf 3342711)) (node (node (lf 3691405331) (lf 117659824472116) (lf 3691405331) (lf 3691405331)) (node (lf 1728667) (lf 891803990382395400) (lf 1728667) (lf 1728667)) (lf 8121147449) (lf 548928))) (node (node (node (lf 11074183301) (lf 1144014369366392862) (lf 11074183301) (lf 11074183301)) (node (lf 1548349) (lf 8855392028460266979400) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 1153052357631524902) (lf 16040911015) (lf 16040911015)) (lf 3293449)) (node (node (lf 1228948) (lf 138549740404776) (lf 1228948) (lf 1228948)) (node (lf 13490512007) (lf 127553751547912) (lf 13490512007) (lf 13490512007)) (lf 62129856897071) (lf 3227973)) (node (node (lf 11342766245) (lf 7822239238048180518958) (lf 11342766245) (lf 11342766245)) (node (lf 990909030104334484) (lf 17181925432) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641074869) (lf 3539327)) (node (node (lf 93089501971846011145191444) (lf 100062001102902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523603999) (lf 1062977062656868360) (lf 8523603999) (lf 8523603999)) (lf 1024123) (lf 963880277192015939))) (node (node (node (lf 13355901063) (lf 786462) (lf 13355901063) (lf 13355901063)) (node (lf 4362592311) (lf 131955623329876) (lf 4362592311) (lf 4362592311)) (node (lf 136905372803303) (lf 140753863868472) (lf 136905372803303) (lf 136905372803303)) (lf 3391773)) (node (node (lf 1368227) (lf 810742495222071340) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 138004547862540) (lf 57729259986953) (lf 57729259986953)) (lf 9372026984762366017710) (lf 3359067)) (node (node (lf 59926403964941) (lf 116559910174766) (lf 59926403964941) (lf 59926403964941)) (node (lf 999917328870719638) (lf 138004547862608) (lf 999917328870719638) (lf 999917328870719638)) (lf 69826975260727) (lf 954855490918711336)) (node (node (lf 65424633258007) (lf 9298113876334496874550) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 1108015258624950284) (lf 1925349) (lf 1925349)) (lf 9445872513900345131228) (lf 16643981379))) (node (node (node (lf 1215997189164187654) (lf 1117024657037197342) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1441187619047702584) (lf 138555109113976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 9076897092324469669996) (lf 7449976939) (lf 7449976939)) (lf 3211559)) (node (node (lf 8412526037914533249156) (lf 1080958476085624876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 140754333909014) (lf 1663051) (lf 1663051)) (lf 17248952553) (lf 3211625)) (node (node (lf 16040452263) (lf 1116988373153349678) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956256328) (lf 1130538762775740532) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 140204310421687) (lf 11678277678)) (node (node (lf 35737953558581) (lf 14362001472) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693637) (lf 747687701855387684) (lf 7315693637) (lf 7315693637)) (lf 9445881521099734106302) (lf 139648916504672)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080959575597105182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548443) (lf 1144046255204073536) (lf 1548443) (lf 1548443)) (node (lf 7986864231) (lf 8707908128071660404772) (lf 7986864231) (lf 7986864231)) (lf 3293443)) (node (node (lf 30238650327059) (lf 92365419708456) (lf 30238650327059) (lf 30238650327059)) (node (lf 125907571875973) (lf 16844423176) (lf 125907571875973) (lf 125907571875973)) (lf 132507057823917) (lf 3391803)) (node (node (lf 22542605918217) (lf 9298113870836938735660) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 138001863180344) (lf 14430134419) (lf 14430134419)) (lf 112434676557187076642734132) (lf 3219847)) (node (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 6510321749) (lf 108856349229064) (lf 6510321749) (lf 6510321749)) (lf 8121032761) (lf 136347495432227))) (node (node (node (lf 1105927) (lf 117653516058654) (lf 1105927) (lf 1105927)) (node (lf 8389140541) (lf 9150548940839411433544) (lf 8389140541) (lf 8389140541)) (node (lf 9076870068535266164902) (lf 140750642249784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244301)) (node (node (lf 156134677839884) (lf 8855392010868080934952) (lf 156134677839884) (lf 156134677839884)) (node (lf 14430036103) (lf 130850138996744) (lf 14430036103) (lf 14430036103)) (lf 140203907735783) (lf 3162439)) (node (node (lf 127554691580068) (lf 11677466670) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098999269653250196) (lf 1130533261996294212) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 134705544077493) (lf 10939269150)) (node (node (lf 846776247694688404) (lf 109963377180726) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457348688) (lf 140753461166088) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089211) (lf 1144024264971190339))) (node (node (node (lf 9740205152082650513412) (lf 17046683678) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228309039) (lf 14362083414) (lf 4228309039) (lf 4228309039)) (node (lf 136905372803301) (lf 140750642348100) (lf 136905372803301) (lf 136905372803301)) (lf 3359007)) (node (node (lf 29140078370853) (lf 7896017206044386557996) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028805) (lf 138004279394318) (lf 7047028805) (lf 7047028805)) (lf 62129856913489) (lf 3375457)) (node (node (lf 11068532865973856059404) (lf 136351119769646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798001593970114710) (lf 1130533264412213352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113039213253971786519593014) (lf 1134999476013858856)) (node (node (lf 93696104730989123407855638) (lf 1135007169977778230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990887) (lf 17180327950) (lf 1990887) (lf 1990887)) (lf 9335178535360133824700) (lf 17046986878))) (node (node (node (lf 3422740499) (lf 1144052852273938462) (lf 3422740499) (lf 3422740499)) (node (lf 565315) (lf 8855401042256591503444) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3375401)) (node (node (lf 56628003282983) (lf 109962706092076) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040681671) (lf 90170356006948) (lf 16040681671) (lf 16040681671)) (lf 16443662515) (lf 3342697)) (node (node (lf 1433773) (lf 819754094670823476) (lf 1433773) (lf 1433773)) (node (lf 12765696389844770111562) (lf 129749619933192) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 9372063017957968363734) (lf 1135002771930857507)) (node (node (lf 66524816023607) (lf 16912449600) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 882795691481956388) (lf 15906709733) (lf 15906709733)) (lf 141304359002361) (lf 11274616862))))))
set_option maxRecDepth 524288 in
private def p20889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad433d80790f22073c0e88bed18360d4c6b24791819e04242a2c4271aa2306a03ccd5f008a018c318871f0d6a18dc36e867b1ade1a6c03c8bed0a8a074460d83531ac1151602280cf02121e4410589c5084e069c1768c1b0a8a303203cc04500c618c438f86b50c6e1b7433d8d6f0c5e1c74327869b0c721a8c36a81cf00f1357e02280630c621c7c35a86370dba19ec6b7869b019e10bc0e58d690212082c5f683cb084e069c60d8d671ad615146af4d6f808a162c2cb859d183a306c60c84fd080213ac0e581cf1ac235b61a98bec89d7033c21781090846305c27585eb08d60acc2bf409b8136300a32fc6570cc1026e04d865e9ac310bc14482c30b0a0bb427e8c0d1ac6306204dc42f1ac235a45f6809b181a0bb46b5409b8052026c0328cf199e21ad26b5c28901620b0a6b4c1cb0086018c31886390c6e18bc38f86a30dba1c7435a86d50d36193c03cc20b034e01e26b3c42f051215cc6b2c5a5058630641768c0d1ac700a469c4079808601e4606809b84fe00a414a4079813a10bc14482ed05860d0405b8375014e00e419080790135151601482971a720c8460c84010a8935862c5859d183a30642008d5c9abf0bb46064d539aa6304a6aec431027613dc2364d5b819e10a4084465f8862035c32f4cf5819e073c67a80629ab30a04067842902120ac40e583410b09355e6088d05808e306c68284249aab1b146a381069aa730446a98bf9008e018c31c86a30d8e33fa6a9cc11008e018c31c86a30d8e109460d843101ae0ab45f681e90cbd1096140842506860ac26a8c5a718390ab614083450559353e0bb8cc49a9b00e405b4d4b834e082a6a4c12f180534ae695867c9a8f1b7433d4d4587c6135a6a1c3ed08a135062288d3f8be234f633786f49a77009405a8be69a7309fc1fc8325052d34de2f58c1c9a6b0a04156435d8b02132c1f4435b86b60e2c1ae4d3386320d62698c4fd081a0fa2697c327052d32361438c8c800b010c053800500c134b601480609a3f076468f4d2b8d461bfc2264bc3804e008c5e14349884a0d241584d299a2a011c693c6fd00c207ce36e863683e307c411081f2806303340184d1f819e347a692c0cf03a204940848cef08a5348e38986469a43033c091810719e733cc0304d1f883a013c0844651819e01ec0e78109014e19e40e4c7030ca107160e4821b038934762dc83af04d2179468dcc83019134661dc82b306a932ae02c8caa9a2f0ef426185f4996709bc6594549870e0e0413685f88a8715b419744af8a920f642a144ab895e0f5c25546858e161a1268ac41b08a1344e20880f8865b0cb41ce4d1184d607aa687c3d507ae135a686c6a30dfd161e2df85bd0c11140e64f82350a0606922a2c4fd0a89160e2c183df0b0d1c6e21d81188d431cdc10b86b10d411a4e38d86929a170c6c2824d098bd6135a683c5f11a0b33a40314d03808e33b2680c1d1021133fe21485f185020aba0bcc1790be2135a67ec039067133ee338870d8e061c3267cc19d046933de06b843707d133d60848cf3991618ba678c71f0c6133be64586f48d9719bc3654ced85020abc675c05f19d31afc38e862e8a030fa42e085010739339e215846c99cb085c352872f0d390396066867301c91c6612c82748c4b189438c45c7847e171a671c27f052919be38e86be81c3033407045c78b6e171a31fc27f07e20b6c14a43f38c7e19ba018c1af07e600c40714ce187e20b7c2284695841619d438e869499bf14f42ed4cdd8b7e0eec2be85f88da709643694cdb8a72149c1f44cd9877e335e13c8cd58dca1b9c3564cd38b7a0eac29785de99a30ca40604ccf85f6170c1de84c90bf6088c24145dd8b7a176c2ee84fd080e0fa230bc0390545185600586170c2933362df85630bf20e2c2824ccb877e179c664c72d0dbd331e13785fc865f09b42fb432b86560cbc1ce4cc581ae10c409d8114998715841e18450998310042364cbf8a6e16c265ec19d03d91b4e11f82788d2f19b434b461d8c3a1b4c1ba45fd8b7e17f234cc7030d3132ee14382a89973100c150470f88120a82325c71f0c951886310870e996f104401d82a48cdb1c7c336465f8276045a034c0bb00d1025e04b865e8c5b197c31686df077d32d621d8116812f1cbc36f40938126025c00f4ca999520efa659c5bf077a13542fd4cb181ae10f408c463f8e2618fa326c7030c991c063898700995f16f42ee4cad8e3e1ad2655c43d022d1a0e392868299531c8c37046738d761b7433946d188d20bd2347c6b50e3e1b4232cc68f0e3619622fbc5bf0bed329e35a871f0ded11d628782450b9111ce23983d508e9329613d87288e1310cc2c046278c4e1c2264bc247192d328e3968720994307d4114817a993f036406d8234991f16dc6474c9d8d4e195e39286569937324413a468d8e4a1a32146c28b051a0e7264cc0830a0e0ce264bc3a9091e172a0a3c19d028e093411a4c9587520302649c5b7040a143c13a85c719231c8c3534c8f87521722646c40d054d322e38e86748dd71cdc357c2750c5718ac35746138c261bac1e946878e5e1a1a644c31906711c8e3928722990f1a94642c72f0cbd320e39a86678dce199a396c72f0e59196e13c86298e5a1cbc352427d8d5a030c13dc6290cb5084613e821104f532061d1823d018131fe1d8825b019131f6241822f0739) (ReplayFast.packedGroup 6 0x114c5fc81cb0786305426c80d7087a04642af8cc7183a1734305469d993a09ca198c2811ab10aa615480b5066115160148d2719c10cc65c6854517f20114001841d0d2a300c2cf8be70c8618dc36e867b00ca306c21c83308a8b2e342a2869b80822f6a2a2c2a9171a1514001869b1836106434a82a900ae10f4601859f0c721a8c37f871708a2350c22983c3182a136434e855f81ae05dc23c811909ae072c2f0855e8d3b000c60d84190dfe11441f78c1908a613646a18c1507861c5c60e85cd0c16035c2f083bd0abe331c683469b80061a54154843d171a300c2cf86b5182e2f6c20b804106621512154cb8d1806000c5f680430ca2306c1548bf9083a33d2328c3470ca10aa65c682a900010cc631b86dd0d3618e435186ff000611446a183eb07de305460c84fd183a168c2e685850d3a1502154c6390d461bfc00184410d2a0164144843d05860bd4601859f16022bfc05b80390d7e0f0420b8455182e13640bb830105fe0cb469b84d707ae0aa2196c33106591afe01c800308a20fac1f78c1906660aa234acb8d1822011c35f8bed0d2a151235fcc11068a1afa328c59503a61944329c4190ca50a5e13f82969787033c0844791819e10746a946bf8006106c1408b8d008e0ac435f871d0c5e000235ac1770d691c6e067806302da3552376c5eb0afd1ad602a80d703d21c6a34ec1cb1a951a5631c86a30d8e000c33ac41b0be1194e37f87171985194635186390ca60012323c3ef0b323452321c02500c1151669d806089f7106c69f44719a1a18e21a6c4d5198d0c2e6788060854f0a2402b83530585000e1a68bf918060c2c1448003058a304c5c6804502461514006805717da073c27d8c1b084e0d1c17084710ca2303460c8be708060ccc15344fb9826354427d4545971a0d345fc8c0318260c2c217828900060b1416183411a0a151460c847118360d4c1708c0d080602dc2c8c039054915166098d5f09f72e34609830b00060b846068647013511c60918045084e1644376434d8616304c02c8d4f0699107e1d78cca869b304c18584710b162e343218675069a072c09d8caa869b306c60b841f183213ec609800305c23034201830b00b210bc162828905860d042b087170d46194c2a28319069a0a9c5f6803900861e422a2c30b182610bc00182c50512016416182e1181a100c1dc85448ceb304c6a884708c87304c6af847188e22e322a2c309070a0a9467e8cb888e30c2c609800305c2303409d84708617304400182d517190c1e183838d061513ae09181d10d2a0192157c077007f1c74321401b8e5e1a7410b40039826000c5e1805917f22e3402b8bed007e003400d8c0309d615140e78123019e042433a871d0c5e0abc03044eb97f2300c0918bed039e35ac21384231836305c276809b181a00a403086310c6e1c7c36e86b50cf634e460c8c1d080213f4275409b885e026a6b5c12319e92f0e5e1800286eb0ca41ba44e787fe11e427384a89ad318e435186c71a692f0e5c68c11007e2f0c02a8bf9016a300c0918be7004a01e25e1cc1117da2e3401f83451a6a1afc38e862f178601726b2c1cf1ab5000e0018b8c9957035c65546ed80ca13ec2b086ed0cf90cfe2b981f086770cec1c1833e9a8f014c6a34d618ae60d6a6aec393071a0d526acc3450561193e38e864e878f0f1c1e08d53839e04226a3c4250d82019606780649a0b07440e78d6d183533ae23b84928f232f9c362c07b014d076614081d90692356c360cd470d890abe0148c0d08060bb4152409b8806354a03ccceb19fd018e21085f08007304c03c809b00c6300c0918bf9086235a40018c108137018c6ae86c080c70f1c1e08d591836018c1578c1501363414608879108620fac09d846f05da307460685a907f23062682cd051ab3354404d4d578ac60fa2157c09b07ea359204dc3c707820abc60d809b00c72fe402280630c6e1b7433d8d569a0f072c08c42af87820abc1e3809b17f2011403186310c6e1c7c36e86b50cf604240e58d6118060d4c67a8bec81370abc217809b07d604ec279846c83cf07940f38234855f304402383c11a0d026e1e383c1182a0fdc606809b08e20abc60d8d59008a04ec5fc4d5980c618dc36e867b02762fe46abc10903a2300a157c42f050e0bb4161847106a62fb4021813b17f233d4601409b9822026c2168d568137011c60a83f51832000431c86a30d8e109460d84fd078a0f0431c86370d461b74363867b056235641a0834501362fe203ccc13055e01e26b3c2ed08dd1bb635187168d771c7c37683d2822f035c08b46218c421aea157c2af1ace35a608d8bdb008235ac60682ed080635a26b5c02900ba18c438f86b51a7235926b4c42f0c8e11ba6b3c2af085e046c2388c0d005235745fc80450c8e11b42008d67183111c621782ed080611c26aecbdb008235742018401181a30640148d679a7233c402e4d5d9aba3072360cbf90246300a001c0470502046c0918bf901ae000a157c2af1805191e27b8c1c855f304402382810236048c5fc80d70862000e08a8d4f02ce305c5ed8421055e1afc360871d0e2618bc3238077000601726b2cc191abf16a460e4d01819e0114032c4271a010006031800100c9354e176846a8f2313c460e409b8b0a07a45f640799826354c04d8bf918060114217828900c618c431b871f0dba)) (q (ReplayFast.packedGroup 6 0x19d2157c0230082017a0f3ccdd03e61bf465882af18e2079c63a8c510b3e114c26f8c6a99bb32c40f38001177533162f88c6899632eec15782eb18e130460b68c10865b0cb465d414780721d7209cc139028d32862018cc687f706c41fd446b880216a423542af83ce31d46628bd7055e04ec619842319b90abe0f38bd7177631ac15782e719da100c63a8cb118d210bc650846e87f70fec0714ced98d62eec63082dd11410abe1578c23058a2eec5eb8023198a079c63a805f0c6232b41fc8cf518c10fe61fe8ce2855f2eec5eb802303ce325c1578415085e31a46628ced17750abe67e8c61192e0abc2028bbb17ae008c66281e700be18c40c58cad08da338c1fc8c7b0b5231da67ecc97055e10145eb81e718ea2eec67e8cff19eb0bb46348421884233d267fc18b08dd33f664b8bd703ce2eec20a842f18d233d60118d0299bf02640e142af880a2eec5eb802301ea003466f8c33192e0aba677c19d03dd337e63a842317ae33140f38cdd99ba18bc645810702da2f8a66ecbbb19a3008c02d46978d2e082a662cbbb00822f8a4e2c9c50c5d32de2018c6083cf079c64b8bd7196e31c4010800d055e32d66198cb517750abe5dd8cc517c6059c020806700ba0abc3174cb7996e2eea0f3cc7517ae079c64bcbbb05ce31aa0f3cbbb0046325c6348be300820174318862f0c7a00fc65c8bbb00ce01046688c23023e30cc02c81e7198933465dd80230236101407a8ccb82a601ba663c2ed0549330e21e8114992f2eec64b8be2997331c465bc12f18a132d60918c50992f008c64b4cb18842011c0118c8f0be1325e0208c96994313dc63d4c97809a323e674805c8c77184431d806e991b013c0e78bc298fb067413581ee983b0f5407a4c1b81323222040c0ab0101306620280f4982f0c9c14b41478862101408b811501ee051c07a4c15882203da361c41101e9187630e86c2982713bc63d4c11883a049c083433180a20cc2606c19d037d300e21d811497f3068c36a4bed829e0fa25f3c38b07260c222b0c3470ac12f6e1c8839b06092e361998cba8527106c1f88d40806700cc19382929603195c6404375809e0dd22a2c3f10a892bfe51f84528143028430a4a3f8dea271633786b491570fb4270844e8f230fbc2cd8450805f00bc31f46198c3201da360c1cf0d811866691861888ab1b2435b445388aa0f04229475d866632323a8ca3f014a2712378c5950de11cbe1358ca08e4b0fc422746ff886a0b0a360c6b50d821bfa38fc40905491c761c5839306091c6e17e801e8e2b08640f6471382ee10dc08a470387021c0a387c64d00151c2e21e82c28e070e1418246f3874633422c8c2870b210d76219835c8de3107469246ef808a3482373c2d71a510a5613f82948553107415446e588421c6a275c04509d51b762e18c7c8c8f0b4c32343c7809e0f1a36dc2871a61076602981d886930a041a446d980a635920bcc4ef02f11b5e2de8cde81c70334071429184fe0a42149c27f05250a6613f8298820b033c08242b185020ac2083c0cf020d178e2dc85e28bd316e42f445e58b721792358c5b7192d11d62db84748b9316dc2e445cb8b6e172a2f3c5b90bcd19a635886688cbb1ac432e46a38dce1b92031c6a300c5190635186408c731a8c31c461f8dba187a340c70b0d01186e392861a842f1c9410b46238e5e188a348c72f0d21066e381819a8d9f1c0c38a46c98e261b3a17cc71f05f118f638f863c8c231c7430843d38de60f4a34fc6f107a51a2637783d286ff1b6c1bf46238dae0dfa30dc6d906fd0be636482f8842f1a7c10b419b8d12066a005c61b0015186630c800a8c231844005461f8c3e002a031c6230015013602680628dff014c6ad46ed81aa344a36ac5c11a151afe2df8d168d6b014c67f4031825600c230bc2870c2d1a6e143870e810302e404045058b8214120a8c0d902a117d62df85f48bf316fc2fc45fb8b7e17ea08ac0d70229044e06b811281f3035407c40f781aa03da079c0d501e503d606a80f48223035c08842a3850e0a8a241c5c30905176e2de85da8bb316f42ec45d78b7a175a161c2890585069606d81a481e3035407845df8b7a177a34ac24b191d0a9614382a485430a1c150411980aa04621a6c3bd06990a9e21c82a68d1f09b466e467d80b232c2329c287196d07a618c8354827f0b7c09f4109883a033c0f481088ca30e1418443779a721a3c1bb45d389b6112a2a2c41903d2347a0a3c26b028d1206351867c86eb04943c84295805e0a521a8c4330dd90d3e677844e86970eec663413f80663384653813e855304942ca806503d333bc228411981ae07a465a400380062e346a4811883cf059c03b4119971a000c1758118827f09fc1f88d2e82332e3434d8351016a300c34a80030b3e0aa45c6844117da194460d8119057601645fc813f1a0a22ac2b9889482330aa40018c030b3e1a545c68bed0ca2306c1ba843906960d3c1a8828916022bfc32985450782105c20e8455182e2fe426c8177023215cc2be84d7090211fc0f3839d183a174c30345458006151435f8c0c8ca72e3431bc6fd0abf1b7431b800086eb300c001844101ae2fe409f8d050eba15cc3a8435198061a545c680030b3e0aa41a08be70c8618e431b86a30dba1b5437f87170cf60dd460c80b706a60d4402b8c1b0832019432984511a86) (q (ReplayFast.packedGroup 6 0x3242a5809d06b1345613485e48b23092c1d486570e4603042c886949a27093c04c853d038534460858d10878f0ecc1e34d0d876e321439680c903a61792685cc611a0f183c659470f80ce00ac38746ff8a6e1bfa663c5310bb111c611f847099530ea40614bf5899e15a42fa4b8d8ad616ba592c4c907d118b631680ca842715a46ab41e380520fc420d80610dce18c43178cad0cde0a5c1b28cc683c3078c10981e08ba700e45c6458d87da174a1a7c4190b1a1142083c34f020d2c3e0e78108960b14bc2ed4af987fa00d457c46e580a61b9257dc03507fa038257ccce30ce6038255bcca90b952aae01d8bf4954f2bec55b8aa7024a2aaa552caf9154a2a9c08e8aaa95f72c3c5924af995f604a40918af895f72c1408f8afa964b2c940938b04961f04bc0918b0e97eb058c5fa43438b2e0d0a05cc0b90176035c02c801e9a0b0edc065445588aa338a681c3ed024e113a67fc3a90496172a661cc8704ed1a1602c8cc288431a1435542d185a21082387c70f011d33f61a280bc99ef0f6c00f4cf585120c0a676c5ff0bb533a6290850489ff0edc27f4cdd854e02da1f9c0b1016d01be1f9806e98e300dc638405b8c62016a663c0470561331620d8ce09973048c0304cb787ba12b2072c0e519c51b5e1718ce286170c2c671461d84b609da212c3ab049e1b5a1a1c3430c3a109265ac099016d32c6204840706692db61d08b6c9947095c0ed82770d271a4c3544c978b8611fe23f839c8c370ebc2dc83a30c3531c60de8c70991f127424b83e8990714a429d83e88783098c1e04c7b87260e341ac430d8e5a304c258830c98ef0c641dc82b31a320d5c2a5809d1a3931d61d783b11091057e11d815e8a8f0f8c2a34c71881e03e2635c56b077617e2634c6030ad61afa630c56b069913162628c60982f15f460b4c6184de17ea628c6290bc910ee21d811298670a9c38581ec984712e46094c17816207ba609c269076e179a5fac40b01e91646041859097df0f7c6a24be9881603ca5f1c56d0bf10f061d783c082bf05040af44c7898e0c22034c2fd00d12f5e0868d10893f187c34f4499893e12641f4454d876615325e2c5070d292eee12e85e4848b091428a85c8972f080c13a4b87833a039c0df4b858972179a5b8cc9b0b912dbe2a5809d03e12db613a875d9922172a37fc0990671198e34986628d2f044c33e84cf060d19b621b81128a9b15342f2463d81ce070231ac31906ad17c615e83e88b23141c0e1455b81fa077227fc2690bca320c0654471874a14342e443cd994617221e3c55b0bc90f062a785e48603103c079420f806e03c20f3c09d0a9607ba0e6cb7f178a04a45e441af880a03ca0b5c0f301e20f540068114809f05ac027805300a22e12027c16b172e013c5c3416b808601140238bee817b011416a842900c233a415840a18806359a04dc3fb03621a5a020c029061634e2018c09b006100ce20e859f19c100c66288c9717762f8c020803318c200a402f862f191618c465680a1186600c45fa83c719c500c605a80308137028465a403397ae00c401c80a118662f8c5dd803318e2049c20e809b0eba31dc1f782eb0b320abc2388450813702846198bbb006631c420e8be3024e0b14157862f191601045e18c51014230cc01881cf016a2fd2019cbe31776008c0508c33008200cc634842905aa026c6478300813700c420185908067100c0188039198d00c60508c3317762f8c02081e717d20094628812300b618c43178635195a00fc34c803107821054214841d18d231c40198c6108060bb45eb806709da01dc04d846f0206162c09e820b035e308a019c02505c2305a018cbe3177601040508c3317d20094628812300b618c4656803118c231ac16e803280632fa40508c33177600945f18c510246010402d862f006231c405e8c230c6219b40f384ed07f631dc215866f079902f620181e709da10ac5dd80250082016c317866f027a0c042374031814230cc6288bbb17c601045f480250246016c31a86990c6219b40188c230be2318401d8411017a167c10781a709fe03e205ecbe317d231440508c331776048c020802500b618bc6458bc3039a041c0b5816916de2f5c05e801b08d517c66358c5117762fa401280a11866048c5f1804100b618c4656802f17ad13fe5dd8be9004a02846198c5102462f8c020805b0c6218f40a98bd700ce01ba235c6a504f10f36180846b18f50c065dd804106010cb634c820a86030bb41628cc481ef00dc20781bd01ed0ab6208803b197502860f38be317760ab405084ed197102860f38177086e046c08a805500b22eec65c8c6905022fd408d8bbb008213fc5eb802300ce0174318862f0cde00fc2f88d3500ea0f3405042ad83ce10dc5f1830118e2353c09d84ed00b201546348bf509fe0cb4317866f18d22eec5f18041055913fe5dd82c5059632dc237430197c62eec180832d05d231aa196cbbb055e2f5a180c1e702ee10dc5dd8be3008218bc3378301184604dc658430183ce304c0f3817717762f8c0208437004e18c43368c5107f631dc0188be918ea31a433e80590512110418084d704da337437f82f5081a33dc27f80b503dd0c061eb81e705fe0c042208b7116da337437f82f500720cb266ecc6b0c6232b4159863f028e318263ac62f0cde31d45dd4cb1822a01646348c7585ae) (ReplayFast.packedGroup 6 0x26b24d1c50f1345381e7038899112607dc44f42078406081c50b4e598946395e29685d89cab064c0efc26103bd394e29b8cde9ca3357c0644927918a037c49349a38a1a268a727c6a51be539361dc8d169c9708fc2e54d8b8aca0c741aa450188721402688c1410482085a085c26b021609a41db8d111b1607b20d5c683042e06ac0ae4d5194da354453446938326095c6fe869303b9392612885210bb5391e0fb8cc2990f321c6fe4e0d84a208d264ace0d1929391620584a48cb3090c32c8e0a9c8709b41de8e39099217f2720c49b094634fa71fc56b1a6538f62b685fc9c7714445424e39877a0fa469f84cf0bf938de2be8d329c4f07dc6fe4e25847a37f44c4c54f0a3d25fe71289891c4e25fa712ce371c4e389271bca1703f626da328c3810ca137de12e8df69947064c0fb8ca29c5708e47154e2f9c5e266271ac23d04f138ce15982f29c37325434a80831c3538c632b8e0a994b382c65282449c33195c70c4e2f9c1629526e1c54b1b8538b62b985b2960b0eac5824659811a1962715c25d1c53081413b4e2783ee07fc4d54e25840a2772711c1570035388629785ae9c3f10bc1f44e1d8a5e175a0adc1a902b5386e2838c8897db09b45f64e198d4e040a0d9c24b0365385e09e85b480c7021404480629c2b15cc058833f0d0a0d6a709c4dd0b95384605883b91a65383e201833a9c1b06d434a4e0b84860e9c04680c09a6b098469a4e09885a162260ac12d1899198e01d8c148367195c3918c9503661a520efc0a5076a077c33180c89bd708fc6f582729c0f381c4bf8203136d381e0fc81fd1311196632c81b88a6714cc1f4451f9bd21a9228dc51f0786146a702c23b02b935062658d40806f070c01b81c09c070edc13480c89c03093c29e83ab0bbd34361348d0c9a0b09a46824dff824a2e6a6fec25704e537ee2028401038937e61598111877204421f1c3e307ba16126fbc6eb0bcd134e0a6806884c7133426983e883af098c1db8d1503ae0322676c24f0a6233b26fac6291be708ec13c45f186120c1c17d85f083cf0edc1348c850e5a079a5f1c26d17c537c62a5835e9bd31cb468a449f9bd2172a081c25d04f104060818101093d37be2b681ee9bdb11942da4deb99221a526f4c3790bcd372e6e5815a9bcf09ec39a4c17833a305a5ccc407080213e25c4cb95171204ac5cc4dd1885637426f1c4c91bc51be638086f89b9703746e54bd7815a2f5a6f2c3bd0bf617e42648d3e9bc7133c6414de1849a14ec25185d89bbf10c42364d8b8a9602746c54ddd849632526edc2b5060d149618e85650a4a35526ecc4991baf352c1f44dd589aa05ea68dc269076e346c6094dd3833a07aa2f6c5850bda18d26e8c42d0bf9373e04e8dc09b9b0acc1dc83029b6b36d45cd4dcb810606fa592c3bd17ea2c942fd4dc9876a09a41e380a51a35371e133854c9b8b052c6a54dc38a0e16c26e0c083016d36fe6158b9b02522ff22f4c54b0bd119b6336843b0bed36f621584d69b770c9461f4db987662e126d8c3b904da15f46d84db78cda36da088c71d06ad015621d867d022201541ad4db78cfa0c1a6dacb9302422ee26d9c23f0b9136c626185fc9b5f12843028cc69b5b1a9c6d5c657018136a61dc870a9b4f14dc6b14da58a6e368e04c81c48ae309342b881be9b43139c2da4d9f8bfe32ca6cec46505e5366e2ff856d0a92176a23ec47d02a1366615a82ee829f053c6a54d9785f61324241437d85660bba0eac1d506fa032a146c28d0bb916862ef85070b4136562618d7e9b2718045374d91816602da6c7c4690b69363615983069b17346c68a41e79a2a079c0644d8784ba361a6c4c24d01da14d40e041d5990a1a1c0ea801a9b0f1c8439586af9a1a1aba6c2c23f1ac9360e23285b097db15b45f64d71847e35c26b3cd67192936060768535038935fe1de85fa9afb180c2a14d7b814a0ed46bcc2731aef321c0644d3b9a76341a6bac0eb1ae702540e24d6b9ae635ac4634d73841207f44ee4d7184f216443534d6f8b2219826b6c055022935ae0ff88989acf327413c4d65990e09e26b1c1c50d860cea6afc09d016d356e2348c189ab3118429a85b09aaf06742c84bed877a17e2117c229043a08bc5f64d55834214126a9c1c103861fd601b80f48fe71fcc3fa83e89aa3123c4884d4f8b9634de69b872a869715ac1a54d4b85f6120a6a4c5350b5907560b781d5018d34fe2bd8d3e97db327c5f682349a8b096c12b883288270a6c29f841299eb0f641ea8584838f15c40e3428b851633d26a0c4d107d134fe2bb83e89a7715b41a64d3984ae326a69bc62b04f134d605283b5019134c604c833a9a5f1b0c17a4d29856e0c1a087c3e90982043c0f64571845205920ddc1bb02c913062b3857107d112f625e84c107d1349e1dc83089a4b0acc1ad441f8b72107a0f1c2c903c5340e20e8d0296db08fc5b64cb9808a32e2149c2c905252e161338b848b1b105c2c6434f87de0d3a60bc26d182d00ce09280328c7b093431e4c11808a30421fcc02d07f1066e069819a85f30a0c17c4d15876e34521e3c263078d331e1278cc69953092c6544bf5877a2fd2690c03507f109161d28244814310bc050434985c2358a028c0510691324e11f8c928ba710342e940b9851202e2361c03b0d851c2e02c870a8ddb00ec3764d1784d2321439683b71a2a)))) (q (q (ReplayFast.packedGroup 6 0x26a66048bff064a295a493c92713512fee06f892706da24725cfc21904360a9c38581ea973b117c5394b8f87620efc6648d14956f0b645164835906a2eba483c907172604745d349079b7e2ebc38582c717651c6e38d8c78906b303c0948c3e8f63000c63781b1188d1d766298c25023a30d2339c57319550dde1928376853319cc14c471b864a318a38accfb0a35197e6ee865f01911a860ce8cde8d2f08fc247875d1be517be30286588ba708e4102854c8b0f16e40a086a1170913f612180c0899b2e7c18341e3808e078a1cdc23d0b0d0b061288e58829f13340a742a387422ada145c23d0bdd06f612380c2810313bc04040f581623582077c0991b4d02060c58185031a13dc27a828b0c0a0a7c3288be70dfe0c1c34280f5010238cc38a81bd0a4a03ba0dec3070e360354090875481df0ee4183828900262e3c07785f081eb19445f386ff060e03d470e819d0d0a06f405a82a303e2374c15b854b0432095427e8d710b221cc42f28a00837b02dc04e81bd033a0e8c2d88cbd0a0e14d410c82550ba613f472e8d731ade0322151c095016a07c46e9843904320b0c61d82f4837b168c1538d2f038903d63288be70dfe0c1c342839b001a0b0415b8057054602dc09081bd01ea16c41ec8588873719445f386ff060e0e6c34b82f51bb632ec1ec85350b1216c234bc2a3058630740904587848e20d227ec4fd14820d8451c44fd86ce0db454040eb81d62e3a1cdc011012a3642145c29f09ea13dc0c68185031618241cd83b90516380418386511a4e0af41598bfb05f61a5c641439b873618240ce8e01049e0c1c328868517f614ec29485d309fa06fc05a81f1087215fa27ec19d037a03d405b800d013a13f4619439b8c12161c700824f060e1944138828917f614ec29487b10772349c2f8839b193d1ec633e85d30546048407a81bd002200346c845d385120ad469782f5173a174a2f7c69d0185174e2e981be89fb095450184fd18fe1ec464285ef0d4a37cc48340818122020270ec3af07620eb4439494b871e0c12499c933129637244a14dd98e160c1a38dc2891a4e0afc38d4dd7871e0e641844db187720d5a61dc2ad1875025e04b83be942710f41f44a0b94160d845094d73907e0d8441e4c4184b637ca5cec0db173930ee65d85d307b216c40e0819d0b112e7e69382c2973b08a40d08dd691772e741648b9e914730ec1658c4085470a8c451836111490a8e1b68367117500ee01d82a299ef0fa40a58dd899eb0e4c1c283389987091c0604cb7847a33625fdc24f0bbd2fde11e8b0184f22c043534a95875e2eea437c22104320702433c3af04ba3362181c38f07320c0a41ac24b11f50e7e0d08834863f0e7c4fa4103847e040a040c31f0101218612c8df28ff708ec081475186e623fa38ac6530542185c20681c48803100420281c08b0b097472e403b807639aa27ec4fd06d20dbc43044fd90ce0d84437429f831a0a7a209c23d0c390a7e14f86010c0613d427b84c3077a06140c5841306120e141c983070d0a0bec1d1828b013213f419b83390a0e14fc29582a5002617c41f484390bfa09545fd83b117ee03242c287151cba27ac1b98a108e2b29041b98a948b0b0d9c1b4875088270ef4184838507260bec18386851bb60adc15987fb08260e8c1de828b01320bd419c852b07d2036c05b8121037e161438a85070db61d343af8e690ea502060cf808098530f5465b4bfb9c3a397472d4585877a161405985fd003a088c6eb4bf7990a1a9451a8b8993fa0da44fb4a35847a21c612d8278906b14ac36a480384421b523fdc6c3066e06f419a47e7849a070a14fc18d053d1ec61b987b0853f130c0c2829f060e2e2430184fd0ab6330c11e82790a661a943538c850cae31fc3ddc09d016e020c64047b186da296234bc69706e60dbc3d846978f760db43f345ef86d20dbc51a44fd84da399c02b8dd2853f0634261830705660ef43008603053e17f4110821904aa13dc17a82ad140608f413c86a50d4e3214391887118fe02743fd80b684fb09f413c429f89860c1c6ed83bd06120bf417d86030bde13dc0c282b70d2e0acc1de828b05ea0ab414f858519ea13f46b98cba853f374c14f80a919ee32ea14fc013053e34fa34bc3bd0d2e300c13685fc8ff7174c0e04201840220d440181ff0ff52e3e04a803c97132e246554097812e03225c4cdb10e1504865c78bfb17ee04840968b8897f72e3c097812517112fde5c5812717ed2e3e5c78bfb023a04a45c44bfb9852047c5d04b8f980a2fec0918b8e9cd7093401c81c69cd3096472e4e6789860ef46d8826d058615ec2fe4e3b847a030a501ce3b14220dbc5014e6587422172731c3a11b6539861d089fe9cbf3244108487b90f60dbc4344e5d847e34dc6d9487190e20da41b088669987096c12c8e5c88e311c411f8c9a8ab7156c504836d13dd21c6430886f08e221c241ac20903fa20d23fcc7f903fa2052416ccc3019508063fe8845040220b272ec2571029156e1b9836f13d1097e12f855a9cb721ec1b9884e9c770da41b08a089c3b21141b4883e8a67214c1b7885a818f099406345238a4614ca375c309073a0c6c131454d84ba1bac2a64659875638720edc3ab19b6176a0b4c5110cb1031e64286910036031c0b481da935b064c68845ad87fe101c2d64541881e15024d1c9a31c76) (ReplayFast.packedGroup 6 0x32b41a440f985d60b8459e404f827a08b411381eb023603e415783b3009e17042df820d02fa2ae45548ac71562073c2c083f10b1604220bec20d030605f2106c5c10b7e2bc457a8aef15da0a942c485810682162c1588d3d1989060e0e781830db20dd45a341838b8216fc33c867b039207cc0028061068200a42c48b4082fb17042df8b1116162c64584858107e200a42c586e681f304f408d841501f22c445548ae916160b5c0c1817d0c5d060e16b800082fb19bc19840f9827a046c07c843316ca2b1c57a8b4f05ae0dd42af867a81f31054027813d045a089c0f5811b0b7e10fc07c81cf15462bc457782d702fa160c27d834482fb0e3c1ca835681f30e3c1ca8357023610545e18c8b0dea19e434c83d5027a170c2de85bf0b06162c1e7820d02ce05f40c184a701f20fec55c8ac1157a0ffe1f684db089903e620a811b01f22ae46a18abc81f30f5420a86ef01f2082a1e7c41502362d1c1e7879116a6168c5a643cf85d62aca106c5bf0b06162c08d84151786322c37a867b03e619e434c81c907aa04f41a2820d09b206241e783fb05a62ae21fdc11b05ae082c15181a70dd90f3e08d84531572082c03080f9834e008407c434595462bc416b879115ee168c579420d841a0b14360420d8b7e160c2c585bd079e0d145608b6105ae001410689c7115227221a2c5bf07f60d144ed43fb89720d144ec43cf868a24e21e4cb0715d62c840ec8b3287670ecc55882d516710ece16382e115650c9659b859516f90c562c9859f16650bb621c83530b110b2e586805316890abe2e185c101aa0a1c20883e885230c9414842a58836107458542a3968e2cf41658ab885330fdc22a831484e710742284107883a041a063c25b0472064c13980c70d490a5e25c841e8363096c1d88cd88277092424782a282331a9c072c6570e461bcc34a409b83fe37f2013c5a7004e026c01c82c519ba039416a82e718cd03965da82cd1765038e6df8123023a2e4a04dc5a70135009e2d380270137026c5d782d91769026e17382e118bd009e01382c50549013602685a7174e0b9c623404d8b4e2e9c2d3809b17e2010c5e5802300ba169c04d8bf1009a310c1a280431ad1013604d804d1a9a328204dc04d0b4e026c62182ed054d026e2d380e3013630aa071c13b0231026e02685a7138a026c36386b4813719045ef8bcb00460abc033811b023e302c66586c2809b169c61f85a518ae2e9c1a486bd0c7200a4072804d17e2010c02e404d8b4e30fc2d28c57174e0d2435e86390d6619bc01480e5009a11a408c8c2b008a0172026c2a71886026c09d804c81370464026c6b5185500d618788b0804f0a5c02687b108c6100c1ff840508c20fac2d285a70b160a64013809b17822e4c5d38035064a06c438a83fa8137169c2d283eb08c2101420184630f62013414b83ff05322ebc013c2d505c2303c6328c3f0b16009c0d880e3013619ac33881cb19161c3428c83c918ba0a9c6558c2d191a2fca14cc299177a0b8463142998b160a6416a82e1187e31746328c0f054e009c5f9809b0396073c6558c2c8533123c5c98bc1175e0c9457d803505310a5e026846308061014230842d0b4e0a5c41a82e1058e241c5c98573023a36fc5d98059022d0a5e026840301cb169c61f82e1174d013623089e708c61184450858b0b4e16941f58461080a0ffc201804d08c603941018c57187e314c6058bfb006a037c14b86b70d721c043868517079e1252072c3eb0b162634663843b115a07f41d980e48877315c61f8c0b17f600d428d8621052d0ece2a585730ada331c0e28a4114a2020c6d283b3047a28e45dd83a71b561cc2072c9c7198e25f2026c7b108c6100c1ff840508c20fac2d2842d0b4e1c6c4f384b5009a223c07281fd12f9013625a85a708c210141ff840308c61ec44f3804d112a07dc61f8c531816123c57c404d896a169c23084050806118c4f38203187e302c69086b30cde01342f18c2a809b32ac21d8bdf188605dc0268c548bc7047c5d344b588c215b4519854b0b4e16941f58461080a0ffc20184630f6210b438d89e70ae615b445f823f04ba230c45287b50f6e080c5cb8c3f18ae314c60586a50a16121c3968d210bc61acc25a8612918711844f3854b115122fe4c988a9131d1c6e38d89e681cb30fc6298c0b091e00d4072471b838a020c6d2871b04ae08fc6b3471b8e3615cc4df471b8e3627042b6819d0752290c6c4825d0d2e240a38dc71b0ada26fa38dc3d90a9616240ce8d891152242c51d848f0e3522a612e83b318a2040a3d8c46308060ffc22f840508c216942d3854b124e2e743d881c501062adc45f88a913da07f44e185730ada28f44d48a4a917f169c202845f0806118c23087b1156e2e7c41a8bff11860d8c45f4bff8ae6226c5d782d518ba0a9c6558bf3039e30b25cfcb9f0b4a169c170832517812e7e3d8846308be101416c82c7173e22fe6d288be973f101422f87b1156e2ffc0fe8b9f1b4a27525cfc5a70b4a118420287b10ae606740e08b9f18cd2ffe6d28a06956f169c2d28403156e2fee6dd8c56956f117c52b84051b4a1ec24d4c3b317761cc44d2c6571bb91ec622f899b08be27ec2d385a508c2101422f8403134a080c61f8ab70f612696231845f1165249e6638659058227ec51688b3124e080c4cd492793522fec493836d1349)) (q (ReplayFast.packedGroup 6 0xfc41718031195a1bdc229827309b2076458984e1161900c608d804101d2010c17183f1006207cc37e827300f100c608d804101d2010c018807986922c5a021c2e307e2046c02184190c6e1142021c40f05c60fc42e183990b8208cc1c7838701aa010c14483e90a02105422886fd03e601e2021c2e307e200a458582730dfa07cc02140e98b3e010203ccb190063011407c40258b860e64119838f070e2d0459c82890a010006020859f008200040188183004a0b5c08d8079020e008c0c483ed07de2dac0748cb88313008c3734183804a0ccc1564107820e0fbc56c4107823601040008031004a01e416b8a3f04e501e603c8023159d01e608386e702c60fbc6388b16804b0b5c023811b00f22b8c2cf80250c86041c074c1f303b21bf426c845280f30b5c023811b01d201e2083cb1307da1b9a074c023004a2b32018c00100822aa4157811b05a6167c6a38ac708662b040c18afe80030abc20a8411050e010408d85c3073208cc1c78227070e16fc11680d500022aa455980cf0a0210d40f68ac7158216540e88183159600c40ec89e50f1e2af41f6847707fe1bdc35d8555057a2762018c2af082a046c0c484f50dda2af40d383ff065a1bea000c0010062013e5a481d909ea2d4a018c0010082013c20882870b860e64119838f070e0354280803102c6076437684f5034e0c9458e84eb16f900c658982a50061000608d8041009e03a41578435071e104406a8287070e170c1cc82330a020fb420a81070b2a113400086fc820f0fb458c8b75008a0bac083816d15c103a61f6811b0082013c1578415161603a45a784331696073c37a8c8b18222b720e7c2eb1a0503a62ca8d2b1a01013e15784d903b2013c5858b49008a0fb426d8b4b086603a45a7404f855e104414385c3073208cc1c7838701aa140421a804f16ea136c018404f855e10d40278b69162a0fb402280e985d60aa2027c4db09be2d5a021c2eb197101065578b0700822c7c1578043164210bc21a8b27165a013c1578435165a10bc59380e90dea322c6088ada81d30abc2178b2705d603a2021c043027a2c9a021c041163e0abc5578b07008a046c16b804309f603a20bec02300bd03a66818b2b03b213d459b4043882a13640ec8b2b09b62cb42198b330b2613ec6a1404180822c8409e8b27155e046c0f140418b86170406a828900822c9c2028e1e80832c1c06a8005155e01140208b33084e0a2408d82e3008610d4596820b0e4a013e26c84db03b22caa021c427155e00a408d85c30b8203541f480e9009e1bdc656863f16450106144811b0b860e642e08233071e0e1c2df82a706a610e428082c50b1215fc1f584630396162c0848b26800b046c113822d03d604f40028aaf160e2c9c5758045083a0104599817d039e2c7c0e983f10b8216fc392845109b2162c0ec870900862caa105c04503a71bf40f980f8839f2abc09e8b2702fa01142e1839904660e3c1c380d5050e10442808b2109f60e3c06a8287070e170c1cc8233082214045908aaf027a2c9c0be841d023617042de86471662073c07381630a822cac2c58d42839f0e3c06a8287070e170c1cc8233082214045908c7115ca009467e417d85c60b5c58f8b2108720aba020c005155e2c1c0228aeb027a2c9c08d8d1f0cf6322c0f986f500820bac1a78b3118e2190c5724041827a00145938b0702362bac68f8c8b0dea1074557816300822cac17488aa809f17042de83f105c611441a7858b0a822cc2020c13d000a2c9c583811b15d6347c33b8cad155e058c5958ad100820bac1f68b0715d6347c64586f50a9610741e4844f039e010e26d8b2c8083008c1f686d6800b01040278005023604f45888d010cf607cc02140518b2e13aa021c13d1622011408d8cd115a90016020804f0236014402181d902fa2c4c1f684db05d600120bec0430b2a1064027811b008a340433d8c8b03e61bd41ff81d90236334456b40438b2a013c08d84d90312010c22982e905c62c3459d820d0dd9010e2ca86f50df61bf4645869903e63404574804303a6082c07c81a70dda2c22028c041009e046c0be805105632c542778b1c80a30144152c04505d61bc2106c1a709d505f602881d9041a0fb40be8b12841b165420c844d0dea322c00282e91a020a9458a4005883216542268005008a0aa2002c6fd03e61bd43278ae903a60d1c00240518b2a106426c81d902fa2c4c5748b1507da138402182a508a21bd437e866f03e6014407c820c854b0b8c16b820d839e2c2a0ecc5c30b7a39120bec04502fa01920e7c435055e2cea027c13d02362ae45548aa30b2a013c0e78183158210d455982d303b1073e08d8d1f19161bd433c86cf03a2165420e844d078615820c1c5c30b7a136426d8e451579013e08d82af1562151416d8ab4808304f4116822703d6046c2e085bf009e010455c8aa915462b1c20e83750872322c15785810dea2ac42c58ce080830a242e1839904660e3c1c380d500822c445748b19008610e428082af081e2c2458b818301f10106020843916ca2bd41ba817d8cf600060f982eb000103e61718d2c8083011414485c30b8216fc06a82af07d20fac20780f90082073c0be8588839f2bd45bb859b161d05f620e80450b820e3c2df839506b216042c58b0f08a22bb4579817d0ded010607c8b3d00822d8a0c1c63102fb) (q (ReplayFast.packedGroup 6 0x2d41ac4293875e1c84394872d0d46179c26f83be852318ac713417d87f233c40be428f99ca09d2144cd110d4d0a1e52f85d314d509ce12e8e34846708f4021422d875e2e12113c267052d08366da811f025a30c2105c12f02562e4a0f9c24704ce161a0f1cbb5023e30ba0ecc44109c9074e11e825904f1074604e8040839f07dc11c8c871a6906261d18188838717fc5f64189847a06c20c1c29f1b2904fe0ff8210820b04144518ba0824b0674092413d99221872092c5310213093c0e14107833a09b46f7410591760b5c1718c3881d3143407440f9832607ec2a981de81d308fc5b840bd87560cda04bc203042101e604e8c7e80c314dc698405f85aa0bac1708c5a80a70b1c1698bac80830ec41308096806701041448287006601445d482cd1755014616c82c7176100ce02082e10065013e06880d3042d010602087ac8087097413b4041850e0a24177403385120a1c17382d518b100c629e86a0804b092424783a10b95005600a88c7152e111c5234015802a231422188a6802b11142248a44800b10e436d4001800a00c400a8b23000a0abc020800116aa009421684310065000600a8b23000a0abc020800116b210d421b843300672d14165834316b9000600a800100660014361815300822aac5ab83ed00a500ce00a8005055e2c8c2cb859f16ba10b45aa403186420ab2017c24b193633fa00ac015000a0004018802f009e00945558b5e8063005400282af00020aac3298aab157a2b5c595803116d20b44030812316be10c4589403188560bca00ac005055e017c002801505e6194a00ac005055a000400a866308220a1c2e1839904660e3c1c380d5006214045548ab9155e32fc18a81251169005600282af002a194c22c8032802b00040028663034e0abc329804309ba0144179843500290146215842d08622dd459680511629010e00280010ca600bc1578411050e0354021805f804a02f2021c5c3073208cc1c7838705e600c4280807916c900be00282af088200bc019c2b505e500be3298004802b138426e8b60800b000400a800500b20412002c043002a00940178041000a2cf4588802907ee011467186bd0c72017c0918b26800b00bc0028b09024e005401280410002041a002c005008613840178041006632b437b8d0301d204bc58340e9808200bc021800509c200cc65686f71a0600044598725082e0ac2021c015004a0bd400a8025005e01040008399114203a45af8127162610f402c87130999005607c8015168e00bc1788041000222840978b20802b00bc07c8b390052001402085c30b820354202810916920fdc67186b70e0200540a98043169610ac1f482ef0f59010e26e8cea802b03e459c8109169200bc014804107ee338c3598c8b080a00042e185c101aa306400a83e9085a10c45a78b0b00862c82084c0f9004a07642788b52805f00bc07c8025156500be07c8ab3005e03a455e41058e26375a017c1050512001402080010b86170406a8ab915822ac421a83e9081e2b142cc802f153d041e17a88a0805f13841f6802f195a1bdc225841d155201643894105800a010455c8ab1153e00bc07bc6b70d92137418940538b1a1be40294005800a03a45ab4005967603e45a2802516aa0fc402080f716b616640028b59020e1632002cb2301f22d140128b5501ee2d6c2cc8b3b07e201042e185bf086a041408484d909ae05dc5698b0d000a0a52084c0f9168a00945aa8b23020a03dc5ad85990082114c37b8b5b167632b45aa83f10521041e37b8cad052a2b4a07bc0f9168a00945aa8289167600042e183990b8208cc1c7838701aa103c07b80310a020fa4573841516ba2c3459181250b2a04fa082c12f156903e61558399129503a62e185bd081603a205ec42b060501e6588854b044e08b459381ed0246074444d4061965604bc55e404382463402020c2c50082194c1d940418086010401282c505d6194c59e405388ee136c249404380820b143298ab080830b7c01282e11571009606a8405004900ce014863e8063170c2e082891425000609b8000800b329c1394001800a01040008031027a2c44019804300a6046c5b28d010cf607cc56a80230ca60b1465c405380862cf4014811b16ca340433d81f3008a0b840304043871e014c06a83870b860e641198079167a0a1c2808b4705aa01e459e82af08662d841c7805301aa0e1c2e1839904660a1c2808b470236010a03cc053051e02f407c8b5f07ee01e207cc5c30b7a03a60b184ac817b0b1415382a280f300a4022811b0615014e022811b0b8216fc1ea840f08222cf40148079168e0a8c21480531786072c2c48341017901e659e80450236170c2e085bf054e0d4c16285890396014c5e181050846059c5b084d709de363a029c02919e5010e3728ade8067000409e818d0b7a16fc3038b668063000409e8ab8804b170c2e082891c3d00060208005000200945548ab10062012c550403180622acc20e811b0b8216fc01986f5191601945e18ac703960bb2018c0330592014c27d40258002046c0748025008e0a4c16b841b0062010c229403185ae011c27d402581d200040208005023603540188b09008a00946808c8b0dea01e41748b3a80f3107437880439a8613640ec8b3e804b2ce42e085bf168200941a98439054e0fac2c482c503960422018c0e90236) (ReplayFast.packedGroup 6 0x592037c3e507b612a400ec1870ea9006607b80e302360f941f083db0032063c22a801d043205e4328860b0c1a01bc25485de80df035c06a85a90241007606b811b01ee038c00c818f08aa0354306801d02420f841ed846f0b4e07c200ec60d01ae036c06a81210b4e07b40df401981ae035409080f701c6046c1f083db08da11bc2d381f101ee038c050817f0f2a007406c80db00de078c00c87ce803b035c06a8aa48033035c00c801d01b60354307823d1602020c09080b70b4e07b405940e381ae03540718c2b0bc6302a08fc3db07ca12a42de83ef16e503de0b68495030a035c00980d5041a13b41838493194203dc08f41e384b2096c39e416d89ee035424a80d70241047e06b80d517ba2ff40b6877681ef035406b820d09da124c22c818b030a078c07b845308ea1d8a07bc11f05ce30d407b8c2c892b06343aa449381ae035461b8c27023e2efa23acb8102b22ef222cc0d701aa13d4279820d841a36d45fe81271841115606b80d904de3752229c0d701aa36d45cd8b8309da05b45df445187421f3a227c50f1cb90b6e61e8c4b05b63112226c09d1be1112e1d08386889332143968e0316de34521abc3191a6619cc1ab443d80f6012430841398092019c30c405980b204e207bc0f71a410fb61d5852f0c0a17bc24e84970bb616ac10d84570daa0a7a013c5af004e16d21a4c3bb087900d601a88b90692225c1f68c850e5a31fc54a854b1c220d1c45743ed84b60fb445b8349112e00c4448823908d50fb601a825b047e0fb4457846b1172110e642872d18fe0d1c54a43ed8692225c1ccc5731c210d2601a88b9074637244578399069222da1ccc31907560f3c37f8083112207dc1a74349806a22e46e488af047a0d2430e81f7112231dc1ca434986321a943538d1707020d2201ac75504b60ec41cc88b7047e00d44598603087e225c1f68d7903ee2244220c5371bda0e5221fc6031afa15b425d84bf05c216ba01ac399116e08fc1d1825b087e225c136856d1b0a31fc04e81ef034606c42b68755006a228416b846105360bd221fc399116e08fc12d83ed1aca31fa1f6c09d014a0f244574399875633b42ff80e11122086411b8c6b115e0fb45f6889685e317fc1cc852f05e110c611c8430887b02c471b4139800204e21fcc56d07f10876300821c879f0eac1e74031849e00c2117c223045d10ee0008afc835709040d544358bda1602080c0cf02010a362de828c886307dc34942d184863252166c3b905a100ee34d803a80670b3401942d98472328a164c26d05b108c613682c8845f08c4117442f87760e242fc40e18bfe2c12037c5bd1c1900b6016806f01c110b61fe830a87db096c7238d34862308f40468b0084ab0e9c0468205069d07c61598310837f1e2c3ef87431b921f2205ac79d0ee612e43d240a18432036406a816507ca0f840bc848502fe061c05a826d037e07c4050860c83e3095406a875b0e9a1ce43b083b7170a1cdc3158279020608e43af874f0b9a21ba050c18702fe0f941f08179060e02d41368be70ca20f6c06b83e707da11bc05085a70b520acc19a81f1013a1ddc21687470fe61fdc25c8d1a885b10b43f683610fc910b63ef84b91a361d0a1f6c0d701aa04820dfc0d701aa1dcc3a9879d0e7e1e941db84b9170a1ccc31384e30882048205ac25507ca0f6c13885f3061212942e685ff0f2a0f841ed846d01ae035405a81210eb102d61f083db08da035c06a823d08562c0405a81bf024233d41f68756885708f4214cdc11601109e289850b07a506fe06d80d5049a06fa211c1fd04ed107611e825b0837046413c4419874e0d3a20bc23d1ac9104672f86b0881f0ea42c2440b847e34e42e443ff876235e209ec3a1047e081409e847487f7359406443f981ae036c13681ec87ef1d0c60987de8467147c11943ef87de1da21f8c5e709ba0efa1f7c7d9091e1f4a1f6c08d0e9d0fae0fb821087d3096c12e874887bf0f941ed8b050cb2094425443dd81620cfa1e7c52f19110f261dd8e3e878713d46ca43b38afa0d321ccc5690ac60aac2f7438d83ee395210ec497073217ec1c0838d195e087424143998432088c657838509050cbe163832e80bf15e419840538a7a306a028c05f00a2014c5d4439580c2194c6d2438f82220c1c04e84b11a350e262bc8575053d0e1e11f8d4e86eb0acc6d8435d8ad6148416e8330869f08f46d682328693195c3918e1a868b020c4d2434388d232fa199cc8518fd0cc61dd85f4865b195c3918ddd1932172216ec4cf09920a7a0bec2dd02f90c962ed8381071217e464f821286231c7468c42cf859e0c443658674861700a416e80450615043e1ee819d07be0f54087431584a239241608caf09360a7a151c433195e11e4151430388f210d414f42f1960a17bc10d8219199a17dc25f82aa85db08fc43842eb9bba1c3c65442e9877a0bec2648308806700cc67b41db8066076a171c0330dd50b86019852285bf00cc72042d9806638e216bc0331c85098e019826285ab00cc6a042d38066378a168c0330be10b3601984bc859700cc59242c980663792117c033045d0b1e0198d3e842700cc10942b180661262087c033021d0abe01984c0812700cc04942ab8066323a154c03319050a9e019835c854b00cc66d42a38066177214fc03307d1007e019801e852f0eec2b585f4852b))))) (q (q (q (ReplayFast.packedGroup 6 0x180c6f641dd820207720c1c26f03050fb60978dfe878b018c1e243e9874a392a1e9c51d0e1a0d521e8c25d04b621ca1e5c0ed0059001e003843c8273001c09c43c5800e109a175c00705d5018e00380628203001c080400b800e002a1c4c0070c210dfe003869e86bb001c1e94355800e1a2218ac0070c250b8e003861e859b001c30a42cb8e4616dc0d585c68067180c019416d8bfe0b042fc856302d90a9612e865b17090a4e16686d2850b0b2c14984e28507096466c428197ea0a9206dc6a705d900ce35f84c30ac62fd406d803308be13e213fc04900e208de32b823684e71a9439082770b3a398a11bc00704960ea46ee80c300f600ac31d41d784d216e4642872d03ae006a085c19d0215040e1668102843f088c0f340658432079a003c0070e89002620182a8800f00242db80070fb500260038009047a092c3d140098f2e0a0c14287d107460ec41bf862b10e1001e003800906320eac03283c5077608bc658821f0bb6149c11b833100be03da11bc2a305560d5210fc3bb0432087c2fd8c97058d08be1dd8319075616f42eb8caf0a72086410f82c708fe17ea032c3c50f2e096c003800900ca08bc1398c850d4a38a404d8349046d09ce3e883a3045e001c1dd825b00120c641d58c7f013a34cc2f585750afa09fc1398e2884ff0c641d587d1074608dc09f82738d4e195c0608083067214e40bc42378756014c3c0422f8bfe1f5a0bdc22f02f5019611e82430756014c3c14009801209cc11b823d00c909ce004825b00c908de00487d1076208dc32a8c850192027413942378fa20e8c06080831abe08da139c06508521f4211bc00900ca1f4463f8c850d4a21c2032c2730fa20c541c440098fa20ec41d1800905060a141bf862b146a1e5a004c28116a2001c3e8800900ca1fa41b682b30f7901961408b510fa20dcc1b782b30f6500261408b5104e61f4411b858b05022d4413f8b43068209cc1e88009079631ac2b5868f04de2dec33e855d16360ab438b8b030902019459a42378fd60db415987be800f001c3e8835d0f89001e00383e90fad001e3e883b104e60e8c1428283000e0dfc334865d046e1e9c3dd82e2846f14bc1d587d1074617fc0708659043208dc060808306760ce4204838b0bf217ec23c80e2800f0fa43e883ed06ce001c1e2c2730fc1001e29783210b8a0f440048007078a17fc5bc85170e2218e402e8ac887db14bc139827f0fe217fc07086591686086c10c8409199a05b21f4c7cb06d21f421f3cc131c063454258809d0a960e3a139c7970fa20a14141861b0d4e09ca1f2c3ab00de175a0d1c1a319d10f862928cc70a62035c2b785ae864b16f46768cc7049e14c41c18381093a125c19280e3044214142fa84bf01ad0e76009849d092e15bc2b2802c86af0c64726433f81620cfc07a8da906ad0c7611e8d7a83f70c746aa40f78b7e17ec00c821901ee0e7423d8cae82d3064c0fd8168838f09442bc82a701aa128c07681c687bf12ec10e43db85f6126c36e43cd8b1e1722195c3bd06550e46090818b0d850e3e63d8d2685e30acc2f385e50962152c17843898f420dbc3cd435d86c21f2a197c4bf00bd0cae2fc85fd0986183a18ac5ff0f4d0c2e25f829686070d1c68a42ff813a3492178cd5d1b990b8e70180c904b61e9a170c56b1a310b7e2868e5c85bb0acc1c742d7849e14c46cd428f84ba16e40a0823b051d0b566268bb9024630c2084c19d021104764d189ab1506145454c4065823a019213ec25d047e0e8413b85970b3a0f3454a4215875e0ec44354157842a055c13e42d3833a1f9a166c6ad0d461a94396825d075e0e841f8844a85971c14383872d0e46127a009c01307d90b2600982f0858f004c21742b1802610fa157c013065d0aae00983028553004c16e42a780260e22151c01305450a960098314853f004c1ae410f8026043a002c013000900ce009803283b7004c0ed428d80260b8a131c01305c108c600982de844b004c164421380260b5a0f1c01304c506fe00982d482fb004c169417980260b320b6c013059505960098230823f004c16340f780260a32071c0130425036e00982b081b3004c15740938026024a06bc0130555035600982a8816b004c153406f80260a92016c013053d007e009801e803b09bc1368112803308941c885fa80270f941ed80f70032007405a81870302004c25480d701aa00b43e987950ed21ddc11d825904f21a9434380d9186a01bc61240d98282123426e817101b205645c9830b181d03665e38b81085a2f3a037cbe5177a2f64631804b02f9004e00983db003a32ec07b80b5030e047c1f284a903021f4c3ca87cf0ed21ddc12c823b04f201bc35287d90e5a0f7c1d58425045a1f5465785d70f121f7c10c821f040a0ef42fd874307fe0da4195809d0f920bfc088402d97a2000c5f08c5f18da019c1fe8159005902d600c875481430ea41c3406f88a21a5a00ec019003a1f3c03780f70746182c307876907f21e2c3e987950fb2095c34b406f814217fc07b801900de0f841f387cf0fa61d0c3ca87690faa31040c486a5061e0da41b78c850f561f243e18c7f03e20acc1a4809d0869028600c80a103021d52050c0f7003201bc06c80b5047a028206cc7430f2a1da41fb86291881028605a83e904f21ddc352872d0fa61d0c61187de80df01bc06c80d504a2) (ReplayFast.packedGroup 6 0x7ac4cc80fb032a05c425b837f06ba0b8c031806d017d057e48886a70cae1a94642823b04b60304041815f182e297c1da8e5082bf1a9c32b89110476030404185ff0d4a321412d89991c1629541a48a5f076a032404e81f4821317fc53581410d4e1a0c32b86a5190a08ec12d815f1c0a01ac0368109139a34d40ea8a5f00e605e4060817d86f60e9c1448a5500a626620bcc11b0f9a06a42e68467133205f429d852902f1119e144808500b62aea0d4c08301ba046c3e681a9038a26620d4c289036a021402d8ac282131a9c341815f00da01ac0a08e050236195c3528c850476096c3e6810901820de41bd83a70196032410b8a5500e601fc018805b133208140d58ba30b9a2e92084c0dd04b6020c08485d10b9a30344cc820503522ca468841098106096c0848999040a06a40da8b2f1a21115611e851288a708f4280421f8452087a226c5ff02d910de1d58518884f0eac2ef84670297052c6cb40b98bfe02e2184ccf506110e0e1368e3c838f0acc1c184930af2071a1c1c2b31aba12fa10dc26d077a0eac10d85fd099e13241c143ff84da32f467784370bf90e0e12883ab08ce114a04acbe708aa0c2202dc2cd00b502460488095003d0bee2ff828083ab32140ea42c18bfe331c298849b084e16ba14fc31909bd02e65f1856d0a860e2c1c084d1099602e4016852d0b5a175a14ac205105908be1d4869683d30ee418c83db052a07a20fdcde1045e13240be82a9054e07ea117c05f0772071c2fa41db84a208bc24d81da8293052403441c78aea071c1ff8dc483d30ee41d5831907b602f419c81e9081a173429382bd055200b417d86dc850331ac2b58297053e08642d584e70bb105b6160825117ea05b414082210706333c22685d887070e0c24d83ff0baa109c282431d83fe0c7228cc4670bbd047e08f8bf88a2f09b41de810902fa173c10d85fc86a326ac0468a828017002c04740d381a2034c00d423194fa382c4d3421b84a2152c11885a083eb0ba423383ab04da0ce419d831b17ce1c7415483510536102438585df043607d2289c2090a9909d61048274818b372c062450f999e038a211c25908450cb6125832c8a1b321439684ef9b8e13ba285c1ad0035140e10484708a03382c101869c898f0e041c284c6851309640fb819305121282147c1f703260a3a27dc9891c5513c626a8d2889df380c6828d1500f601cc2a780a6897f124c6e644a780f60baa252c50f040a37aa24bc60107be129c157c3d5055d119e29385390449115e2bb811f01ae1292157c4bf055d0fb61d786550cae197439686e10e56304c70983be86ab128c2e6849b04622fe4112414d829a0fb20cdc19b06a90f36302842483df0b3432240d9893a125c06c41ed8b6607bc0f6846708ae35b20abc25d1c9e08fc6c381d702ae33fa13ec23f04ba09f413986a70e5a1c8c1e68a9489db097412d885e87830f0404d44eb84ae096c41744e5861e279a26fc3ab196208ba1f6c26b19f10a8630082a085470acc13280c9013a0c1c1f682a306b5136e361820f066d135e13385b91359133604e8df8861b0acc1864437886e35b2226c52100590c363968c8507720c347018d150726113224fc859061e212a0a3c4c31b1900e601c8146863b098418e44758c02127a0b0cbef02c10cc63008330884f17fc21341bb849a06ea0b6c3bd02d90f8630283e08883180c220432584b611d210ec60104390c2e2ff83248347180c18540b98ace068a02cc0b900b1043e135810e818f07dc06344c584b635e208cc24b02310a7e2ff829e898328cc1878a74897b08f41524481945e0c3c538443384b2096c40c41f19b1a120421981f0896b096412e825b10450f0631483c081ab18041ef824f094e03541c185d9093a035c1538d5487cf1cc433083e686bf09a415983b9190a1cb4064809d1b1a1c7425885e906bd129e12780d50bb50a7e296829e8017193400544a5849e14ec2ec439d873a17ba250c23b0e310b5615982d4893f1afc2ba83308557149429a802c82c3343c15540ed82c203b42814499861e089a19ec651067912061598bdb05660ee46c683ed0e3a12021bac0ab06e912561058bb8817b0c6405e449385e60bbc2018ce6828f1c7c0a385de87db0acc38142d587720c1c1828d5d05f610cc684412785aa0fb45d381271855039607286608903325c26b433187be0a9c01684bf0661017e267805e88ff28741b78a0688f3092c23c447b941a0dbc511447981ca1cc2029c3ab00a50a861dd84c480770a84206803a88eb097412b883688df29e41b98a3288db26741b9898c88b712842f743f98dc21ba431583f888b328344c58ca5144911561d582fb05fa01bc049833888a7177c5fc83fe87b709441d58319077215d42bc85eb07fe0f6c03785de88a3100c65d4009856637341be800905e510fe1d8862c887b097436f86af0dd110d62d885af08ca182a0ddc22903750fb61f682d4885f116c230802c885b0af42b7835a816329741b78a78815f02c463e40ab815e02aa214ca8d06da292a122c9ff13ea09144c140ab8156007a10ec4c31b2a1afc5fa821d0432158c07180d71cad109e16080e282b71a0c11c82590282056c68840a7814e07260e4800a850317fc14043ff8946126c01643fd875e0a92148c6e904720a421fcc23f036618721fbc24301850fc60ff871887df)) (q (ReplayFast.packedGroup 6 0x13dc00b845f0a1e1afa00cc185031a062c26c80170026130c27c8603116200644cc820702421bb418080f1041e008400e811d17ce0cf200ecc4f188a0b6c14c8c3c80331a141834017802e062c02a4017802612ac0c68be909ea13cc0c284e91852005c00e82b1052e381c08985b30a96048440088990286077c4604017802612ac0c284e9031a30a400b8d7d1c0e044c00c84070a8e12b200cc013095606345f484f509e637b434d81211192224c45e88a70a2a0b6a00bc0130956063427a84af002e09b402d401780261214255818d030a01d427a84e9003213cc2fb8be90b7e04843368c0303ca005c129847d0469007600984ab031a2fa427981851852121403a807f003a048203fc3c3095501d6464889f1126223446382591925016e703811d18ad012e02581ef00e9004e02d818b002501a6123814110c21a940eb801b874e091c35286a7190a195c6828e031c760304024806d00d6029a009c91100aa004c00d86050a6237b41f0824f160a295452f83631455017e26180d4803727e45358857003627340ff8e2514d6004c02a8d9314de1094031807e8037096c00987cd14d608ec12780550062017c52a8a6f074e16e403482091162042c4ad81411c32218400d80c10d4a01b4035850c80d30edc12d87cd047609dc145834f04661314352806d00d6152c04e8c850e5a13bc63e895a80272664034809500aa004c2a5860501ae0e744fc885714be0e344e6409593f2025412e8a5500aa114c0c688b0812b0154034821d14dd01a6488899913f201a404a8055139a29ac42b84fb01f229bc0638a5e80d301a402a818512b501a65358069040a27e2034c09513f201540348a6f09421a94143835710ad02564cc824102b625fc04a8109142e281450d8841136e144404681930a9e06e46f4868a821302540ad897f02122a0c54d83510831042608681091c5613ec3538e3113a504264f08169150d025604a815b00aa05641508155127502560ad805513f209044bf8d45012a27741a8819302121a9c250409592fe0254086c83302d2218a04ac60104221a9c6ca865704320254086415b9332056c53789f914d6095452a415b80aa1804347815980fe29aa0aac97702d2259a034c60107be0abc03441439126064c44c413788ba00b208fc07b011604e2086ce0b0462073c4e940bf8cae06f405f837b02b5029e04380a682131a3432b80c1017e06dc0dc837b02b205540d540f78bb632bc2038164818b050443084211c09006e35286a70036195c34181910189036630280d78bde036471040c787be180406340d58c020ef435f8be70ca20c1c21c80f6818f0a7c19882c7054e149c40140958c02130c23a8b99093a1762034c3df0c020f94037849d023e035a031c601065e035202fc3df0c02125c2a4857b08ad015602d885713f229a4536823f00be015453783b7054a025202ac05f02fe29b402f806913320ea403189cd13f2096c4ad86d31cba0e1c35286a70a0e121464283bd029634d452f81871162015407e81fd018e195c6ee8083049a36042b585250b2216c401682211ba1031e3078c2a80d329b402f8063139a01a404ac17f12b501a64fc81530b6e08fc0c9825b03ee1c64352801b028a1a9c3e680c7014608da031c9f904b608fc13c83a90d4e397432b85070182020c03182d31331018e11f80c10106113c7058a6b14aa15b45fc85b11c1e084a02fc9f904b629a4536822f1221016e42b89f914d2016c53783b7047a0a944ad805f02fe244202fc3b7047a0a9412d8c410d4a1a9c642872d0cae03240658c13013a0124259872d1a2a152c4ad83b70b72017c4e683c703ae297c0a183b900ee34cc68b864514aa0c5c17c83a70c45017e3968c13096234542a58c7d0e5e2664086821f1c1601a452a8093016d016e02d89f902fe256c03189cd012a017c0b68a6a80bf08f41f8831d0d4e297c32b805f03b629541d38e0b0182266404181fa812b018c4e6823d04b617fc13c8a6b0d4e0c7432b8a5f03d229541d38e0b018226640418187038e0dc4515406394d208f412d806304f20944353865702ca0f5c2518de1086e38ba031c23d04b617fc13c8a6b0d4e1aa432b8625030e22c42228209043629541d38e0b01822664041851680b7016c659805b13f2244462086a5190a17fc03189cd1a6a297c0c08a6914d622c422289f9139a07fc48884d51b1a28ac239837114aa0eac02983191332136c06f8c0480c717fc53583bd09aa0d341d9857b14be0d941b58a55145613c404a405b93f2244462086a5190a1a9c11d825b0f9a256c0a080630212273469a81d514be01cc038828114d607fc0c7811b174e2cd410b8bcb032e01b402d41099222256c0a089f918821a943438c850d4e096c13681c30d1e35fc5358a5f09620ed40b880c901f6027412d8dd303d626640c88205166a3442031c95b14d227e4031818e80ff297c1b28a5480c717fc53586a5190a2444084848d091201fc4e68d3514be05f412d823b02821a940ea807100e607fc242811b0d4e195c34887cd01860304036815900c626647008a55010e016c5568b8b042e04dc0cc81011729018e0ff825b0512064c04280630b7607742a8835c80ff24440848489091a050435386570d4a1a1c642823b04b61f34136815f06f20dec1d380cb0192085c52a807300e202740c8807f0062) (q (ReplayFast.packedGroup 6 0x28e0b1836d0145058e40486b1109d056e00580211076058c730815b1cc209941d885250ad6002427283bf0dbe1b8c642862701920274216835b057e05a40a48091016d05a62b584ab02d212c426482ab03b216c20b4c56b077214942fe82210432088c6a582ab005a10042d841638a62014c053831f02b707c427282271401035e3908729190a09ec0648dcf1bb9002617083930011029e2ff8b8c8017008405380d713ee09941d883a3047a2fdc13c86a50d4e321432b80cb18fe38ec038807300f600ac0058321011e19243e383888017002c1b78a6280171f8c00540d78042029c06b812d02b6058c0b2837314e105960938a2c82c708f4132815f82be2a7420d8a8882bf0dbc1b98a8b146e09cc64284cd18fd056e13283b1074608f40c48bf704f20c3c35286a7190a195c0658c7f1c7601c4039809d00f600ac6fc8159011e19243d4838882b30dbc08c8a4c82ab28e43d78011002d04b64fe836f06e627d4095c9e7024f0c641dc82b305de0a741ba82fd0609035e05380d7024e29c4029836f14ad049e010826500a608f40c48279061e1a946428c7f013a37e4240836f144d039e1b789fc814f215401080431076216412c8bf7014e039c07ac37310b5039e18c8e65047a09e4353885d0d2e0cb4405884b070a061c15984be814f399443d8e5d0652214a051c8690d2e203202cc23d07f9013643582150979010e42d805306de214a010c9310037029c00d805901ea24fc25a80430316049c12685c50c160134010896f020625a2026c935030e3852021c059031603d44b1801b014e016407a893f008612d42e2860b024e08fc6c38e630a0e16bc2da81870a96013468e84ff03fa343404f80a30e961954175404381ea029c00d8059127e12d411f824d0742162c39d8823075e04ac40d80991b4a14dc7298cf51b02039c3508229034220543fc8b6d0816010c6fb848508ee0fd435284b109061cb40168a95082a155c1e9412b847e04641b08043103a061c70a87f881eb029c00d8819127e096c11f83b1074203d420e812d0ee2361463f812b019504b600d8819127e04b412d8d851a6a2562096c0a70036206449f841d04b60ec46c28c7f0196027404f80a307921de406d82ea81eb096c083809d1b0a31fa030cd851a69016600d83a1014e016407a893f04b604b46d280610a6e1b0c0c685c50c16363c01388cb0d2e254a096c0f5014e006c02c893f04b604b40aa8159119e25bc4b284431c9d0566053836112ea0db44a8846508f234542a580810b6505561d0811f083a233c4b78157126d04b649f83a104b6049c09640f5814e006c02c83a1102e201425a8697103e03d440d81439b4a01840c686c280b320641d8893f04b6016465a809d1b0a032202cc819127e08fc1d880590c0604140a8814312ca24dc05284c503fa063444541518c0606742b6826d03d9050e1b0825b01ea234202cc93f04b60e84096805906c225c434b88d080b324fc2b58058825b233c34b896880b3096c02c88d301eb04646f9405984b60e8434b8d8506da31fc17f88ca8037029c00d805912c1033e11e825b19ad01660678819127e050c16083a30a6235d46d7805912c625742dc823d04b60ec409686df0dc210f46428657009e03d449b412d877e0c3c4a682b306fa1144179401b814e006c4b08cb5013a093c0708053006204b4499825b02a904b640b812d100904160d18b8d052e12ec155401b814e206400d896d0746041208fc18d1c2904164a4825b0efe0ec408286a50d4e321432b80f597ee31fc065811f1c75006e1d1893f02a2056400d815b00b314c4127819d01ea15cc1ee8037038201642d8415b919a096c62086a50eea258c085893482b3096c1b0896f1b9224dc092808317ed006e12d83a312ea2594468877b18821a94085801a82ab105c63f41518a6217fc5c6814392b20d844ab412d904612d440e88151bea0f1a089c11d019501e66428079016d029e05383a110320ec4089877d128e096c11f8d8518fe032c093812b823a036e32b80da824f08fc20d411d8092129c0604113814e20641d8836906e60dbc49f825b1b0a032404e8cb512ca37e44a7410b876232146868c7f01960a2c1a7809f0211029e08580a712b1043666a8c4082172584029895706de257a084c02b027104164a48c4111a903e6300842481e715b41ff40f1845a0f1c4dc40df86d227f206bc05313fa0dbc4fa40d586c227d2067c53d1c02058c6d1407d80fa066a025c17102e6033c02540a786d2257a04ac36906c2296203ac36f121901561b9836f1475011e1b48a76804314dc72986a10b6a16bc0d08e08803b0ea42db8e4f005e388c145401784b61b4c35286a7190a032c13f80c88023096c117400f891e0504165400d84d6079a001c055031a22c40c5818d000606bc27b800d00422662001c18d000622c4006c9f904062662001c017031606340c28013133222c400e843b00061bb407980f102d60f641ea83d7001e0044553812702a21824023800d1c2a0bd416181051455011e13881a500e9000e0c6818502421a1426c8c051716000c6008047059d01fe07e82d880eb094c11a405b80b601d4094812b176d01d65d1812d1891016e6038c1f025e2e4200cc60305d2038c35f401780aa062c0c6801909ee06bc00b88b11332081c010cc0b003b037c48840178032) (ReplayFast.packedGroup 6 0x36031880b001a01d4073800d00ea02442988063019e0f843028171004e37b40c18902819f003403a809100c6059c067816f04b608f40b881830206239a0c1c3611b9223920b8c92106c224920b7c8f106c223ca067c3a3001a01d4048806311de033c48c816f02b223a20b7c3a3047a01d4006853100c6059c04586550d4a3204209808303fa07141568159123a22141b686d1120905661d883bf061e0b7447f407580c601d448a406382b2018c006824f0a6614c430285d909e616d20acc06307460034123816f01ce02440b8832503060564429836110a90656432836110d90566192815910be212c35283af0e5a0bc20c1c36d10ca08541878cd882e3018c41d416f80c614ca085c36910a9018e05380628123093c2de80910249040e235808b8746096c08580d103ad00fe1d1825b076237cc5fb86a50d4e321432b8c7f019606f4024807b00da01ac0478077007e1922031c06313e9021e21785b080c7018c1b68a0101aa0b744f3406380c6021c12d83a30762059c6f98bf70d4a1a9c642865718fe032c0de807b00da1f0409c408780c60034073816706de0d841b6825b07460ec46f98bf70d4a1a9c0458087190a195c63f80cb037a027409c87b91bf21fba031c06313e9039e13785ff0a6233b409683811b4217ea031c00d1b3e039a006c00d101606140b78171001a018c20e892102062472072c54b01ad018e0b8824b02de00341d1816711fa23dc3b288f107da018c07280c30116021c0bc416f82e200340b7841d121905be006816f11e20d841b688f3030623b20b8c00d123e05c4497836106da248c16e890882e3003448f814d06c20db44918183121105ae292856b0696134426581bf055637ec2d8400d830a003442e800d02d605c4089886b0e5618ac3fd883c82e300340b5836106da14cc0cb8195107205c43fd8850832f20fc08c83d11be506562928d8d056606541be416b90a614cc1b08c6110a9057e2328e3281af10d406b8bc48203347427f81011a2900360c283a3001a27fc053c25b014e3102006c15f0332069c123816b001a1ac400887210e5228343cc8c8504f6065a006ca07151a096c0068e4e82d716dc1d8836106da068c35880110e421ca4391827b19860c8c31182f7034a05ac1348a14834b0ee41f38305056627ca0d1c11901ca0db41b081a31882283a0d1c0af13f631fc04e8df90852055c4e1400d82ae00344ea41998332342c532836114b5066668580d50022295c1b08a6081ab03544fb415f829a057c53b836f06d20dcc5488a3905ba2a020afc15f0332280a0afc2470336096c008815e8337156c16e847a833300440cc8a8906c22a4a0ccc36f06d229fa0cbce03023a34120cac2f30806078a006c19d001902be2b980ae830714942b5834b1ab206fa0bec14d102505e670181391a0905ce2838d62817702ec24a8ba6817702ec60a8c0a817704a41058c20812306745eb80bb012105360c18d06817702ec0a640818102182a0b7c8f106de23e2031c3a10496018a0acc3251be5038612780e0825b17fc663412b8802354a060c2470746030208fca911b92275a089c865004a2032080cde7023902c65038db91419018e1f680c080ab21e443f8499109d001e010800b000e01544fb88550f8e0e8c0318a650136062c487409b847a0ec412c88611c9e1a9c08c8c850cae044c63f40638f8e36bc302830b084a243c533806914a50156003800b004221544fb8a6304ca08f402a8a6504e60dbc642809b14a501561b78a5301021092003c00b0042001c02a810507c2018c08f80b1031608f41d18259020216e470c83e719021c8c027812b1b660ca44868157139504ae48b806914b5040652e8a7b02e62462058c537072a026423280b71b060d4c1794063820a217c1d783e110ba015412c815510a611e4178836d1095015608283e1107639844ff8a0104960f9c32b872301821a540aa832913e9001e003812d004209940058055047a018c2358c85013731fc04e8cb480c7018c05882dd02020dbc1b68a2e80c708f4010826509863634080827906da056202ac18b00c6014c132823d013601542dc83e7009e04041b780691229040652c8373144d026e031824f04ca0ec404082a3190a199c352873510c20bc448c404393fa00be1b9812a800f0084005883b02fa0c840bc80431cca096442d874104fa217c60b882f03fe0a2c003818b1015001e11f809b0d4e195c6ee802b04b207fc6f58509005e0fd435286910d0e050400e848b00d6065c04781010c9205bc00383150aa207820bec1790086399412c885b05be214a0bcc04310b9039612580e482e70464430405580aa2a3c1b68a4e82e30db408c884e820b180c082416d901e0dbc406400b8016008442a815b13ed01e611e8bf704f2020c03c86a482d70ec40b1c0d70049002e010800b13f621640adc25903a6029e3528c8518fe028e04e842a8017002c010815b0146029c0aac1270729029e053816303e205520b1c52500120e540aac23d07460ec412c81b104f20c3c0aa81191461029e1d88531014e07c40c4823d054a1302051c16304b208f45fb827901061a94353872d045a217c3918e65077214942b58009072a028c1268d81055217f4110859110d20db442741638a62029c0298259009a07c40b14169861e06220b1ce350d4a1cb4116836d10a1)))) (q (q (ReplayFast.packedGroup 6 0x34c044808500d631fc06585e5068e01cc0e486c480fb0a3c034c23d07d6022c3524025847a064c0124065801a2654006836106de019403e878700d101f60c2802080cb00344cb899d18d2268202bc0530746015c032807580aa2432032c0a700a5015e00688db0762003408683bf1336310418786a5132a2634642836118fe13344cb405584b60c42029c00d104e014c4298e0b194a195c35383eb00aa05b440881c3100d015601b853310ba02e4417405390a6382c32b86a7101613b46f9404d896a2fdc0468865009a206a023ce0b11ad00f606089f5011a260a01bc861103100c614e86d1053a0cec180803c804f0d9c524401d83ee064c12b823f003a2462012c1f70039006e11d8274801b0e8c01281a7001a001c1b08853034e003401b80310036009c0128047088220ec12c88590d2e217201bc031034e011c006800706c20d9c01b4031804e00940d38047001a001c00d80650062050c1b080568063069c006800700360094013806506ce011c30580310a6e03bc2d78d8f0a9620e4029805480cb00940d38047001a001c298836706c2019430283cd1bda2132032c1a7001a001c1b08027004a011c1d683410036018c6d28e011a2603742428191018a21240f9884280c720f4026819480af0d9c018883d10d621344348259115239742328dc280a722a4428403186820d840ca886b10d2044c24784b904ce09241424027901600961d18057004a069c006800706c20d9c018801b04ca011c1d683410736009c2208cb5013a03243308c850e461a9443080cf13fd009e132802701221a54358850700c627a41f78a06804f09940328a0a804b015c01381cb034e0034003836106ce006c0a0803104ca0eb41cd805301221a5401285cb0a0e124424580630b6e00c41cd81a7001a006c1328047000e0eb45008075196a02740648d1d0cbe19842ac8555009e01f410b4075940e27a40408dec80a7069c0068007003609941d6805300cb21845fb86a5010632147284053834e003400383670062011c1a08a0b13e214dc07780811b1d009e02b8031008e069c00680070036014c0a18361004e08f40324053834e0034003801b0062015c1b080470c160e6c032853700a603ba032c027023e018e4308c9d0349015e0d3800d003609940238007075a0d0402b8063020e15b404e80c906ce32143528e3502de23b41a180ee80c700c40d3800d003609940238007075a0d041b3836100c601d411e814302e2240448f876b00c901d60d3800d000e0d841b380310036099402383ad11f61d9447e88ed04960196072810080c7182c031823d00ca14dc0778d8f12122414149890a80cb05c4152891c80c705bc47685371b1e03ba030c0651aad015e01881a7001a006c1328007075a015c477823d196a02741fd405786c20d040b7891f00c22392029ce171b4900c61d180470a62069c006800700620f343028ded06c20d9c5134031834e0034003801b008e014c1b08367006e015c01881250106330c32a86570e5a1a9c43080b0806f14c412780e10bfe33b409685b50702139c2fd822110de00dc6ad8a2680af014c12381a7001a001c00d804706c2050413283ad00ae36947008cb501ba121404e80c90cc21a0c0ae4057875a009c43086a50e5a295c5c28a5c804f009c4da4053808e14c40d3800d000e0d9c1b08053079a18146f6890080a7069c006800706c2011c1d683410036014c01882d702de247425e817080a7069c006800706c2011c02980e11219014e02381a7001a001c1a0805301de344c65a8395033e02cc234805705e5014e1a0818302e1011e023805310b5011e1d181a7001a001c1b480630036099403a80470b6e09244fe88610d4a034c04d4063834e003400d8063000e14f4700848500ea037c06280dd1b4501d60d3800d00ea001a031c1a7001a02540034053834e00341b48006801b0034081806310b60034029819700c6042a029c06300a6042c42d405380c6216c006831900a604241d1806301f220bc09f86a710ba131c19640f980c606041008053021203e4031885d0822216207cc05302120e8c0318811101e09f40be405380c6216c0318109001a00c4029823d023a03e442f8369078220c208ec00d0062014c0cc41099076018e006806302070604077409f94ee0da453240918e421ca4642827b0299018e0c2800d034e06040818109012200c4031832102ce00fa031c3a3047a096c1d881a701320c846b1850700c617240b981a30e41018e0318922812304240d3800d0642059c01f8109034e00340d4823d04b606041d8832102ce0e8c04f809118fe032c0b9825b0762039c08e82730ed906a6081800d033302641d5853d084a3804306826f06760ce4204838b063606fc2fe83e3095104265c481038302069c006816700a6065c0818199021106961d0825b0762393c0d1c0e7066505ce04c865d0e5605cc7314199864200fa084c23d04b60e8c0488c7f013e0ec412d832105da1a94353865701cd027e1d8825b0122032c63f83a311d61dbc44381fd013e0a2c0848bf6832f02641f94103801a014c19088ef13fe092406787210e5209ec0d383a307623214081814d81ce0322081c26904c205344de40e7990a16dc06580d30239033e01289fa812332143528d85125a04fc475407586d22452031c3691259009e6e483611419) (ReplayFast.packedGroup 6 0xcd200cc03d003213041b98a23031221f200cc03d06e6120401d83af07460efc37086570dbe090c01f83f709fa00ac04280190362287201fc877108a0a94410403d8316001201dc367003e11b201bc369003d00d61ca803a805f15b41c184c9099e098c5fc8086804f09441d580f706aa094421340078682001a012c1530009007e0d3800680030004076401d82360e4200cc227007d003e23282f480130eec1598d8b001100360108e0b1281001601e800f000a003400c89fd06d20dcc4fb814713cd0036002803d001a27f41b4802f13ed003601e800f000a007c41d8a0111de00344c1893f003a27dc1cc83e709ae26ca00ec26918ea37244d980d913fe0d9c4f38d9d08ca035c15b82f5031a300c1c8889c800b003c01e801f003a00140134019898619445f386030032117c65884f8800b096c006802500be001446d8917094a245463482b1121e073c4714005898619445f3830705d20e8c12d886117ee1a943538083190a0cb419b833918fe1034002809d00320e3c04f402584b60084466802512be04f44b08369018e2562012c2c9056225840128934804f003c00f801d047a0e8c0068819104e202c219814110c22fdc35286a70e46017c42e85b70a16172200ec01f001e00f400e8027024e387416284b509b20c8401b8035008624541b4890e80870e8c430818917ee1a943538313190a195c3668c7f019638ec325804900f601c4036808f059a02043ee4035801a119417a8d9d0dda0ad415b818d022a048401a40379c3a00844b18959008e080c0c68888804f049c25a800d1032209c405885f10aa0a3c2e98bf7105e216c041803708ca0bd46ce82b5031a04541c887fe803b003c00f803d004e0034021801d08da11bc040875112290076021800d009e007404088ff06ce243c0c68357006a1a9404b401d94660d9c533839d073229ec00e89d0809f0e8c3c388db131a026c1b3899f073a265a021c021119a258c4a6807d126a010c1b9895e80870e641b38958804f007c01e800d1032212c413880b10be16e41b3828906e62154417839910b5007e0c2800f801e27ec00f8027001e00f402188ef076224fc132804f024e27dc1b489fd00ae058c4ff40578a5e17fc6c7818e809f13944f3813b06ce0dcc4ff89f705f627f2021c8ef127e280425c822d1a361cc404e86571b820302018cbe702c21c7200fc00f13f6009c007803d11de007c01889f718c2010a018c3b106d227f41a68cb30ada17fc4d989ff04c2058a00fc8ef0746059c1d8800d1402013c1df84e518ee27dc1b48dc913fa26cc02b80c1010602dc01b84d3006202a400f405d9a6a26ca027c6df190a380c37086570746091c06081bd00da01ec01fcc850b7209a40698178806f02b405b40279076003e00780371225003e013800f007a00dc01f804f00ba0ec41b481cf0ece233448a88e3002e070c48b404f847a0ec446682a5123100de053800e804f003c01e8037004e244a025c0a30989009e025804f00d201ac013806513b2049c4e1406586922982013c2c506e601946cf80270692278a035c26f047a096c1d881cb03ee0fac01284c50d4e29cc04e8a610cae0c641e483bb190229c431a835901060dcc21c854b0aea02f45168431053603ec05a817a80d3013c0b38069139e29840c08165058a0dcc19f8a7080d301a453a404f801a266a025c00d1336073c025804f1b3e019669d89ce809f0da4538404b801a266c1d8818114ea011c10188b2808f08f40234027804e2a4c1b98a3c804f0da40134037801e00f41908037007e013c0258d3b1a160d34487854b071a238a025c321006e013c1d1804b121e01940ac891880cb1b7c1fc8357125d013e0278321006e017602e8127121d01760c4830f11fd013e190803706d2012c65985ff1229012e11e83b1123206044408203008f13141a38232807f003446d4037847a0e8c0b3825b076200fc620818917ee1a94353830f0112021464286570d0631fc0658e3b009201ac09c807701a203340278d231c0a16e431984dd0fba017426a8abe801f00f40238859001a209c025880b006e1a9c40c8433001e2172025c80b001a209c11c80370d4a1a9c40c84330e5a1a1c05f814117ee08b4036806b0106021442f804b077a12c4032836910b614bc184404790b200f41d1880b008e13b4275834910aa0da442d80b91a75011e34b8bf710ba020c023806590aa049c1e7805381ea212a023c3ab0b7a0da41b3885b109614bc19c8cf506760e2c1cb829b051900f602989f500a6011c032800d06da0d8401e86570cba1cac122805f13ee0f9c0cd815f13e501960068825107a32941b78847108a18141b0883f06da20e42328d9d05ea38b415c82bb0dda06343fe81170419011e02989f500a6011c41d83b1074600341b7803d0cae1974370872b077e27ec00684e501aa09144fe82d5050207c2023c05313ea0e8c006836106de00f432a86570dc220ec1d883bf008e283c23f83e718c2287a023c3b109ca03544fe835f18c2280201ec03d008d015e32a8055990a1cb41818e0280a7014c02b805500ea003446e836d06c20dbc46c88df02be238202ac06500aa022c040818512ad022e0458a5d011a296402f813d14b502363018bed1395022e12d802514ba017c52d408180fa16e411e83a304b60ec44308e190d4a2fdc0618c850e5a)) (q (ReplayFast.packedGroup 6 0x5fc00080150106001c01a80190866009420b8055076a34d40348077002e01b201ac149001200d405b80eb0155005600c8015004900060bf8019086608f469b817f003210cc00180850002004c34a850700f100060428019010205fc00f819104420cac2a5800100e601d4034813f03fe1a94348825f030e00f2000c081003e088419580030342067c1158085077a093467f8485037615c40c580010c1e0aa42fd4079847a09342c886a70c7a01e413b40858102000c00f819d04da0cac2bb857b00e2093434a8cff0a0e12140e0814b0795020600c8033004a062c1db823d01020a94013408182fe00aa03fc06b03fa002a022c0430412011200ac01301b63772002c005002901f6002837680f700146a84079800a35aa03bc0050f1901d6002897880e7001454c4071800a29b2037c00514f901b6002893a80d700144e64069800a277a033c00514a90196002886280c700144e9405f800a281202ec00512cd01660028a8480af00145434055800a297a029c0051081013e0028874809b0014495404b800a2442024c00511e9011e002891a808b00144944043800a220a020c005100100fe002889e807b0014464403b800a22f201cc005128900de0028a1a806700145374031800a28aa017c005143100ae002895a804f00145344003800a000a012c00510ad00860028a6a802700140098a6c803f00140094019800a27e2006c3a50d2d002e00288b0800f09345c380f2800b00140bf80210016003400c801f000e009400480d4804b28340128458803f00140058021089a2804003c005031600640068021000e007c32a89f506c2382c013401f8e5a0c3402a8c13141e12e44a1401980160034010800707620e8c0028321003e00f400c8a01005e00c41df89ff049600ac33086650cae1c8c3408ddd0d2a172c49f89fb0f26020c2838485090e1384132833b02960a6c07185b108d210bc44e831b1aaa00ec4c140318dbe3214015c05d007d00662268018803f0034010800b000a178400c89ff000e09a42f0800b0762035c2a58d1d1a2a02743988345016d00660a4825119a6116c24d803901260adc1838dbd05e5003601080070762002c1d180050032003402080310682007c22c803300560efc01b86e080830034010800b000a113450040378e460912018c01900420352006c00704d200841d883a3000a062c01583bf083e003436f84b107722f9c68b402b89ca27ea006c00503160064010800707620e8c1df86df0dc2321439686571c06003401b802b01e2283a015c007074600c200cc021000e002c1d1802b09ca010400c8399140226cc0e883c88033008400c404187620e8c1df86df190a0d5c01b8e028057008401589fb007b0084005800500662802015c02113f6002c003802100560e541d883a3007a00641ab86550cfe1b7c390818d077e279c49f889d136627fc4c182e705ca03f40fc82d1026500f61cc8018806309a41d883bf083e1b7c2588dd9089100ae0028251089a334c297845b006200aa01bc3b107460efc36f872d18462e3c1a3894280430084003402f877a00ba012c361003d008612d8078800f20ec002817f030e062c0058007089a008401b885c80430014005844d047a0e8c01280211032127c42e82590b6e1b4c2258e5d17ee1a9435386ab090a141c04180d30d02052c19d88590ffe0a6c270848701c600ec413839f085e32fa01dc5b7036606b40da8217026204d40a2804501fe0f12012c00b02aa38541e4809d104e20643ff807f105d008621983a3004a32da003c00502fe062c0038005031600ec24f8127000a062c0bf8e1d004100ee11e83a310ce217a01cc25119a614bc1d58031067100de40c885302321b4a012c3ad10a9008640c885f047a0a9442c40079032013401c801f000e0d84031401993ce0d9c4fb400b800a05fc00589fd0032056c005895e8033216c005c037001600ec00c802106d2056c012403b80320da400f8826803300f4005801904ca0dbc01d8369007d00ee1d88243007500fe4fa812713ed006601f83b104860e8c12d8205003213141b4828b00ce02740248bf71bf201dc04480850ef607ba01fc36f1282049c1b48942807b0dbc429800b06d2049c42a4025930e049c012403b840a012a01cc829104a01644154027803e260a012c36f1309002e002817f001500661d8825b0529002e01c8a2f007a014c01c8019004a009c01d898106d2002a01dc02107620da400f89910f0a005a013c9e7027a28c200cc03900320da400f898c803300f4029803900320e8c002836f007e27b44f483bd004e13944d8804106d2027401d89ea807f014c1b78243000a09441d88039003208141b484c5013a28a41748111057a289c18c806f005500e6002817f007a00e40d38367001500e607a83b1007a0dcc00c83a3000a009401c8947143a1e7c132830f087e0db41df83bd00e601c450486df0dc23214064809d046e288401389bb1a6a284401dcd330af20f6c0ed403981ea00f41b9803902d226ba01cc23d01ea0ec401e837300320e8c1b3836d00721204141403992f625ac4b9830f06920efc148893c803300140bf8019007a00e44f988510982062201cc019007a0ebc01c895513de12f45244039803200f451683a306d2007c1d7898d0486253411382a509c9006600c817f000900ae1d583390072) (q (ReplayFast.packedGroup 5 0x12ac307800b0022314a001c003000e00640ce80050642007c000800d030a06045eb810f015e009c03d801d0016003c39380310586189c27184b1060d003600180070032007c000800d00f60544012802b009a00ca006c0090031001e0128005000e00540098019003e01c401382650019004e0038015000a063400c807f00260e94132816701d2002c035802101fa36dc6158603005200ca00ac015030a00aa00ac019003e001c0118070800f00040254005800a06340138181003e000403d800700920054004c4330141001e00f8071075200642198696800b019c0008007000a002c0c280090632007c01080710032009402584330412006c03086a7006600b426186508013000400380050016061400b800900420064019845500a9005e009803900a5002600180990002358c001853f0a560ba411240058002007c00180270012183c04c8005002e1b0c14d807b095602ec6ef875c800b007c01380090c1e11cc0028c4d002200bc024848f095631ca008c209008a01cc008804e8013010c01e803f00220102003c00700060004004801f00d203bc02c805f008e018c032802900ad001e0018007003e000401d802701de0164023801100c9001e001801f0002061401a803b02a200dc11e80ef04f2016402b800700c900d60008185000600d401dc0ef00bd00d601a8013007203bc032805d00c600ec028806e80a700d4005801900d600ac012805500a30ed40528d77084500c62238030805b0ea419640298752055a011c011004d00260048002803b01ec1f4806680130064004816b182e04140008027006a007c025822f00e10026004801d0046180c00f8d0a803b000404c80230c0600c400f8525077615ac30b84ab003a16c429a82a90bfa088c6a5802d057a014200ec6030a4a0eec2b585a9003a17f41108219044610040958d4b026d007615484630039008e292856b052e31ac1108219055210046a4401d8002063a007c02308ca003c6ce81850d0a00740054023803e000416284ab00f6002c02980230051014e02d82ad05e9008e00f8001001601ec255818f058a162c0368bbd18a6048c0118129186a30940bb8175055a01d46bf8c6317d601f4193805280db118400f800100da182a014c58b17b207345bf8bc9055a04bc5e68bd3005216a403e8bd480eb10143fa406d869a12ac0a780e280d302bc70a4061847e097413b86a5076e1314353865708e20ea425280e6807308fc1248048806f12d401c8267006d014e02f8057081e0162026c0070da500d6275803904ca014a00bc33b1b32330417a4015803e0132003c19d0d4a018435340018006007c0a98081077a) (ReplayFast.packedGroup 1 0xf80710032001400f80010006001c219800900f6063400585030041002600c8009000f000c00c801f000206140c0802700f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20889 : (runProg 6 (evenMask 217) (s20889,get4 s20889 0) p20889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h72 h76 h80 h88 h92 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s20889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5203 u79 79) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1422,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1422,Z1422⟩,⟨(R u113 Z2550 113),(R Z7513 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3292⟩,⟨⟨Z455,(R (R Z5318 u38 38) u102 102),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5841,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2720 113),Z3512⟩,⟨⟨Z953,Z5466,Z953,Z953⟩,⟨(R u103 Z2020 103),(R Z6372 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u113 Z2933 113),Z3813⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5598 u96 96),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z2313 109),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3047,Z4423⟩⟩,⟨⟨⟨Z35,(R Z5232 u79 79),Z35,Z35⟩,⟨(R u93 Z1489 93),(R Z5750 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2587 49),(R Z7556 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3326⟩,⟨⟨Z525,(R (R Z5373 u38 38) u102 102),Z525,Z525⟩,⟨(R Z1759 u102 102),(R (R Z5960 u68 68) u71 71),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2775,Z3596⟩,⟨⟨Z993,Z5493,Z993,Z993⟩,⟨Z2136,(R Z6500 u92 92),Z2136,Z2136⟩,Z2973,Z3873⟩,⟨⟨(R u93 Z1287 93),(R (R Z5624 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2332 45),(R (R Z6833 u68 68) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3074 u64 64),(R Z4543 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1505 29),Z5777,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2628,(R Z7699 u92 92),Z2628,Z2628⟩,Z3380⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5403 u112 112),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u103 Z1810 103),(R Z6016 u68 68),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u103 Z2819 103),Z3645⟩,⟨⟨(R u29 Z1044 29),(R Z5535 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,Z2994,(R (R (R Z4217 u38 38) u79 79) u102 102)⟩,⟨⟨(R Z1355 u92 92),Z5666,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4593 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5292 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5803 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2668,Z7761,Z2668,Z2668⟩,Z3462⟩,⟨⟨Z906,Z5440,Z906,Z906⟩,⟨(R u44 Z1833 44),(R Z6164 u71 71),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2852,Z3759⟩,⟨⟨(R u88 Z1122 88),(R (R Z5557 u38 38) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z2243 44),Z6660,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3023,Z4310⟩,⟨⟨Z1384,(R Z5701 u112 112),Z1384,Z1384⟩,⟨(R u113 Z2514 113),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3211,(R (R Z4619 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5212 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1431,(R Z5735 u96 96),Z1431,Z1431⟩,⟨(R u113 Z2554 113),(R Z7519 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u14 Z476 14),(R (R Z5331 u38 38) u102 102),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5847,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2738,Z3559⟩,⟨⟨Z960,Z5471,Z960,Z960⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z6412,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,Z2947,Z3829⟩,⟨⟨(R u88 Z1240 88),(R (R Z5603 u96 96) u112 112),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2317 109),(R Z6793 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3051,(R (R Z4434 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5243 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1493 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2591 49),(R Z7582 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3337⟩,⟨⟨(R u76 Z541 76),Z5378,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1763 u102 102),(R Z5980 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2783 u102 102),Z3616⟩,⟨⟨Z1003,(R Z5500 u112 112),Z1003,Z1003⟩,⟨(R u44 Z2152 44),(R Z6515 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2979,Z3878⟩,⟨⟨Z1315,(R Z5643 u112 112),Z1315,Z1315⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6839 u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3089,(R (R Z4553 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5267 u79 79) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1509 29),Z5783,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2648,(R Z7718 u92 92),Z2648,Z2648⟩,Z3412⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5410 u112 112),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1821,(R (R Z6027 u64 64) u68 68),Z1821,Z1821⟩,(R u103 Z2827 103),Z3663⟩,⟨⟨(R u93 Z1076 93),(R Z5540 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,Z2998,(R Z4250 u79 79)⟩,⟨⟨(R Z1359 u92 92),Z5671,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2496 49),(R (R Z6987 u70 70) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3181 u64 64),(R (R Z4598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5296 u79 79),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1569 29),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2674,Z7789,Z2674,Z2674⟩,Z3467⟩,⟨⟨Z924,Z5450,Z924,Z924⟩,⟨Z1837,Z6244,Z1837,Z1837⟩,(R u88 Z2870 88),Z3764⟩,⟨⟨Z1160,Z5568,Z1160,Z1160⟩,⟨(R u44 Z2248 44),Z6676,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3030,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z1406,(R Z5710 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2521 113),Z7285,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3237,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5220 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1468 29),(R Z5740 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2558 113),(R Z7531 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3317⟩,⟨⟨(R u76 Z488 76),(R (R Z5343 u38 38) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1733 u38 38),Z5852,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2752,Z3572⟩,⟨⟨Z983,(R (R (R Z5476 u38 38) u102 102) u112 112),Z983,Z983⟩,⟨(R (R Z2051 u38 38) u39 39),Z6428,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,Z2962,Z3849⟩,⟨⟨Z1254,Z5615,Z1254,Z1254⟩,⟨(R u109 Z2321 109),(R Z6801 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3056,Z4503⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5252 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1497 93),(R (R Z5759 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2605 113),(R Z7622 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3352⟩,⟨⟨(R u76 Z548 76),(R (R (R Z5385 u38 38) u102 102) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1789,(R Z5992 u68 68),Z1789,Z1789⟩,Z2787,Z3620⟩,⟨⟨(R Z1011 u24 24),(R (R Z5512 u38 38) u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2180,(R Z6524 u92 92),Z2180,Z2180⟩,Z2985,Z3882⟩,⟨⟨Z1322,(R Z5653 u96 96),Z1322,Z1322⟩,⟨(R u45 Z2386 45),(R (R Z6848 u68 68) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R (R Z3102 u92 92) u108 108),Z4562⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5276 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1535 93),Z5788,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2652,(R Z7725 u92 92),Z2652,Z2652⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5425,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,(R (R Z6060 u70 70) u92 92),Z1825,Z1825⟩,Z2831,Z3726⟩,⟨⟨Z1091,Z5545,Z1091,Z1091⟩,⟨Z2233,(R Z6599 u64 64),Z2233,Z2233⟩,Z3008,Z4266⟩,⟨⟨Z1369,(R (R Z5679 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u49 Z2502 49),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3197,(R (R (R Z4603 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨Z314,(R Z5301 u79 79),Z314,Z314⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5811 u38 38) u102 102),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2678,Z7835,Z2678,Z2678⟩,Z3493⟩,⟨⟨Z930,(R Z5457 u96 96),Z930,Z930⟩,⟨(R (R Z1867 u68 68) u104 104),Z6272,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2877,Z3773⟩,⟨⟨(R Z1170 u24 24),Z5573,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2256 44),Z6684,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3034,Z4373⟩,⟨⟨(R Z1410 u92 92),(R Z5715 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z7352 u64 64) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3246,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5226 u38 38) u79 79) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1484 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R Z7543 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3321⟩,⟨⟨(R u76 Z501 76),(R Z5358 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1737 u38 38),(R Z5866 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2764,Z3585⟩,⟨⟨Z988,(R (R Z5480 u38 38) u102 102),Z988,Z988⟩,⟨(R u109 Z2110 109),Z6444,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2968,Z3860⟩,⟨⟨(R u29 Z1267 29),(R (R (R Z5620 u38 38) u102 102) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2325 109),(R Z6812 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u44 Z3066 44),(R Z4525 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5258 u79 79) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1501 29),Z5772,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2615 113),(R Z7688 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5389 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1799,(R Z6008 u68 68),Z1799,Z1799⟩,Z2796,Z3637⟩,⟨⟨Z1019,Z5526,Z1019,Z1019⟩,⟨(R Z2185 u108 108),Z6536,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2989,(R Z4190 u79 79)⟩,⟨⟨Z1330,(R Z5659 u96 96),Z1330,Z1330⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6873 u64 64) u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4577⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5281 u38 38) u79 79) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1555 29),(R (R Z5799 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2660,(R Z7733 u104 104),Z2660,Z2660⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5433,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1829 44),(R Z6092 u70 70),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2840,Z3735⟩,⟨⟨Z1114,(R (R Z5553 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z2238 u108 108),(R Z6616 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3016,(R Z4294 u112 112)⟩,⟨⟨Z1380,Z5694,Z1380,Z1380⟩,⟨(R u113 Z2508 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3206,(R (R Z4614 u38 38) u102 102)⟩⟩,⟨⟨⟨Z406,(R Z5308 u79 79),Z406,Z406⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5815 u38 38) u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2708 113),(R Z7847 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3503⟩,⟨⟨Z934,(R Z5461 u96 96),Z934,Z934⟩,⟨(R (R Z1894 u38 38) u39 39),Z6350,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R Z2887 u104 104),Z3795⟩,⟨⟨(R u88 Z1183 88),(R Z5579 u112 112),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z2297 45),(R Z6707 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3042,Z4393⟩,⟨⟨Z1415,(R (R (R (R Z5720 u38 38) u96 96) u102 102) u112 112),Z1415,Z1415⟩,⟨(R u49 Z2530 49),(R Z7493 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3260,(R Z5194 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5205 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1424,(R Z5732 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2551 113),(R (R Z7514 u92 92) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3295⟩,⟨⟨Z459,(R Z5322 u112 112),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5844 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2731,Z3528⟩,⟨⟨Z954,Z5467,Z954,Z954⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6399 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u113 Z2934 113),Z3823⟩,⟨⟨(R u88 Z1234 88),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2314 109),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3048,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5234 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1490 93),(R Z5751 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2588 49),Z7559,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3327⟩,⟨⟨Z529,Z5375,Z529,Z529⟩,⟨(R Z1760 u102 102),(R Z5968 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2778,Z3613⟩,⟨⟨Z997,Z5497,Z997,Z997⟩,⟨(R u44 Z2140 44),(R (R Z6504 u92 92) u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z2975,Z3874⟩,⟨⟨(R u93 Z1293 93),(R Z5633 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6834 u68 68) u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3079,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5264 u79 79) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5778,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2645,(R (R Z7704 u64 64) u92 92),Z2645,Z2645⟩,Z3382⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5404,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1815,(R Z6019 u68 68),Z1815,Z1815⟩,(R u103 Z2821 103),Z3647⟩,⟨⟨(R u29 Z1050 29),(R Z5536 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z2197 44),(R Z6567 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2995,(R (R (R Z4218 u38 38) u79 79) u102 102)⟩,⟨⟨(R Z1356 u92 92),Z5668,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2492 49),(R (R Z6951 u70 70) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4594 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5293 u79 79) u112 112),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1566 29),(R (R Z5804 u38 38) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2669,(R Z7762 u64 64),Z2669,Z2669⟩,Z3463⟩,⟨⟨Z907,(R (R Z5445 u38 38) u102 102),Z907,Z907⟩,⟨Z1834,Z6184,Z1834,Z1834⟩,(R (R Z2862 u24 24) u64 64),Z3761⟩,⟨⟨(R u88 Z1134 88),(R (R Z5558 u38 38) u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2244 44),Z6664,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3026,Z4314⟩,⟨⟨Z1385,Z5702,Z1385,Z1385⟩,⟨(R u113 Z2515 113),(R Z7165 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3233 u64 64),Z4649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5213 u38 38) u79 79) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1437 u12 12),(R Z5736 u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2555 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u14 Z477 14),Z5333,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5848,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2743,Z3563⟩,⟨⟨Z967,Z5472,Z967,Z967⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z6416,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,Z2953,Z3830⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5607 u96 96),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2318 109),(R (R Z6795 u68 68) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3052,(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5246 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1494 93),(R (R (R Z5756 u38 38) u102 102) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2602 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3339⟩,⟨⟨(R u76 Z542 76),Z5379,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1765,(R (R Z5986 u68 68) u92 92),Z1765,Z1765⟩,(R Z2784 u102 102),Z3617⟩,⟨⟨Z1004,(R Z5501 u112 112),Z1004,Z1004⟩,⟨Z2170,(R Z6516 u92 92),Z2170,Z2170⟩,Z2982,Z3879⟩,⟨⟨Z1316,(R Z5644 u112 112),Z1316,Z1316⟩,⟨(R u109 Z2361 109),(R (R Z6840 u68 68) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3099 u108 108),(R (R Z4554 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5268 u38 38) u79 79) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5785,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2649,(R Z7720 u92 92),Z2649,Z2649⟩,Z3413⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5421,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1822,(R (R Z6028 u64 64) u68 68),Z1822,Z1822⟩,Z2828,Z3689⟩,⟨⟨(R u93 Z1077 93),(R Z5541 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2229,Z6588,Z2229,Z2229⟩,Z2999,Z4257⟩,⟨⟨Z1360,(R (R Z5673 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u49 Z2497 49),(R (R (R Z6991 u64 64) u70 70) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3182 u64 64),(R (R Z4599 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z5297 u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1590 93),(R (R (R Z5808 u38 38) u102 102) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2675,(R Z7810 u104 104),Z2675,Z2675⟩,Z3488⟩,⟨⟨Z926,Z5452,Z926,Z926⟩,⟨(R u44 Z1838 44),(R Z6252 u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2871,Z3765⟩,⟨⟨Z1165,Z5569,Z1165,Z1165⟩,⟨(R u44 Z2250 44),Z6680,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3031,Z4341⟩,⟨⟨(R Z1407 u92 92),(R Z5711 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2522,(R Z7286 u64 64),Z2522,Z2522⟩,Z3242,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5221 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1473 29),(R Z5741 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2574,(R Z7540 u104 104),Z2574,Z2574⟩,Z3318⟩,⟨⟨(R u76 Z489 76),(R Z5347 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1734 u38 38),Z5857,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2757 u38 38),Z3575⟩,⟨⟨Z984,(R (R Z5477 u38 38) u102 102),Z984,Z984⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z6432,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,Z2964,Z3854⟩,⟨⟨(R u29 Z1255 29),Z5616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2322 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u44 Z3060 44),(R (R (R Z4517 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5253 u79 79) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1498 93),(R (R Z5760 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2612 113),Z7625,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3353⟩,⟨⟨(R Z564 u79 79),(R (R Z5386 u38 38) u102 102),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u103 Z1796 103),(R Z5996 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2789,Z3632⟩,⟨⟨Z1013,(R Z5521 u96 96),Z1013,Z1013⟩,⟨Z2182,(R Z6528 u92 92),Z2182,Z2182⟩,Z2986,Z3884⟩,⟨⟨Z1323,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1323,Z1323⟩,⟨(R u45 Z2394 45),(R (R Z6855 u64 64) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3103 u92 92) u108 108),Z4563⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5278 u38 38) u79 79) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5796 u38 38) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2653,(R (R Z7726 u64 64) u92 92),Z2653,Z2653⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5427,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1826 44),(R (R Z6072 u70 70) u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u103 Z2832 103),Z3729⟩,⟨⟨Z1095,Z5547,Z1095,Z1095⟩,⟨Z2235,(R Z6600 u64 64),Z2235,Z2235⟩,Z3009,(R Z4270 u96 96)⟩,⟨⟨Z1370,(R Z5688 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2505 49),(R Z7022 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3200,(R (R Z4606 u38 38) u102 102)⟩⟩,⟨⟨⟨Z317,(R Z5302 u79 79),Z317,Z317⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5812 u38 38) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2679,(R Z7836 u64 64),Z2679,Z2679⟩,Z3495⟩,⟨⟨Z931,(R Z5458 u96 96),Z931,Z931⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6284,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,(R u88 Z2879 88),Z3774⟩,⟨⟨(R Z1172 u24 24),Z5574,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2259 44),(R Z6688 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3035,(R Z4378 u96 96)⟩,⟨⟨(R Z1411 u92 92),(R Z5716 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2526 49),(R Z7361 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3247,(R Z4694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5228 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1485 93),(R (R Z5746 u96 96) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R Z7544 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3323⟩,⟨⟨(R Z510 u78 78),Z5359,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1752,(R Z5867 u112 112),Z1752,Z1752⟩,Z2769,Z3586⟩,⟨⟨Z989,(R Z5489 u112 112),Z989,Z989⟩,⟨(R u109 Z2115 109),(R Z6447 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2969,Z3861⟩,⟨⟨Z1278,(R (R Z5621 u38 38) u102 102),Z1278,Z1278⟩,⟨(R u109 Z2326 109),(R (R Z6817 u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3067,(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5259 u38 38) u79 79) u96 96) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1502 29),Z5773,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2616 113),(R Z7691 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5397,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,(R Z6011 u68 68),Z1800,Z1800⟩,Z2815,Z3639⟩,⟨⟨(R u88 Z1022 88),(R Z5527 u112 112),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2186 u108 108),(R Z6540 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2990,(R Z4197 u79 79)⟩,⟨⟨Z1341,(R Z5660 u96 96),Z1341,Z1341⟩,⟨(R u109 Z2420 109),(R Z6876 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u45 (R u29 Z3124 29) 45),Z4578⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z5282 u38 38) u79 79) u102 102),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5800 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2662,Z7735,Z2662,Z2662⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5434 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R (R Z6128 u71 71) u92 92),Z1830,Z1830⟩,Z2841,Z3741⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z5554 u38 38) u102 102) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2239 u108 108),(R Z6620 u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3018,Z4298⟩,⟨⟨Z1381,Z5697,Z1381,Z1381⟩,⟨(R u113 Z2510 113),(R (R Z7087 u71 71) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3207,(R (R Z4615 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5310 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5816 u38 38) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2713 113),(R Z7848 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3505⟩,⟨⟨Z936,(R Z5462 u96 96),Z936,Z936⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6358 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u49 Z2895 49),Z3797⟩,⟨⟨(R Z1200 u71 71),Z5581,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u45 Z2300 45),(R Z6711 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3043,Z4397⟩,⟨⟨Z1417,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1417,Z1417⟩,⟨(R u49 Z2531 49),Z7495,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3261,(R Z5196 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5208 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1426,(R (R Z5733 u96 96) u112 112),Z1426,Z1426⟩,⟨(R u113 Z2552 113),(R Z7516 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3301⟩,⟨⟨(R u14 Z465 14),Z5323,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5845 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2734,Z3531⟩,⟨⟨Z957,Z5469,Z957,Z957⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R Z6406 u92 92),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,Z2942,Z3826⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z5601 u96 96),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u109 Z2315 109),(R Z6766 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3049,Z4429⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5236 u79 79) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1491 93),(R Z5752 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2589 49),(R Z7560 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3333⟩,⟨⟨Z531,Z5376,Z531,Z531⟩,⟨(R Z1761 u102 102),(R Z5974 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2781 u102 102),Z3614⟩,⟨⟨Z998,Z5498,Z998,Z998⟩,⟨(R u44 Z2150 44),(R Z6510 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2976,Z3875⟩,⟨⟨Z1304,Z5634,Z1304,Z1304⟩,⟨(R u45 Z2335 45),(R (R Z6836 u68 68) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3080,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5265 u79 79) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1507 29),(R Z5779 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2646,(R (R Z7709 u92 92) u104 104),Z2646,Z2646⟩,Z3384⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5408 u112 112),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1818,(R Z6020 u68 68),Z1818,Z1818⟩,Z2822,Z3649⟩,⟨⟨(R u29 Z1056 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z2198 44),(R Z6572 u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2996,(R (R (R Z4219 u38 38) u79 79) u102 102)⟩,⟨⟨(R Z1357 u92 92),Z5669,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2493 49),(R Z6954 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3158,(R (R Z4595 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z5294 u79 79),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u29 Z1567 29),(R (R Z5805 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2671,(R Z7767 u64 64),Z2671,Z2671⟩,Z3464⟩,⟨⟨Z908,Z5447,Z908,Z908⟩,⟨(R u44 Z1835 44),(R Z6192 u92 92),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2865 u24 24) u64 64),Z3762⟩,⟨⟨(R Z1146 u70 70),Z5566,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u44 Z2245 44),Z6668,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3028,(R Z4325 u96 96)⟩,⟨⟨Z1401,Z5704,Z1401,Z1401⟩,⟨(R u113 Z2517 113),(R (R Z7166 u64 64) u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3234 u64 64),Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5215 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1438 u12 12),(R Z5737 u96 96),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2556 113),(R Z7523 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u14 Z478 14),(R Z5335 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2747,Z3564⟩,⟨⟨Z979,(R (R Z5474 u38 38) u102 102),Z979,Z979⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z6420 u104 104),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,Z2958,Z3847⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5608 u38 38) u102 102),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 Z2319 109),(R (R Z6798 u68 68) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3054,(R Z4493 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5247 u79 79) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1495 93),(R (R Z5757 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2603 113),(R Z7596 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3341⟩,⟨⟨(R u76 Z546 76),Z5380,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1787 u39 39),(R (R Z5987 u68 68) u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2785 u102 102),Z3618⟩,⟨⟨Z1005,Z5506,Z1005,Z1005⟩,⟨Z2171,(R Z6520 u92 92),Z2171,Z2171⟩,Z2983,Z3880⟩,⟨⟨Z1317,(R Z5645 u112 112),Z1317,Z1317⟩,⟨(R u45 Z2383 45),(R Z6842 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3100 u92 92),(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5270 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1531 93),Z5786,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2650,(R (R Z7722 u64 64) u92 92),Z2650,Z2650⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5422 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1823 44),(R Z6036 u70 70),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u103 Z2829 103),Z3690⟩,⟨⟨(R u93 Z1082 93),(R (R Z5542 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2230,Z6592,Z2230,Z2230⟩,Z3005,Z4258⟩,⟨⟨Z1362,(R (R (R Z5675 u38 38) u102 102) u112 112),Z1362,Z1362⟩,⟨(R u49 Z2498 49),(R Z6996 u70 70),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3195,(R (R (R Z4601 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z5299 u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1592 93),(R (R (R Z5809 u38 38) u102 102) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2676,(R (R Z7811 u64 64) u104 104),Z2676,Z2676⟩,Z3489⟩,⟨⟨Z927,(R Z5454 u96 96),Z927,Z927⟩,⟨Z1847,Z6256,Z1847,Z1847⟩,(R u88 Z2873 88),Z3767⟩,⟨⟨Z1167,Z5570,Z1167,Z1167⟩,⟨(R u44 Z2253 44),Z6682,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3032,Z4357⟩,⟨⟨(R Z1408 u92 92),(R Z5713 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2523 49),(R Z7312 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3243,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5223 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1474 29),(R Z5742 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2575,(R Z7541 u104 104),Z2575,Z2575⟩,Z3319⟩,⟨⟨(R u76 Z499 76),Z5353,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1735 u38 38),Z5860,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2759 u38 38),Z3581⟩,⟨⟨Z985,(R (R Z5478 u38 38) u102 102),Z985,Z985⟩,⟨(R (R Z2056 u8 8) u38 38),Z6436,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,Z2965,Z3855⟩,⟨⟨(R u29 Z1261 29),(R (R Z5618 u38 38) u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2323 109),(R (R Z6807 u68 68) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3061,(R (R (R Z4518 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5255 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1499 93),Z5768,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2613 113),(R Z7626 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5387 u38 38) u102 102),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u103 Z1797 103),(R (R Z6000 u68 68) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2792,Z3633⟩,⟨⟨(R Z1015 u24 24),(R (R Z5523 u38 38) u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z2183 u108 108),(R (R Z6531 u64 64) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2987,Z3885⟩,⟨⟨Z1327,(R Z5656 u96 96),Z1327,Z1327⟩,⟨(R u45 Z2395 45),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3104 u92 92) u108 108),Z4565⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5279 u38 38) u79 79) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1553,(R (R (R Z5797 u38 38) u102 102) u112 112),Z1553,Z1553⟩,⟨Z2654,(R (R Z7729 u64 64) u92 92),Z2654,Z2654⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5429,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1827 44),(R Z6080 u70 70),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u103 Z2833 103),Z3732⟩,⟨⟨Z1101,Z5548,Z1101,Z1101⟩,⟨(R Z2236 u108 108),(R Z6608 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3011,(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z1374,Z5689,Z1374,Z1374⟩,⟨(R u113 Z2506 113),(R Z7028 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3201,(R (R Z4610 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5304 u79 79) u112 112),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5813 u38 38) u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2680,Z7844,Z2680,Z2680⟩,Z3498⟩,⟨⟨Z932,(R (R Z5459 u96 96) u112 112),Z932,Z932⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6288,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,(R u88 Z2881 88),Z3793⟩,⟨⟨(R u88 Z1179 88),Z5576,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6696,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3037,(R (R Z4385 u38 38) u102 102)⟩,⟨⟨Z1412,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2527 49),Z7390,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3258,(R Z4696 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5229 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1486 93),(R Z5747 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3324⟩,⟨⟨Z512,(R (R (R Z5364 u38 38) u96 96) u102 102),Z512,Z512⟩,⟨Z1753,Z5869,Z1753,Z1753⟩,Z2771,Z3589⟩,⟨⟨Z991,Z5490,Z991,Z991⟩,⟨(R u109 Z2121 109),(R Z6448 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2970,Z3866⟩,⟨⟨(R u93 Z1281 93),(R (R Z5622 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2328 109),(R (R Z6829 u68 68) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u44 Z3068 44),(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z5261 u79 79) u96 96),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5775,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2617 113),(R Z7694 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3373⟩,⟨⟨(R u14 Z688 14),(R Z5398 u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u103 Z1808 103),(R Z6012 u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2816 103),Z3641⟩,⟨⟨(R u88 Z1028 88),Z5529,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2187,Z6548,Z2187,Z2187⟩,Z2991,(R Z4198 u79 79)⟩,⟨⟨Z1353,(R Z5662 u96 96),Z1353,Z1353⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6877 u64 64) u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4579⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z5283 u38 38) u79 79) u102 102),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1557 29),(R (R Z5801 u38 38) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2663,(R Z7740 u64 64),Z2663,Z2663⟩,Z3458⟩,⟨⟨Z883,Z5436,Z883,Z883⟩,⟨Z1831,(R Z6136 u71 71),Z1831,Z1831⟩,Z2843,Z3756⟩,⟨⟨(R Z1117 u24 24),(R (R Z5555 u38 38) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2240 u108 108),(R Z6624 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3020,Z4302⟩,⟨⟨Z1382,(R Z5699 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2511 113),(R (R Z7094 u64 64) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3208,(R (R Z4617 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5311 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5838 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2714 113),Z3506⟩,⟨⟨Z941,(R Z5463 u96 96),Z941,Z941⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2921 113),Z3799⟩,⟨⟨(R u88 Z1228 88),Z5588,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z2304 45),(R Z6712 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3044,Z4409⟩,⟨⟨Z1418,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1418,Z1418⟩,⟨(R u49 Z2532 49),(R Z7500 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3263,(R (R Z5197 u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5210 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1428,(R Z5734 u96 96),Z1428,Z1428⟩,⟨(R u113 Z2553 113),(R Z7517 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3312 u96 96)⟩,⟨⟨(R u14 Z466 14),Z5325,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5846 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2736,Z3536⟩,⟨⟨Z959,Z5470,Z959,Z959⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R Z6408 u92 92),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,Z2946,Z3827⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5602 u96 96),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2316 109),(R Z6770 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3050,(R (R Z4433 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5238 u38 38) u79 79) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1492 93),(R (R Z5754 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2590 49),(R Z7563 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3335⟩,⟨⟨(R Z536 u12 12),(R Z5377 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1762,(R Z5978 u68 68),Z1762,Z1762⟩,Z2782,Z3615⟩,⟨⟨Z999,(R Z5499 u112 112),Z999,Z999⟩,⟨(R u44 Z2151 44),(R Z6512 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2978,Z3877⟩,⟨⟨Z1307,(R Z5638 u112 112),Z1307,Z1307⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3083,(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5266 u79 79) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5780 u112 112),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2647,(R (R (R Z7711 u64 64) u92 92) u104 104),Z2647,Z2647⟩,Z3385⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5409 u112 112),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u44 Z1820 44),(R Z6024 u68 68),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u103 Z2823 103),Z3651⟩,⟨⟨(R u93 Z1070 93),(R Z5539 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2199 44),Z6580,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2997,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1358,Z5670,Z1358,Z1358⟩,⟨(R u49 Z2494 49),(R (R Z6958 u64 64) u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3180 u64 64),(R (R Z4597 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5295 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1568 29),(R (R Z5806 u38 38) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2672,(R (R Z7775 u64 64) u104 104),Z2672,Z2672⟩,Z3465⟩,⟨⟨Z920,Z5448,Z920,Z920⟩,⟨(R u44 Z1836 44),(R Z6204 u104 104),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2867,Z3763⟩,⟨⟨Z1148,(R Z5567 u112 112),Z1148,Z1148⟩,⟨(R u44 Z2247 44),(R Z6672 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3029,(R (R Z4333 u38 38) u102 102)⟩,⟨⟨Z1404,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2519 113),(R Z7207 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3235 u64 64),Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5219 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1439 u12 12),(R Z5739 u96 96),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2557 113),(R Z7530 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z483 u12 12),Z5342,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,Z5851,Z1712,Z1712⟩,Z2749,Z3566⟩,⟨⟨Z980,(R (R Z5475 u38 38) u102 102),Z980,Z980⟩,⟨Z2047,Z6426,Z2047,Z2047⟩,Z2959,Z3848⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z5611,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u109 Z2320 109),(R Z6800 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u44 Z3055 44),Z4499⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5249 u38 38) u79 79) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1496 93),(R (R Z5758 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2604 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3351⟩,⟨⟨(R u76 Z547 76),(R (R Z5384 u38 38) u102 102),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1788 u39 39),(R (R Z5988 u68 68) u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2786 u102 102),Z3619⟩,⟨⟨Z1009,Z5508,Z1009,Z1009⟩,⟨Z2179,(R Z6523 u92 92),Z2179,Z2179⟩,Z2984,Z3881⟩,⟨⟨Z1321,Z5647,Z1321,Z1321⟩,⟨(R u45 Z2385 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3101 u92 92) u108 108),Z4561⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5275 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1533 93),Z5787,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2651,(R Z7724 u92 92),Z2651,Z2651⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5424,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R Z6052 u70 70),Z1824,Z1824⟩,(R u103 Z2830 103),Z3691⟩,⟨⟨(R u93 Z1083 93),Z5544,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2232,Z6596,Z2232,Z2232⟩,Z3006,Z4262⟩,⟨⟨Z1368,(R (R Z5676 u38 38) u102 102),Z1368,Z1368⟩,⟨(R u49 Z2499 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3196,(R (R (R Z4602 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5300 u79 79),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1594 93),(R (R (R Z5810 u38 38) u102 102) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2677,(R (R Z7816 u64 64) u104 104),Z2677,Z2677⟩,Z3491⟩,⟨⟨Z929,(R (R (R Z5455 u38 38) u96 96) u102 102),Z929,Z929⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6260,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,(R u88 Z2875 88),Z3771⟩,⟨⟨(R Z1169 u24 24),Z5571,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2254 44),Z6683,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3033,Z4361⟩,⟨⟨(R Z1409 u92 92),(R Z5714 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2524 49),Z7323,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3244,Z4681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5224 u79 79) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5744 u96 96) u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2576 49),(R Z7542 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3320⟩,⟨⟨(R u76 Z500 76),(R (R Z5354 u38 38) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1736,(R Z5863 u112 112),Z1736,Z1736⟩,Z2762,Z3582⟩,⟨⟨Z986,(R (R Z5479 u38 38) u102 102),Z986,Z986⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,Z2967,Z3857⟩,⟨⟨(R u29 Z1266 29),(R (R Z5619 u38 38) u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2324 109),(R Z6809 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u44 Z3062 44),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5257 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1500,Z5770,Z1500,Z1500⟩,⟨(R u113 Z2614 113),(R Z7629 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3357⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R Z5388 u38 38) u102 102),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,⟨(R u103 Z1798 103),(R Z6006 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2794,Z3635⟩,⟨⟨(R u88 Z1016 88),Z5525,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z2184 u108 108),(R (R Z6532 u64 64) u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2988,Z3886⟩,⟨⟨Z1328,(R (R Z5658 u96 96) u112 112),Z1328,Z1328⟩,⟨(R u45 Z2398 45),(R Z6869 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u45 (R u29 Z3115 29) 45),Z4567⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5280 u38 38) u79 79) u102 102) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1554 29),(R (R Z5798 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2659,(R (R Z7731 u64 64) u92 92),Z2659,Z2659⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z6084 u70 70),Z1828,Z1828⟩,Z2835,Z3733⟩,⟨⟨Z1105,(R (R Z5552 u38 38) u102 102),Z1105,Z1105⟩,⟨(R Z2237 u108 108),(R Z6612 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3012,Z4286⟩,⟨⟨Z1376,Z5691,Z1376,Z1376⟩,⟨(R u113 Z2507 113),(R Z7029 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3205,(R (R Z4611 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z5307 u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5814 u38 38) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),Z7846,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3500⟩,⟨⟨Z933,(R Z5460 u96 96),Z933,Z933⟩,⟨Z1871,(R Z6292 u64 64),Z1871,Z1871⟩,(R u88 Z2884 88),Z3794⟩,⟨⟨(R u88 Z1181 88),(R Z5578 u112 112),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6704,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3038,(R (R Z4386 u38 38) u102 102)⟩,⟨⟨Z1414,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2528 49),(R Z7490 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3259,(R Z4706 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5231 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1487 93),(R Z5749 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2586 49),Z7552,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3325⟩,⟨⟨Z524,(R (R Z5368 u96 96) u112 112),Z524,Z524⟩,⟨Z1754,(R (R Z5956 u68 68) u70 70),Z1754,Z1754⟩,Z2773,Z3591⟩,⟨⟨Z992,Z5492,Z992,Z992⟩,⟨(R u109 Z2122 109),(R Z6496 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2972,Z3868⟩,⟨⟨(R u93 Z1286 93),(R (R Z5623 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2330 45),(R (R Z6830 u68 68) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u44 Z3072 44),(R Z4541 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5262 u79 79) u96 96),Z88,Z88⟩,⟨(R u29 Z1504 29),Z5776,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2626,(R (R Z7696 u64 64) u92 92),Z2626,Z2626⟩,Z3375⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5399,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u103 Z1809 103),(R Z6015 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2818,Z3642⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R (R Z5533 u38 38) u96 96) u102 102),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z2188 u108 108),Z6552,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2992,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨(R Z1354 u92 92),(R (R Z5663 u38 38) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6880 u64 64) u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 (R u93 Z3147 93) 109),Z4587⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5284 u38 38) u79 79) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1564 29),(R (R (R Z5802 u38 38) u102 102) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2665,(R (R Z7747 u64 64) u104 104),Z2665,Z2665⟩,Z3460⟩,⟨⟨Z894,Z5437,Z894,Z894⟩,⟨(R u44 Z1832 44),(R Z6148 u71 71),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2846,Z3758⟩,⟨⟨(R Z1119 u24 24),(R (R Z5556 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,Z3021,Z4306⟩,⟨⟨Z1383,(R Z5700 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2512 113),(R (R (R Z7127 u64 64) u71 71) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3209,(R (R Z4618 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z5312 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2719 113),Z3508⟩,⟨⟨Z943,(R (R Z5464 u38 38) u102 102),Z943,Z943⟩,⟨(R u103 Z2015 103),(R Z6370 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2928 113),Z3800⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5593 u112 112),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6726 u68 68) u70 70),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3046,Z4413⟩,⟨⟨Z1420,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1420,Z1420⟩,⟨(R u113 Z2549 113),(R Z7512 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3291,(R (R (R Z5199 u38 38) u79 79) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20889 ok20889)
