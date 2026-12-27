import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 8560027917512914272268) (lf 57349)) (node (lf 128105521160329) (lf 864791188510081078) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 9298167911833444024360) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 698139315632504846) (lf 16443547813) (lf 16443547813))) (node (node (lf 598025) (lf 3228009) (lf 891794095985967124) (lf 598025)) (node (lf 925761) (lf 1008923977362178134) (lf 925761) (lf 925761)) (node (lf 8707854109071898132620) (lf 7896026214343152943150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 882795697320525860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 107213658325022) (lf 8707746009480191049784) (lf 12147925139)) (node (lf 31339772813353) (lf 9371864809538799108124) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254295) (lf 7896071254737473241142) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329300533) (lf 1107993270875504708) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1466531) (lf 878307491996762156) (lf 8781713156148537688168) (lf 1466531)) (node (lf 4362592303) (lf 1080973869248479262) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 9298239994716249522262) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 8781316786604770230280) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3408193) (lf 6789068429939049660430) (lf 1597579)) (node (lf 7315234859) (lf 900825483422752832) (lf 7315234859) (lf 7315234859)) (node (lf 99135754527523827993837576) (lf 7379508371979579588652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 1062934733740933134) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3162487) (lf 9076680872263355498518) (lf 1155085)) (node (lf 64325255864341) (lf 1144037463741677664) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 9298059828740921819182) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1130504672680280102) (lf 1957999) (lf 1957999))) (node (node (lf 117657878806662) (lf 112163272884254) (lf 891820484265033796) (lf 117657878806662)) (node (lf 12416622761) (lf 1080956277062172702) (lf 12416622761) (lf 12416622761)) (node (lf 1108003719927611542) (lf 9298122883533751631926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 138002668650576) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 1144021519279570988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592313) (lf 1144046255204073502) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401323098192) (lf 1130485978969063432) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114603713) (lf 747672310840082440) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 738668410120208398) (lf 10000343173)) (node (lf 3154468879) (lf 1135014321366990912) (lf 3154468879) (lf 3154468879)) (node (lf 1044949476249731208) (lf 8855301941074556616748) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960214593576) (lf 1130517865612050452) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918828892453707914) (lf 3408255) (lf 7674674287159932289060) (lf 918828892453707914)) (node (lf 9002839869819446395028) (lf 1134992876326076444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 9372080992216517935150) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 1130538757541249062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261056277933637652) (lf 139651063988254) (lf 9076843027138708570180) (lf 1261056277933637652)) (node (lf 1564827) (lf 864786790262095902) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 9298077853035035983936) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 138005084799064) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486322021408760414342) (lf 1008913530592428078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336097181701) (lf 6715425583125804515368) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990885) (lf 1130531058946473992) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 7674737322161552801800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 1107963581578280974) (lf 4764852231)) (node (lf 1071961176664227982) (lf 1144024264971190339) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344237589254090412032012) (lf 9371909854331165917228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 1130512368188047382) (lf 7449960523) (lf 7449960523))) (node (node (lf 5435924489) (lf 900805692213452828) (lf 8707908128071660404772) (lf 5435924489)) (node (lf 105015777091735) (lf 7527055294175667142684) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 9298059832039456702516) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 1107986673805738040) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 1008913530189774888) (lf 1062963868517204048) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 1144013269854748702) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 9298239987019668127816) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 5239505895649074839560) (lf 2056315) (lf 2056315))) (node (node (lf 31338833158153) (lf 918833290969448500) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 8265006128515753967656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 828747552983023628) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 9003074032256896827400) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 828739303156154380) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 963870386754863158) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 9372080988917983051816) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 747682759824424974) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 3195245) (lf 9076734914359372414996) (lf 109960357789828)) (node (lf 12282405043) (lf 1135024766928781398) (lf 12282405043) (lf 12282405043)) (node (lf 16040730827) (lf 9371765740242601426990) (lf 16040730827) (lf 16040730827)) (node (lf 139104396091597) (lf 936838892849070116) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147925125) (lf 107214061027358) (lf 8707755016679445807160) (lf 12147925125)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 9371810780636921724982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007283) (lf 108862053744710) (lf 2007283) (lf 2007283))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 1008918473160097822) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 9372026976508780085344) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 7674521149379438624776) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3547567) (lf 6051207674188580175886) (lf 1089541)) (node (lf 7315234829) (lf 918841539252813888) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035271) (lf 9297969755648862617644) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1130537656418992142) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 3449251) (lf 8560226081394077073430) (lf 5167751181)) (node (lf 101716973740181) (lf 1144046255204073539) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065159822) (lf 8855355985369596788782) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 1130512369261789222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675913) (lf 123156241842206) (lf 9076689904751377694788) (lf 1543675913)) (node (lf 499763) (lf 810742494416699422) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 9371954895824997842998) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162423) (lf 1130533262801600592) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88858040197222780681601030) (lf 819750800632234030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581245) (lf 7084324435803647606824) (lf 1581245) (lf 1581245)) (node (lf 15101305041) (lf 1130494775062216712) (lf 15101305041) (lf 15101305041)) (node (lf 16980517089) (lf 7674674271766769500168) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 9002749776382260445198) (lf 11074117765)) (node (lf 7449468967) (lf 918844280247222339) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 7896107278036934131756) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 1062934734143586324) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080497671) (lf 89620666892316) (lf 7305793448880598712356) (lf 2080497671)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 8264961099116549947444) (lf 16174948553) (lf 16174948553)) (node (lf 7584211053) (lf 1130512370469748792) (lf 7584211053) (lf 7584211053))) (node (node (lf 253979) (lf 878297596123529256) (lf 8560226107782356140102) (lf 253979)) (node (lf 2056371) (lf 1008901980485435422) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 9371909865326282195008) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 1071984265065775208) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31338833174565) (lf 1080971124630487086) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940561512599404548) (lf 8855247895680004816936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 1130534357481406472) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 9076689871766028861448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 675621313871790100) (lf 9597689991)) (node (lf 7583686701) (lf 1008918477656555596) (lf 7583686701) (lf 7583686701)) (node (lf 114912724082885) (lf 9298239971626505338924) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1130531059885998102) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 882796792335859750) (lf 10134659219)) (node (lf 100617327796375) (lf 7527082315773431414812) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443482309) (lf 9298077846437966217268) (lf 16443482309) (lf 16443482309)) (node (lf 16175177937) (lf 936856485035114564) (lf 16175177937) (lf 16175177937))) (node (node (lf 1573020) (lf 1134999476013858856) (lf 8707908152260916215888) (lf 1573020)) (node (lf 12953559213) (lf 1008906378532012062) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 8855401037858544992332) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 630578720528236552) (lf 2089211) (lf 2089211))) (node (node (lf 7046897705) (lf 1008905279020490804) (lf 7046897705) (lf 7046897705)) (node (lf 13490512007) (lf 7896107275837910876200) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1130512367516958732) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 7674485122781442850828) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 891789697939456012) (lf 1335429)) (node (lf 3154485291) (lf 1080963973643681827) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7379481350381815316524) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1130511268139532302) (lf 7986864231) (lf 7986864231))) (node (node (lf 109962438189188) (lf 3211631) (lf 9076861015148939018260) (lf 109962438189188)) (node (lf 16308953267) (lf 1080987066810892384) (lf 16308953267) (lf 16308953267)) (node (lf 14027382927) (lf 8265006131814288850990) (lf 14027382927) (lf 14027382927)) (node (lf 130307497500845) (lf 1130531060825522212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838659603) (lf 100060054863902) (lf 8707800052675719594040) (lf 5838659603)) (node (lf 106115288719541) (lf 783718697226534942) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 9371846809433940754486) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072821) (lf 1062958374113345606) (lf 2072821) (lf 2072821))) (node (node (lf 125905692598437) (lf 1008900880973979692) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 1008923970718318622) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 138004279394331) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 6125057697579801018376) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 7674521152677973508110) (lf 4630585349)) (node (lf 846771849111306380) (lf 1008911880586788928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 747682760227078164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3391869) (lf 1107967979624792086) (lf 112711552835723)) (node (lf 101716973625493) (lf 1144052856904466556) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 8855401021365870575662) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 137999850078246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972877321) (lf 131952334995486) (lf 9002947964452679057476) (lf 5972877321)) (node (lf 94905178124558540946620442) (lf 918828887084204062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 7527172407557188288576) (lf 761939) (lf 761939)) (node (lf 13798700558169410289718) (lf 1130537660848177232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100617059377319) (lf 900827139535339566) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 8264916056523206393896) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1130511267736879112) (lf 876645) (lf 876645)) (node (lf 1974465) (lf 8781478916191355863048) (lf 1974465) (lf 1974465)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 7674674275065304383502) (lf 13221798021)) (node (lf 96218744414351) (lf 1008916274136809539) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 9371846803936382615596) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1130538756333289492) (lf 15638241481) (lf 15638241481))) (node (node (lf 95667109314694) (lf 774708756574732316) (lf 891802892078989348) (lf 95667109314694)) (node (lf 65424767508519) (lf 6420241642551826022428) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 7527136372163099492404) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 138001058037816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286173) (lf 819747502097350696) (lf 1062958370959065158) (lf 1286173)) (node (lf 9224227824150015983770) (lf 819754091852234782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 9372081002112122585152) (lf 1728667) (lf 1728667)) (node (lf 2023657) (lf 1130538761970434152) (lf 2023657) (lf 2023657))) (node (node (lf 2751782921) (lf 1144009973803499566) (lf 2751782921) (lf 2751782921)) (node (lf 15369576645) (lf 7527091329569755938856) (lf 15369576645) (lf 15369576645)) (node (lf 1925315) (lf 1130538755527983112) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 9076734907762302648328) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 7674584206371291693076) (lf 10134610055)) (node (lf 925743) (lf 1080976073842098252) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 7379508373079091216430) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930661) (lf 1130534358420930582) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 8707800042780114944038) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7527136358968959959068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960373522580) (lf 9371909858729212428340) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986896979) (lf 138001863344196) (lf 7986896979) (lf 7986896979))) (node (node (lf 1835200) (lf 783720904101576748) (lf 8781713142954398154832) (lf 1835200)) (node (lf 12685058205) (lf 900825483422728222) (lf 12685058205) (lf 12685058205)) (node (lf 2072797) (lf 9298167931624653324364) (lf 2072797) (lf 2072797)) (node (lf 68727329366109) (lf 7674485120582419595272) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 92919941079177) (lf 1080971125033140276) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 9371846801737359360040) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 137998105247756) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 8707529812508821061644) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1107962482066653196) (lf 1335431)) (node (lf 15772000427) (lf 1135014320695902262) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 8855220876281263800364) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 1130517865209397262) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3342703) (lf 828744800714293270) (lf 11476770955)) (node (lf 64324987412501) (lf 1135030259721961539) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040681671) (lf 7527172397661583638574) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 1130534359360454692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 109955995164702) (lf 1107986671322464312) (lf 47832447049751)) (node (lf 12953526455) (lf 900812289282998302) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 9298077847537477845046) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 1130537660177088582) (lf 2007221) (lf 2007221))) (node (node (lf 125906229502117) (lf 1080958476085649452) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1080987063388209182) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1130481580922486792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089185) (lf 8560027915313891016712) (lf 2089185) (lf 2089185)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 6789140487533087719438) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1080969471201927232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 7379562415175108132908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040680) (lf 882790749048438804) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112711552966797) (lf 3506557) (lf 7674593222366639472676) (lf 112711552966797)) (node (lf 134702322458773) (lf 864776894657314844) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 9298167915131978907694) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 1130533259983028262) (lf 16040943791) (lf 16040943791))) (node (node (lf 5973155861) (lf 138546787147806) (lf 1098986069003272260) (lf 5973155861)) (node (lf 1548443) (lf 1135001672419213342) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 9298059838636526469184) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781975) (lf 129752774836312) (lf 16577781975) (lf 16577781975))) (node (node (lf 127005875314855) (lf 963865983540813870) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 7084333443002902364200) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 1130517864806744072) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 882780299661443080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 9076689875064563744782) (lf 2617319431)) (node (lf 855780147877691534) (lf 1080973869248479299) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 9371864818334892130348) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 828747553654112278) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 122889) (lf 878301993364799516) (lf 8781587017975575740452) (lf 122889)) (node (lf 65424633159703) (lf 7895981168451274506268) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761491) (lf 7527172400960118521908) (lf 1761491) (lf 1761491)) (node (lf 132507192107241) (lf 1130533261190987832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832345237) (lf 900827139132686376) (lf 9076843028238220197958) (lf 14832345237)) (node (lf 8389140541) (lf 963869282075574302) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9371909869724328706120) (lf 1810525) (lf 1810525)) (node (lf 2007225) (lf 1130537662727225452) (lf 2007225) (lf 2007225))) (node (node (lf 57727112241161) (lf 878301994975412276) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 9371765736944066543656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 738675560435449868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 1098953083654438920) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8781478922788425629716) (lf 13355901063)) (node (lf 925741) (lf 1144026466477916236) (lf 925741) (lf 925741)) (node (lf 121509793800333) (lf 9297969756748374245422) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 747687708499165220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3557007381) (lf 1144000075715338268) (lf 8707908129171172032550) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 9371846795140289593372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134155184144532) (lf 9372026952319524274228) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577880275) (lf 1130533261996294212) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 819749701120606252) (lf 1099005860212703320) (lf 352291)) (node (lf 16980091037) (lf 1135012667535654942) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 9372081008709192351820) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675216444) (lf 7674512142180183867400) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128104447402121) (lf 1144013272338382900) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 8855401018067335692328) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1130533258238197772) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 6125057699778824273932) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 8781388846397831544844) (lf 548869)) (node (lf 828755251310133384) (lf 900827140072210486) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 9371954888128416448552) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130484879860072462) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111943) (lf 3309929) (lf 936830092259754004) (lf 110512261111943)) (node (lf 11216124835161132335144) (lf 1080981565829988419) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 1130511269615927332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 94562496643102) (lf 9076680890955053170744) (lf 99516339626117)) (node (lf 3825655861) (lf 9371909845535072895004) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 8265006136212335362102) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798452) (lf 1130538759554515012) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1351717) (lf 900814494413422636) (lf 9076861061328427384936) (lf 1351717)) (node (lf 4362592287) (lf 1135017065582231582) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 9372026971011221946454) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 9076464691784659927048) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3440961) (lf 7674512145478718750734) (lf 1335443)) (node (lf 59926403964965) (lf 900827140743299136) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 7527082324569524437036) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130533258372415502) (lf 15638257831) (lf 15638257831))) (node (node (lf 3020005387) (lf 3252619) (lf 7674737329858134196246) (lf 3020005387)) (node (lf 64324987297813) (lf 1135039058432458864) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159878) (lf 9371846805035894243374) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826572574767) (lf 882796796832153638) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117659959222418) (lf 117658683621406) (lf 8560181070686570725444) (lf 117659959222418)) (node (lf 12953526441) (lf 1134999473395925022) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553853078) (lf 9371909859828724056118) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260759) (lf 1044949473161969744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526037914533249156) (lf 810743593928343587) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575929) (lf 1144052852273938462) (lf 4362575929) (lf 4362575929)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425)) (node (lf 2072817) (lf 8560036922513145774088) (lf 2072817) (lf 2072817)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 8560027918612425900046) (lf 11074084997)) (node (lf 7449468971) (lf 1144019869408149568) (lf 7449468971) (lf 7449468971)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 137998642118676) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828892453707908) (lf 3441023) (lf 828752497295687716) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 1144000075715035164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 7084369478396991160372) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 882806692436803640) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933637640) (lf 774711505823563816) (lf 9076861041537218084932) (lf 1261056277933637640)) (node (lf 2056383) (lf 900815587817930782) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 9371864829330008408128) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 138005219033176) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486322024707295297670) (lf 1080959575597105187) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512800755778) (lf 7084360464600666636328) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876163) (lf 1062934733338279944) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 891787498916200456) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 9076861011850404134926) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1144024269602144328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 8855446056262632734764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 1130517865746268182) (lf 16040960235) (lf 16040960235))) (node (node (lf 663565) (lf 900827138327379996) (lf 9076861023945032040484) (lf 663565)) (node (lf 101717107859607) (lf 8855220867485170778140) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 9371846808334429126708) (lf 16309182611) (lf 16309182611)) (node (lf 16175194321) (lf 1130538758749208632) (lf 16175194321) (lf 16175194321))) (node (node (lf 10551960982613777399830) (lf 1080956280485314600) (lf 1071971067906162768) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 864791188308672542) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9372026963314640552008) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 5460866824533992112136) (lf 1024123) (lf 1024123))) (node (node (lf 57728185999397) (lf 918833285130903604) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504384708614) (lf 8855301938875533361192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1130504670935449612) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 9076861008551869251592) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 8707691942095406694412) (lf 1106053)) (node (lf 1044936279962468488) (lf 963870381587324982) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852101) (lf 6641611587432091074604) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1130494775464869902) (lf 7986815079) (lf 7986815079))) (node (node (lf 900812293645844612) (lf 3244397) (lf 1044916484390453268) (lf 900812293645844612)) (node (lf 12148170899) (lf 1144031964036055126) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 7379562416274619760686) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091565) (lf 1130517866685792292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 810733704834072708) (lf 98966985670686) (lf 9076689898154307928120) (lf 810733704834072708)) (node (lf 3825639465) (lf 9298239962830412316700) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038389123694614) (lf 8265042165009354391606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662517) (lf 138001997561926) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414891845003001860) (lf 963877534184423468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1080976068271767582) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 9372081019704308629600) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 675614716802023432) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 872488965) (lf 3178821) (lf 6124994650483552600078) (lf 872488965)) (node (lf 59926403915789) (lf 963875884313002048) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 9371756731943835041836) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1130538755930636302) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3187075) (lf 8707800033984021921814) (lf 42334217805837)) (node (lf 99517816152213) (lf 1144046259834699888) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065127054) (lf 9298077843139431333934) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194347) (lf 936839992360697894) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825393685) (lf 123151745310750) (lf 936856480538820676) (lf 3825393685)) (node (lf 516147) (lf 819749693805658142) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 9298239977124063477814) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 1071971070926241872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88859811120685952419553314) (lf 864786796906020910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581241) (lf 7379472340983537303592) (lf 1581241) (lf 1581241)) (node (lf 1843421) (lf 828747552714588168) (lf 1843421) (lf 1843421)) (node (lf 16980517057) (lf 828737104132898824) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 9076536752677232869390) (lf 13221601413)) (node (lf 7449468943) (lf 918844288233209928) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 8265042159511796252716) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 1071941933398343700) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154370575) (lf 85766403506204) (lf 7674728330355460833316) (lf 3154370575)) (node (lf 31339772796951) (lf 7379454319987958022172) (lf 31339772796951) (lf 31339772796951)) (node (lf 16175079633) (lf 8855256909476329340980) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 936849887965347896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286299) (lf 810740302842593320) (lf 8707800060372300988486) (lf 1286299)) (node (lf 1400987) (lf 1080959575597105182) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 2023669) (lf 1130534363923857512) (lf 2023669) (lf 2023669))) (node (node (lf 22542605918217) (lf 1135002774548742190) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 9371756729744811786280) (lf 13758963909) (lf 13758963909)) (node (lf 1892547) (lf 1098963530357309448) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 936823495189987336) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 8559964871516177481748) (lf 10134560903)) (node (lf 385065) (lf 1008918473160097859) (lf 385065) (lf 385065)) (node (lf 130306155323595) (lf 9372026947921477763116) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 1062934734277804054) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 1008892084880957468) (lf 891803991590617126) (lf 12013707411)) (node (lf 135801968418967) (lf 8264961085922410414108) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832672917) (lf 8265105214304626065460) (lf 14832672917) (lf 14832672917)) (node (lf 16175145169) (lf 1130517868833275972) (lf 16175145169) (lf 16175145169))) (node (node (lf 1835164) (lf 1135014319756378152) (lf 8781695128555888640080) (lf 1835164)) (node (lf 12953559197) (lf 1080963973643681822) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 9298122895628379537484) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 5460875831733246869512) (lf 2056435) (lf 2056435))) (node (node (lf 7046766601) (lf 1008913530995081268) (lf 7046766601) (lf 7046766601)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 936833944040112140) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 639588118806249484) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 936825694213242892) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1080963977066709046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 7527055302971760164908) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 891797947900542990) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3244399) (lf 7674584207470803320854) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1080987063388209219) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845521) (lf 8855301942174068244526) (lf 16040845521) (lf 16040845521)) (node (lf 139104127393965) (lf 1062939682415673380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 105564055535646) (lf 9076734934150581715000) (lf 3691241495)) (node (lf 101717107974313) (lf 810740295393411102) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 7896125297933001785398) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549813) (lf 1130533262130511942) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517145063557) (lf 1008913530458210348) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 1080981565829988382) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 698134917183275016) (lf 2089183) (lf 2089183)) (node (lf 2089213) (lf 6789140484234552836104) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 675618015336906766) (lf 1409392645)) (node (lf 1062952877763674276) (lf 1008911876090257472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 8855256905078282829868) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3416479) (lf 9076861016248450646038) (lf 95118293049477)) (node (lf 134702591025317) (lf 756690501989810204) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 9298122879135705120814) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1044926383417786406) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155863) (lf 131948912074782) (lf 9076734940747651481668) (lf 5973155863)) (node (lf 1564861) (lf 963864884028997662) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 7896107289032050409536) (lf 761931) (lf 761931)) (node (lf 16577880279) (lf 1130538760359821392) (lf 16577880279) (lf 16577880279))) (node (node (lf 96218610196615) (lf 918829992434565166) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 8855211866882985787432) (lf 680003) (lf 680003)) (node (lf 942181) (lf 891797947497889800) (lf 942181) (lf 942181)) (node (lf 1843393) (lf 9076626821371245559816) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1105927) (lf 3473751) (lf 828740402667782158) (lf 1105927)) (node (lf 131403384971431) (lf 1008916280780783688) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162635) (lf 7896125292435443646508) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241449) (lf 1130493676490096662) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739465) (lf 878296495806578716) (lf 936838888352776228) (lf 1006739465)) (node (lf 65424767508503) (lf 6641602571436743295004) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 7896071253637961613364) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194665) (lf 1044936279022436408) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478164998020038606868) (lf 878301994170105896) (lf 1098987168514900038) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 864790088797028382) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 8265060189303468556360) (lf 2056395) (lf 2056395)) (node (lf 2023609) (lf 1071986464089030764) (lf 2023609) (lf 2023609))) (node (node (lf 7046766631) (lf 1144009971319988270) (lf 7046766631) (lf 7046766631)) (node (lf 13490495621) (lf 8264961092519480180776) (lf 13490495621) (lf 13490495621)) (node (lf 1925283) (lf 698136016963354636) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 1044909887320686600) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 738671708655091732) (lf 11208351879)) (node (lf 368681) (lf 1135019267223158860) (lf 368681) (lf 368681)) (node (lf 114912724033677) (lf 7896017207143898185774) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 1130537656955863062) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161436819) (lf 1134992876326379548) (lf 1044926379995103270) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 7896071240443822080028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155184259220) (lf 8855446060660679245876) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577896691) (lf 1044942876092203076) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033958556) (lf 878297596391964716) (lf 9003074071839315427408) (lf 15033958556)) (node (lf 16980091061) (lf 918839882200645662) (lf 16980091061) (lf 16980091061)) (node (lf 1810589) (lf 9371954907919625748556) (lf 1810589) (lf 1810589)) (node (lf 68727329366077) (lf 639585919782993928) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402149) (lf 1135006073083625524) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 8265060171711282511912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1044920335097200652) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 9076464693983683182604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 8781695091172493295628) (lf 1597575)) (node (lf 11745452171) (lf 1144014371850010678) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 137998239465486) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3482023) (lf 8707691947592964833302) (lf 11476787339)) (node (lf 33538930286629) (lf 1135030264486920288) (lf 33538930286629) (lf 33538930286629)) (node (lf 13624729743) (lf 7896107279136445759534) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368015970476) (lf 1130537657895387172) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782145171) (lf 109964249595934) (lf 8707908139066776682552) (lf 118209782145171)) (node (lf 12416639145) (lf 918826688060915742) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 9371864823832450269238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 1107994370387132486) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229436549) (lf 1080971124496269356) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 1135030259721961502) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 698139315229851656) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089153) (lf 8707601867903835865096) (lf 2089153) (lf 2089153)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7231862345302922264590) (lf 4630683653)) (node (lf 1062952877763625100) (lf 1080971125838446656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 7527136367765052981292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 1130511268542185492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774704907278172292) (lf 3539325) (lf 747687704002871332) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 918820090991067164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 9371954891426951331886) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 1071947981182058534) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5973155849) (lf 138551552344094) (lf 1107993268392230980) (lf 5973155849)) (node (lf 2056381) (lf 1144008871808172062) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 9371846814931498893376) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 138004547862616) (lf 16577781943) (lf 16577781943))) (node (node (lf 100617059360903) (lf 963877534318641198) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 7379481348182792060968) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 85221278679048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 936826793724870670) (lf 4764803079)) (node (lf 1071961176664260774) (lf 1080973874818842696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 8265105209906579554348) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 1130504671606538262) (lf 15638012073) (lf 15638012073))) (node (node (lf 5435940873) (lf 864780749122306076) (lf 9002947946860493013028) (lf 5435940873)) (node (lf 93694038668630720082395158) (lf 8264916049926136627228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 7896107282434980642868) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 1071957876786708536) (lf 16175194349) (lf 16175194349))) (node (node (lf 14832345229) (lf 963877533915988008) (lf 9076861042636729712710) (lf 14832345229)) (node (lf 4094074925) (lf 1008905279020367902) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 8855446071655795523656) (lf 6510321741) (lf 6510321741)) (node (lf 16443580601) (lf 1130537662861443182) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825541157) (lf 864790095440904244) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 7379562412976084877352) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1107960283043397640) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 7674728321559367811092) (lf 13356032135)) (node (lf 532521) (lf 1144026463994478659) (lf 532521) (lf 532521)) (node (lf 130305886822541) (lf 9371756733043346669614) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130494776941264932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182836931262867980292) (lf 1144021518205829148) (lf 9076861025044543668262) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1071964473856475204) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 878301994438541356) (lf 1108013059601662040) (lf 1351843)) (node (lf 9298023808193998979228) (lf 1144019866924613662) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 666607517547266056) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101716168319113) (lf 1144013269854871604) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 9298122875837170237480) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1071941932861472780) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 7231862344203410636812) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548871) (lf 3244337) (lf 6789149493632830849036) (lf 548871)) (node (lf 1044936279962468516) (lf 918834390481076278) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 9298239969427482083368) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 1130485979371716622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111941) (lf 3342697) (lf 8560226080294565445652) (lf 110512261111941)) (node (lf 1466419) (lf 1080981571400237142) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 8855256906177794457646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 891802896575283236) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312389) (lf 107213926793246) (lf 7674737348549831868472) (lf 10537312389)) (node (lf 4362543159) (lf 8855446047466539712540) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 8855301946572114755638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1675403390463279156) (lf 936857584546742342) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 9076870070726705397868) (lf 29140078370853)) (node (lf 8523358271) (lf 1144024264971190302) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 6789077433839769534472) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3506497) (lf 666610816082149390) (lf 1597587)) (node (lf 3020201997) (lf 918839888039215168) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1071941932995690510) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020136461) (lf 3277175) (lf 891795195497594902) (lf 3020136461)) (node (lf 93089501971846011145191444) (lf 1135039055815114819) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999913480043151502) (lf 7896125293534955274286) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 69826438324271) (lf 1130511269750145062) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870385950048390) (lf 117653516083230) (lf 8707755023276515573828) (lf 963870385950048390)) (node (lf 864792845495992488) (lf 1144006672784883742) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798001593970114710) (lf 8855446061760190873654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 1130531063778312272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113556504708) (lf 810743601377476654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 6420241649148895789096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 1130493675550572552) (lf 15101321425) (lf 15101321425)) (node (lf 2072801) (lf 8707610875103090622472) (lf 2072801) (lf 2072801)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 8707601871202370748430) (lf 13221568645)) (node (lf 4228243495) (lf 1144019866924638272) (lf 4228243495) (lf 4228243495)) (node (lf 12175328511995280900106) (lf 9371810775139363586092) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789404873) (lf 1044920335634071572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3506559) (lf 8560118002699601379364) (lf 1171471)) (node (lf 9002857885867424645268) (lf 6346436651858344083484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 7379517383576880857140) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 1130511270958104632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056277933621256) (lf 878296496611885096) (lf 9076870048736472842308) (lf 1261056277933621256)) (node (lf 1466539) (lf 918829986595848222) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8855401031261475225664) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 1062977065811017832) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 1080959579020197934) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7379508369780556333096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1130533257969762312) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 8560181037701221892104) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 6789077440436839301140) (lf 4764917767)) (node (lf 4362461229) (lf 963882476215304259) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 137998776336406) (lf 15906726091) (lf 15906726091))) (node (node (lf 663561) (lf 918820090991370268) (lf 8560118003799113007142) (lf 663561)) (node (lf 135802102669479) (lf 9297942725255005323292) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443400389) (lf 7896125296833490157620) (lf 16443400389) (lf 16443400389)) (node (lf 16175177961) (lf 891820488761327684) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551960982613777399822) (lf 1080956277062393896) (lf 1098992666073038928) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 900819985864507422) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9372081006510169096264) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 6789032397843495747592) (lf 1040507) (lf 1040507))) (node (node (lf 57727112224777) (lf 963869287243235380) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430052551) (lf 9371810772940340330536) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 882790748511567884) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 6051171644292049518604) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 882782498684698636) (lf 1138821)) (node (lf 1044936279962452104) (lf 1008906383028650038) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 6715398563727063498796) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1130504671069667342) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812293645844612) (lf 3309933) (lf 1071938082557329428) (lf 900812293645844612)) (node (lf 16308936883) (lf 1144031961552699459) (lf 16308936883) (lf 16308936883)) (node (lf 14966988999) (lf 7527136368864564609070) (lf 14966988999) (lf 14966988999)) (node (lf 132507057627309) (lf 137999715860516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 98960543219742) (lf 936849883469054008) (lf 1237015)) (node (lf 4362543145) (lf 9372026939125384740892) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 1044943975603830854) (lf 16980549875) (lf 16980549875))) (node (node (lf 99517413531813) (lf 1008900880973791267) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1135019264605519902) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 9372081028500401651824) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 8559964864919107715080) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 6789077437138304417806) (lf 1409359877)) (node (lf 130303739076749) (lf 963875879145463872) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7084369473998944649260) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1130485979774369812) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3219847) (lf 9076734915458884042774) (lf 95118293049483)) (node (lf 134702322573477) (lf 1144052854756982908) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978770662473870) (lf 9371864819434403758126) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 1130517866820010022) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972877333) (lf 123158389325854) (lf 8560226106682844512324) (lf 5972877333)) (node (lf 516123) (lf 864785690750451742) (lf 516123) (lf 516123)) (node (lf 6510288969) (lf 9372026953419035902006) (lf 6510288969) (lf 6510288969)) (node (lf 13798732086116386390102) (lf 1130534362313244752) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88859811084653856798556166) (lf 864786790463569966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 7527046293573482151976) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 1130504670667014152) (lf 1843409) (lf 1843409)) (node (lf 16980385985) (lf 8560117987306438590472) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 7674593210272011567118) (lf 11074183301)) (node (lf 61026049810471) (lf 963880277192015939) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 8855337969871575646252) (lf 1925323) (lf 1925323)) (node (lf 16175145189) (lf 1130537656821645332) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222795) (lf 107212852936732) (lf 882795692824231972) (lf 11745222795)) (node (lf 65424767508531) (lf 7895963154052764991516) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085556937) (lf 9371765743541136310324) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211049) (lf 1130517868027969592) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269907) (lf 810740296400142376) (lf 9076734941847163109446) (lf 1269907)) (node (lf 2056363) (lf 1135002771930857502) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 9298239982621621616704) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 1130537662458789992) (lf 16577896681) (lf 16577896681))) (node (node (lf 57727112241189) (lf 1135002771931029550) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 7084369471799921393704) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1130537656016338952) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 8560226073697495678984) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 8707538824106122330132) (lf 11208302727)) (node (lf 7583686697) (lf 1008918479804039244) (lf 7583686697) (lf 7583686697)) (node (lf 130305886871749) (lf 9372080991117006307372) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 1130533258909286422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 936839987864404006) (lf 14161191059)) (node (lf 105015642742935) (lf 8855256896282189807644) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443285653) (lf 8855401024664405458996) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367919587536) (lf 107758045659163) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958556) (lf 1144006675268616232) (lf 9003056057440805912656) (lf 15033958556)) (node (lf 16980123837) (lf 1135007169977434142) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 9371909871923351961676) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 5534662808028219293704) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999369) (lf 1080962877555081268) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 8855337967672552390696) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 1130517865075179532) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 7674512144379207122956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 8707800028486463782924) (lf 1138823)) (node (lf 11745468587) (lf 1080963973643788342) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1130512367651176462) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 3285391) (lf 7305739397988488773654) (lf 5033271307)) (node (lf 1482805) (lf 1080987068958376032) (lf 1482805) (lf 1482805)) (node (lf 14966988943) (lf 9298023799943902789678) (lf 14966988943) (lf 14966988943)) (node (lf 9298240007368016167116) (lf 1130533259848810532) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 105557613084702) (lf 1062950674377670712) (lf 5838725143)) (node (lf 12416639157) (lf 819747494782369822) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 8265060179407863906358) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 1071965573368102982) (lf 2007269) (lf 2007269))) (node (node (lf 125906229469349) (lf 1080958476085461027) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 1135024762163740702) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (node (lf 17114833089) (lf 7674584199774221926408) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 9076473702282449567758) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1008913531800387648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 9297978762848117375020) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 828747553519894548) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479093893) (lf 3441021) (lf 6789149506826970382372) (lf 112710479093893)) (node (lf 134702591025301) (lf 774704900767727644) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 9371909855430677545006) (lf 6510223437) (lf 6510223437)) (node (lf 16175194287) (lf 1130531060959739942) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825377289) (lf 131954482479134) (lf 1044942872669519940) (lf 3825377289)) (node (lf 1548467) (lf 1008900880973791262) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 16577880247) (lf 127553751547992) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005338443943) (lf 918841538044854318) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 9297933724652820332584) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130512367248523272) (lf 942183) (lf 942183)) (node (lf 16175079617) (lf 7305793433487435923464) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 9002839848374808018958) (lf 1006706695)) (node (lf 105015105872015) (lf 1080973869248479267) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 8265060173910305767468) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145161) (lf 747682760361295894) (lf 16175145161) (lf 16175145161))) (node (node (lf 122893) (lf 783715955829489692) (lf 8560226089090658467876) (lf 122893)) (node (lf 65424633258023) (lf 7084324429206577840156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1080987069898653896) (lf 8855301945472603127860) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584194641) (lf 1130531062167699512) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164998020038606860) (lf 864783498371137576) (lf 1107994367903858758) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 900818886352863262) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 8855401035659521736776) (lf 1663131) (lf 1663131)) (node (lf 16577798329) (lf 1130534364192292972) (lf 16577798329) (lf 16577798329))) (node (node (lf 31338833174537) (lf 1144021519413788718) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369609413) (lf 8855256902879259574312) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 698139315498287116) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 1062924286098604040) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 828743701202665492) (lf 13355835527)) (node (lf 532525) (lf 1135019264605519939) (lf 532525) (lf 532525)) (node (lf 130306155323533) (lf 8264952088618760306734) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 1107970730551590934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 1071947978161979430) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8265042150715703230492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134154513055892) (lf 9371954894725486215220) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443662547) (lf 1130531062973005892) (lf 16443662547) (lf 16443662547))) (node (node (lf 303139) (lf 810742501865848876) (lf 9076861048134287851600) (lf 303139)) (node (lf 12684992669) (lf 963875879145439262) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9298239989218691383372) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 5534689829625983565832) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101716168335497) (lf 1135006070465912884) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 8855355982071061905448) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1130531059214909452) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 6789077436038792790028) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 9076861010750892507148) (lf 1204363)) (node (lf 15772016811) (lf 1144014369366499382) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 9371729710346070769708) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1044920335231418382) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3195253) (lf 9076626829067826954262) (lf 13624270987)) (node (lf 31339638464533) (lf 1144037461594194016) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681615) (lf 8265042160611307880494) (lf 16040681615) (lf 16040681615)) (node (lf 9298226494919463764140) (lf 1130538757407031332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 112161125400606) (lf 9076861034940148318264) (lf 118209782145159)) (node (lf 106115288703145) (lf 963862685005709342) (lf 106115288703145) (lf 106115288703145)) (node (lf 999917328870719638) (lf 8265105215404137693238) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461493) (lf 1130538759688732742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6641602578041397330052) (lf 1135001672419401772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019871287656622) (lf 1144037459110920222) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401457348688) (lf 1130484879457419272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114734817) (lf 6789149491433807593480) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 7305649321597894688782) (lf 4630814725)) (node (lf 1433647) (lf 1135012670153392192) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 7896071249239915102252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 1130512368053829652) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918820095354028164) (lf 3359103) (lf 8560036937906308562980) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 1008892084880654364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 9298239972726016966702) (lf 7583965257) (lf 7583965257)) (node (lf 16040911023) (lf 1130534359494672422) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261038683465875464) (lf 139648916504606) (lf 8707908145663846449220) (lf 1261038683465875464)) (node (lf 1564851) (lf 810743593928343582) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 7896125303430559924288) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 130852286480472) (lf 16577650871) (lf 16577650871))) (node (node (lf 127005875364007) (lf 1008901984982138926) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8264925063722461151272) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 137997836812296) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8707745983091911983112) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 8707800029585975410702) (lf 1543626759)) (node (lf 1071952929991475342) (lf 1135017065582231619) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 8855401020266358947884) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 882790749182656534) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 663567) (lf 864776894858919964) (lf 9076734923155465437220) (lf 663567)) (node (lf 93696104730989123407855638) (lf 6715398554930970476572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 8265042163909842763828) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 1130534360702631992) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8117414155484147122316) (lf 1008898686447255592) (lf 9076870049835984470086) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 1080962874132037662) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 9298167929425630068808) (lf 8389402717) (lf 8389402717)) (node (lf 1908921) (lf 1130538762373087342) (lf 1908921) (lf 1908921))) (node (node (lf 2751766537) (lf 864790088998453300) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504451858498) (lf 7527136365566029725736) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 747682759690207244) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 8707908112678497615880) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3178857) (lf 882786896731209748) (lf 1122313)) (node (lf 7583834153) (lf 1144026468625399884) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898132676) (lf 7084369475098456277038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 828752501791981604) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626131) (lf 92369915805726) (lf 7305793459875714990136) (lf 99516339626131)) (node (lf 1515577) (lf 8855355975473992138780) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 7379562420672666271798) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 1130534361507938372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 864785697394393132) (lf 1108015258624950360) (lf 1368227)) (node (lf 1564735) (lf 963880277192015902) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 9298167937122211463254) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 8559955857719852957704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128105521160357) (lf 1144021519816441908) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 9371909852132142661672) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130534357749841932) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 7305649320498383061004) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548883) (lf 3391797) (lf 7674674273965792755724) (lf 548883)) (node (lf 1044928033423917192) (lf 918834384642531382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 9372026945722454507560) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 738675560569667598) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 3178861) (lf 8707800032884510294036) (lf 92368171745412)) (node (lf 3691421747) (lf 1135024762163740739) (lf 3691421747) (lf 3691421747)) (node (lf 14027415751) (lf 9297978763947629002798) (lf 14027415751) (lf 14027415751)) (node (lf 132507057823917) (lf 1130512369127571492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147990677) (lf 95668450738206) (lf 891813887195267128) (lf 12147990677)) (node (lf 3825655849) (lf 9298167905236374257692) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 9298023804341949300790) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 1130517868967493702) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274414894044227608610) (lf 918828892922937388) (lf 9076897092324469669996) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 963882476215304222) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9298240000213807661152) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 7305586267904576503816) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 9076464695083194810382) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 918839882200670272) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 8855247897879028072492) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1130534357884059662) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167620109) (lf 3342711) (lf 936831191771381782) (lf 5167620109)) (node (lf 93091568025198314593337364) (lf 1135039060579942512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071971074081079438) (lf 8265060175009817395246) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826438291503) (lf 891803996086911014) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117659959222406) (lf 117660831105054) (lf 9002902928456405270596) (lf 117659959222406)) (node (lf 516157) (lf 783720896249823262) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 9298167919530025418806) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975162455) (lf 1062963871671484496) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368103) (lf 878300895061114926) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 6641602578033813061672) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 747682759421771784) (lf 1843423) (lf 1843423)) (node (lf 2072769) (lf 7305739390291907379208) (lf 2072769) (lf 2072769)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8781388847497343172622) (lf 10000375941)) (node (lf 3154436111) (lf 1144021520621748288) (lf 3154436111) (lf 3154436111)) (node (lf 1679563) (lf 7527172396562072010796) (lf 1679563) (lf 1679563)) (node (lf 132506789404841) (lf 1130531059751780372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2080497675) (lf 3539327) (lf 8707691955289546227748) (lf 2080497675)) (node (lf 1499191) (lf 6715371533333206204444) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 7896026217641687826484) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946257) (lf 891813891691561016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 237595) (lf 783718705078321192) (lf 936857580050448454) (lf 237595)) (node (lf 1466523) (lf 963865983540641822) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 9298122889031309770816) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 1130533264412213352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2751782949) (lf 1080959575597277230) (lf 2751782949) (lf 2751782949)) (node (lf 11953940559313576148996) (lf 8264952085320225423400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 1071941932593037320) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 8707754990291166740488) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 7674521155976508391444) (lf 4765048839)) (node (lf 385069) (lf 963882483530252364) (lf 385069) (lf 385069)) (node (lf 100344827939109294114897932) (lf 9371954890327439704108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1044920335768289302) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080049508360) (lf 918841536836894748) (lf 7305793449980110340134) (lf 1225023080049508360)) (node (lf 135802102669463) (lf 9371729701549977747484) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161584277) (lf 8855355988668131672116) (lf 14161584277) (lf 14161584277)) (node (lf 132507057856721) (lf 1130512371275055172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15101075613) (lf 1080971124227833896) (lf 1107999865461997648) (lf 15101075613)) (node (lf 12953559221) (lf 918834384642424862) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 8265105227498765598796) (lf 1843421) (lf 1843421)) (node (lf 2072827) (lf 7674476113383164837896) (lf 2072827) (lf 2072827))) (node (node (lf 3825541129) (lf 963877534721294388) (lf 3825541129) (lf 3825541129)) (node (lf 15503794375) (lf 7527172394363048755240) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 891797947766325260) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 6789041407241773760524) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 9076680866765797359628) (lf 1204357)) (node (lf 1400875) (lf 1008906378532118582) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7084333445201925619756) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 882790748645785614) (lf 7047274535) (lf 7047274535))) (node (node (lf 109962438189190) (lf 3162479) (lf 1107966880113164308) (lf 109962438189190)) (node (lf 12282388627) (lf 1144031966183538774) (lf 12282388627) (lf 12282388627)) (node (lf 16040730823) (lf 7896071250339426730030) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590605) (lf 1044925283906158628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563219) (lf 100066497314846) (lf 8560226100085774745656) (lf 2080563219)) (node (lf 11511056563710617616424) (lf 774711497837576222) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 118211661586583) (lf 9298059833138968330294) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 1130531063107223622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95119098552453) (lf 1008900885470511148) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 1144026463994478622) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 16845045787) (lf 1827031) (lf 1827031)) (node (lf 17114783983) (lf 8707538817509052563464) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 7305586271203111387150) (lf 2483101701)) (node (lf 130304812884109) (lf 963877535526600768) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035269) (lf 7896026213243641315372) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1130493676355878932) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3375485) (lf 1044917583902081046) (lf 112710479093899)) (node (lf 103916265447573) (lf 1144052852273938499) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 8265105211006091182126) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 91269867700262) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825393673) (lf 131948911812638) (lf 8707800059272789360708) (lf 3825393673)) (node (lf 1007679) (lf 900814488306286622) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 9372080996614564446262) (lf 778333) (lf 778333)) (node (lf 13798732086116386390070) (lf 1098992668690514000) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 88859811120682653817520134) (lf 878307492130979886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7895981175048344272936) (lf 581699) (lf 581699)) (node (lf 843877) (lf 882790748243132424) (lf 843877) (lf 843877)) (node (lf 1974497) (lf 8707691939896383438856) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 747675609374965774) (lf 13221666949)) (node (lf 61026049777679) (lf 963880284506996808) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 9298059827641410191404) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 1107970730417373204) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222791) (lf 878294296783290396) (lf 7674737337554715590692) (lf 11745222791)) (node (lf 31339772698647) (lf 9371702679952213475356) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 7379562419573154644020) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211025) (lf 101165472350264) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269899) (lf 878300894658461736) (lf 1044943972181147718) (lf 1269899)) (node (lf 2056347) (lf 1144009971319816222) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9372026958916594040896) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 1108013062084804712) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825541159) (lf 1135014320159031342) (lf 3825541159) (lf 3825541159)) (node (lf 112713432342661) (lf 7379517376979811090472) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1107970729612066824) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8707800026287440527368) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 6789140490831622602772) (lf 13355786375)) (node (lf 532527) (lf 1080976068271767619) (lf 532527) (lf 532527)) (node (lf 112713566560397) (lf 7084360467899201519662) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564993069) (lf 1071941933532561430) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 8560226090190170095654) (lf 12013723795)) (node (lf 135801968320663) (lf 7379562406379015110684) (lf 135801968320663) (lf 135801968320663)) (node (lf 134155184259268) (lf 9298122882434240004148) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986913395) (lf 107762542116932) (lf 7986913395) (lf 7986913395))) (node (node (lf 15033958556) (lf 1144021519011135528) (lf 9076843033735778336848) (lf 15033958556)) (node (lf 12685058221) (lf 1144014369366392862) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 8855446073854818779212) (lf 1810637) (lf 1810637)) (node (lf 2072701) (lf 6789041405042750504968) (lf 2072701) (lf 2072701))) (node (node (lf 101716168335525) (lf 1080962874132160564) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430036103) (lf 9298059825442386935848) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 85221547114508) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 666609716570521612) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1062926485121859596) (lf 1204359)) (node (lf 11611234443) (lf 1135007169977540662) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 8264925065921484406828) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 936833944174329870) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3309935) (lf 7674674279463350894614) (lf 9597722763)) (node (lf 31339638579237) (lf 1135030262339436640) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730767) (lf 9371810776238875213870) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167084) (lf 1071946881670430756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838921751) (lf 107215269134366) (lf 1071957873766629432) (lf 5838921751)) (node (lf 106115288719529) (lf 864783491727163422) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653068439) (lf 8855355989767643299894) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547829) (lf 1130534361642156102) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413499013) (lf 1080958479508570156) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 1144031961552699422) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 698136016694919176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089201) (lf 738665111585325064) (lf 2089201) (lf 2089201)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 6125057700878335901710) (lf 4630618117)) (node (lf 1062952877763674252) (lf 1080969474624847936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249747652) (lf 9371765739143089799212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960349040712) (lf 1130504671472320532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835717) (lf 3473789) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 103915996881045) (lf 783712100156686364) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965261) (lf 8855446057362144362542) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 1062940781927301158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972860937) (lf 138549404860446) (lf 1062957271447437380) (lf 5972860937)) (node (lf 1548459) (lf 1080958476085461022) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 8855337980866691924032) (lf 778267) (lf 778267)) (node (lf 17114783959) (lf 138004279394392) (lf 17114783959) (lf 17114783959))) (node (node (lf 100616656707719) (lf 963865988708352046) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 9371720700947792756776) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 936833943771676680) (lf 843843) (lf 843843)) (node (lf 1144052859925168320) (lf 7674728314962298044424) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 891790797451083790) (lf 1543577607)) (node (lf 131403384938639) (lf 1080973872671359048) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 8855355984270085161004) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145129) (lf 1130494776001740822) (lf 16175145129) (lf 16175145129))) (node (node (lf 5435940877) (lf 878297595318222876) (lf 8707800041680603316260) (lf 5435940877)) (node (lf 65424633258007) (lf 7527046286976412385308) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 9371810779537410097204) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 1062950677531951160) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312397) (lf 878307491728326696) (lf 8707908146763358076998) (lf 10537312397)) (node (lf 4362575901) (lf 918833285130780702) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 9298122893429356281928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2007273) (lf 1099008061853302892) (lf 2007273) (lf 2007273))) (node (node (lf 57728185999399) (lf 819754099167117364) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758931077) (lf 9297978760649094119464) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 698140415009931276) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1071931485487562760) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8707691946493453205524) (lf 11208417415)) (node (lf 7583834157) (lf 1135019269370642508) (lf 7583834157) (lf 7583834157)) (node (lf 130306960629957) (lf 8855247898978539700270) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1130538756467507222) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 1107976775717814310) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8855337961075482624028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269451923604) (lf 9298239976024551850036) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662515) (lf 1062957274601717828) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 878300894926897196) (lf 1062977062656868440) (lf 319523)) (node (lf 16980091053) (lf 1080969471201902622) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9372026965513663807564) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347516) (lf 6789068426640514777096) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 128105521160359) (lf 1135014320561684532) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 9298077839840896450600) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1062934733606715404) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 675616915825278988) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 6051198666989325418510) (lf 1335435)) (node (lf 1417261) (lf 1144021519950659638) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 7084360466799689891884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1130531059349127182) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 882787996242837526) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1144037459110920259) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966907023) (lf 8855337970971087274030) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007367613317292) (lf 828753601303609382) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100065692762246) (lf 112155286855710) (lf 7674737355146901635140) (lf 100065692762246)) (node (lf 12953526453) (lf 1008898681950502942) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 8855401025763917086774) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 114359611883600) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1135039055815114782) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 698140414741495816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114734785) (lf 7674593206973476683784) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 7674584203072756809742) (lf 9463472261)) (node (lf 3154468903) (lf 1135012667535679552) (lf 3154468903) (lf 3154468903)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282160193960348811304) (lf 936833944576983060) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918828891447050372) (lf 3383707) (lf 8707610890496253411364) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 1080949679992324124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 9372026949020989390894) (lf 7584096337) (lf 7584096337)) (node (lf 17114718383) (lf 1130537658029604902) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261056275651919880) (lf 139646432993310) (lf 9003056050843736145988) (lf 1261056275651919880)) (node (lf 1564843) (lf 819750793317302302) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 8855355995265201438784) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 138004682096728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486285992611741450374) (lf 1008901980485607470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505183301) (lf 8855220874082240544808) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925349) (lf 1044920334828765192) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 9076680864566774104072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 1071934784022446094) (lf 2617368583)) (node (lf 1071961176664260750) (lf 1135017070347386952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947140) (lf 9298122878036193493036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1130511268676403222) (lf 7449976939) (lf 7449976939))) (node (node (lf 106505) (lf 878307490923020316) (lf 1107975676206186532) (lf 106505)) (node (lf 101717107957927) (lf 7379481341585722294300) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 8855337974269622157364) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 1130537659237564472) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551816850382935736334) (lf 1008898681950724136) (lf 1044949469739286608) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 1135006070465789982) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 9371954905720602493000) (lf 6510321693) (lf 6510321693)) (node (lf 135256306679992) (lf 1130538762775740532) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7046766629) (lf 878307492533633076) (lf 7046766629) (lf 7046766629)) (node (lf 12027736542807803314182) (lf 7896071247040891846696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1130494775330652172) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9076842994153359736840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335881) (lf 3211625) (lf 9076680871163843870740) (lf 335881)) (node (lf 925737) (lf 1008923970718318659) (lf 925737) (lf 925737)) (node (lf 8117504253868195217548) (lf 7379517380278345973806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 1130504672546062372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312403) (lf 92363473354782) (lf 882806687940509752) (lf 10537312403)) (node (lf 35737953558581) (lf 9298077833243826683932) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 7527136373262611120182) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1130537660042870852) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 864785690951942188) (lf 1108016358136594520) (lf 1400995)) (node (lf 4362592311) (lf 1008916274136809502) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9371954913417183887446) (lf 8523620447) (lf 8523620447)) (node (lf 16980549869) (lf 8707529810309797806088) (lf 16980549869) (lf 16980549869))) (node (node (lf 128104447385737) (lf 864791194952532022) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852103) (lf 8855446054063609479208) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1130537656284774412) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 7674584201973245181964) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49be0bb926ea63f197c33d531d82ae02f298dc15702d14c661d782d9255e4b8c966d2cd10714c5e23d83d8a62b14342ab53138b1e155a96fd2df10014c461d683c6a61f184c354530d8c260f7a985c157008e02f295dd2bb10014c2602d83dea60f016c96d52f3a5e64352982c4250cb94c0e40e88a6a60322b443b85ba838305f40e048a191562282979d0d302764bca97fc83524d54bf63ab90daa5f74364250903ea5f305dc02c926f8c3249ba97bc2e503814bd627d82c702494bce3ae90c0a5e30eb4977c031078d4bb63a890dca5d71f6c3f152e9843a0d42973c03125794b960bb861905b206ba971c1770c3606ba913c623244d4b8612381aca5bf207441d926aa5bb04c484952db875e185c27e83e0a5b34ac40d652d78dde1cc2958d2b110014b5609b9070a5a7045c1f052d182ae05ca967d1d310694ad645692b4a59b21943ff52cba51620aa964c5cf0d814b1e2ee863ca58b4b0431e52c387be4b06927887ca57f09240d652bd875a17ac1e352bb903a20ec1ef45238276434a290c5210a8a148a95cc4d90a3d1bce37985ff0bb14ade25090d8a56b20b41e352b3808e055c93d42c585b20b12958c81d110a18e2957c6170a060f8217cc62b00de0fca17bc2f7067a0be2956c03f250948fe0ba923e858b05dc16252ab808601bc04652a9824a003c04452a782ee0b440eb81af24b218fa952c00f0016047a951c00b02410b163078063035d04260c9810905830b1419a82c0a54305243b2857f07221e248c78162a3a3163c1f2851a824f01ec8e84123824e005c091529f82f601240ce469f888e129234dc0e9021516fe34f85bf0d354a76266856909094a6e306863ca533180c0d2529789ce155a94ac09701754a4e0549014a5230e64178528f81d20482946c5bd0b7e1b028b1d16322be1b148b051c18bf64702945c8ab10660f7a0c4c175006a08ac0c45289820e0afa943c09701a14a1604b80bea50703a404b8026838718b40e15281872a478240dc8c7066220a440d527f85ba230c407c8a9101d49f607f920aa4f7025c05e5279829e052c05e527789b61bf293ac89d106949ce43f889d915a2272938c17f042e009a937c2d1035d49b600c85d8a4d7186c1efc3af07bd49a63f8889f912a227a933c28906a149960be86290bb1498e2c584a4a4c301a404d525f910220164518804a4bb18ec92dc1ad24b3209c43e5257883610046da5255842a0962726cedf053a3932458c5d90ed61be42ab47c391621f0c434859aa4a715743ba43c5875a0f12928c3af07b9493e4558832a49b150c2aa847ea4970b445e7524982ea06223bbc7630eed491e0358088a48b081410681b301111dd63b18774a4871d8c1af87768deb1dac37a5241875a178420683c48deb1bd42ab523f853a178c01c818a81871784208863c8137085404d80d08183030400680c2a47b15bc1e5847ea47705241c4811302c548e638d870d0bb114ce1b186790ef5119e43788711049118e231853308cd48de3b385710e221e0291ac50924671f143f2409182f6010c30082b303f6068a047c0910016023a3dec06b011d1eee00487bd0f7548c62888556a45f16743c5922d917a219a915c86b0faf22a43eb479187361e42914c5f703e61972913c17d05c607dc0e052258d9a182431f52238bc60622910c4e509d2155a2d9c7310b6618f290fc1710ada05a28fdc005000247ea90ec29106a1486e2b78480a4331c643af5217876e10a431083f2a42b0a24179521381a2007409052118f6205c2907c8ab10f921560a58854a41b03a409247918ed21e42409c8951025482e1da817b00a2009a904c4d90aad481e2b78556a40b0854118488f9156223a246c487091a143c2ab52039c4e38942ab52018fda21fa8ffc60300a20f62417c865105d47f608f801d01a11fb645687ec8feb03ac1a847c18f821fd204fc14f013d47ee2f0863d23f3470c1e348558aae0cec0ae47e190aa1f828fbc569088e130c23f51f5831e009a8f7c49123dd47ce2b2855f18c947968f287e0a3e31a8412f47cb8fc21f2c433859ca3df123c12f51ed8c5a07028edc6bf23b547ae0be81c2a3d303bc08f51e781d2047a8edc44723b5479645f8866a3c7041407f8026a3c3085412f51df8ade13c28eed1cd0b39476e26084a8a3b305f431781c2a3af15a4266847e9117228c44551d58ad211fa8e9c8ad1059474631781c0909b22fc42651cf8fb621a28e6d19510d1215645f88ae90a321c442a47c58f8a21428e5c82f10ca1fca8e4c3692359471e32d8440a38b001400085e1078a18f48e1c82d115a21fa8e0c6630d2d46fe10a825aa37b1f1c45c51bb814246e633491aca36f0e445b251a586c246928dac8bd115d46ce17d91b1868a098a8d7c17f03020d428d6c215046d466e3b1919aa33b46741d251ab90421f6e45987daa3530634627c36f04610d561ac8355189d201e4598806a34f0ee41dd8556a34b159433a877aa3470a248d0c21506de0d428cfc1470aca054a8ced1951041466e2b2877890eb1fac413c8ab0fed1f263e488268f731ee443a85baa33303a4013519789b213ca8cac8b31161464e40f9191917e1f828c7c8c50fcf21c43f348bd917e22f23eec36f04651f1e3e387dca31b051c2af835702a516860a485810706058a2cfc5a10a5e167a8c5c6670696155a8c4c44d0945) (ReplayFast.packedGroup 6 0x49a400c3c7095506be307817726d206ba11dc801266908d611a833704754cbe29f84a8a56f01141db85ff07b213a42729354a1271ad4376488585ce01141db8e8909563a2c36986cd21ae43642fd8499240e0f62400d0d305ce20040fa806d265e424a400d0932172434c09690710956018c01981d321a6183c0bb92b7207e091c0d68801103a22149a282e70956109c06190caa56f00cc173804100de12ac307808907ea109c86585e1241e4ada9b5c411078d4d161738063006601bc9a252ef8d9a18e2970c045084e0232969c03b078d49760ab810b003a02ea907c1d324b9468e3059369058922ae33186949067071404347f78c1a4df4907929a806712ac86790d3080a00cc0e9883320e204e486087f7115621f49af875921b51fde86980330956074c3fb9093219e10140bb860d075e4db2419c2e7006612ac0e987f7212601ac867860d21a61014074937d115621f497747f78956433c8698405006604b43fb90710bbe1784970431d8bf60c723fbc1770c1a0ebc94d887d11561fdc41992d3035d43761cc91a2806712ac8678033080a434a019c2e7217201b40199071008243740fa8086a1bb41c486790c121a604cc84980e926f220e4432888326f612aa7ffc0e926ed00ce17390b900da12ac9c181f521ba20d4456882d26523ffc01983c721964abe0228086a1bb0b9c9c090dd03ea01b425590cf0c1a0ebc1f092af09f6424c171936aa707430409c90d2a70301b40fa92f6a6ff207440050d583d243522d9c1d70b654df60bb83af0fee20cc0d792f507c14dee30681e925dd4de6173806d0956101430683af07c24b6c27d90dd26ef0bbc092525b83a605dc912824924b54dd62238480a6e70b9c022937180d2022292ec17704921b3492e536f8cc6462295dc60d25754db63fb8833035e0f8416384fb02454dae1738125001e021a3c8c5910f214ad601d92b501854da692c863ca3db05f417791eca6cb4b0c31d53258a9a149297dc44709454bde0be92f6878f0eb42f083c6a5df030c9af92e1a5f6432a96ec3af26d14a5e226869489d713ac94b52b590fe0eb42f092b49f2b0eb42f092ee914f05dc0d745b382ee183c99241c380ee05f417781c28a4718341ef42e79f2a12ac0f590d3083a0b9c27d92e1219e148c9b5936525ba42e4098909300f2146486e813720e216cc16391e68b67183c0bb81af1002207444288a70b654b7609392dca6d7148c7ca90d305ce13ec97090cf095618cc103807b0262424c171813723ce41c2970c4ab083a07ac1d7860d00b60f8441c8865027604c409b88832182424c83880e926be436c15a80df1ffe011c96ac15702150b9e2558f9521a610740f582e70a464b549b281312126049c85c860f25c2200440e8885026e41c4061863d2196177c97dc4ed21b5049e0be8126a5c312ac307817703d606b497092faa5ab148c17384ab1f2a434c319820700f604c484982e3241a4b525f4c0cd004d0b9e2558f9521a618cc867843f0a464dac10384ab03d610745f484fd21ba13fc84982e702454dae96a8131212601dc171920ca6d313fc1f053678c5e189c85c90d9257f05dc95f536580b24d940be90b8a6cb016402b90b92126049e1718126a5c3183c97053638bc218249b0c6cd0c754d7e2ef929aa6bb183496152f78c5a4bda9adc6650aad47e61d6803123f14d668e1929aa62b1afc3c850d58da618ea255d0d50eba12aa289c51326294d5e40085bb103a21ea9a9c49f0aad4d3e1db80790a320fca43bc6a90b7622444568876a60715bc27952fb84924bea255d0c10956148c03790d302724d3c0209070a45f075402c9302914715fc91744f987260bd2255d0d5219e0ebc255805309f23e54035806d212642e430d935321821d543ad90d321ba436c27f82d911454d4e27c8f9526a6434a451c6ef0e62228c45244f9a19e13e420390d2a6a712ac035813321254bf61cf8168911322b444444aba19e13e41fa90d526a6433c27c90d307f2432c86a83f5080e3e5486084ab2172019c30d81cf26ae437427e82d124de200440e88a70e621bbc97e53578ea243529aac4470aad12ae02281f90119129e253854709554d4e869840707f23e54865820126a3011404648a3912a20dc1f148939146224a98fc2290bce117498f534f89f24d361fa8088a697010404653498d522266400881d11314d1e99d9070a68b03549938ffea687011404453418b26469a40ac8bf102a0cc2242c56f09094cc632985d889f3435427c875d26614b860bb81d125c14cc6860852300d64cc299fc1c5011d148e86085231f294ce62f886630db21a6299bc2cf25c54bce8699339011113e69798f9521aa13e43ae9336a67b05f40935337885a434c99b933b8082022299bd33721814cd68609331a66a424a981c61924de1bbc398930310014bb639e82f689f34bcc7ca90d50eba4304976865b266113d627a853d09f14bb686790c121a64cf485c933b2182434c0e292ed2647019c991533da1a607e499dc08d2673010499bc13920e14b7e03392df24dd4cd609990d2a6671cf4290532f825a4cba998d0d302724cbe838932d8082021a995c54d0a8e146a97fc82d115a019c97f5329807e021a993c03f01114c9616781aea62f153428d431d876a012c98b42af863a05a2154c2af05520d42991d2db259a49ba990c4470951)) (q (ReplayFast.packedGroup 6 0x466c81e8065038a07e4821860d0dae16bc43e924f07c213fc8205047a08e1d6c27a5047a0e641bc09690c2a08b177c31e4893806e49da3fdc6d70b5d16c63aa904b05b24b5a162d307058a4aa481e90371ff240a4953808f038a08049a342c5a60e3fe481b92a7208600cc81486d7058a40f40e9860f2182038c9278fe510fa4adc31d903b0bba0c7482242c580de074c307806305f24ad48259047058a092445987fb0b62224a9a3d34720714db612381aca0e704ac099907286670ccc17d5369808a4d9e2fa83d8a6bf081404752a780664c1c953904125520ffc81e43e3822a0f8a9aac04500de022201dc03b25794d3e30686d725830f7c96085aea68f0b3c94c534583f201b40455337851e03d28ffd1ff218a074c85a52cfa59e0f8298fc4f10a9a11fa98cc44708fd4b2e01b92770c1a4b2a320c87d0b5f19042d7863ea62b21f431b530d8bf64dd2954c06f231547b6225809ea3673a147438556a0070e648d94ff99ff2023a7fec5f10db219727fccff903f2491c0e2806b001e04941639003231600fc0198ffd2532037481b4ffd9ffa40f2801c06b1ff2462c923804523da00ca7fcc08f248e00fc0228029006607149548ff9260e410c81e8fe52076183493b91d310fe400a983c0dd0065400e36b92b69ffb035c7fe4ff9806601ac9238045007e07140078125255200a41f9919b256a181c7fc90431fca411c81d86cb24ee3fee8e192b69ff3071416392a901ae40047fc90031ff6017c45386cb25e7496495b52a9a552035c800840d1ff54b8e95b85e100764b6643f92d3a3a64c42966c05f048e183c0d652b78bc218ea95ac62707e54aa6821840d20754a9e820841720854a6686092cd21ad49de22c9240a4d70184913525da426430292dc5df0c8148fe2fd83d8a45f183436b863f10fa493c1ef925100c2410427e904aa45315142a684a4a44f430430d82472425488e8ca885ea42720ec907d37f035947fe0f481cf217947f631481bea3db47b486883f7219947b620583ff2191435629d90d4a3b3162c34f51a58cbe4d22449c8930d51466e31783f2a31718841f950d58a7e12927ffc60f254d22fe023925c9167183c90748a98bba4352452c07123f9226e0389212912b1db48c543dd876a0f7243dc0771ffd21e6202935e90e30b44917486f8d924c7a379c3b50de52196033931890c7019c99b486182ea488a299c7630a65054e0a3815282bf05240af4165829205923bec7630ef9061e0ba8186831705d40c54155828e05521e1c3ad07850f261d683c882c705240b14161829205820d4c17703510f861d783e0835b05dc0d641ab82ee06aa3c3c7650f0d1e363b2878c8f131d943c447858eca1e1242fc76323491de63b1877887c70ebc1f1477b8ec61dea3c5c7650f1520a620892d28fd320a43f447df90521f7a40bc871102d212e438886e903b21c44254213903a084a222c8650889002643280089073219441c484991362122420c89b10811f3e44d87ce907f22a441f480991522022401c8b310051efe45987be908f22cc4234819917e2062405c8bf1015217644a88a48b7721ec2dd485b90f216ea29cc8630a71216642e85389087217c29c481990b214e240bc8610a71200e42d8538888b210c222433190320cc23dfc8170661084e401821280131efc00450db80c24c3286cc06b2651435e03392e285f30edc17c50d3880e4c1a867c17b2531432e3b59276831317a40c450c180ce49aa85cc1e3247d40fe311922881eb053407a46fd8ed61bf20dfc17d037d05760a5815c834b05ec0d241a382f6068a0cfc17b033d06860bd81a08ccf1db433343f3876e0fca149c181052506760bd819c8f031d9c3c04e8986ca466a1ecc3b507b1221603b91ec9003164c98a47bd8c564d3a37ac077244d145603d91d889570ed48ff447780c2019c81b43dd88e60f6211dc345067e0bca019c51505ce08ec0358033038a12ac31987bd010e011421b403390020fd428a90cf075e12ac306888509f60f7441c88651106163c0198067217205f4030903f1d1241c431f92c7244a176c2ef85e10d86435c86c90db21961dfc314849d0cc60ed434a85d908ee1bd2442c2e7047601ac8608885010d430628a90cf0066019c85c8061207e0b9c11d806b24263a2e0d88122900320042c78e8b21a541c630683af258a0f72745c4fb04761454867803300c240fc03390b9095618341d7840507ba20e44328883244a436412b81c3115b136428d480185ce08ec40087bc910b003c090480184761454867803300ce42e4173806b255206c4173823b0a2a433c0198061207e01ac909451585ce08ec0358515024e430440090d3027241c41f2928e905b0a5434d480185ce08ec09390c100d64bca28ad0b90956074c25582e70a2a109c86590d307ea42e4307823b256a41c407482e7047601ac1f281208a2b42e4173933f21a612ac3078515094243649b990cb0822030c43f88ad105a2004000925a8a2b12ac30782e7047601ac81f8e8b0a1e145444290cb08224ad49a34e8ba07e017c255860f076e0b9c11d806b07e64adc31385b121b2091c366934926cd221602f8e8b0956183c0bb8247110a4b6299ac41125694ade173823b00d60edc1f9862721b212ac307903f00be074c36692b126cd3a2e74482e709563a2c2ef85e121b64adc865412783ea) (ReplayFast.packedGroup 6 0x18f443f887d23a61fb492790b9212240ec8a191fd053e13b48c351fd831600041ef503d8052011401f9143203a089481e42698bc61014306903900d64b2c04481f521f6019c1349143086245d436b9047a4ee18ea134c03d0bc640f4988882b23a6209c43f81ad04d218ea3fbc06522b601748be90472306010c96587f703e243ea3fbc043080a40e403580672426424407480890fee47f42f09142a427010c3068405207201ac99a9143011247f681c8431258245d2823c04300ba07fc9655039838a40e48718043259540e60ef81c703b6460c87d86f5223901968be806500520114021803f2286438c80e822520724cfc112936b23fa0354831503d83be10449b5503987ea10b49b581df2305019602e917d00ca418c81c81c5259540e61db806b207243ec92383f5084e10b42159143230645d42f0860f0dae18ec320887f203a474c04b90431052438c848817b233140e6035808902fa0edc03583f5084e10b42159143230645d436b85af10fe474c414889321224a0c80e406580ba01ac062924707ea109c216842b2286460c8ba85e120721b5c87d8127223a07a42d7887f23a6021c0f8903c80bb4b3c80e803f00ba456c0378065230610b4044504182ae05aa032c05d22b601bc03292cf203a00fc82090fb011240e61fa9038a08301748ad806f21664b3c80e803f22fa4e4c043405da1660194831805d259e407401f917d09fe410490990fb00da4d140459183038a07c4306840521c60f842f19046a42713fc02e803f048e186c909918325ba20ec9bf933f26d94b7627f83e1272a0fe48ba91430bea0f72909c61b080a074c90983e0a08342cc27f906300ba0fd482091830c1a0f8441d937f25ba43ec0e9936ca5bb0fd485984ff20c6017482091830c1a0f8441c8883106a474c03692dd22ea10c48a1882921224cb40e280c2a5bb03748315041a0c610d406e917480cb4b3c80e803f00d2021c967901d216645f40e2938521c64e5c1fa92dd21f607e48c185e32082456c03284ff0c1a411c1f0504187ea025c03484272082450c8218609230a4e6612b80d0a5bb0fd49c290e3038a4b748ad8427085a450c8c190410c1e410a96ec063270a438c0e2861b25ba47ec100887d2306178c459863b230a1b5c24b9174a72f4b3c80e8069264d4e5627f83ff07c14e160fd92dca59f42cc8be80d520c64b3c9c25389808602229c2c06927114dae2f7924923964c428fec40b07f247f2967c0d520c601a4859917d272a0fd4071917508564e1421a915b2286460c03284ff006e1834967936aa72b45f40e283f521664e4c87d8133223a07ec10090e3230600d411285e30c1e21843f587ed23f621fc8ad863b08561b5c8ba539383ea4b729c8c6230bee4e3e0e081bf034643740d0538d8c06068a9c5c20122394e260448041025a42429c3c81b0f0d4e16022843101154e0e30181a0a6fb10b40475039884e10ac81c537ba5a620d29bcc58f26414c1e2c7851aa5bb04cc88e52af8086021a8fed1fd22e94a9e03492aea3fb12448ad5043807a178c31d887f23a61fb41e2924908a2087c9565041885645d436584a1230940e68ba914303a640e4831503da1c640ee01e9310a073183c95350298c1e07640d6501f8c36019c124925c9ff74c64223853b09453f9612b862923d521ee12b91fc8c833fec44942c58e92138c37d80f4835f00cc16281af260e21ec81e806d0c8240a48208fe5010e0104096901e9fcb07d49bc4641885a410c0939039084e40ec03690410c8201b41fa81c50dae16bc43f91d310524a3c80f487ba60e06bc036803310f6021c01f80e31fc921ee98381af058a0fd401981c503f207d4821860d0dae16bc43e924f208248bc43d9028a45f019496e487ba0820fd443d922ea6f304cc81c4641a65a190243dd03910f619029bbc59b100621a2129c25306a1470e10e85d8a16f15142a684a8a0970e7c0b85037a38616ba41bc2e3024518fe12586a88b63171c34a41afa60e06bc82044778dae49dc95b41afa60e06bc01980e31fca43648149037058a42dc81e861b08ee0fd427f83e1106e20ec42e937f0c7e410c2d881cf10c518fe16283f5260e40dc01981af216e40f430d847701c63f9486c902909fe0f84927887d2096074c31f504b8dae410c3ae87512072412c0e79322a16f0fd4216806f084e410c81d860f03a61b5c85b92b6a6e71c64277534f8b2a05c2920c06f010d412622b92408b6340e42d8875b20914d1e2b792f3888e11f296bc59502d54b2e0358086a58b1f6c8c651a382a205ca85bc87f23a6224c9948fe48b67018c2d942b5856a13ba0d7c2c50cb606ba320c139203d06be01981af01ba410a0d7c205058a00cc0d781c507ea468c962805d0c824d3c85b51a3838a0fd421380dd206e40ec2f091a30ea6412a0d7c2c5035e00ca953d2cd0dae4bca0d7c1c507ea06bc95392c5a06e40f4960c6d724ee16ba953c641216e1b5c030860d258106be04181c507ea109c06e9029206e410481d860f035d190696686d7104e190293bc87d23f7493c86041afa66a407c0748125058e47ec0d750c38c1a0f7c2f092c4a0e7178431e506f8ad211f2823d24f10fa4a6a0d7c5e1035d3fe6223923c858b00cc7fc92a7058a01b48cd9307205240f4837808d008a00fc020903b1fca41cc8239042a0e70194965506f80da))) (q (q (ReplayFast.packedGroup 6 0x370aa1bc14b044a50daa1cc5430aaa0ed424183b72866089c2f48989287237946f3803d287637cc369860d07f650fe0ef903da07a2182a1dc5430aaa0ed42418227131250e46f284571bd60ce4a1d543d827637baa1cc227076a0ce42a1845d08b63ba4a1c8ef328771b844cd8673133e1d5c3c05439844e1b4c371899aa867170c1db83b5029650cc1149437931250d605388d2a86737946f38dd90bce06840e281f103e6364c6f98031082a1b4c30692d90c7550a619c834b046e37dc319814d029e37ec376942f02fa50a401381c503be170c0d08dd8a85f37ec6fb85dd06720d2c11b814d0682053c6ee825b049225c41138dd902f6482c0138de5076e379c03383fb116525c60a6814f12e625c401354298c121774361814d029e05f401383b5076e37946f383fb0c7621f4927942f285250c61138dd8a85f05f40a6814f285e07140f58d930086009c2e181a0a85f053c0a6920b1bca18240be942d004e0edc2e18de703420fec0f893091b2550b60a7814d24163794021804d1b26375420a92e2a85712446f35429876e379c1fd84c91309509e08a8160a12318bc03d9090833f0acc0cf46858156055233ec67d0d0a1762a12c5fb0bf213baa11c37f05b60e944078822a84305fc0be8258a83f157c9de541d89b213c2a0dc21b04bd1c76387871d0bb150662af9406a82f157ca0391cfa39e1672a0ad1e50b3d191632283eb086d504e05a815c8a8f15342a3851ea8230594a07d1e50b35503645e919107224fb40b286a1018a12b2992c58f264a12b2a05c4d90b1e0f948e8851d25431c8408692a0a8131314990540786c202940aa5405a25a3f341fe9148a1c306dc17b50bf9f3643840ec90bea80718040d242618b1e0fbc256425d84c20cfc12e46898d1211f2a00c20b27f2080a9ffc1b105ed4ff60d893fb8476096a9fcc5f703494fde3e48538a75f083c9d753f589c203d29f9d33d094d4fc63de919b05e54fbe35193ed8722161c3c553eb850e0b6a9f4c44f013d4f2607b93c8a593172496453e78ac21dea075c6fb01d547c606291f0901b1efc40682daa7cb0f6c25645338ac214ca195c32b054d4f8e0dd92908013002442d53e18d0e19fc2ec4851870a1e22284c8510a114f7e351878aa7bb0a2415f53db903a117a9ecc8bd0f154f5e14793d589ba03d29e9c23127a317f40d153cf831a0af29e6c4d90a394f2e1f685d8a7931bfc15f53c780e6009a9e2c6730ee94f0e03c91e6a7830e443c493bfa31e05929dec0f902a54eee1a28232a7731a8464280c525014ede26c84eea76b0e5412f53b38e561e229d8c84308bd4ebe0d3825a8fab1f5409e485190a2231240ec81d11714eb645b884908c91f563ed87d4a757013c91f419d809a06729d4c10d0e420bd29d3c1b104b14e7e2f792f4a6c3076c8ba531d8bee010c0d0530583b64bd2954c42d255146662fa9304a2eb00f49c991cb25793f9603891989fc7186c0d640eb81d60a4a051c0731fc9017602e8fe301ca028c8ba51858c1e178c3ddc6d70c75028e05184970f7521ee039887aa307183c061517d891e12028adc02d08264c428a1c04d273d40ee2f7903aa23b07cc0d146f78dee0a4a848c60300a24e3a831c07705c6070280ec04d0c020ae40d147bb80ba4c747f141758bc64bd2088c5e30c121b3481e92f4814701747f1906301be407202bc3af02ea015c015887f10fa1fb4927886107c2044405187baa0c744748c1805d1fc6418c20e917c80cb011c0ab869b052a01949885063a122456c8a19063274e12448ba514380ba03647f15029849e40a224fc49b093e13aa859c42307b9424602e8fe300b6461488e91830c1242cc848804b228617849b2911d23061b348c2509180ba3f8c848931d81b2418a848c09700ba3f8c9b09143274e45d4239931d22fa04dc84853a780ba03947f15361a23a460c2f0805d1fc6016c8c2860921664b0c9b053a5a5161faa9d1c5f5085e0f729d0c36b02b90f7602583dc90872124421539183e64e429c5c5f527154d4e24d9352a57f185495f539f83fa17dc9cec2b103454e4e14f9392a73717bc1e253938bda062a88ed11d22f94dd61fe83dea23b01747f1813b0eba44729a6c4490ccd43ee14482f4a1c708f406850b3a6ea4e4c8c1805d1fc607440f381dd21f6447487186f5009a4d34859539790720f7a9c9c05d03d63f8a9c5c42507b14e1631781bea6eb01747f1937521c607940e581e1230643ec88e86f5216601747f1813122f94dd602e8fe3270a44749ba81d121f54e1602e81e71fc54dd60e2805d1fc607ac8c185f70dea068c85982b1269b04a4848533f8dae100431d52f5806a089492452dd80c60b3c45352cf80da0222960c60103454a0e144839905e9484e1b791aca3fb17dc0d0518783a64db492c80c2a07b1fb443f863aa0731bb420b8c4c8fef136498942698ade4dd2032c8310f82062a02ed17d00ba01948ad90390fee438c1348029008a00fc8a1901d07f208949b5426980ba01ac9a6917d00ba01948ad87f704d2460c871806b230e17bc81e518784d2460c871903900d6461c8fe914301d200f4848931110621f040c5829d2716021a8fed03900d647f43fc8835010e07e487d80670c36435c97a83e0a3fb01ac8e9903b207b40f48a1518780d640f6219808884d3438c81c860d080a178c81e8269223a) (ReplayFast.packedGroup 6 0x17a4113823d06960d0432f86c90d5219ec3098987008a510c8f78ee4930f0d2c1a08d931b66038c8f78db687930ce41a58237047a0d0412f83c90fe6197c36489871b26038c4378db7110e47bc447930f1b65261e2a18555077a120c0a5804325163764071845d0066315c265816a8fe7371c0218e968793179c014822724921fac3f787f3111e222c4178987079237ea4c3c5e7077a197c36486a910de19ec309942b288523464688051008a368a468cdaf00863a0244bc26d015600a444b928b11a217a492487eb111e0d2c1a0823d01ca037c6f58dfb23de197c36486a90c26379a44bc34b068209b412f823d029a053c90580e501be37ac6fd898723de197c3648de70c26016c35483df1072225aa14ce5d1d86504617192a4930f37941fe89869d77124479549879bca379c20784911bd5234606f8dd8900b1604a08426d84da20140a780d511a203446cb48d181be09b64028339069608dc055826d130e4a2c0148dd91b2617a40ee92490fd6209c4688ebb1bba4d2602c92be9d771b246ec85e90052077492487ed10fe3aec6f981f722fb50f46f04ebb8c1218ec20e8dee91a30ce41a58237029e50c45d2480586720d2c11b80ab04da261c9458ebb1bb220140e281df038e37cc4688ddc900b17a43648029029649243f788050dc2374c12592fd05053aee2a18555015601142418339069608dc13689872516053c75d917d03121fbc445886f01aa0344707517d808a053c740845d1826092c0688e069d7701148be8e8108ba3aea8bec1c5008a077c0e38ebb08ba3bcc4688ea29d7709ac6094987a51615542a18dfb1d2e3aec8be8dc7008a120c77d845d175a077c0e38986a2fb037c6fd4ebb8bd237ec0e281890fe620bc75d804501be371a75dcdfb00523bec1e4c45d079109b60558339069608dc2aa814d0296150c0a7920b00860134241826d1df637ec6e38e4b08ba08a456b8ebb032603e46114ebb975a07440f589879d763d24468c623037d09b62a18555029e053490584830156010c19c834b046e197c36488d1130e364c1368ddd037e181c3118df303d650b2136c1d104d9261e114917d08ba304c1358bac91a3010c0a7814d241600a4468898722fb037c6d7498788ba179c4378971911a20bc1e448d1838a1b2432f80431b2609b46ee81f31be61824a16426d8492185402c9349035902ae19c834b046e15540a683410a86053c13688d102f6060c9059447004e120c1db8971015608a4a198dfb1bca379c6ee942f04b61b241248df3139207fc32c8d9307fa26c2055c5430aaa120c1a5814b068237dc7a9944104b63adc12489b50156235a4b8c339069608dc468814f029a05ec01385430aaa482c241814b130e234ca1b8339069608dc2a18555029e0534468920b090605ec013818304da0d04a19825b12e123461368339069608dc0a68341029e2344945898722fa096c0be8027076a50e4a2194351bf61b244cd94290dd637caa1ac14b286950e6945814b11a650de0538df6a2fb4a2c4b8c9710dc215540a6854b029e45f40be8027076e12b2a18c24b01a2374a945d28b286237da468c26d06720d2c11b8555029a0d042a1814f09060ed4013817d04b61b848be8971251623446fb528b844a08a4749517da2fa092c1238ebaa2fb15542a585430aa23824871c24924051b860a780d084db0ce41a582370aaa05341a08543029e50dc871928b04b209b4370817b2416511c0138483076e45f46ee8dd31bca379c02f922707f60ff46f981ff1b2545f6114917d12e11b861a08339069608dca1b928b04b2438c2aa814d0a86053c46882290dc225c401383b5090645f64c3845d1d46091c70748d19bba374c6ec8247044e25c2370c34106720d2c11b943725160964871822912e21b8446884c522f923460a5822911a2029c4c3517d84e2265a370c339069608dc871928b068250dc12c826d128617142aa854b0a861204252898722fa510a136d4370aaa05342a1814f038a512c114897104da511ca1c944d004e265c3708481289151362aa854b076e266c37084a4a88f05340a79446a8970714a25528ba1c60ce41a58237286e15542a1849709024a2c0e29449289737740e381d31bb247f46f95449829a053c11489872886116c9058eab038e00ca945c4a1092e05340a794490452261ca21845b076a482c7558f05004e00cc30d80670b8a06241ec87eb07ea4a2aa24c497029a053c6f586d528963764113898728860ed40139449132d512e24b814d029e05ec9058027288629c4a24c6b501a1511e0d0817b0b86009aa22c3830749261e0a6814f130e26240135443a886116c22b8de4a88737ac22e8ee8a87350e40ef81d31cf150e674781c71d65438e19c834b046e05340a790e3004e37dc0bd8e93044a052c4689439014e261aa1ccdf70aaa150c240849701aa38828bec5550a8610948be83d8884b109c2128206a72f4e5c2478f10a72f186c0339396a1c70ce41a58237286e3adc6fb85550a860ed41db84831dee3c4401b861b00ce438c74982250bde071c4c4924908b21fac7938827272f4db424b8e20a1c7170c0d090e31e8a07fca1d50e3838a3adc1db8f1100ce186c1da8ef707f64e5c033861b029e1ffc96681ad21c63882a1bc555029a150c0a7817d004e0ed42e18483287237dca1b8e93034251060f8943b81be)) (q (ReplayFast.packedGroup 6 0x260e797847781ba374a0cfc19f06720d2c9e082311e5e028c05580e3029a053c6ee8dd9038e11dc9268045004e46146f9843313060ffc6f74983a03e260c6fd86d904f2295a8c2c1c7080249dc8c24477829a053c23b8de50bf601141ec802707ea174c80f86990db637ea23bc61b07ee407c6fd933908ee37ca0cfc19f0ba20ce41a593c1046202ac2e185550a860ed423f869906821b84a16c6b504b550ae1128e80833f15541ed819ea783028c2aa814d0a96053c0bd8043004e0edc2528f2f029e0534905817b0146010c01393c101c637946ee83f70c36019c0a7804301a208f41ef883b26fe20cc0d653c1876e4d960718de69e5f3cbc7828deb2612035470b530986960d040a780d125eb128412d4f2f9d5637ac05180ab0aaa0d2c19c854b029e0f6c033861b01aa385c06884a30d6a08f43319309046200cc0e381ad0ff21fb497a85db0bda1a5c3888f2ea613186c033814d029e482c0218ee9106606b43ff883921820fd41fd808b03fe3c8a97bc14d029e250c4a28026a07f0f6c7124f018cba1d7410147078be20edc33192650db218bc2aa8543068e154499e91990e6a11fc37e87070d29308e6118eef081e3c7a611c41308323ba2468c14b02d9225e2c393c08147028c44b88d08eb717c41a385510cc617643ad87550df9225e0518f00912b124470e40a38146225444b4ad783ce3b4a44acc23112a15542a58ad70c4212b256bcc230696225419c8ad7046202ac37385f125ee05ec0a6814f076e10a4013818f0cb9308e0a7833906962b5c11880ab0dce22540a5834101a2096c611903e95af4c2456b530f8f6605aa984c14b098605aa97bc5550a9612b256bd2f701562b5c2a1855109dd39f60ee81e71cf94bde05586e70e2216fa56bc6e70a861544238842f27562b5c2df528b809a13da7cac315057d21d643a81ac9e7b3cf420383fd1ddd3cf677284131e113b1e017802b1bb1225e6f980df1b7d225644a84971d8d225644b8d928793123c1e48415081222521e4cdb307f636ba051c0a31e022342051c0a30792107406f8dee9db71fb443f86388793028c6c980d51b2e12446d984051b75028e0518f3d1f2a037c1e4814f029a482c6f281eb0c124d8c76d887d1bce493c9844f9581463e54366928b07930f246fd528b81be028a7cacf3d0146037c0f58dd90bc63b6c6f3860d00b64d9279ec0a31e03039406f8dea9db71244763c0d901be374a051c0a31b7523464688d929c4b15542a584a282eb019c45940c383be05d2051c14d029e028c0618d931b5e482c6d181df02ea04443f68dc710fe053c0a6920b1b46077c2f185af25363c02061c0c301be379244ac48f1dc9030e0f5814d0296053c90580df1bb2178c01780c310fe1fb40c58295026204dc6eb8dd50c6f013c34d40c3829e05349058dd90bc616bc912929b0dae37ec6f3848f1bd5028e31b81eb1e7a17847ca91d310fe16bc9b180c31cba4a6c36b860f112a38946f38f151e363a9c06982e50146384a712ce251bd63cac06984a11c2d389624784911bf6034c71248959db63b1c2478eca8c6f3cf42f08d931b5600dc44a81c503be074c6d18da70c6e20a495e8d9b203a372a31bd2f71b9e182c41591d3249e21fc31b86cd0dae371c6db862920c6367c917848f1b65225694586090c16183c6e38dcf1b4e0b940518894a51700dc2f092d90c793cf62f081e91e7a18f443f91d30276364c01b93109e7b07a4304860d251621fc79e813b0b5e3c066d986d71e014a2e307860d03d205340a791d30fda20a409d8d931b66369c6cd939f02fa368c02683b7004d3cf609d8dc69e03123c6db4ec38cc6499215ac14d0296150c2a882b5021539be2fd8e4a9cbb182c31e4e4b88e20f62611c4c702d52b661688bc095af1c4427949718d8a18e23f9c3f91e71067e2a584a48157067c0558ad71b8625c43f94ad7833e037c6fb4987826a3b5a4b8cdf7008a50ea446c1371e71067e055882f033d17a6022804109e1067e055819f0bd2223444b88d181c636da44bc497112b03546cb42af82962b5c020804306720d1c07c8c23055e0aea446cd93105f01143f9c0410fdf150c2a884f08bd3037c0cf83c9879203646e943c981ca125c6f5426d84da3c1420c8f0884db100c2038f1e833f02ac008801306720d2c11b85550a960d042a18551112a09b412d83c9038a17a40ee81eb03ce1fbc1a385511bb237cc6f085f70c464bdc0cf47ef81be17a2354c88d105e0f120cfc5d9033e1bf22f4c3c9038a0d2c1a0826d04b6150c2a585550aa22254055801100260d1c35485e9077a23440ef81db1b7e36ac31185f525ee17643ad86fc8bd31aa46c9834b01560d04136825b079217a4364865f047a36bc4378887111e4c3c4c346a98156010c94585430aaa01142418339069608dc1a0826d04b60f242f4814b0a96154435488d11bca077c0ed8ef31d864e0437a8f011cba3bbc28f850115b2029c62946a986960d0413680ab00864a2c2a1855500821b2432f83c9047a00a42a585510fde37644378887111e038c35480330c2647bc8d947ef8d92150c2a881df03b61fbc22e8df31bc21d6c27947ef8bce197c4b8867a8bd3371c3f9804103be076c7258f491db61bd4737812d1e790f2613680ab0052225c1e488d1044e17a492487eb0fde223c445942b1b8e011477d542b91a2) (q (ReplayFast.packedGroup 6 0x15e73a8f2716fa39d479381bf0862370c79c805703ef04dc724405780ae3a4c0288e751e4e06fc2188dc31e7205340a5813b02160ac476b405783ee39240278e751e4e06fc2188dc3005607dc724842f1e8a07942f184231e22183479c83f502961fcc7ab887910fe015c3f68e6b105a062a3f9ce4b03ef39d479381bf086222346e141bf837e1fcc0fb8e2100ea01a443a41f78fe606fc0fb8e6b00d601e443a41f783ee1fcc0df895900de3c4479c840502663d141008ed692b346146e141f783ee25625bed15b1bed21d67888dc3080e3ce23f9c7f310ea06fa0fbc1f71dee39d4793915b01a637da3f9c7f3037e014c2a5855100d201b4037806b1c423adc7888e6b1e72147430d84ff245e2df441d80cb241d1fce0e287f312b3023c6e147f383d63d140fb8ef7037e002c73a8f27274607141a58339046e07748fe8e9283ef06fc0fb806d1b8601cc3f941f7837e07dc43acdc31e7204c473580710fe7036471041f79d6e07dc0df834b0a960d042a8806900de01ac71082591e2239ac79c851d048e13fc64d424f82763b5a0fbc1f712b2370a0fbc1bf00de1fcc78841bf815606fc7a28e751e4e456c77b85e103ee3c442478f53049e00a401f80491b863a4c20a81e510ea0f14228898690eb39d4793915b1dee474c43f9362849f06fc7a28e751e4e07dc788848f1ea618241db915b1dee17840a6814b029e02ec76580270922087c75b817b1c423a4c02f824f007a073443a515b809611cc93c41f7837e3d1473a8f27130e11cc77b83fb1cea3c9c4c384731dee11440df8f4503ee4c9c6e141f78bc2183401881f70789261e1a583390296053c05e80c1009208ca0fbc05b1056493c9ba41bf815606fc6e1924d24ed06fe73a8f2701564e8c77b81f7037e3adc02c81d1130e3c441fe861b21822c6441d937f035a08f406592871c41261e75b81d11cea3c9c9d18ef706960d04248848f1c423d4c131824f177625662098f38837f07dc73a8f2706960d0431181bf23de07dc31181c102fa39d479380ab27463bdc78883fd12b207740f38e931dae01242fb8315034525661a5814d0672052c0a78959004e01241198bab018209e42628bec83ef02ac97b8e4922b63adc0fb8986a2b702ac97b8e4925fe3a4c0e28e751e4e01648ad882b104e4afc9cb8f52a2b739d479393a31dee17bc8ad8f38a5ff07f44c352f78696053419c814b008e4bdc119818d02154bde0a5814f01754b6697f939aa4ef00fc045524d86960ce40a5814f03fe0214119803f01753b2e0a6814f02fa01ec013487590ea492273acecb1cea37dc257834b06723cbe11985550296150c0a780c10176012c23e4ecb9cea37dc2578555029a150c0a780491d963cbc25785550a96129403480e51b8546160988f389e5f01bc03a8dc301b63882765d20b08fa49e273ace7501c2370a73ac0d71c42028403480aa9c9713b47244e318b0e0592712c5dd03b218ea6fdc56506ca1dea6f9c1190e5639d26f5d1930749379e20a841d1ddd379603d93849bc3052c0b44dd983a207ac7594dd780de12923adc019003618743ad4dd385b232026c9c4ab08e208da569c14b02d52b162f8865c94af1cdc28d49839306295c06a80d91b25295e4c1808514ae364c6e980711bae04c46f74a579306052c07180df055e36da4c1c08500d2152c037814b02d61554383c5ad094911de0968e30810b02140a582af8b5a05aa0cfc03d0bde1c1c9cf40a38bf601142188e4a810b028c055819f130602141578f2303f211da157c0a3033e05f452b80851dd202ac0a685430aa2053c31982af158a17f402181a3004e0edc78283fb15a607a47658091056213da569c3b7086e2562562c085033e260c15780a302fa295c05586630aaa150c23f834b067215441188f2f0066077c97b80410db61a642fc84f6855f028c0cf817d14ae021477485e11bd602ac4c186630aaa150c23f834b029a0ce40a781c503ea07c476582311e5e00cc98287ed10fe0abc01383b70b863c1434c83fb0c1a1b0c95b42af80663b2c19c814b068e010471f82bb055e0a740538ad2810b038c0424707a3960f1223bc87b0aaa152c38384a4810b067c4c1808510f611da042c0a3033e05f452b8de5130602ac19c8347038a07e40fa81f11be637846ec86d7081a2b1402080851baa0aec14e86db19bd2b1601e85e1081a05340a78027076e379c30692d9267d260e051819f02fa295c8c28983038a07c45628e251bb237cc6fd8de5007a178c20692d926c53896051819f02fa295c8c28983038a07c40718ac59bd63ba47958f2300664e7c30486cd0bc23b6a4c1d1850aaa150c051819f02fa295c23f834b029a0ce40a5814f130649346f58f231c4a0edc0138043046200cc0ef8ac5014e2eb2926c0a3033e05f42aa814d0a96053c926804324ed4936051819f230a05f452b93650082038c6f98de5081a49329b2c555029a152c0a79277804e37761db84a29307087c6ee89831e5d37760219446930705f452b89831bba10346f982251d1d37760be8a57130605340a7903f1bba0edc013804101c649366ec8df31bf637540ef86d70c124b8a8c2c5550146067c2a581f926fa128a797cdeb044a00ca4c1d42b1bc9067e4c1819f1e5e4c249b24ddd8aaa152c2a185511bce08948d949839e5e038c4c14a57829a053c1da8045004d) (ReplayFast.packedGroup 6 0x11ec70381ae83ef07dc4c14e07829e052c05d821f24f211440328dd51c0d07de41781f7011137562f78dd483ef20bc02b82b903ed383e2aa854b04ae128a704c0690949381e7728ea324d6383a6fbcee51bae3a8a6f3c5550a96150c2a891b31cf2375e0338de69bab00f470e4c239b5e015c23a806502960ae406080290092087c9b58da295af3ba406e8e0e85cf00cc06e8e0684db00f42f7924880ab1a3405e402b80ae375c01582e700aa3cf470b826c85cf260c1db8dd71d960b9c03a930885cf00ac1fa8057063a0b9c2478c2285cf15542a584a900ae375c15c402d8572260a015cdd7005637dc4c1402b805638246eb83b71d9600b49848c9a805b01d464d402b80aa0b9c015802d15ae3b1c6ea914322f92b5e02b8dd705ce00bc0188e3915ae3a0271cc0571bae38d60a5814f045a02ea173cdd700ae260c15c82e7207d25660f982b485cf260c1ed805700aa17c42a586630db238d434a869708a211d411682e70d3e095c0728eab25b2256212bc14f04ae01cc0684c9b81ca326a173c07d01ca0b9a71acdd71306015c0a5814f017a1a4c05d4e21803649b270ec3c52396492270bc42f1cdd384e25082589c1303947824de78c364972446c011002617c433186d90bb222346ecc695016e1a5a6ebc5510a86002c0428dc380962df602384f0912b18840058085009205342a585510dce10a490b8ac504061d5418d811f0a3d015602b898300aa0fd418e8de700aa260c02b83f5063a3bcc2098f348c2705ec024802680ab01544c1861301ca036444a8f228c27015c78686131d1e01246e1461380b62df4779803100ca015c0a585ef01ca03647918e1d08ea125c0608f49043e184c9d292489b87039415c8f2296fb015c0258ad788f649e202ac0e500aa370c4c1805516fa0edc0328dd71d96012c02380491df61b3456b4dd7930601540728b7d1bae015c0a6814f1c12482c70080331e563aac2f18dd89c134c2406c8e0e9c0317ec8594dd780ae2564005927896fb039402a898300ae2df400580750572326a5bec0e500aa370c6eb85e101ca2df402a4df78572015a5bed30901b238245be8dd980b222ca6ebc0e500aa0edc4c18ecb008e03646eb8e3f092238026ebcdc300ca03645be86090d9a4b8a6e1c4a1091e326e06c8e1696fb15542a585430aa23aec9014ad79d0238e42f18efb0c1218ec43f87ed217204a4a14405593062df402a80290062039456b805680ab01f403280570296053c02a80e5017a0ae405d8dc3043e08b44188c9b05cd370e228887512b1015602b800b1bae370c228805523a621d407289589baf0124005807d00ca087c02a87ed10c203640728e07092e0b9a02ac055106a036407285231c26125c7824055829e016c02c80551d4e4e647094dc38296030264dc7c110c12df64c1806500ae052c0728b7d00b6183464d8f2b08ea0ae406080290092087c74b93a510c1326e306806500ae052c3668c9b12b249e406080290096012410f8e810bc640f264dc60d00b60194961936296fb019402b814b1e2a3c1423a82b922b6030401480491dca087c74293632402218256bd27912b311d423d8ee8911b1e3c1a385510efe1bf243ac5e107891e3e331878f0db61b02419c4231cdd20b621187ee8fe747743bd47ef88e212aa032c057038a11dc0328dd90fe60ad4042807b038a11dc03287f3056a02146ec80730fdd1fce0f581dd1d1d1fbe03285550a961fbc256406588ee01940e289831b7e0ad40ef8da28fdf11dc0e28dd90c521d6c83181eb03ba399c74785fd056a021400581a3056204a4722475b83d62b5a23bc1c508ee260c15ac049056911de03284771b46076c3ae8daa88ef1d7473e42b58bfa08b40d04065838a019403590d90109019615a8065038a023c0a5814d0082042c2a1855108664dca032c2b500ca10cc3f7406580ca20bc23b9345039e17c40e281db1cf20684116898288ef396471a812d1d9d0ad623b80651da6071415a81cf1d6511de03281c5056a07a40e98e9e856b01b415a42b988ea49e2032c5550a96019415c806900da01bc0358e5503a6399c3ad84ac8573071415ad329010901964178064849f05340a785d10ba6009a032c065106607de2aa854b037f01a46eb4065814607140478087086a01b415a806503a639140968f3480cb11dc75740579cea3c9c0df83f500ae3bdc1278e93007a17bc0328dc3086a10ac79c8f451e2218340fb81c5039a078c75b8ed7057239ac9bd922e8573504496541f7837e39d479380651b8610ac78884351e8a015c77b824f1d2617bc1fa9359037e015c77b824f1d2617bc01e80ab87ea4c42032cf39105a01947108071057101960df807d0156015c21e81f701a601946fb41f7849e3a4c0e581e11d6e1bd476b406580ae3bdc1278e930bde00f40df83f500ca07da15cc24f037e39d4793834b0672052c119808509820302055c0571dee093c74985ef007a06fc1fa8e751e4e10a479c8f4503ca223472481311cd601e403280aa849f093c00580490155093e0df8e751e4e0ae47a284351b863ce43f99143049d1fce0df82b91e8a39d47938f39086a07dc6e142b980ae150c2a884ef0fe6370c79c80911dae0ae409c8e48857305340a582b902151fce0bd814d029e1fcc78883b7004e3ce403c882d826239aa3f9c1bf00fa18cc02b83db0879))))) (q (q (q (ReplayFast.packedGroup 6 0x81297bc5650ef54b9e1c68164a5b346543bd4be9819e2fa2969c14d05164682966c56506ca49dc0a952898206504a93cc20500da08327abc0cb071a3d5a93bd1bd1d1149b608382baa4bb0f2ca0e524d8ae6469a91ac0fd0206009a913c56f2079485e1b89288a41f0dbc1a282ab046148361a283370696461a905c345066e0af268ecd1d022a2da237ec28d0df947f615e82bf009a06828fcc98f132617628f0ca91152a176262ac67518a947761b781070ae6057411682c08f231cdc3c84667889a199a8e5c28b004d470e1b791a1235e0a342ec4f2b8ade0f2c79584ee911b0d8c2b2888d1e1946de2bb815c85870ad416147438fae050a39fc7430e7d467613d82751761466e2b7847ca333096c8c1825ea30f46bc8e18350a30b09bc13a8c16a30701cc0e0517d873647828adc28d06a1450e1da83b7086d44760658164a1b315cc0ae4ddd87723772867cdeb2475430e00e8124a07f09ec1378bbc8df31be42ec503d879611f281dc10702b91cfe39f85d8a06703dc37f8f00a0530dfc8ce4fe38f920e927cace8901ee1bfc27a4f578b0a05927a9c7db10c93d26260923c9e8b0dd405c823684d302e41344f39823216140b14f2b8a9a11f2793c36f020e02e40ae4f158ce64f9a788c1071e013c362b294069e0b0f343024f01879613d277dc3711c893bde42f8565237a501a779c10705813ba62ec86af037a0bca772c2ab04711abe39a873b0bb11aae35586af0bb13b5e2c784a89da7085411946b187ca1482356c6ad0d621762767c60f230d228e3b288a28aab0fec2aa4e258c1e3892765c60d267d190620686409d8f0fec8614e458e32391275dc38f27bd37de2b98df69bdf111c6f74eb78bbe3972759c585284d3abe1ae93bc9d57075c8c14ea786de4f3a088c1df02213a8e03881208d0b0164814421380be4db20bcc179042511161d8844486c30d843424e3f8b0e38fa70ec38b1c39385e2c58e1695af0d9456b48b38ad222ca3c7c6250f1d3a7e31091989d2f104c9734e9380d64a3a747c5f722393a160e992cc8c2717f43094e81876e3b2a73ec051270539e60ff931c9ceb10cc9b44e6f80f6466a735c051219d399e1c89191117a161c71f81630e42043428f4e598ab612cc2ce46858ac61a1272ac4ab063a08c2725c5ad09a93926082815c9c8b0a240838f949c7f0e443c44e3986ca15943ed919502a64f247444e3583624a4270ec5832765385e22384c30951383e2c39191117a058c169878890cb158c4324e078c5614341f94e018afe166a6fbc1071be31c642794defa61a11fa6f3c28b1b2d37562be855f0b35372e6f88def0aad14de91a816285ab22f43c587870a6e0b5440a4dc78b0a04540b14dc38a52167a6d3c38b236d368e2cd922d0f11367e1cc93a69b370d1419a818d0465365e12d825f012e4f1a611c36f27760af25bec36f064206349dd93ce95af15940aa495989fa40ca459c4470986120244ac155111b1f7c45d877a907720ec25448838f960592432c0a702a920ee9438075094520be15d80fd24e11b9e0c6820c8c27012411681a48aab17848fc929a8a87474c81d44298ade0f2622387f685cf01ac90642b9829a053c3094257879611020fbc03d25a50196260869e805b11c434a402b805600b40328db703ee03746cb406583ee00ac016898300ca015c1a5814b068211d412b825904be0b9c6df82b91b660edc7658e01005201246d783c91b46030410f936a857300ac01682e71b7e015c6dd8983080a0ae40258c2285cf015c0fb834b0682095c12f8259005600b44c184751b7601944ac93a3091e4ce46d18daf1b66087c01e82e684af07dc4c1805704ae10a43118543111a0ae22a1c9830aaa152c25693a30a8615441db8b7d1d9510a612b802b005a07dc6dd898300ca015c6df84291b8e1b3430486e71b660edc7658e01008e36bc6cd841125c51b9e2aa854b27c910a6015802d1b7e260c02b847503ee365c6dd80650cc6123c36e8db300c2101430683df1072220c43c8dcb0bf21dfc34a425784ae00ac01681f71b2e36ec03280571b4e017c2148db30dce36fc20292268dcf00ac01680571b76095c0fb8d971b4e017c2148db3130601949d18daf07f2489a214cda7130638042478daf1b8e20bc6df84290dcd20be2f0841111651b9e1db814d029e17c431086e7112a009c0bd8f0084af260c02b800b057107de4c1805703ee002c15c802b005a07dc03a8db31b7601c46cf80731b4e186c029806500ae36dc1ff901f272a21946e3883b1b9e4dfc3128fe3047a1e3a0fbc02b005a36ec4c18065250e08f44178db703ee369c9848db307fe375a0fbc82f04ae07da417c02b005a36ec4c1806500ae052c23a82b90922456c0608029009236cc6d7821f1b460b9e1fc936a83ef260c2aa854b0a86154425183b71b863b2a0d7c1af1e123c142058ee4835f06bc77783ff1dd106be1fc83f71e3d00b6417806500ae05340a5814f03ee0fd40168085057249e405d8e3508a211ec10f82e702fa009c1db8e0f035d0b9e417814f029600b404280bb043e015c93c847b08a238d40fb83f500ca0b9c9439309047a379c6ea8df685cf00b4042882f00ae38d40fb83f524f211ec0a7814b0176087c22882b900ca06be56b8dd505cd00b60fb83f5105e015c2a5855100de01b4034806b0a3a260c01692791c6a) (ReplayFast.packedGroup 6 0xe2c0a3888d0fb21f1c11088bd06621e1c14282cd05ae0afc1a88e0d01ee03643ea41798d42071411e829518ca26444c68c6718622b6c8f98c6328ae1d8c56b838b028e0d943ec87df0f8e22f445d87870ef61bbc39486d30ce219ac3dc85bb0d721fac0bc85d9030e0cc40ca8653059a4312782c6df0db61ab40ca8f052489193e3b5915a8c8f011c02482c0832702841b384f9105e1bfca3f945704f23c34156948103250ab61a2821b0176011c9cd419381820d9c1ca8193041a080c37286470c9e1b7c0be825f269a4a54009804726b217620c9c39506ce05ec156860103264a5405d825f0042053ca3886aca9030e5401f929501761ad4a0d4f0d9b0e3c34582545798ca515c56d547f905e1ec4a3ed47b176209e45ff547b84e609fc6315477a8ee097aa3cd2950176005410d941b28ef0964a3ac629038148262b79208a51315dc1b89288a8e74cb4994815c89f313e418f8170a8831f6ca03527789c2155a648c37102064e6a27ccc910f4e13e290bc71f242d13e641784f924ee5102a37c7e50fae0502a20c82f182e13e413c8cb689f31e5c27c53cb8952129c22693ca94d329a45368026a8771c6490b44f9905e4844a1d826702d60dc47229211196e2d24417943b197219d41b187b702d65104a3984f90fc61bfca375473969232ec9e48c82a6fb161c1c8937ca8e31dac1a8537da32222f49be4c91905e3242a35c2bb0c020afaa33c7210a494616a35911c99234614a338c90a8df46543bd8559020e465aa36c5610ce61df227cccb9197632dc1b18587072219d43bb88af232222f49e481631c7e320c086872109f150eea1d8c16a8d71f9c19854698fca1f5c09e546784de099c61f5465918a1f9c6e3546380e2047aa26c069010d13e614484f8a88722bc33a8776a877319c59a942b18c549de138826718c53c3693b8f0c95d72bac6184b9b8fbe513255ecabd17352c1e63280a5160d2c2658480a518cd50ce7ce8f9103c63e8aa18c54f0a8213c293cc0ad24f2009a445d1ab074914de2c285369103222c44053df80d201b412c482f905e05c281fd03f27bd509e1b78197287520be3d3882ea78b18a43605383a8864f226ecc721021a4e0a417c82f1bb20e540b8486586ca21929bfc1e703d60744872533f8d424fb23a1c7430fc94b461b2919e9bb3412c6ec92d106424f7a968cdd9209620bc19f833d06de4f7c0c691a925a20aea37ec4df0e661c2c37e4dd9874e20be41781709b570e442c3937f27d925862b093c4905f0c7ca13817d105e08541b78961031a46a40d9823302d650c405c85c30ba21ec434a475b8eb636fc0f48daa92c320bca13817d0f6205ac0a58961105e05aca13933d042a4cfc0a58dd90382466400d86b928654cfe1b78199267e055c1185433a86649926ecc7b102fa08542e586bd0c5a37649408be9051603f4969854f0a9203d428d812292c34ecc4b0827f152937662e385bd06de3762a13c31f284d513e1fd8fc0a84f509c41787b10f36513ca318c0304fe3622a31d46504fe518aa1bc391286d518e69294631731513e14482f3289e5182a32cb1f17a6518e1c49436a8c30a24178482fa0965184648826b20965184417832117c1518618f882ea8b312dc232543d814250f244ac3650aca2252a2bd27715ad513645d877c80ab01541185435915e22f470e482f905e05c29efcc9104d62f82417c36f28b251340c69435031a20bc10693df0eae3a9a9efc18d105e0834a2b816a905f06340be836f00da4f7c8f585cb02d650c48d48345105d517e6d681e91b81517638c82bca8b7111c2565459a89a509e0c68205284e05aaa2bc3452352055ca2ac7570581514e035811ea8a3196c044544f85120dbc9b5873b0e7a1cd43a582bf251e05ac710814b26d95136a268bbd04fe1ec465b544d84e209ac3d88bfea8970f94a24c58f0945511e1a28230a7bf06341b78041007e4f7aa21c7e7118a38faa20cc83195e32ec5a481198b0a0e4470e811926fd50ae1c6942a8fab0d943ea919e85570aac1a8543d8f8e2b5aa18c0b328614dd61b29374a87700fc118543980e2026a6ecc197046637641185437842a09648df80c50d42463e8c78e30a86b0a2415d810702d550ce3b591c2a8630dbc0ab80ad23960aeaa17c3f50c7950ae351911d231f463c9f653a987364ea2a14c5831d75509e3ab91dd16f93c9e2bb8f26a8234a9496553e7816608c29f2c11305b94f7e8d48345057549b6189836f031a0a24936503b8ae640ea9e7c3e527994f262c3923aa62b1c9439487b9262937de26c8df6a78f48a428e53b385124dac86e876b27654f061bf830507494ef6186830517a549a69348704a7770d643bc53b3851243741cc876d1dd14ea635d86b723854e9e38b81950581199e10e8666a74b20048cc862d04b54e6e0c982baa733064c16053978e4220029cac77f05814e162c994089fc70d5c4324abd966a2e6477b8abc95d7349477b8aea918f3f8c4634de7867a0d146f353839c7e4dfe8c78162a6fb38fc9d48162a6f706048e551f1a7da47c47185375a32a1f6c1b785651c722b5c3bd9373868a02849b2536d8eda08641a8536b86de066438b82bca23b161c88e536998c63c3458251b7817246da9b2c669046d4d6614682baa67f066438b82c0a63b063433486ff18454c3637f93098cd21dda97fc657031a)) (q (ReplayFast.packedGroup 6 0x530634684c504d152fe29f84a2a97b0e3440254bb92422414299893aa97312ec25a8c98a96f212c2cf50c38a5a020425d841e8a0b15f42824d03802a430a384c7091a0552061858bfea5ef0d943ed919515ae4bdc0509480a96b13647334d1da36a1dea392c7251a3952ce1c49492a9630f6427a4e21a90e38842ec41a59cd606942fe847ca74f0c849d353e7831e4f9aa57c57309e103be17580ee9fdb3d9c80981371fd952b600e801701a11be68d386f90aad3886710802101a152ae2508497086d1bee0c080230032048417d40ef81de1bec14954a98ae213ba8dbc375236d39262b9837501663922a53c1cd1f990b361c582cca23b0e3c88e51bd873246f2a52d1911b8d528e1c58587022651a6a348162a9431cf409046f781de1bdaa4fc58f1ccd52760a58428a6af05dc9ab81aaa9370d643bd549980964a1226fc73309be146aa4bc5730fed2af655e9326916318ac45854958086491aa49c7e5101e3762a48c389072234a2a47c21106b61efa9f2c68d1e893766143830327c91df61af877c960b163c5828ed69ae302cc0ae4c65873206c41c885871c6a37641794c558fc61f943df880f047e0b6a3c6c78d1ae2319433b8d868f1b1e343398c548f1b1e34631548d86360bcaa45c1910409522611886630bfa1a52a43c01f00320342a42c7372571520e42e872ea90319a411a547fa6b2155a800c365200146ee1ca836923750a9614382a4905f0e44417547d85220bcaa3dc1b1073250da997c53b265d51e60d88399237d5146215808885ff0a1c17f5423a8a2080a17fc2ff284551c600e800f0179406e8c888bd20351e163508784854b0c0c15242578cb6095a166c58305994e361f2843ea33f467c74480f72719515e1af8f1491170c244458eae9103220433d542182f605f4102541b807e02f2a04c11724fd4ba610292e90415088e111881aa80718842ec53f38092080a9e3c669246d4efe35f825aa77b196c105539b873206c418b939b0fce231471f93ed0e421a849fd539b862e0e442c3888d02c603140869399a6d2367a9c6c6ff232d4da61a28e34a6b3137426d8292a5d3010ca015295810204fa93fc38b0e5649fc70e52458a9e13ba8fcc1bb04b147ce1748258a3e308548d68233009247b62fb81a2a3bf0a44865c709219545f635f917ca37b464445e937d068a406a8ddc2151e1a23043f1901a8d8f1b1c3bd515b8b76153491e500589b24012786c3650aca1f6c8ca8f0ca0370e448f850058e42147a800c865237a3c5279cc3891e713c3656b91bb0ef53c1645e872110a13916028938c9c6322e43e38eae9c1f003c00b80869a071c542ec4b9b8aca0d945cd8ad6992301249604c3f83be07747d64be187760ed42774b098092011c15d4b07917a2142049c09302e12c1625683e509a92bae15f804d0579024e3d38092957b005400580be9523008400980ba931f161c1c88162931b0dcc38f85710f01231e1c88e0e911b0e44718482f874a464c9e44815a77a340c1838be08fab1ad4a04478d8cf235ba3c3c21b015e47b2394c3e50cd7163c9e34093812619ac190882f233a066e0cd8c3e8e4b045c0898b908e2f1a84062825c8e174fcc12e46718fae1f92335c31f012516ee1e591de8127024c0b8419b84e62f82081c10303360b0227cc8c70f150cc610d93e881fb05fc0be825a8127024c1b88e4501f902965f480a485af11343fb42d5a7da0e442c393be81fb024c38c80fc851717f434b40fd851613e41ca879b0f6220bca3e8279152a34945488d8917324f243f388c51c3a4fb46bd86a10dfa03f2145c4f9072a1e6c3d8882f1326263c59a8c3118ce4f243f388c527da38743508c5b0dfa1c64a3e80fd81fa0d14145825f17d2040c9cc40fd86e2052c6488253057e0af407e819517d217640da825c859b1cac3c642ad85121c5c3858ee884a71db4974425184a24a42110c6b90d7a1762107c4d90ade0f2c27741938b8e1a5a0bcc8bd267e1d941c48149232222f471882ad018a2054107825e812705cc27c882f01261ec4a3e8395051206c41798e3506ce1cf43a58751057e3a4c10540a584ba506c0dd802681271ec4049898306ce13e41ca882f0f36064c350817904f2361c6c48d25160a4da43b183630716051c052888d0fb2088445e881505aa1e1c14282cd200a378c129417983261e6c41787b1012631946338c3115b647cc631838b06ca05e406a82d682f320bc6328adb06ca0e2c63191f3131a2644350947d28f613e414a817915ae1f643ef88bd117638743c3877b18b61c9439486d30bca19ac35c86bd0dfa1ee48fc87eb032a194c0c3900083271e6c3d88093105e064c06a8b09160e2bac1988279014a2c12198c38b105e2b6c8f98c6306ca0b5e55e8e310fc61f9c8ca88c50ef61b249f6419389f21e6c417947d032609e46c38d891a4a2c143b1936906c60e2c0a3888d0fb208848c888bd102a2af4156c38b0b0e38fc16b8162832731946338c3115b647cc631836515ae1f643ef88bd117638743bd8c5b0cd21b2436986670dfa406c329864b23f1024e1b384f9072a20bc05080930f3e51f415681790dfe191c94a86bf04bd05e6a2b82791e19024e41780c101420d9c27c83950326191c94a80bb28f250840108093029e086ca0d82590d42193c782862902f209e46c38d891a4a2c143b1936906c6) (q (ReplayFast.packedGroup 6 0x1db43b5876902f608f41248247048a08fc7a58e1f0c4a1b0424b92991e4a0b243d88fff1dea10dc92d85d90bfa18047a38eab1e99496e3b087691446298c1d193869fff1db43b5817b076a180c2ec4eab8bca0f0e22b83c2807707fc0f881fb0eda154c1a785490a82153c0bd83b7106600ec7a888b110bb1804277403b83fe07c40fd88331dea0eb41db8eb51daa07143b6876b06860d240bd87210c320b441798eab0bb2176c2fe86011e8e3d3401d86ef1c8e3ffc7a5885d20e7091c2508e1e90bb3ad41688619038a06ac3fe885d0e6213ec1738e6902663cda7ffc2490cbe4d5a755ceb505a20d341a1862704b63d2c1248c7f07d6320479b8501027239a41738e4690670edc75a8ed50eda0d342a9876b069e15241a18541069205ec3018427116217647a882f30c4e0b4412d8f4b049231fa3c7c0430eda154c3b5834f0a9215040bd878f076e3aac30188b10bb2181c313955f115216bc91286d71eaa20cc7964eab8eda0d341a187691d563a84762860f26c64adc76e86c30dae189c36091ef1d993aae1db876d0ed605ec75585d90c0e189c83992251df93aae2fe86011d56183c75c8ebf0da6496a755c8a9208a3d623c7c34d068655847ff878f047a09649358eab1d523a942f08ecb092e3ab2755cdd71dce3aac785526b9d925544762478faac61e3c7648ea11d8a17847658ecd092e49ac70655638c1a183c754478f8eda1da445495630c4a1b0436192b70f1e3be2ab1d5632ace3c0c7558f42aacf0b44aa685e125323b9aab1cea92aa23a927ffc76d0ed605ec1da86030bb2181c3128fff1d4222a475c85af01461b5c7564fff9ffe557c45485af0dae558c99195659e26028c783556380ba028c799555f9dc639742ee85af0dae557a7ffcf0b00ce3b44454955d1e861b5c7ff5561aac2489478b55618c1a489476e8ebd11523d54ab08efd01461fec79655619d563cfaaafced901463b32aaecf3b01463c82aadceb11d0a386aaaccf0f1dea0ff46e055578bc2177c77f55558bfe5022aa9c4b30ce61fcaaa8c5e107f64a6aaa7c61d0c52081aaa6c60f0c790f161fb84570bce0f7c00083c4aa97187436f865caa9339bc24387f6a3e70d148f955478d46228aaa2c4bf0196220aaa1c3630cea1fca9d4c7692751220e2c0855d110555062c087f2aa7f044c91d830328dd481e223920699230acc648534b80d64d2aa9ec041248d226612581cf0c2a06b444c863e90df1cf408f46a988ba00dc354886ea1fb441c87e84131f4d54ee3ed92d0aa7315bc24155378ace13ba916c5810b3a48b471f55358a9a14fc2775533821613d2a40d48119e554c62b784eea76f159c9db4bb58cee2ed2a97c11307120762a96c56d02b950262b39196a6b7509434a876d26b54bae96892eb02c54d3614394089bcf15fc1ac83850b3a219c4348873117a46543e488510ef20e9439086ff05fa1d7a146c28d0442379a40dd4b710491a06340934c8d1f1a3c38d878084231d94108881b1d7554ae1c78da2a5ff0c8497f4f118e323c42a0fc35d283d0cc606683308ccf1ae43335529869600ac3348339046d365e07e8d96a81b161ca0647f38aba1fca9f8c07927e1549e39e851aaa4b0e3c48453d98afe4f642cd53178b1e4c5aa91cbe5179a046458b54e9876e05f4a745521a9da50cc87acfb9081a3f4a82fc4ed0575413e87a904f0492417aa8fc3630ef154762ae855f11e94b661ac92d8aa37152425254bd819652f2a8cc3831b8d545e03b928ea5cf032c9734f6781b2035406e8f66aa2b15242a984a8aa27163c28e5511a6160aea7b0c0e501c63d82a87c07907e507860f0859caa1318bc2ec4feba6fa22ba7b9d5091ee6037c7f5550d910a146aa61c1e5039643ba82dd4c320b603947b9505ba986416aa85d4ed29df3ee4a778fd2a1e743cc7e981d31f41542606a80d91ed1541e2a6853f09e55316a6288c4a7b34f6443355058afe2142a81c71909ed53ce0bd94f2aa0315e43c046478c8e49eaa7fc5490aa6128a8ccc3450512466281dc371207553f620d8110a9f702040a154f9882a44aaa2fd45f03ce07ac76a494992ae09bc4a454f78466012405e54eda9da44d41fe914ea9eb3f2c8538129210553ce0bf8232a9e353b47dc94ef87f63f0aa76c409082a4482a75c669005553a6317867ca9cf037c80454e5825e429aa71c0e31ed143ce0e881eb21e553867b280e31f51537e4a1827512a952fe29d94be9b4715fc6d1537fa6fe537c0e981e91f39537e9bf8fa3039e3eb2a6ec37126f60afc15e817b246942ee85d8fa1038e3e5a85dc1dd03a242eaa6dc57708f953660bd817d0411535e137827512e5533e0bd94cea9ab0f6400885d8a81f1604a078160a9930ac4a644aff8aba157c2ad8afea9a717d4277400d801a002c06854d1a9a209ec1358c8aa9a32eec1378bda84cb251c1328942a99f05f41015433a28e457c2048fcaa62f4c5c25150bd85fa0e920f6c359074907868f2816283b31604a07816283af07840eb81d9039a0794a1941d783c207b40eb943283b33e4c0ec90b483c342f4a6781c903c250caa67d0e503963eb285ed0c5217a07547cc450d8a1a4d4aa30c07100e65182a66c55d0ab62e32a65c4d90fee121c28e54c989560acc27a54c786e2052c8e5d1af23960d42a62c84b0b39530e06c80dd1f9543d6125824721e9) (ReplayFast.packedGroup 6 0xec6e0834d068603644498e1f1362096a449c0d9112526c607284971e49224e4528e1e90c7180c06f8df52166039479246c180761b04105474d82763cda360c64b02f617dc713886311261db43b58fff0bb222642a483430ed20d242a78e2b07fa1d3417986c10cb6298c501872b0a36293a360cec1038a0d341a186570cb61b0412d8f5d049226c23a6c5410a9e1d342774e2b9c561d447814e2b9d4a071497c87ff1072434c778486390c6224c01d817b1b8217dc3258fff1b62389c71587511ba138ae6da8da9038a0b4494c83bd00bd389e3b6876b076e500a702c4a11b91375e204805b26b936462f0841525e125c609d8f40914f04dc719489982763c2a449c8931d8a3ffc431864b1da9224e75088931d92226476a803b1b5a01640e28ec6913300ec6d688931d920ff475081c51132187445348999d42071444c88a7a03e3b7244cc1c50dbe1b063b687690d8208f46eb48938eda1dac0bd83b710c63b542fb940290c700ec319820a90671244711482b9d5a3a94754882d1d711e3e7858ef11e7e189c7ff4615891e37221f5c409082a3b9a1e3d24f0a4508fe2ee897083533cdc2048dbc80c30b4416c8e5a80bf017c6de8f0b07fa3bc202fc05f1b62101c773405f87f2104c6da403b838a1db42a9834f0a9215040bd81f103f600ec0d4823f00c20f1c1db862b11623ffc2fe83df091e12441f58e0d1d423b44762805f1d9d0f7e1ef8ef1081a3c821f5c3eb1d62399479f8f3b0c1e16cc366824923490fae20884171cbe3a9477c8efd1dd6018c369865f0922226470843c786920d0c17883f500860d343b585490ed2153cab1851d048a1d2430183d90c4a096c1f183c71d52398478b8f0b059e1b341248417190a320478384d10a4e320a1e3c40508023ac479f955d078e1b342ee92b087c73b442028ec8878f019c43192bf1ce1018611f81a9007607ec0f881ff038a0184ab18245078e3b24730812b1c7a13b43af43df8822105c775423f808608fc01d43c7880a10047588ed11e865574033926f0bba1b4c9584245848a0fec2028ef0848b3c2c2088ee6847f0fd492341ad81463d620d4c03b03520fd4a4a41a983fe07c475a81fb1daa39a41678343069a0714021803b07ea0184787834905e2218c9b882591c3e091c59f87ff1072186c03383e280c301bc01d83f5271100ee0ff8061007606a4787403b80c207fc01d81f123f63ad20d4c06103fe071401d882703f63b540f88eb5035a39a43b58769047e387c123805f042606a49378607058e0fac7a8423f83fe07c40fd806110660edc0e2803b104e3b5475a876d0aa60d3c2a4854102f612847a58615049206ac11f82d111623d4211fc5410a9e21720d6c06310c60b3c95f8f0f035241cc7a540618076493c41381fb03e207141a183490f1e21fc8e9806105e206b43078e85047e018c96e92bf1c1a3b74768922f09423b2211fc76b0a921da42a78e5b1c0a08fc73b82451cc214740338749257e189473842458eda154c1a785490a8205ec1db862b11623ffc2fe86011cbe39b47398eab0922398a11fce6505a24c8c0d58e610492128473841ad80c207c472b81fb1d4204cc758406183e2018430382452ac501860e2803b104e1dac3b48061047e3a140d688a7047a0b1c1e383df0c560fae28c874887bf493c0e28827257e229c16381ad047a3a142a9876b0a9215043b4854f07be1d2431288a524050f7e27d83e1114a38521e3c2c703f60f1c4528e0c878f071401d882724de2294715423f80c207c401d924f047e0f7c754423f83e207ec0e2878f10fe474c0218343069208fc17982450c4e3af436683c71c664b8c7528427248d0f1e03582e707d60222122c3b70eda1dac2a0854f02f63ffc42e85d8847f0edc3b68553069e15242a0817b0c561ef44588fff085617f43008ea51d5a3ae47558ebe80c307140f881fb00761e3c43f91d3104e1db42a9876b069e15242a0876902f6000411f8061076e18ac28c88b11ffe1d2430082c7048a3a9495e8ebe848b3a140d5823d1136384495e8e2880c308fc00081c503e207ec01d878f10fe474c413806100ce20ac12283c704923c5c3128fff1dce125c43a82c908a241244498f131bd208b495643c7838a06ac16388a4848b0d341a1825b0c4a3ffc1e38ee680c307c411f81ff0076493c1a68343048a096c0358043011218947ff8ea900c252ac70542459d5201847058d91113508fe0f881fb0076493c4138245047e20ac75480611c1520ae74280671c2908fe41581c5047e08f4713806703560b4478e4e2786920d0c1798ea90246364627d9250847f0d241a1823e90573b240338ea085933ab40338f06848b0d241a181f103f60bcc1a68245059207c40fd803b104e010c4158e851c560b44706482b9c160374756842b248d0b261db8349068607c40fd82f3038a00ec413876d069a1dac0bd82c904b220ac6c88e850492389c3138fff0bb238442fe848f238a388c22b8e189b230edc3b6876b02f6382c1258ebd0c4e3ffc2ec8ea50bfa123c8e28eb908ae3ab2415c1c5035631fc705842b01ba3ab2164c349068607c40fd82f3069a091697a88a4847f0bcc452403b90fa20ac0fd81f103fe07143c78ed51d6a00ec78792df03fe07c40e281fb10fa1e3c75a882b00763c3c6eb81ff1ea200ec78781f11d6a36440fd8ed5038a)))) (q (q (ReplayFast.packedGroup 6 0x1aa64158ebd0cbe1b14440823e8c2b0ac41ed8ef1000a391438c88388c030ac46d883f50516370436e8db9000a39f4301834d067620b41e2c3dd046d0ac60bd876b0eda0edc1e285d90c4e181c30782b1081a10542f083f5078e36e46d48dc90922366436681d325623a121e3c00525550f161588411082a0fd41e2806f1b790f1630083bd0a82153c9458dbd000a0232158c005051618546e083f525550a2e0bd85f71c4d00ee8f78de4800b00ec00281f305620a2c3178fff078a0f1c6e0861588263cda1e3c415082236f21e2cdb11dea1074778428b85620a2c00281f3007636d478783c3883a3c2a158c3c505161854783800503e63c3c1e1876d0ece037c6f482b10d861b4c78985fd08ea1a52158c615051600141e181f31e1e0f1c0e282b08c2b00140bd860f0c0218543094641891e3d6a158c2b10b5d0f1e30a83c3000a07bc1e38ec48c2b0f0c145800503de05ec301860f11323b22309c5412489183e3b6876b076e54221e2c0e507870a2c00281f3007607143b6876b02f637046da83b70c5e3ffc2ec8db10bb617f46e286d30b5e21fc43e91d3111e0f146e4848f07850f166e08dc50da636c4304865f078a0f0e1e18db8878b124431f8d98851700140f9803b038a183c6e0860d0e9a36f4309887d249e0a2c6d88fff0c5a374427e9250851715042a783bd10ba00ec307800503e6370430681c51b7a4cd46ce804d078a36e41ed83bd087a178430a874d0c2621f4927922f1b4201dc43f91d3075e1db43b5876902f60a2c6e2864114b6358c52a92650bb237240dc862d0cbe343498a8dd08c8336f46e0860d038a184c43e924f245e368499a8d9d01d236e41ed83bd087a17843b387690dc6372486d86a91b32365404b802714be298c3d887af1446294c2ae8de685171ba43b6876705161a5411684511b2a00dc43a4615838a00ec307800503e637043a6861310fa493c306876d0ece1b0c3698dc50bfa1a5430a84511b6247142914613a53655442d785db0c2a36c21e2c00503e600ec3078dc10bc21d3430681c50dae3b2c320887f10fa36548e9924f078a184c2fe8dc48c2718343b687670a460f140008dc510ea08b4309474d800a07cc01d860f03563702307c60f000a07cc0f786c18e9a3b52309c4510d39183e00281c50eda1dac30684090c1e0ed430192651bae00b63b68767258e16bc36186d7244a3cb40168f5480b7016c961460f800a07bc0e2860f0aaa3b12307c05b038a3b1c1e3c13b1de105de3b587690c5a0bbc3a440058076071444980051b5205dc75283c70aaa3aa21e3ceb1076e10543b68553069e15242a0817b078e3b0445885fd0c023ae475f86d3206e3a5a1e3c4150bc23974158c87f23a636420bbc03b000a36a40bb80e51d5905de002803b1b523ac406f80d91bbe382c23992b3114d0016449803b056200146da8177035710146de4177856200ec449861310fa00146da8067078d0016158803b1126184c43e88271d0a366425082b10076372401d86c105620714309887d104e4afc000800511260bf47428d990c1e06ac19183210f7626c443f91d302ee1d4c3ac8dd11b9a177c37792bd260236c432f8e6b084637141168db91b27038c6ca49b1869a0d0c3b387690942096c6e482491942322c6518359105e2d0a3ddc2b100761b0444983211b7a0fd41a6833b0822105c6d88db90c0642cc6c98e6a835706ac86b82491c0a36d230ac76d0ece1b0c36b86d31b7200b46e24613856200ec3098db10c06224c30781c50eda1d9c30a92c70b5e371436186d70d2a11c46dc4615856200ec3098db11126183c0e283f50c2a18e42ee8dc50fde1e3e6dc86dd882e36f230ac6d70da636e43f78dc48c2700ec15888930c1e07142f095510c7a18e46da840d0d9a18546dc42b19126184c158840900b24aea158c613104e21f4449860f0d820714158878f0eb23ffc36e883908361fea158c2b10f1f1d64aab860f2a9a18e420e84150d9a1e3a158c4af05621d6441c42b18eb2183c158942f0fdd0ac615883f5084626c478942b18c060d3419d85410a9e0f74279823705611b7636e841b0f751b76783862725de3cb2309c05911260714309841d082a102436e48799d0a4afc43c4a03891e3bf243ccf2d1e0e128470c48398bba177c7ac8f31105a3c6236ed2bf0f1d184e36087591126184c36e883900b20714449861310fa4afc7428efd1c2212848fd8ee69073224c30986dd10fe474caab92f08dbb555c0e2954c8c2701640e292bf0dba184c0728f2c8c271b744498fff038a1b0431280df10f220e44d88eb7140637d430987fb1bd937d63fd8f289407180c3b68767056606347ac8dff08f61a7241cc89300b21b749ae883890f3039479948399ffe189c0728f068dbb071402c92bf11263a147ff86dd10fa037c41c862710f2125c70a4879912601649ae86dc9073180c6fe90b323f63c5a36ec1c500b24afc7ff8603076a224c36081fd0eda154c1a785490a8205ec36e862511623c5c79f88790e9e3d6a36ec9b100b24afc7428fff0c061db43b38a030c4e20e402e86dd0059280e7ff8631105a3d524d8c6d31c4920e675b8fff0c62125c71484ed1c0604dcaad47ff9d6a01647a592bf0ffe037c6fa88390c0642cc8608f0e85630ac473548938d8207f44498e6903fa00ec6e081311e6d224e360831b03fa) (ReplayFast.packedGroup 6 0x2a024abc59312ad2eee1da83b700be36441738d9307f2101c6d78bba9baf3ed46d9c4111f89364e6c882e7076a0edc02f8d931b662eea6c9cd9105ce0ed41db805f1e7a2eea6c8c3b5076e017c6c889b117770ee41dd8bba93630edc1da89b11f723f0c1fb8fca93630edc1da89b1076e0ed489583fd228d36461db83b51e7a36ea0f0c58107120782648c3b70776549a453c58b1bb90f1e3748232835f0f6c4b383b7076a0f1c45385ad035d0f1e1db83b50b5a0f1a5ddc5a914ab16942ab42e785ce0edc1da8a5497371054a274a578ade11fa52aca531f6a0ffc7db4a5388160fe47e049b1881e100c89042e788260b9a4b3c15102d5219600d801301111ffe434859e8c570e34aa243db8c561ffc1ed88b1052a0544012801b00260ed4010856f14d221943ef88bb1d121bfca994957876e0eec52b4927876e006c00983b5113310e421b88798cb6021a43ac56f17c11ffe1da83bb0ffe2f821edc3db076a159443188750b39218e1db83bb0af616042be857f124e295c4a043db87b621e23e3c38507490f6e25783b5076e10dc32a8899095e0ed41db84370c5612bc1b2876f0ba2172c2e180250036004c2ea83b5004247841ed869514d2218c78a8673117244dc3e3875d25a204e488048b1812627aa453c5a70b56469a44cc4af076a0edc21b8655095e12d425f83db14e1224e32c8086910312d449048798c56294c43c84af096a0f6c52548798c56294c2b283b7077621e42ce857b0afa15fc5278a5714c521e61da887590d21f6c8ca8f9525a1218e22c8457112918ae1da83bb0ace18ac3ffc4f10c771bfc07b92cc8c570ed41dd95368c4b1da42c691a68c3f1bfc27b45a39ea621a2274c769085110ce334842f814222521edc3b9076a0eec2b784ef233611fc37f866901422e6a1e2c529149d0b9e1db83b50832101c88f42c9899e450a159c5e30c750ac6a678954851741f409a90fe83433f4c0ef8f96833f0d8c33a855d0ef505d69d08170812311640cf408d88e213a427286e90efe4d6c2d184d480b3089c0ed9248805b01440028e8121210016016808d05623b3479081a11ffe15241a183490a9e0014792828b0c3e188c28d82f3026604e4731813b1c820b9c6dc4005805a02341588ecd1e42001402c901d0272390202cc02d011a0ac476681a11ffe181c02c8f31012207a48224091811a00b402c81a11ffe001472282951e423cc42ef80911e5a21fc44e87050dde3ccc315862d1e0e05d475642b1800a068472286030a82153c15988748123189c31486251e0e0b242198f3280b71ce428d402d805a00140d087191c8900b600281a1005a180c30a85410a9e13ca016c1a11ffe0ac43168625012210bc218805928be00b43ff8dc0805b06840488431085e517c7ff82b10c5a189421186070c0601641e2802d10fa209c02d8ea926923c5a02dc1a11ffe181c02c805a878b0f6c6da42b18342024421782b0812300140d0833b0c0639f41a687ef078902360d08fff011a18ac257862529fd0236048808d0c660684158c00524323912048c2b10342180c00285410a9e024242ecf1309fa0172416cf171eba13f479f482b83a607a475044338dde4b6c93a8704811b0ac40d080050c0615042a7808d0123024443a408d8562068404684331e6e217478784af1ffe180c1da80590eda1dac76a882d10563ad2416c1cf2646407c7a886251e95023625781a10562217400280510aa61524704808c8563039400282b11b8a0ad46c943db9b5237240e9901e856312bc0d08fff0c0e180c02c80050aa615240bd866907b620b44318dc10da217741588db5094618a46d481d3208d0ac66e0834d0686183c3138da90dda372412d81d30561218e257885d0342001402885530a925134252482d834212bc7ff828b10590f6e33483db095e06847ff88630516189c3764863834212bc7ff882d034212bc30183b50ed605ec35586ec87b701f433484af03423ffc44083db0daa218c21f887890c71874431488180fa19a425781a11ffe18cc368887907ce10fa43cc1a10c06016400285530a82153c2558bed0902517c6488615260521d630a84f290c712bca7f485d800a010c92041d59d920d0c1a4861f0c463c740ea8ea880770d341a1803a907301b404348338aa6546a416c61d29fd20ae93294fe8f7703946ca46dd8caa450a0eac2f303aa492a30ac04d273911ce4b3828112ad0fae0ea92f8835701fc5f88bed0d462eea0d0c613000a4074a18405987ea016430a81a10956017a0d0c61500b2017c1f581ab000a01342fb81a10c2a01641fa834d06761aa43f78473046d1aa63548db51e0e106478546a98d5236e41ff8dbc8d53100c2038f2087d7185402c800507d6391402f43eb8a82153c6f841ab8356185402c8dc11e1e101c0d443c387d636d41fd8db08357016430a83c3035636d21e1c05908120f0a342d2571b721024783461587ea001404746019e163cdc200955c878f0f1c3008f0b07ee3c82300c40b07f23c1a1e3cee71dd60ffc778405987ea01641e38600856309245df405985620a2c02c8ef507b70a2c431405985620fd420d841d0c2a07ac1ed800502f63bc473e86031ffe12ac10f860f0c0e189c22886a91e7e3ffc30392ef00b212ac22880051cfa087c43f887d1112209c34286dd0e9b197c362867a8dbb0f6c43c882d1065)) (q (ReplayFast.packedGroup 6 0x9f4249924c90c70ee41da8577017211fa13ec3db0346017c35083b7076a2a5449388631556298c52384370cb609f44b7486392020f6c0d1886300be0edc1dd93ed072223143f3884b02c60434a8989211b8e293a490c3b707220f6c0d1886302ca031486a83bb02c60434a898921147654645424921876a0edc21b865b08720f6c0d188631cb2248400d83b9076a4ca423f490180be0edc1da89351236245c21b865b04fa2402493c3db03462a5402f892714c629b448d8391114615743d38a5e92430f6c0d1857f076e0eec490839102c60434a898dc714cd37f62e885c307720ed4548847f090a15d434b48cd85a215fc451859d064e0e4443488cd1ea62482538c4bf14e136be09a906897c354648c9944497770c6c9ff4b9b8a5254ba54dc55d2a5d2a562c987690b2a05ac569924c94e312d453848d791ae06bc4e74a6d897e12ec52d4a35876e0ed451a940507f610247db4a35876e0ed488f8b9b2291264e2cc884910d9259e294811503b1119e23383a4925b50644cf48ed820e36ba45ac659011122c62ae855b14ed1c0e0a58577234d0b462af855b11cd068e0d187a305a11a262ba86888c3f1da49a042d185a222c2195c11f0a490b464b381a3152a28d44c9832b15361c0c1ac83b507760b440ad815706120e9441091950c3e4eea168c8ed0cd20b44404c6ff0efb15cc5f0432b870624b2168c1a313262a6c3818a95146a0d64168877d116a22ec40487c914da0c241954a6d95362a5451a835913830c241d248ed93260dd454a8a35235a09bc4e047ad87720ed434687ac8e070ee41da85590ac2159453688ed0d1a1c0a4c9ca95146a09d44c94aa18eb213ba54ac7b10347068c54a8a9b06be22c254aca950f4e28d254ac1a306a622c20d1ca95034609e44c941a391620a545dd88ed02962a542e18025002617541ba8dfd0f361e9c5508a9b074e24b4a1589c1042a406c4578f1514da02e4118800503460d44a3d82929bfb2a541408a3497772eec8d14df58d163b4a168c0f705a203dc4f54daf876a0eec2b9950293d70ed41dd94ae85a323b407c89eb1b5e0b424abc3670e32255a6f8c36712ad259e4b388ec88c73c5433988b71092118a6ebc373057d36be1da83bb0e3e15c427b4bbb8f4e0b424e4c3b5077615c427849b18ece052c2bc91a6931346ac0a9495785120c4415f48a786b24f0244ec39305e121e6190818d058121d6062816090e30e3c9ec4813870a368a3fec10d0e4214823d6c5770e0702e42414619896a1672269c8510e42364a1edc70307b6134c30c468987720ed434446198e06186436f88a68e5f07fc0d1472d835e23ea381c703098e0edc1da84390c32006c00988788e07017c52d87b30502288a312ca7d0a66268230cc3b7076a0f6c30bc4c7086d12960028e951e8e3d540888df887b7017c2528a2302ce238c3d683da894b16b402f83b70772162c45384a50d42031497e814b0ada189448d8a630706463a1edc3db14bd14ee49a80cb13910fae1f58a710cf2266a1f5c6730cea2622187c5890a390b9e1ca925485a306bc54d405f80260fd400d808907ea172c2e183b7076a0b9c29d8a8100be1bac32e405f85ce0ed41db853b15021bac02f428ba96e22e202fc3b5076e14ec5408df11b5e1d5c3a8805f0f060b440f981c512ae0c3c14542d190ea14ec1db83b50c2e45548a990eb0dde0fac16886190e05185e1fe913b227243a430b86ef07d60b44381d4830ff90c3e3c18daf10ea14ec012801b076a0c3c1fe913b2272433430b86ef005e4e4c3f588a10e5a1cbc28182c7024a427a187c871052a21d41db83b50a7644848aa915321a200c42f586ef24d24e4a02fc3b5076e14ec54087510eae37c46d781c510ea2eec02f803107fa45548a985eb0dde0c3c87581f31bea4342187c3b722a61bbc1f582d1026a1fe43fe9081113a204c43882950e060c3c3b7839f0f6d21c60128013076a0eec4d8405f876a0edc29d8a810ea21d5c6d788751e7a017c012801b0026448489d91391bae43349c890e910e213ec2818121213d375e43a83b5076e14ec540875122761d5c89c86ef1bfa36ba145c53b1b5e04d443a83b7076a0a2c1fe90809b5f21d429d83b7076a441c1fe90fe90eb0ed41db853b15022eec1fa85d10b96170c20384131bae19746f890fd0ea21d5c89491271bfe377443a86951b5e44926ffc6ef038a104c20383b7076a149c43890e703e643246fec02f0bda37d69c9829f24d137c61da83b70a761d745404dd7876a0edc29d82e70dd62a06a768407083a104c891453b85ce14ec3758a81076e0ed46eb8de987f210147dd4ddd8e2236424d8c4ef0ae6042a173c2e713612a061db83b529dd14ee1db83b50a762a04a7887571fa52a061db853b15020fe420887571f8936be2e885cb0b8617548f08a6d0ce62a6a29dca81177617442e585c3076e175429d8daf07f2149c8f088751b2229b434a8a9b0ce63f1a6d7c87507ea26c45dd84d49b230ed41dd94a88a77170c6ee83b5076e53c47e985d1077621d4277853b0ae21a547ea8daf1b21377654085d10b860edc1da83bb07f2377443a84ef0ae21a546c88fc69bbb0edc54083f908223f141da83bb09de14ec6d7c7510a35364e1db83bb260d36465338a850ce62a22540c3b51f720edc7da84051f762eec3a88fbf09fa14b41db83bb260e) (q (ReplayFast.packedGroup 6 0x6c00983b90baa388425684a70b1e12bc26081210112233449a853b150a296c08a80811ed923361ed81a3119a25044ea862b0f4e2ac2466c3db034609c448489bb10130e44396cdc70a52505230cc8670b3d0a4e1ed816b07b6068c3d88a71119a299c0aa85d10b96170c1dc85d502960a4c71087a7160a22c42ce886710d2464445e91950e5a2024476861890130d7c40487788c331ec41ed81a30c3227c2149c7b100420da40aa85d10b96170c012801b002617541ca8215035e1e9c34a8a4f04660d449c794791b360a4a449c4af10c50fae1c983ea8f2f0c4490a4619934e27f4252c57f1d750eee25f82c9871e551a0d7c395237d022e2bf861880431e9c010808b095e0f6c0d182c9077606bc46988f12a8615fc54a88fa87772a9c13c899e85930f6c0d1879700422a4404584af0c4a15fc1dd88d311ea15742ce8869232a0b2429986691202239a1f5c31121f5008644987a7029612942b991a70026008405f903b07b6022c3d881a3116215ec25783eb0b26163c2ce886710d246448ca94bb12b61dec1af836312ed256e5588a89125b0e446e348938f4e224c2b985d10b860ee41da86970906055c4f54893898a022a432c55d2a3d21761d5820c8ff351044344703a3fe076c0ef81c721c908461c782108bdf15fc2be8a8e8a2f05243b2839123090eee2af81af239e24b2164c7db232a145c49688f48117022c0aa83b7076a3fec04583bb059205541db94bf076a022c97985d10b8617ba1ddc08b0ba2170c1dc83b5077637f4a6d85ef8f4e1a5a28bc77b1bf60d8c46943bb8776022c0aa83b700260ed401080bb1ff50eee04583b9076a536c1dd83db034612ec43286e514690eee1ed81a30f2e022c3d584a507720ed44c28a6314be15fc2ae8363035e238ca6d87030cd21dec45c884b0aba0edc1dd859b078a364c28b951281170f6c0d1885d14ae21741db801b00260ed44da8a4b229644bc2f7808b13cd17be19183b5136a292c89783b72296256c42e85ef03f2279a2f7c9b5149644441da912f14da00cc2f781c502aa45c41db914b21e2019c53b92bf0ff21fb49828893202929de1da89b5149644bc1db914b10ba279a536c9b514960edc8a583b5225e256c42e8e7913cf3f3c1fe89e69497256c2e885c30dca1a624adc5d10b86292c4ad8698949726d442e83b7076a452c897916907f6279e52589850026008405f9292936b1ec43d383ea91274ab4253485d876a0edc21b85d10b86224c34c885d07ea0edc1da84391cf200cc3d383eb225e1d743ab911126c245ca449c3b7076a10e4009801b1126256e0aa85d10b861bb43d5869c90bb0ed41db8439086e0f6c0d1801b0026224c53844a582aa0edc25294fe85930edc00d83b5059210e432c9328894b1d9c3b483db12b6017c0d184a5095e13044c28a5f14da298a252c76712b617442e1869710ba017c0aa89b507d612924adc4c9098a017c3b38a5f130a21742e885c30d3a26d4525867913cd21763b385d10b86347434b8a77000a0cec2a48349076e0eec3ae87570ea2196c8fe851b09820fac74a8f3b10ba256a68ec4c914ef12bc02f87670ed2261452f8a630dd60f6c0d18a6d8afe550c52d49e7876a3be41db8f1302aa3d1c1fd84a4936b004c01080be8f871f0c3bd49af800a089c01945a3869a168a490c1dd038e077c7d14881803602148d3833b069a00141184689a16a07447c9415582aa09f61ed81a282ab055413e8ddd116109f64908881135e15fc0aa827d0d421a243d588b11369248644089af0afe24842ce49b5a98a4fb4a92878a92b7256c4f381851315220625a8155135e09f435a89b50d4215fc1c7878b118a1f9c88e888094af12d425d8a4a935f09f43cb89af0f62291a4d7c27d0d6a09f43cb826f13a9248613e86a110ce22f449049738716228a344c6b504f9055613e83b9076a05544d786db29b5055613e81550dc61a220aac97304fa1e5c35083b9076a18942bf89af14da157c451859d064e21a43ed81550142295a536c9af04fa1e5c312857f12e61a841dc83b511ea1574451859d064e21a48ca877b0cd2466a4d7c4c504f925ce1dc83b5095e466c13e86d90d1a19a425786890f2e0edc1da8973097610dc531497384fa26bc46287e712e624ec88e86b5139d25ce4d788c50fce23048ca827d0aba1dec1b18905223a1ad44b949af8afe09f435093ed0f160e3c35a8908924f34749f6491b8aba246c3bd49218f160e141c786b5135d246e1ac836313010fae1f58aa7133e19dc53b490187720ed4a9c472d924224ea2d1c0050465124e1c893d887871e9c0b842d18786556213ec3db04fa124c0b9427d892609f402f82d10b46130447145a385a209f402f81af0b46130452f45a387b6068c2af82d10f2a09f425783db0346017c35084c114c6228c1c8891a85a3124c13e83db03461a84466872d1bba06bc16884af0c4a29dc2bf88a30b3a0c9c2d1472d919a124c13e86a10e5a23ea466c3db152a068a396c3db034612bc46646258e5a2ac2249c27d0296124c92683db034609f4480849313621a8402f85d1124e170c34a84af1162293c312859d14cf15fc2c089408c4b219c43488bd232a52ec9f686251561293e002834d067608ca493c9b1095e13043818a5b14be298c19d834d000a15fcaa18985017208c2490ca891eae273a480c7690296) (ReplayFast.packedGroup 6 0x6ac1e346138eae184a2e5c013299e172a30cc76d0ece17c434a45ef860a20ba2f3c0050bce39fc74d82a11c5d179e726829f054638da157c5f10bdd049600985c30eda1dac2a0854f055e04940be862303f217649a585f509e1049607082af06860d24092875105e504963a8806b0a92153c923800f0022049428d8e270ca6023a157c751055e01a40448041008a50c216cc1db038e3a82157c5490a9e147c07082d90aa615042f38855055e18622f3c0410bce022230cd2a9106517be37286968bcf00643b6876b011e004c2e5c64b26610b662a985490a9e00fc9a2808900de01ac034851d0ea20b640ab870702d50b661a1834905e2001416c85cb1cb6394c14e8e2c8b9700142e581331c860a7474645d5800a3a7414e8e508b970d341a182591dc638347688ea10a02091c6e942d9800a0d2419d82bb06860bc42e58ee31da23a8472d850105b2331a2e5c5cb025604cc72145cb9c5a04e473245c381c23b542e18e4702723cda2e1c5c3000a172c10285d180da4cea2e5c08f0b871b046e0457b8922098a070c0e10756148e2d6817089a71b343698f3f1eaa10440518efc8947001474682272aba091222ec00503be074c73d42e58f1e106c20e8f208567092c1128e0a837f077c0e38eb481c303842a98549037e11749a180e0844b154c2a485410a9e091c87140e188ba1d7400282e501c20894159803301ca3692159c4a30d0a077c159887f10fa1fb49278861000200bc2918db48567077c2698f291e0e1b4c30682b289a7077c3fd422588e61db43b385fb0d2e1b6ca7f40e1800a134c18e8225006636940708dda844b08943dd8dec89a711bc07285c285cb11743ae84d305ca15ec2e1c0051b4a089c6e2457b8eba117426982e501ca11be4d78f2885cb134c00284a305ca00cc7948db903be178c01786d310c21fb443f86390c1611ba172c4a309a611cc36b82e501ba366425090391b790b9636b80050a92153c20d81eb1756313410386ed00f639bc31786b523d60b94171851e88b300142bd84591d2915ee11382251bf1134e23980050eda1dac3b385fb063a1a5c34e86db29d2081c25184d31b72037c6f644d3869a0d0c12d857b03a6134a2bdc0051b5239ec75e94fd1bbd134e00284d30af6369406f8dda8af708943dd44d397562e9420d82491b91128e79280e51b8111ce002834d067608c418e85a288df1d4c799445d8a82153c550445b8da6179c01e8227287d07de0fb887e88b308a46ed43db800a36a46d28dc91b8a0924364822718310f1e002834d067608cc2a785490a36372479f882d078e101c62443c7800a3a641138f54878b17fc30743b986122f821dbc15d09e213cc02585ff08de0f621dac4eb26310b4600982370466025c8fa429380260e6410a828921ba4b4c0a795291612009ca3091f884fb0d1419b82ba82ab004c2fe8ec280bf004c15c8084804b003c95140218042009480984572019009622d845d225500868b0901708b244da00dc28926f9004e13e85c300be055400988e3152a009447d951d11ea0d6400d86550cb623c425f80208027004c3be40218afe167443987c902aa0e1401083a5061a11ca00dc3b7076a10dc2578de6802723b46ee86ff029615cc54a815505260edc294801313ee2ac45448353061215fc1c283a5103e0f6c49d4013952a05542ae93bb115e22e445d88bd10961f2445380130af615fc2f78c91143d004e0aa829300be0edc00d8013076a167425782d111320f12168c4af152a017c2698a63097e1b7416841558526170c01088df0a522a545178a471bee37743be857f13be290437f835f0aba1de445788b92322212c0aa859c85a3187c55542938b8600842e888df0ae60a4a0aac155076e0ee425785d509450a4e01085d1152a1864520855d0b96219c8c8862514760a4c0108619148215742e58869232a170c46f814b076e006c00983b9076a163c8d383c71302246c29986691452536c26786eb01120b4451143c78296469c1a6800502aa0edc1dc8375078e128a312ca95004218642ca86c30f6d18660108a950b86237c4d887a3147612fc2cf8867232217562c782928ba317442ea8a950f460a0455545d58ba22a543128ab102aa0a04137827b04ea2aac4ea896f134251e43d68a1f14fa229c25a881a8ba3174413a8619133e1754a6b46198b86234c4d887a3133612fc30c83852322163c4c58dc7120917561c2855d06b238046d1827b10e61c844a287c9114e0e944bd82fd061206c41cc921512ed17461c2802104de09ec6ee85d502960dd42e8886910e646543e487c71292273c2ae835927761dec1d286ff0cd20c245be89a68f8f21cc3e48869232a0e143e3896b0aba0d643bd88a7074a19a44a983090b4643744a747c782aa51e42bf886710e61f24434919523220e143e38a190aba0d649dd877b074a1bfc334830916fa27623e3c8a7247624ea2eac5c302aa235ca8e88f5119e3804a3c887311b21f2445345d19c02167c44988b0804b009400989c91b221c7c08545cb82aa0edc1dc859b0b3e15ec25784a28b87165401091a28a7712fc2cf44ada58a21a224ac35313810f6e8c888bd0b421ff442842938042291c48b892d145d068e1ab87c680430f6c0d18a9505260f6c0108155095a4a040b585770172218c24a8880895b0a4c3d881550ba2172c2e183b7004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23478540918bf200ee1138f3a80630164017812501c200c401d85e301223b1477381e30c1a4a6c43f887d0fda493c85c922f027638ec72f8db10082028e03b80888123028c76481df0121028e0f191750bc6028c78c854310fe39743a58f1c8147078c048c5e3011b07dc94d403b800a154c2a485410a9e3a0c8d9860d000a39fc0f48555266a36942e88e2e80630164017812501c2001401d80310d9a1b5c74c848f006500c60028e7f03d23a0c03d817d0c1e16bc43f91d3011a00a401880891b4902360028e830bb64c4201dc02f00b20494070876d0ed20234762803b0122028c36186cd278a3b72051cec5035206ac76e80a30222378a0d5cec5000a0d342a9833b0a821b8c36d8ecd1db208cc23e822708ae311a051c1df1dba028c30486e908b63b620d4c1df0eda1da49e28c9f1dba092c30481111c1a410c6f1409183be0d341a191ef1d9a1b5c0488de30146128406e8e0c81473b74a8a8609208500ee31980051b5a083401d80e51d99023609281e300b20384017817d0c66023431780a30ebe1ef40998e728147004c3b68708811b1bfc8ba875f0f7a04cc72f4059805e05f4092863301c200141a6833b06860d2402c86ff057a023405183df048a123c30784910c0a1ba40d4841d082236c4741834f1c220a7c8f784d3049631da0d4c24507be123c04680590bbe00147468ef11e7e078c20a803d0c1236f49c987ed10fe134c31c40a381c20494017808d00b21bfc002834906760af42ef817d0c661d9c3b480a31d1a078c1e381a90c1e17ec79d8473044e1b4c6148c2b184e1d7c3b887b10f5e1c8460f8c250742368a0d4c6331e1618340d4860103561fb443f86d30c7106ae78584010c6606a40028e8d0946061a051c08d00b21bfc002834906760af42ef841d080a105c0d58e8707b636d478381e301463c4c0d68f170c1208fc43f87ed044e061a0d6c0051d0e1b8c23982270da6309a0d5c417083a016437f800506920cec15e817d0c66183c73785fb035606b40e4846f00663cb40ea84730da61d7c613873d0d6a14520e4c07b091e4d0c6e441ad9eaa123c2e141ab82fa183c2fd807b083a06ac9a18dc48357182420b841d011a0014362865f03560b946d2849103c6366411f887d111e18fa0d5c6c50d4205f430785fb00b21bfc002834906760af431981c908e611bc01986ed03aa309a046ced107c60994208806f26863b1202cc17d00b23b441f18edf0822183c2ff8ec480b306ac046817d00b2101420b841105e208ac0d683c50c1e559412243c58bfe17e477c41ad9e6206b477f42f18822105c202817d05e2183c1a785ff0c823cc21a7ca0307bd0bc6009876d0ed6091478c8f170bfe4992115c059080a0014304822b048a3c6474384ed03c638f411f9201217108ae02c8417035602340be860f03923cc42ff83de83931824036803b038a08fc43f8889039217743348e4b08a21d3499384588393132c9084059835602340be80051d1a3d042f181c907be0914778860f091e00f424885f91e7e386c79d86090d8a197c31f88910fda01620e4c013000a3a340f185e302fa18cc3b6876b0bfe13b430792650bb2390c3008f3f0c0e42e43628eda835705f420e8409082a3d0478583c51de102360be8dbd1b9a10142088db5078a36c2017c1250c660384002834d069e0cec1a4882b0c2608240d582e50392099401782f11b4a36f46e684111b6217fc276808d07ba0aec6ce8dc51b2a08e411542f1800a0d342a9834f067615242a083490a9e107420a8e8d1e823bc42ff84ed011a0f7415d8e431e7608e46e5822b853a08ac5d342659da210746d641c99b521074758402f800a0d2419d86ff057a18cc104882b068600bc6d28dbd053e10141328db50f7a0bc46d082cf178100be002834906761bfc15e882b083a10247468f0b005e0f1c9c981c90fd61ef441385b31cc906ae092863301c20014309820910560cec2a083490a9e187c15e8bc50bce18942778473175611c414f81ab1b4911c60028e7f1b5a089c0728ed91d9a11c49d546259dbe25c46e6461f81c204944158633000a184c104876717de0d0c1a486ff0e960bcc5e7861f0f5e1ec45f58bdb0aba0d6432193ba8c3f049431980e1000a184c104876910562fc41a483430e960bcc5e7838b0dfe1d9c5f6861f0f6e2f6c312847304ee2eaa312c76717de0d642a985ad0c4a190e45d87c927811896744946d0eee2b2c5f3866929b5187e3b48bf10ece2fbc092833b0f662fac2ae861f033e494c5d586690b45187e2bf88af117222f4425878b0d961672309c0e1000a0494319935e8b9704cc72941d5878e105c0ea45c39e76105c79443db878e101416943c79da20a7c7a042d39e320a7c76442af85a6395a0e4c34906860bcc7688eb103923d0a132cdd1000a36946d68343069236a417981c983922b620d5c13b1d1904962e1812503550756766829f1e6106ae07087570a82153ca69876b0eda172c002834d06760d0caa581ab02fa173407e865d0dca1ec4119826505b207546d2426584ca0ac20d5c0130ed61db42e5954b0ea21d9c71385d90c2611cc1578473069a0d0c311825b0c86153c2a4851b0ed61db42e5876907b606ac35493a308b207545db8ba517662ebc351882c83ab00140ee81e71cfd06ae3218623069a0d0c12d83db0ed61db42e5876903aa) (ReplayFast.packedGroup 6 0xf9434f44658b0246443f38867118a4fb4350944b1a3e11942d9c5290b3516be05c8ff8877f167c1df859c8a87007400b831c8a2b14a46ea447d8b024b9a237c3790af20414a0944658aba1e9c69543c18852345a1dfc55d1a5614a468f87a708de34120aac3e52a25043e1c284948193085412c91ad02aa08c2063c215015a03349f440098afe156c25a859d10d2211c43388bd232211442ca8765142a28445b581490722058c44693ed1c7e031c064847d021a043c06286a10e4218446199325160a02a41f284431a1a2064230846507820efc378866f001111be26c846f0a8634ac3d287930ae21c446928d2d09e613bc296857f070a03dc68683cb1a2e156c2d78aed1bee332c24a85151e0a207a2d7c3571312068a2a1c46f0a862bb42e1835908de16bc2d985c98fb646548cf45c38ede0e7c3a587371a5a1edc0d19409104203dca9d45b3904251145b545af89b2159c692852d23a234322d1c4f30c6e13ba2a1c5730a8511be17e830d061211bc5ea8ccb1a5a1e6469285290a5a347c68687370cb64862237c30919960c345ea813905fa11bc69587a50e2634942bf85290a5a347c6868df70cb62bb43af918d0e422c1c3ec446f8612332c1868bd50272168c57692d10fbe22ec7448dfb0dfe19a45be846e8b471e0c1cf876f0f6e15b45b581090a86347a2aad1910b41150e2aa8df719960c2426c85431a5a16443cc87370b46349428f88af021a46442d08b6a8b4713640a58a130ed216443cc87370aae147c28d8d2500f215749dd86ff232e13bc3af81050146112c9c545559bee332c18484d90296284c3ac8753232e150c69687690b22155c28f851b00f2113c051454389b20d643b7839f0f060e143db83a50b12207c7338b6a8a2b14b468684d389b24742251c38508ff0d4c2b2888a88fb223488e93b927d911ce334802e88e351bc0b1446f84ea30ca084cd2d0f663414a8c87e7118a1e9471f8d2b0e420d645f083b905fa0c34665921917aa1c6432981091a0a284c0b4826f287640ec1468c8488b7025c023801288af1c7c8cb44158b8e0c5414485c90b7a06221f1c61d1ff90f86331862700b10f7e44183270fe50f6e2c383a0879f1f6445783c4878f0f3c05a847e878b2b5c6fd80a10cd222ca1d0c391232222f4446878b018a1a8470b434f8b1222b2009c0131fc90a36009828c8677004ca6a431d80265372178c01326f50b4e00991ca8597004ca6342b9802648d2157c0130e11029600980a4855b004c15642218026088214ec0132795099600986aa848b004c93c423f80262fa2115c0132751089e00991c28447004c8c341f7802648320f1c01327650756009873e8393004c6cb41ad80260ae20d5c0131d8506a600993e08313004c774417780261ab2092c0130d5d0446009867c81c3004c38e40a38026478a048c01324e10186009923880b3004c2ec40278026009a029c04500de109c1f9842907b100f630585df0c7100ee021872e806b01841578ea0806300147718e9d053e3d7a017c55d0afe1f0a000c001006200bc092863301c20714a2f806d26a1000601880e1005e05f4000860f0bfe0494319875f01c200c4017817d0002183c2ff800506920cec15e85fb1cde00d402c85490ece1da42a7803b19c2338c39e85151da62d546108e67115e14cc1ea8cd880771ef40be860f0bfe01ec2f3804f007600f4739829f1cb500f60998131011236b201dc0050b9639fa000c013006a00c402c802f02fa049431980e1000a1db42a9876b0a9215042a780012366183401d803d012218b42ec86f30bb6179c94d887d249e48bc1f08e5300a60bbc8f34091800a39fc3af84ed027238ba01ec02f006a00042a78553000a15242a091b300760384092803100b218cc19d8349007a1c8428d8cdb20be1d7a01ec013005e00d4000854f0aa600142a48541236600ec092805902fa1db43b58e9d0c5a17642ed90708077001427d84fd09fe3a740bb8e528003004c0708125005e00c402c817d000a1db43b5833b0a921da41a4854f0bc600042ff84ed0bb20aec303862d0c7a146c43f87ed00762f146718cdb031606e401c8cc50e56394201dc013024a178c070802f00b21dac3b6817d006200042ff85d909da18b401a803b007a13f4838403d9d920a7471e403b8baa3b8a000c013024a0384017803102fa18cc3b6876b000217ec2ec862d0ebd000607081250bc600bc01a80590c6600ec76c8f131eb2183494d829f10fe21f43f6924f0ebe062c91780011cda0f8427d8176807700141a4833b01c20af409285e3005e00d4018805900760b4c2f3860d2536013c43f887d0fda493c0c4922f007a378c72d808d81d24b5201ec29f027639cc0518dcc807700141a4833b01c20af402c82270b46308201ac03100b2049407080050aa615242a0854f1d1a3b442f181e3007a3c2c94d887f0fda42e472184ed1e820f1c9c98187006a372c18e803a807b04940028e8d01c23b446c7803100b200bc0be863306761d843b387690692183c73785fb0bfe3cec15e8f41078e338c67087730ebe1cf439087bd0a2a33147328ed307160b2c5aa8c21044638fa018c059005e05f409280e1000a00c47468ed11de2078c046860f007a21fc9b18f3f091e1fec790403d800a3a3401e8ed103c6178c3f6826d031602441e3408d800a3a3476881e30bc6)) (q (ReplayFast.packedGroup 6 0x9ec97f89688d0324dc48e890f114e158496c88208cfb0e6c1a8466f82fa5114304882114f22ab48ca866b8ac2526a32fc0110032008c0c0817b003e1ddca4d86ff0aba158415e81d714d1182630494448657006401183e528961534195464f87e6129a321c17d02f6071e34481c703ba3e72204c395081119063d2876700620ddc32091af08122342320c3a7075118fe140827113550ea63d2817080630ea401894df04f609cc4be43c5920e044c4d4436d870a0e044e840bb8022007c1b680bb078a02f21b6c17f02f60db405d837704610db60bf817b06da08c4018463d8d4636aa31bc515145518962ae89668c3f1f6c434851488b31bfc22c4613857a18ec15d460f8e424742304c81f232222f42eb46018e6e134a2f1c35920521de22ecc5812475175e446871727d91756000858f240d11762ae859a88b303dca0443a985e200c419081d702e10d760be8011003205ec32b8207011200d41e595348603000421442d9873606fe0be817f285902ee1ae8a3704f225f2018c3a7006100d6267903c80630eac22e81d701761d9c3b485d30b8a1ec434b8031037e50841d4896912da25744b1857f0cea550c36b8f468063174c2e287670d2e00040be801103021d5c3a8865b05e60b6422c8273129625442f38031011a00d216cc17d02f625d44a1897906020b6473f445d81760c7c2ec41bf82fa05ec22e81bf1d210ea60be817b0ba902ee1d4817f030202ec1a845cd83a63e622a8c5651c6237ea2a5c8b5284102ee0088019003e052c05d8084881305fc0c0836929e653ac1a843c58d260ddca7941978632065a02ac369002205fc0bd801f00aa53ca1aec2750502265a169c56709b2465c3a7851e832f05f400c802303020e4c0cb82d2850709ec140896905062a8a19dc7db232a0f12178c17d002200640bd94232841075e3d981d685a705f40c0889c83af075c4ed87af050227b2115c001240d075e0b4814b243e0d74184835305e216242e985cd0b8a05f400880190bae05ec26c84090f320b4c1d2881f23220f940448001240e155c19d95350eb21d2c3ab94d903ae147c4b6822b11f911ee00087f688eb0e2ca4993c88813162400c8023279a21bc1a7435d85e21e9451e835f0b121e643d785ad148628dc26c81691226052c73388af1e2a28941a3c429088e000417dc5bb02ae48f2178c7a502fa0064011818102421e643d7834705e2244c5158a43146e0464a1589ff13560e64948875305f50bc60118019024205f41a9830905a60e9440f9191117a0d744918a8b27da22344178e3f0d420314504872120060bc21aec2d306a60c241d2881f117a05f41dc893d12624d342c19429121e2144483872107321bea1a3c023003204840be818113b6242c4f989e513f20d645f0826f023226944eb82fd25210a9e37f82a685e309bc4db42d387060e1449e42bf86360a4e32d875e8507195ca10422b821a263a113c711232d07261ae888a835b22ec3e4849483571644a4241998e8a20020cbd4a105e503261cc821504be052c1ba8351051e0a4406480ad0166009a05bcf671ec23dc406f8fe8816308f41cf821f016254a42ec839525a608541b383471612072430082bf057606343ab81ad27be18240bd82930e9606643ad946b03561afc3a586a10296152c1a3855106ce02dc0cb8b2517b22ff479c87e31c721e9c60441ab8a96154428d41978e96152c2a88197162a1cac28d8b1c83331d6c0158dcf1e9e3c6c77084090c1a22a4369925f0505065e350854b0aa236ac8dd810d0a4a06646f9819717ad06665fd81978e1e088205bcacf15662b1c6d58119021a149456640b18bb20e5410a8367235e46840cb80b7072a18040cb82150bb202c42ca819925a6072405992d6833308b416085f90efe198c36d8695017205aa058c1970c0202c40cc822d272906664c680b1832e0e542ec91a106ce46bc10a80b1016f1f740cc8049051902c60cb8395042a0d9c32785d90c024b4c11682c10bf20bc405c80b1016e11ec23a868305a6072411393df0c1206ac115861d2a9e10ec38186070bc50bc63008197045a0b042fc82f1072a17648d0821525a61a542e3866323320724a1387570dcd0bc63da8092832f176486e8395234208541b391a90462065c30782f1019a51da307c367042a08c41ca85d9242617f432791af04424a0403981ae8c0308542ec8367072a1804907952906a1182603a807b04b1178e2f18b188c0f2a04a908a530c0b37a47da46018f6641020f4c6010c0a07a40f38f988c0b180486281eb1f2518060ed8c3e8bc72fc45f791bb1595176e464943711ed17661a48367000a51722eac2050e06250a00ac015001602f2032c58f07ca01922e8cdeb02c5172e2b383cb23ae15342784109843a1a02004c109001205c22e1c52708cb12ec2cf410982121e9469543c19cce207a084c0091a0a2dac1c183590212332c3cc8d2d0772125468f881f0b1252d2084cb6b1bee347c3cc8108877f19ac253810d0d4236aa004cb6b0296059c1d38d250b02170c6198267190a1e6c696839108ca0efc43391912036371c1a68d1f00120f02232c4b508ca345a2e1c5c30f3634b22e1c1671a4a2dac3d38d2b0aba170c294852d1a3e502c68645c387224f6440286a1018a032c9408c8488cb111c1c88581095e12ec686846502ca371c0628d1f0b1e) (q (ReplayFast.packedGroup 6 0x78a0d4c01f0351062600f818882ef007c0bb4125803e0492088c01f0221038600f80e08147007c0514061803e018202cc01f00b1009e00f8026807b177c38292730079018e03192e4839b073c0ed8f90839742fc0e690f903963f720e6c1e5039a3e9219bc57f02f908962c0817c843b1acc9c2417d897e550a0b6c10d28cd03f62c49004814b06447694023855e13e200cc7af02e100460b686b500b6163c008801909b20974011933d09b64f32011c25d0e7a0e6495c825f20c60cac19b834b069a008a02dc4d90b1e0fb402d4023843a432c11182af0c9a1d7a00cc4d900321cf48e88001004500660b686b50b1e00640118343069a096a011c7af00220334067816b09b2163c0a5857309f2028c3fb935309e2113428d805b0de5006626c933d00b6460a008c6b509b2163c0118019002205f407e80a504ba0d041a18395023e4ae428e849b243e144a0b7c1b3019e09720b6c16d0ea61ad41bd825d0366195ca10816d0e7a1ce411290930cce132426582af0f6200040b7858f029615cc8cb91e72995089632b816d0d6a1ccca10837b0dd2136499794250449150e2b9816a86f7033c0668657284205b43a5837b09f315cc051919686f71ebc3d8816e82db195c35a84d90b1e4ae43d1816d0eda199c33f844d043a19a401585570ae613e43af92190f621ba4974837b095206c412a86f706a113e6191921e82db163c95c84d90a360fbc0b686b500460044052811e82db13642c7851b07da0fbc95c8657055e1d7c191831b0f5e479c8cb857302d9136e99e950c88cf3d1433487f288af082c021820485db0bb41748350884b0a3c9fa42f180f60bc2204c4291cdd0f1e39a829105e90f1626d920687730de4a8042df85c60b7c07a43a5870a0c3427c43a38c3e507a0a9c357103e20848c887db0b4204b40a9439da0ea04a47d543978b2a412a052c399014908be18a822e806b15bc01a43878aee0f1a1bec57108ad0db61a983b886bb101c6f4432b867a47ca17fc30326990bc60029390844f15c411342d980824b2a159c00f0a850ac61c98796811b011c04642ad8aea1a3a0eac33f03a90a760048aec807717dc01d4283800a394a124c0051b490916059824483130e640c440a581fa0292117c399055908962c7829c83ef0d4c17f41e3862a078a0ebc3891bb107561a681f6837f0f2c98c419789b205520c0c767293905fe40086bf021207520bdc5950785042e2ca80d18f3605c205ed40b060102ee26e84f080ab08549f2403188ce166a00fc031017602f4320836929e605fc0bd823100aa02e400f81970ba6171434a8669005603440be80190046059c08f94870302042c50d8a05141a0e3c0df410b8ba6171434a817d070e075c085891d127a06fc49441d78ba6171434a817d155a29cc54b81bf8ab6075a085c66902260e1c112855d0b02058c3f19195021606fc4f0422582fa2a740658dab049240aa0dfc35f0ef506064e589b313520f144de89070ac2042e25a81e0803f0da40bf817b0462015405c818102f6007c18f951081a305fc0c08769072e0d4202ac0d1139601541388aa281a305fc0bd836904620284a798669112a235402a827111dd02f605d8031002205ec00f80d129e608d41bb837501424bf44d58a3d11b62b5c3ef88bb1d121bfc05e863f04d615bc51b835d12a9034605d803101a2042c1be81bf02f619a40be801100321a2c346826f139626cc1ac85610ef609ec45d89470f920e9417e854b0405042e08581bf84de18fc4e2410b8cd21a2c346810b04de26ca085c02b02fe0604085835106ea4bf2085c76900020db413789cb06b2158413d877b128e22ec32c87c9217a5082068c669005602ec01885d30b8a05f4008801902f626ac0df822f0c8228f408586950d8609ac4aa82f101120fd432c8283235e1da452180d10d42092435382b31cf63ad482186e91d4a1094a7f40d182fa034436d8ebc81a326ac00c801f0db603441124283935609ac4aa801100320bc4044865928420a0c3ce8170850726ac135895506360e720ebc4b51146092412586e9209906fe334803102fe05ec118837706ea0dbc51e88db0aa2276a085c0a10172225446d40bb837e00c4008817f004605ec00f828302a202ec9878a3d25ee21a415887df117637ec74486690dfe08d43ee80bd021615bc0eb91970c6e28c2158c56502fe05ec56b8eaf0142313c4ed40bb8ece102405d42838c8200c40be817f02f60a0c1ca81af08120da43b48a4f0462174c2e2817d0d6a1a5405c85da850706fc01885d30b8a05f4008817f003205ec46d837529e608c405c869505b2290c14182b112aa0bc404484c90db60974a3c80c513fe244c08c889714561c842c7832a85e305f40bd86e5040d0ac60be80110032071403f808705621d7449042b182fa05ec7c886e50b990a0e158801100320a0c0e280870c850ac60be8011003205ec17e8283038a073c0ed81e7010e3e42141c01100320ac42a58954837f00c40bf817b037e0bf41d1864125fa0dd4a7982310cd202e4141865f115e174c2e2869505b20bf4186830505e225b44a891bd11f90a0e17e8282817705ec1bb8df5017519be0a892fc837f174c2e2817f02f6190497e837529e608c405c8695037e174c2e2864125fa0dd4a79817f02f608c405c869505b219a40be83990d0219bc1ac835313e6) (ReplayFast.packedGroup 6 0x1e645224563807a000c3d98a210b6e289c25887b3007a16dc5138765122a05242c3803d0f5e1e9451c85cb147d093e2b1824e8b6f000c3d98569000216da2e5c3ad07660ec42b085ca849f0eb41d983b1028e029c1274449889201622e6c12d25a114e61af85388b9719cc9d8450b87660ebc2854459a32a1f6c96884591d11053e0a784288b73162495c45b7888e37843fb414f829a053c1d683af1e123bbc1f783d7004d1566474852b11c1128e9198506807b1ebc01e44638e7a17da01ec28100790f3e1e7856510310e860008556807b1e645548385007a29bc3d28aa506b20e7c49981690b0e17bc137814b142a271c1d0881f04ea12544cc81cf13dd00f63cc803c885f0f649db403d8f4a0a0400187af0b720eb41d983af076229645548933154a1d941c281490b0e15841ac80fd102e216421788c5117220fc099830d025e0c2471f8779007a108220fc3ad075e020420f442f82920ecc1d8856127ee1a1213bc5850c6e48cca8c41c9870a0722001c4c704ee000c3d2893884ef09dc3d784630f3210bc32b44638f5e118c13a842f050229bc4cc84a3014e27bc44a827b0e3219a45be896484ef118c1ac80030ab209dc48f85610a7216da13bc00304ee16de3d7893284ef000c1e5856708c64c6405c82771205156600188ca8a730eb41d884b70ce64f6c78a442f8796173437f8f2b2a6a19a4217923c8a17177c427850688c71ecc001891485f7059c46540038f4a000a127c84308c1059647482fb14c903f60a483b3076214e43f4816280070ecc1d780030f322abc2c380fd150e04543d987af147e2a94a8c836d023236ac3f289f5142e1a8c3e28289062a2734285827707321c844ce921505ea073c9b58077004a432c127818881fb16b40018799155e161c1c880fb8c8603140b288970fce1c84462933f098e0f9406bd32b2895000e3cc80030b0e161454684c701ae23e43d7846314f60f2c10786ff0b99035e0b38a4505021ebc5544007820e5022001c7b30f32000c0b4800707060d6406b80fb0ba1035e0ab85ad02921d8c06b85df0ac2043408a80fb0d0a207c45e856d037e03f207dc30905021ebc08389ee81af0e0c3f1882102ca058c342813302ae16b41d6855901f644ac06b900c8ab30ebc8a380d7202103ee2138f66800f19fc46e8a4507221d8c0a48007232a177c2b080ff020a041c51389dd06be03ec51681151b8e36ac3f386a1118a1ebc51c8ebb135a076c70b40fb87964edc37f81570eee19a494e4007872203ea001c7990cfe1d8c0a483b30762000c5228391000e200c07dc8c10fc638fc0b18dc70e4204343588a2c800f23742b68561144e172c92e88af294a28b2001c799000603ec003816881f70e0c3b1814907660ec440c8803103e1f8c34280fb02c5001e2b0856d07061e6400180070fce058c6e3810d01f61a1440f88bd01fa49741d08a8c81f70eb41d78133025e420483e84271ef5001e1c18799118a209445384950d0a0c3400393ed075a1ebc07d894d13de278c32d86cf0d9a13341e5912c81f73bec7888a06800f27ec77d8a1c800719fc3b181490b72001c00185b701ee15643d986810fc61f948c887e7232a177c3e2881f118a15842e583590706229c2e88495027203ec31b87d111421cc442888f913f637dc54645cb91ba1a2c51384cd079616ec05c84f50a9a25fc37f922706c64c222acc67f025a04a4095865f075604b4094812b0cbe045408680f70b96156451682d38b120b4a2acc76302920ecc1d88359288a207c45e88190ab2158407e83ad075e49741e585bb11d244847dc84dd015e02d4344c06f004d172e0958115021a03dc3b181490d12177c2b0868b06b2511440f88bd0b9603f653d8a6501fa2142345c5cb144d1a260958115021a23044108685148a28b407e8e3e8d0b0d64a22467f8ec605241d983b10aca0d9440c88030fb2207c45787e325a23abc3bc923b01ee1bfc33f8681022a04aca22940914591a064c781630706291233fc0f70cfe263c4fd8df1143919fe096812902560eac32fc3ad075e441c87f84271f55196639b91d08caf29ec231c365075a2aa425b80a708c519363398dfa8c870f941df46418c6e215c3f4892c8c7f059c474463787660ebc08a85068c1301fc18581448587263438f82c289ef085419a828f046646b4024802688df0e640d8825b0c120d1417e8c6487e315cc05184f68213111c1bc82ad08de052c2b887670aae0f14110810909ba01640ed878728b60fc4013461f8512375a045c5610115007e02d857302960f9400f45f780b6163c2b9814b09b2146c8e8801f87de00043fb844d089e007a2efc3b10766200a2edc4c323b1174e1cc93fc8b9b15bc9668e8901ee22e4a1e931e8b8b195426784408b4301d48c5456b8ad61e022bac399062e4ff22a8c3931c6a4ffc0d883450e421e1412d454b8ab6022a28ec50109fa425227cc09319b913c602691ec89370cf48d8445b8b16130c97d4415897e505a1f0d095213a13f484c418b854649a40c540238cca016200fc01f00450dee00f84f882ff007c0bf434d803e116a1a0c01f07c1032600f80c885a3007c20a42b9803e0b42009c01f00250a3600f828c855f007c7134265803e1be2122c01f057108fe00f82ae845f007c1174221803e08820f2c01f04c9078e00f824483b7007c11f41cf803e)))) (q (q (ReplayFast.packedGroup 6 0x16740b8847d097e14a43cd89d31552004454640bd807a14a405e857f0aba1d8c1d683b3075e0ec4492814907222064401883d10ce23043f1859d0f16223425786a1018a42dc861808b149a29942238164817b00f4296857f0aba1d8c1d983b1017a167443388190292136448c857f0aba167443388bd07620ecc3b18819065a183c3c440db89be10dc1e681e4817b12bc05e84b51492502c48f40bd89b2052c1a3403d807a05cc06d80bd021215742bf876507660ec41569377065a368c390855d0b3621b442083ad075e430c269891882131d94492855d055902f60b980db029e00f405e8a87124a051453289250afe0eb41d7844702822a0c25f942b0b3e26e4433886d0212464445e88410a8a263c446923b1c7e4fb4861810d018a282c39086a1149a400c3c384c10796489c0dd877f07e1050600187ab02e102f60a087a7017905163b2855b055902f60a7817301b6052c49c8145017a29d20a2c1730292036c2bf876507660ec42ad881910ce12d42cc414182e6036c2bf8765029e05040a28a750ab605fc49c4145829602f449c414182e6036c0a78227028a06041c2857f0eca0eb41d983b10282085c2ad859710ce21a440c884708be19a41dc84ed1dd9085e2cf8873042e1f2424a89e282830e1407b85790ece052c25a84d9042e278c1848495103e208c45e87d72a0a0504390810d0b1e1fdc292844f07de028a0a2c17301b6053c0a28a270f46156c1bc857f075a0ec451c84b30b2e21a442393c708bd05163b3949d029d036e0b9814f007a000c53f800301b637dc4f4830301fb118c50740db837e0514001892b0722161c3b2814b0ae6036c507811301fa089c54c8111049d036e001814512560e442c381490eca0ecc1d880db060220642ef80fd107a1f8c0868129223a26fc9cd858f12be0df49e78a5086fb000c1d683af084218d40088a92860315cca0e80030ae60dac0ae84d90296012c27985ff0222093c1ec8a990ece1fdc22691d10e8e0182088d25d0601036e00181450ae624ac0a5811101b6093c54c876705f61c3438d87f7089a01643a383ed26550516001892b0b0e052c07b810713d254fc507837d01b705243b285870bbe1f8c44683b1076620643e98145108a000c1d6811101a6036c2308a6a86fb000c07b892b0b0e041c4f4953f141e15cc0a58111049e2a643b3858f0fee113c051811d07de4f32088c3191da210a201ac429088e13143b58001006a04441e5864485f715e48cb4217820e0df20b9c14f007a000c0b98217079e117417d87630aba107c156892488bb1e6c51f441f8e6e17da1e7c39f037d0cbe11f844b06f5085e01e814f02e62abc49f8003042e2a7a156c3b3076205242c0937682e705cc3c98a7b03022a320b9c7a306f2000c1d683b10f262a7c554855b096648dc334845f108e1ffa0a7c03d11d2000c47581730ab6157447288f30ece053a0b9c00311d605cc2bf876507660ec49bb81491195085e2c0821682e723e43cd800302e509de00187a3083d093e001855d0ac229aa10bc14907620ecc3b1855d100621a422e417f87660ec40a49376807b05fc08a88cb049e05fc01e81bf800605c201ec117022a04342be83ad07620dac4888573055a40ec0ae890d01ee06fc48f855b096a00f42cd80a910d209dc48188470146085c9b2845e837f15cc1b582ad02ba03dc81d890d075a0ebc0df859f10da09dc42080a32186112c7a48918837f12bc25d81bf12310ab61cf857d014200f448f80b9015e02d4481832f095e0ab425f84bb127224cc48c83630f3e111c9138473127d0cbe1c983b3075e167c139886711fe213418b85050e420bd417b828f036e009a13bc3b3075e219c435884d0fae1414304872111fe0c5c870403d875a0ec42ad84b5007905fe127817f075e0ecc2be85070f8a21ac2cd855d04ee24e41d783b30afa141c3e2886b0b3e0ab648a87ab097e24ca13bc24f075e0ecc2be85070f8a21ac2cd855d02fe09dc3c9893884ef093c2be83af0766141c3e2886b0b36157413b88c310ae1f241568aaf070a387424a8a171df627d2156c24f0afa0ebc1d985070f8a21ac2cf82771186215c3e484bf0f462aa41c28e1d092a0a7477d89ee84ef232c0bfc3af076615f428388570fd2214c420814904ee058c79c898f065e142c2ad855d02fe23e446e879511e505fe0b1838d131e05840bf86810f4e2aba0bfc0c5075a0ebc0bf90c30f2a273453a8a5d0b26476a0bfca3f140226b45138379055a05fa127c003049e2a7c00183cf1255107e1408a92879f000c13b82fb8f3628ca127c0030b061904495421d84de26fa0a3c3150c3d00f64c984608007158c01e8003028e093c5108a2d148a14ac48a8585022a18dc429885710821fa420f8161096212f40628a27043a28e2127c1470ac6000c1d983af0f422a34530893f0b0a0454295850710a6215c42087e9083e05847ab84b1097a03144e98a7b1552162c3ea41478ac600f400183b3075e051c5108a2d0b0624541c881150a56128c6e34147828e0bec1c883cf028e093c2b18003022a058c3f287c50c6e059c2ac43cf828e158c31f424f8ac6160c2c38924828f1ecc3b28563007a000c5108a2d0b06051c1278a26828f00f40a387a5147d051e2b1803d145a160c0a3876507660ec41e7424f8962093a2dbc3ef0111158e01e87b30ac6) (ReplayFast.packedGroup 6 0x2259c54f0a35128e10a837527cd11ce26c801f2a2502ce05680b288cf1c842fb446180de514222fc28f03b511763d383a8844f03fc11380a2889b0ea43d3837c888b1334219c3cb08710ea61d4837c816702cc01341bf89ba06fa001c445000510862ae859d239a14ca20fc4bb282d08260c6945504110f7e2c087cb08f90ec6339867518a50df61be808b0762351c14087af1b010eb61d9935286fb085c1ef808b06fa1e6420f842106b20a0413a827b075a2ccc5d786b508dd10861ac8275185e17bc599441f84ea31821f8c76b24390f163b583c487bf085c045837d0f321ebc1ac828104f6360c5c98bf90bde51ec68f40038006216a1edc0030f710df604587af06fa085e1d88216879f19cca2c43b18f66022a10bc1690116059c04587af01160ec410b8d4509860f7c2238b750f3235241ed88af079e12f4699923d1e22055c6698f010dfe490a1efc6690cea09a461e43cf8f32352426183cf088e162c2b6814b0002155c1ef827918790f7e05c91b709ce47da1d9d0b709ba076a10bcd4501160ec45ba83b3042d0f3e5ba827f04f22f7c61e865b28f6048c68081131b561b3485442178f32352469e8673096e15845ba827f04f22f7c61e821728f622bc0918d011e2a1dd4089835f0dfe42ac669832123b90ece3cc8d491a7a19cc2b084c704fe09e45ef8c3d042e39244578f150eea0d7c37f8cd3020e4e9ca5843b19a8a09c464743af879617121d6c27518b90df6140826f19610de605c80fc86c70d7caa9434d8fb6465471c8ad726e637ea125c24b01cd022e0458170868f0c14867432f80060d8c1c8855d0b3a228c4338869117a465471f951f0ef61bbc30885e50cda21da10bd191117a4f242eb81b11a0107861448e3882f302e48e4408b82f2022c3cd8d7e82f3022c0b587b102f2078410b879b0b0215746c184bf02fa16746308867232248ec691832f04fe2ff2197c215097e160418b8d9f0162031467883df06be19cc2338d6c842f1e6c5cb41e18f3636120bcc7b1011605e40f0879b196a18ac6c141e1968e09c45c94179996609c46c0408b82d60dac0bc808b1afa024c5c88ceb06be1ec46bd83a7285632bc0638215203650dc4578f151ace39248db80b91e8a028c11881b327a1022e0bc816b0f62078410a8395042e0cbc80d886701150cbe10a857f1726022c25f8869232a0cbc1af81ad16b10cbe78a8467170d085e10a8b951b02406c25f88670a96167c6b5852d0172111c7a48d5683c30cbc2ae82170116219c8c881e101160e4c18c8346811715742bf808b0b3a12bc25f84bb1ad216bc6aa43478afe219c434919126fa465488e8345051232c463984bf06be119c78a8ca4842f2d1c1dd8b9283c344749e48c8082f305e462d87b104f235ea0bcc57f0f6205ac1bc83470aba0d3410b817d02f2078468f88c7060654bc4338ced0a5a152c6aa8f111ad107869cd8bf906163bec676417986c615fc0be855d072a0df468f811302f254bc0f088af0a5a12d407288651aaa35a481994a286fb15fc0be939b04e62fe210bc57f18ba12fc2ce886723224f2410b8c2e86f3317c13c8d80869b15fc1978347069a05f41338cb0869b3054a158c5c868f2ccc0be8b92865f2e54659942b1b010cb61f5951705610c060d484f6855b52cc91d427786de06341448612849f10cc769422781224fa210ec2890626319210bc319237906fe07f85ba835b0c7c05840238fc6230471f898f0e4204341f5400380460544001816a83031c6410741738e721ccc02c411189b2527a07ec4471e9100f61f2844709825122011c023000624ac07e8023000605cc54c88eb0ae6052c1e78a330126060401e811114fd00f60118003079e28cc07e80930f362a7c1c881731532060422389e906be00f42958dc714a21f8c78084c1244e465498641ab876e155a07ec023000623ac0ab8003004623ac083810501fe05cc54c80fd146624ac0c081ab15261e6c54f942b137e111c0ed8331014606b4507939b04fe257a0d6c003022604646d58a7f0d4209820d5c003004603f43d88a328303093c0018a6b13d21ec429c8a9281fb000c01180fd070624aa07ec003004624ac0118003030229ac475810713d203f4549849506da207c53f88bd09b206b44df81ab293e2a7a0d5c4d90ae6052c3b48737035616443c8851b00f2155c35b86bb065d06b6001802311d6052c9f784e9153d03f6001802311d60604535810713d212541b6882114fe06b44c880fd002226fa07ec1490046000c0b98a990ec623aca47828701f906b60018023298223aa0c0c023000605cc54c88eb030219e44c883750cd246b410e41818046000c0b98a990ac2000c01188eb020e27a40b98a9902ff06b4a4d41738006008c3d38277146505962609226829f136403284470b760d3491e4023804600f4296852911c223a426c814f0cb223e20a7c0231196008c01e852911d214b4a0588e0828b151c76b4141815e02d401340bd8be617c41dc4023817a00f40a08023155e14b42948a5d0c022a1a011c7930a52008c5464141817a00f40a2814080470de491b87670ae6052c26c85f700b61fdca128733004505163d381be828324e40848529150d042626c85f7003e4a84a8940bd817a00f4084852d0a5224fc48c8601124904262c087630aba05242ef87e307620ecc40c88670006)) (q (ReplayFast.packedGroup 6 0x54c2cd80310c220762008c1090f3603bc0088061171e35dc62c858102fa14d2084c0ef002201842bf81e502122cc40be87a71719042608492d683cb2e2c08480ef18ae15fc3798afd06560794a0b432ba80e315a0f2c4af0fb60792188cabb1d5e2d5a0eac7f90b3d05b618b855080b7016c11f40bd8cce0162030c10b096a018400880ef017a2cec13c8ba0817b03bc05e816d04f20a04596416d96ee09d459b40bd81de156c2bf859d10d2465405e827901de156c2bf859d10d2465405e87a716720d8c3748df7165102f63d386d480c312d4008859503aa05c403080ef0ab616042ce8869232a1f6c188836104e614cc13c8867232205b45868d8d017a301a188c0ef0ab616042ce839510ce464491d8c6b186e1cf418c827f06562eda0ead2d70ab60c42070c58f062e038424584970aae14442ba40e18362367c1dc823a817b163c2bc876702960e5418b81b106561a043a380e10c020754286936f0d3202f42fe820483ab1d1c0d88d9f04ba4e640ea9339023a14642fd84370d1d180619581b10772031424b816104b604349b443b98362163c12e9399091248c2070c3b90cce038402c80bd25d1172e35484210cee3632195c1b127fe0bcc0868875065515565918421161d15161cc926688cf2cac2108b6c8623119c9164291800a0a420b9c3152505054e1ab817302a651143ec81330aa905ce8c6835702a604e4a22416d90ce21a48c887db24761b02008c01100c102c618880b081530c1ca344061a69e1b8c03087a70a89018605486e3269e01843cd8cac80c302a437181730c0232a40778c130f0615fc0be941719562b842e5806102d905ce05486e3269e05cc3cf8cac82e702a4371857f02e604245a24173815203bc3718c1315c2505c0b994b88dc71bb42ae80a9269e1bac37981090dc51bce3d38afe8de31e8c6bc46ed81524d3c36e86ed0f3635dc25f83df171d0a2e25f828b033d1bb637686dd01521e0c08485ca8ddb1b7407780a9269e1e6c3768d7718b22c0477b85348ddb03bc1dd826718ad1bae3cd85348dc71e9ca6645358f4e35e2054c4b502f61b7437186eb015214d413c8cbc8a6b156c29a46eb8dc61b74077817b269e306460d900115a21e6c60e857f06c637dc60546e38dba05ec2ad934f0dc60f7c133879b01de2cea374cb3720022ad2371c0ef0ab615fc164859d10d246541ef86d48dbb1ec49a746db974614cc59d46d5973e14cc59b46cb8a5a2d0a362c52d170915c62c0855b2a5e34bc666836305390fb671c8ac285f72e8c5b09457174101863b382b7089e15c40a582d707da0fbc03082fa8d830a741b08c3282db15fc2ce88672322163ca06922d131e15340b646bb84ce09c463546b7991254bc5a74611825612b21e7c3750c21027e048809e86e715841e742c386e60b0a0a9c55f02a51ace1d581e8876f15341db469d8d261a721a0d2c9068118de36a8636856f052ca4b42ab856e0aaa259c549096514e61b78538842f1dbc10b45d78706175a358c0ef08991abe21393548d5b01a499446ab842a367a178ce8105e10b461cc82d08b930d942e445d1870617421dbc53f076d078e11681e287030e041c28383169d079646087e31c7e4fb44c7888d0e421a8408680c5028905ce26c858f07ca132432a91d109be10dc1e8817303ca462217dc0a305f514d621085330cf214d49d641a3860a068a354cc6b0ce631b234fcd77033e35e234ec69d192609e4607469d84e2099c62046979a7e09e461d4693850209bc13a8c1886834a341a046918ea61482347c2052712082a148c21505211a366fb816a8d171a8c43842d78eda0b5a341c0b302ae4fd2340c74128f919fe2558e55046518468db80b90c2119f67f380df1edd19b61c983f0893b48aca7d42e78b1e12742f5429183760a4402f835081930b9c0dd80c88cbf01c48f443018056260c334898685230a440de83008cb3136432291d08caf2e3ca978d1a8ca3414406c8fa88bd313642f4808900d601bc9e646498166055c212c11b084919163a584f28c873f2c06f90128c831dac2928a4e81df03bc96b45b18b7a16c20e1c58f07ca13649e681c323a118fe31b91690d9a45c231bc6c90da645aa0a6c14d0fe918d63328ed68c574a5c2ab461f831a482c8d440efa69e1e9c9a787b101dd18561e8843c83a73e7c0e98fcc81df37dc0774613977e0f7c590461184621854269c2370bfa08c2077c4d301dd183e0dd811d25d903be9a78369074e03ba04fc0270166027a2a2c55d0ab632aa239cb4f169a2cf45a58545168903be2b984d90296163c23985f726b61d2c07784f309de4db42dbc15702e6180c11a415582aa16dca894601897e12d465445f3883a10447db45eb8b5e076a2f1c4d90a3601e495c45df850209bc13d8bbe8baf0e141bf8b6e8b972e2c5a283bb171d1316329948a87a70f4c21b40db898a163c1f2865501b600f22e2c045247d16be0a69276859f43b4167910c8b2f1da410a867c876b0ed48db4593846e08d402680908b2301c48f343b5829615dc05c84470769158e8b7916d210a44b42f586ef03151566140826f1695152e37f85e28a8b15fc1b14539868a3b92292c6910d060162285c44b0145141e8f68e450879082619082088557001415544d38172052c26945058262443227bc6490ca20162274ce45258213ba269c42901fa) (q (ReplayFast.packedGroup 6 0x40626e8101260512d637f8878895b1cd48ef41e58e320792249cdf70751122e123851519423c4457244658d6209d46054181830231fa123c52d08c909066fb808a82bf05240898c5502be091c120880c890b111c2b7921b23824c62224c48524360f54224445f88e6117a199c3350665120611f82be88e711cc2f9831c88e7102c20b84191f75119e7e69433080a3f0222fd0f51f95112e02783d8884301e409043d787ae108409c813b1f01108684681351fad0f5e88b9079026e3ec21ddcbc7050e2f4a1dcc48509020f5c2258026876306145e943818ca606441064363a86a14ca1b0c35906e6207478a43578b4212a21a3c56709e50b261648f3884fb06348d4861f0c7609f2193c4870a250c76896915f08263f32189c49104b90c46a858a810c090bee72480a327ae009a159c10d0b710aae1b782aa83931f84326418ba36a19320a3c5ed0315046e08b811516cd043e9a7879b006300c40b9811b1a86043c1408d7682371e9c0088173006235b408d85291af2157432b411b8f4e00440b980311ada043c6bc855d057a21a48ca869f18b22e3c1b4855d057a21a48ca8867232214a408a8dc70212503c1938cad018a1dec3348f0d149e03245804031821e046c018817300220ea40588d17050233fa058c5290afe0e2c395821b0a62368a018c10f023600c40a381c902e602c4159817305022e2c1b68ce6816314a45b980b11a7d072608d80110751051e188811b006205cc0e4814701ee0bec2af839715e10bee17d8153057a12b45b941c98392157c55d8af106da2ba20e4c2fb02a62dcc0e48b568623046c0b980111a7a0c4c57d40b1816224b208dc7a7006305cc087801100621574a668d751ad624b429480b1a322219c29d403182e6043c01883610a52054c15e8b8b171a21a48ca80b116e60e14a4d86c927b102c60a98173057a219c45e84a5168a2e344349195033e2cc410a83751c3a2d9c1cc814b0afe00440588b57097e0d7c3f98669149e03241a8828f04fe3a8c0b68b1a80632bfc087817300620bec0a982bd17162e344338869117a1f6c8ca8e1d0622217c5b38b3106de0782018caff0afe05cc0088afb1ad62e1c6b48365006234f418e83471d5e4b4467280f7025a255c08d8dab0d9e16721a3c57f0fb21f6c3ef88bd10d222ec9f686c70b390c761b28493005e1a8c1d891bb1949043e0b9810f063a1574378410f8f4605cc18e855d0a624b5c0878b8c8437387408b821a821f00440b98d6b0a5204544968391232214dc40f872b1a323bec674810f0f62350218ec7a302e6004418e83471ada0af443391912a322e3a1a3c31d25ae0d5c0b98011068e14a40a988130e563bec5b34347870a15fc6b58b8706b20d1c77d8d1286af05cc008835686c300442264357889a054c15e8b5710e61f24087431d82e60c743d88d4286573bec67f431d82e6004422681530f622dca189c031170d078618a81e085f72c040a98aba859b045c08a8b6285931f9c46282cc85871a842e942bd8afa16ca0b9c59502e21e6c0b942b38512041c81d921706260b0a158c38109290aae0c69204847709e462241e5831a0c84779419584f2310a0b9c173269d051e389814682e700440ca844d02e61ec43d3855b0a5215f425a859910d2465436d85cb12ce0c9c3bd8c6d04f236320a1c115028505ce00892d7089a14a43d88173035a3bec2ad81e504e21ada0b9c5290ab615f42cd817310d246540a887a70ae20bea0b9c23b0f4e156c2be85290b3621a48ca886723220bec7ab8eb3018a0aac355817318f60d8c66042ab9796301c1b18c08847701fc3d3855b0afa14a42cd886b0fae21a48ca82fb12ce04541938143061633e4aa98cfa832b4b5c3d38194845f0a3c72481da84371cac2844195847612d4008844d0ab615fc294859b10ce22f470e886b0fae21a48ca815306d6052c23383930f621b54164831905620acc1448253045e4f7457582bd01ee0aac10d831d03764f8c179810d024a04fc0ca807f0aa90ace25a82b305a309e459c42b388420d8c59442b1964e10845a6423b802211342ad857f0a52166c43388bd1c3a054c3d8823b035a0ac40048b6d06c62d42158c1ad042a156c008844d02a60dac0a5866d05662d7c5cf82d104420dac10a84d302ae0c641ca814b1c921c542f382b085a351e413f8b228567156c2bf8011089a14a42cd8869232a219c45e815305663c541b183270f161a84a3c827f16250ace10a839506d6052c5ae835f1c921dec3348a4f0563032422f835084771ec425a8011089a156c2bf85290b36219c45e8e1d02a608ec00482c9167d08ee008844d0f6212d42ad857f0a52166c434919502a60dac0a58393063208ec5a58b4d08e619cc144877526da4dac37f812505660fac1588077024108ee2bf8011089a14a42cd8867117a054c1c783bb2a561e2c3908efb173e0c642cd886d0f9e21a48ca836b16ba0d7c3bc877b0dfe09ac3348613057e08ec1688b80847715cc0ae823701fe164c0db823a85a30284040824a83cb34b46c18b9b17410766640923b168d05ce5d08109197d054e1c88966823721a43ed8867232248ec4c785cd1a4104261c6896682071cf41cc814b06e20c5416882890dfa05cc307825300b2046c117946b0206009c15e821b055501861c1834680231654008817080630d5c2af85810706) (ReplayFast.packedGroup 6 0x3dc07f860916223d1411a8593068a08640c88124854b006c08584bf0a52167c43987c905621e9c5a042278116042c113802316c1089e045810b021e12fc1d185291586167c434886b10e6201c8ca87d70f920ac45bd836b0f4e2e8c0cf855d06be1dec59d8669017246dc07b80ff0c122c947a282350b260d1419f82190306064409282a516dd04960db81252919076625f84a5118a212c6e1408b821e022c0ec83df138610543588cb11832107c65e82270976142464f441f8b021d9c65884470a12142c64f841f15c510561c884150c4a32f220ac01b06da1e9c64943df8b2a05ac1ef82418482043a1efc4bf10120766045810f0b02042c65f81d90d6232d460e84150a6a2b9a0ecc08b0216043c65f84bf003616040ec8cc10a7615741af95410b3a19a443587d7074614a408a8ae702ca46dc65180f725290766045810b197e12fc29687a7192d022e087808b28560f7c2af855d08fa07641be85351615076623e810f03b2117223ec10f08fa022ca1583df0abe15748c888670b8605ec5858d6106f2099c63443df88fa1f9c462808b27da1a8406588970e42043ca5e83df095e14a42a8853706f91546257845d0a6f163c28893790bc61b82045c47d2322219c087810b011614dc2af8b0d048e358c1bc86ba8a6f042ca5e83df0976358c28485291b05022e23e919110ce043c04584bf0abe370c120810b1606091c2848af88a631afc1cd93a48a5b0e0c3964527859a0ea2285c2b70899133e433886923221f6c79c829d283230ca0a1c52902851276294849d0a4d0ebe32a84cf075e0f2c0df843700de050491e850b22b5067694f819d02b9149e2be84bb0a4e166228ac06b0241144e66685d916c105ce0b98b8a877315bc1dc44b987324fea10dc58304350cbe00d8c7480230a5400842278b0e0cba0a3ce49044d00e601c81468917105455b4471957e2e8425d857f282d0cde28884d485172e0c1458b8084c32e0c5c28337170101ce039826083bf135432741dd83be07747e640fd828203f21f6c5110751067e5d0819f17450d0685b834124510fae856916709fe45321c6cd510232341a1aec6ff057d097e11081db04bd098699e81c10c4610fa0d6d32b0c525122011c59502e2008c14a81ad0021008e011934e848314d422640238f62008a0c0c5110899008e087859502e2060496b817b00461134294824104c21574a978efb001109860a88efb1e220a746b085d923ca091a120d2d7004611342948181048215740a982bd2a5e21a48ca819f1df61e6c61b4241a5ae008c2268529030205ec77d84bf0b3e219c8c885d904f230d20c0c59502e24b5c0c08df717263bec3cd824083034b5c0bd81810aba37dc22682bd10ce21a445e9195033e3bec2328e1d0f362cea0c0c1811df61e6c1c64181897e4a242bb829500221e6c081818117462db44b986a1088e163c01e800106ba16bc3c38261004d0e362388b9481df2c840778b0e86bb163c22385ea8623542c1888a8106ba36ca1b3c1b50c96082a1a6c403229d0cb67ed8f8b0a063f0a18fc215079d0a2613a8bb283c3429c2819146829f44ec281909e821317042de874881b736bc7c54011802214a49a7801b01b604241c981e112ad0426294838d0212371c8c888670b3e15743d3879b0f620fac25f80b11b19036e9a7801b00220d343d8879b05121e9c18f852906ce13ec4ab8efb065a036c39082bd029e54ac1f68868869b043c9a7801b00221e9c18f879b0f6211c42ae82bd10d24654294836704821a2c0cf8b3b1e4e0d34561447196da02c45d1446596d6067c59543eb897e34aa120cb6b01622e82106c65b0419078607b838d0afa13ec08481150a6211c429b82fd0e4243eca8b921482e711440b94011802211320ecc59515a614420c0cdf701b5004600892d6829f2e7c3458ba2802314d400840ef833e2c8a06dc55d0abe2b02045c4bf07bd006e045801b167a053c63b87ab18f2157406d8c7302a6145206dc01b01161e6c63d810f029e31dc3d58c79167a16044d180ef18160cbc25d80db18e1053e045801b167a0604639814f18f215740a9879b18f5060600d814f18f2006c59e858101de05f4605414f8f4e022e00d8b3d18de0e0c04587a318f215744b3801b08c9022e00d8c6f050231da00dc01b269d008e2ca868c80371ec43d3879b029e0764120852d0a520c7c08787a703b2006c2c083670b2a1ac4045853b07d6060401181e10a250fae29685d90fc61c642b785c9041e2b7a120c31f003615742c0859b2a5e0904644855102a61ac2120c86910ce0c7c1b38393051207849be8ae68037160465e8cc115ca0e4400d855f12ce219c659859d0972502c65041d9821e1e9c2ca81d907d614a412043eb8aba54bc79385810aba166c43391910a760e446d1898f0e4204341f58c8502fa30320ecc7a7063e330400d8867091637dc659401ba322176464383930035053e3cd8b4f0afe043c3d38b4d0aba0d9c2aa8ab70ade076415e859b0b3a2d1c36584af029d07662bf886710d246440f085c903b202c459f45558afe1e9c5a68b4b02fa3c9c59345518aba1604a97859b0aa23034642922310d1154655b8ae515362b7229dcc1d197e05f466045358296144228ac79f18f5144e5738ae315a20cdc5724165888e0592167c2cf214d144621480010a1313040a7c14f032d))))) (q (q (q (ReplayFast.packedGroup 6 0x4468a43b18022342a1d7c0111a4d0e960088d288747004462d4397802235ea1c7c01116fd0e2e0088b8886f700445b4436380222d6a19fc01117310cde0088d34863b00446a542dd80223092168c01119e90b1e0088c308587004459a42bd8022318a15cc011178d0ace0088bbc856300445d842a780222c7a152c01117a50a8e0088c008543004456d429180222bd2145c011180509860088bf284bf00445ff424b80222faa123c011194d09060088cb6845300446b7422780223492112c0111ab908660088b9c841f00446c44207802235ca0f2c0111b1507660088cba83ab004463341c98022356a0d4c0111abd067e0088d52833b004466e419b802232720c7c0111895062e00887b319e5061602d9196828b00440c28cf9072233cc0a28ced1b8e1f9c46287a50f6638fc67b8cd50e42062a0a2c011030a33e42c38cf30b5a059c66a87a519ee0d6413785ef18ee332c39e818b111a263c062810d028a2eec35083a51791062e0c28cf906b217bc665826f18ee46443f3881f118a1a1413d93ed05fa0b0c5e4418580221e6467941818722161c22c88c10fc638fc0b18721056503ee2c380fa82fb05f4a3c818102f60dd40c2417d82fa0e641ba821502960fc4a3c81b106361314110417d82fa06161b4816883031ad4a3c417d8d56025c10a817d29ee006e33486870056006a0bed4790d5606c410a8097002a51c493d941b0572063c45585f1040d05ee10a9489235905e62f888aa82ef05ec0bc8b751a7a05dc6a2417b86fa0e2c163872b0232387417f82cd16f22dcc5bb88c111862d4c2b0867306c64654407877b165a0ca416e81e5060e2c5a0bcc1191c3a2de455c8b7303162dda0bbc587023248ec6a381c915e505ce3b5876d00b105be03783f282db004413d827f04d609cc6318d4b250232da0b2c4090955016e16b805a82a700448ce414d88be11cc0a6831d081e44d20a6c41b29f1050e2b98658821700440cd40b18ca203740728f6e81230dd404880b30461024e04586b50996033c0b7870a8063162c2ab402f8022024a011c011076230c2008d2d70dba050c0178023021600c400881530afe02c42ae810b0062052c0a64153828615740178023021600c40088b6119f2160425f82250b3a30ac4339191024a144a0a6c153030102c65ae817d16521ac4058812516a1050e2ca904b005e008c08580310296050c0bd8cf716be12fc404851119dd050e01780230216335c3d38cfa81df111c989402f872e00ba057c27518d500d61408c06805f4d3c3d8802f0a520902017c10b0062052c0c080af0022042c018934f02860d7c01a802f0cd205e42bf855d0b3621a48ca886723220bfc4968464815f050c1af855d006a15fc2cd8869232a1de437f8011021600c49a7802f0cd215dc0a58595063203bc226860f041e465c1bd833701fe02bc1dc40efa69e00d40a18011021600c41af802f0cd205e42ae857f0b3621a48ca87790dfe21ac3eb8867117a46443b7836b0aee008c496814d01de05f414581a9021a05b4590819d011e05920a6c1790aee0f2c7809535117e120a077c011021600c49a78143006a15fc2ae859b10d246541af802f0cd205e44339191125a0c643bc886b0fae22f43b7836b0aee008c5978081035204340b6819d01de023c185860905463e4a0a1c035021600c40a5817302860534004414382e64d3c01a810b0062052c00887a7173e4e6c602830b00fe1444226892d0ce2050a0b9d34f021600c40a584bf02e61e9c0c0803505fe20245b64173821600c40a58511269e1e9c008810b006212fc01a844d024a2024168416580fe06147cb414d8162060201ac1650f62042c0a681650062052c0b98035042d05ce085814d02ca00c41af855d057a21a443583af232a1f5c69d877901022dec294811502ee050a0b2c14d021600c40a5934f02ca05cc1af855d021600c4008857d057a21a48ca87790ef619a40bc819f02fa133c5d0419f8022042c018817903a905960a6810b0062052c0b9835f0aba1dbc0858031002215f429482bd024a21a443591950fae1de43bd866903aa05f40cf811502ca06a46b141d5857a21ac3eb8529021600c459d811502ca31440d4c081093a05de150813e82e7144410b414d8dba042c9a7814d097e1e9c6c6414d821605343d38d2f17460a1c181810b006215dc2ec87e32322201c43382470b3e359429483cb0d621134a0e8c6d041e03dc1ad82a6829b042c3d38d8d0022042c018812504f231b2092c39906ea052c10a83f1236e02e411884d3000a01340a6825e821f0c5c9cc408b86ea052c045401b842a0e641f881770035022e06386b5003708541cc83f1237e06f414881a90465004636e810b0116006c087817b173e049455f801116ba0e8c3588b93166e14242388260824b1574228810b17422d2c1c7892f029614440088b9316ba0af4294835f10d221b44388da3005e46543e786a70d4a1c8c334877902ca1c045c083db09760204443824b045219ea087c08b02e6006e087857f00361ac4045812504e2122c593412580360902087c01b0d62043c045810b172e2cec29a84bf02162b0c2af81d50a121b1200dc10f097e022c085857d044e076400d83a30a520bfc55b859f167e21a44358873232a1f5c3e482b116820dac1c982a5169a15741af817d0ef62c9c33480b9236e) (ReplayFast.packedGroup 6 0xa04825820f0f5e2e02107c35320960e1424a881f117a0c241cf858706da38fc10785d0844f437409e42178f4a412a0d5c29508fa15b41b8814b00020e7c1d48589020e13640d5420f821a1c842dc83a883ef06740c58c71178a30843d4817c83db06a46ac81f7036e1e946b2820f19c63bec09e8167170a0e2479c8d3b23220c1440f81ec841f2e146ac820f06da34ea107c1f7036e059c0d441f783ee35943d281a883ef06a40fb87b31a7507de6ac8b8506ca54645f0836d04ea1f8c17e8ce326ea31420fac2811ac5077e18583071985075e098906a839340b406e9096838309d460841b7836e2bbc3d98290836f0a0457b87af052104f61d8813d0f6633f209ec3b105021ebc6864127824e20dc37a938d027906be33285ae827b0b8c03b8127106e1bd409e834d029a143c0d792a523ce3a040db81c107b217fc2a184f2838303bc2bb816a836f0b947928f37083237020d7c1270dea04f41a688370a1e05341718077254a479c74081a7035b00042a841a7aaaa0f6209ec10d034e0b8c0db8077035a070409e8d1106420c8c67181f71a7504f60e48da705fa1ebc3d28321064604f45b28cfd1a1e161c0d7413d85fa04f416d88110fce263c5c0828116e104f6194828716aa04f466741c985fa0e3c0d483b108ca263c3f28321101e4fac0ce41ad906e18bc31681ac824f0b8c03b81f528ea049c41b9381262d06de1d5879902e106be1ac85d082bf021c047806f086d054e10a8530827b161c2e8402380460f6a085c153021504863d8809b827a0e7c1508763024206bc15e835b0136089c19f838906060a1c0af8763024206bc15e835b0136089c19f81130712052409e8303050e09041ca879b041e36ac4c786a10fc61f9440782db275e1efa0d7c13d035e1e6c10741af8136089c19f81130712052409e839f02420c0c14387651b56263c35087e30fca0a84407835f05b61efc0d3824d035e090209ec13d0482048418e83530136089c1bf8495103e202c19f85ef03ae4e5c107413d84de0c72090c02f0315026e0b8816b0a121e6c107851d005e062c204835f07260cfc233836b0136447406582670fc60b5415e91950d4217dc09e847302420f1c17b82f5036e06e41a2828f016608dc33485250ef615841144121872e08f40a58467113607249478121236e0a3c179936d037212040ef41c988ce06dc03593bd039214ac827416d80e24a3a09ec33f0a121e6c107851d01361024017818b0bee0d7c233839304ce0af406582d5047a0dac0a5824304d6145c12f828505ea0bcc9b68077113606e411f928f20aa0a64810409b86d614243cd820f0a3a10241cf833f04824e6c2b9809b022a17dc10b409b84be01fc0178473067e119c8de87d3029636ac09e86a101ee12e40ae81bb26523e146d6827302da0bb404d82bc8a3b0cfc1c887210e7a38fca3283968a130e7c3b782a088cf119c18c831c88cf0c6c13d825e84a30d141284455862e38d21a6c4670a120d3428e8fc28237115408d8d12844705cc11145518ad2111c018454b8a9615445da8bf68aa319d43398bac8a9708a45d98679180914ee1b18dab05a114de8048ff502623d92217c42f276e013ca0445358ace1fda296cf8d025a3df2294c529214a441c0978fc28a5314a484a81311f4d14a6099813b1f0d12961ba8d7086630cc4228827305650cc613384a4848b055c19882448a0b425c2828fa88a3b14242008fd28a2700cca6194a71f3d1426233834d082e0ffc7e2434d883610641a6446788ce50cc20e8407229113e628e910a88ab046c0898b8687830f04186830719fd0f065ee830517a10e8e2ff856a845308a41d187b31a7d0e8e1d1826f19510e8e5c584551aee0f046b4836d0232062c68b821d074511563cc8228878308a41e087991aed0f065c584d9045216243378afd1bee1e940c58d7506120f0434243a384f62fd2163c7192811001e2a5800685430a8418e87a708110a863d987a51a99051664f826f1a6d03e618182d0812b0b740ea83a305fe0b1a001cb3718ba0af40a48585028a0a8427c8c4107060454a8c80f90fc61f9c0c587db232a23143d28c690ec615949758ad70ace1c6407b84f309ae200c04a82bd0f4a31a41c18585132a1e6463587890f163a246fd87230e4e19842f28455000513e63d982bc828b0af40a281671881051662e83831b8e464440f82bd0f4a31a4453836d00123bec0a240f9854203e427c8c5d0f3231ac1c885870a124bac3d28c688a13043408985b90e7a30ca27cc4f90f3231aa27cc1150b0a0a8407c839125d631a43d3816885430a8497e87b315a903ee26380fa899f161c1c8874302c5132e7f8900b0272405a0c9c5bd03251316854910f025642121a5c34b20da426c09a8f8e86970d2c83b81291f5d0d2e097812b1efd036e1a580db027604e47ba434b9f0a426409b906480bf045408b8b6a8057021402f834b067200ac3348f2e897f016c2c791972572178c8f344bb84e2099c15e44a584d60ac224ec373103a515a245c115054d120e31b863f0d9e1b5c8c04335866a511a1ddc1f51071062e5ae818b028a05a2008c011077511f600884f888e70044a40447180221c92232c0112921117e008878c88bb004440a4459802240fa228c011182d107e0088b48882b004465c44098022361a1efc01119050f6e0088cc88773)) (q (ReplayFast.packedGroup 6 0xa6e127832c82bf057c0a642999cfa41bc15a91d4852f189ca874291a27e04ac8bc414f829e44820e0c291038209c45dc429183822f8a143c3f524a1001e2098006850b1044003427d8962001a13bc4bd000d099e207800684cb1034003425f8832001a127c52b000d093620380068497101400342458806001a121c401000d09061ff8006847b0ff4003423787f6001a115c3f9000d089e1fb8006844b107400342118836001a107c417000d05e636c817884131e94017404f809e0f64273822a836f05cc132419b861a0c241828bc082cb17d422540d18f320342095c40b000d036e0cd8504818308541b4839506a10206074811f0e7a4a3a029c081000d014606d81b6805b00140288e8102ca108c01681ef0c0618bc029807b05e20824060812b041e02c2095c0c10412028400280511d020594211802d03de180c31780530a0a039410840c1841200140288e8102ca108c01681ef0c0618bc02982f1044a04ac0cd905b027204ec0608f78844b082400280511d020594211802d03de180c317805305e204ac82d8139026604ec0fa80c1042f03747b640c182ae02341e586e7018104ae0958209800a01447408165084600b40f786030c5e014c05b849f03ef07dc0bbc17729c107de0fb80e501be3fb20fbc209027207da104cf7901c63d8a095c00500a23a0401681ef0c0618bc029807b0412025c013927b02b6028c10b40db8256036a104c07b00a2025c01380051d02059401681ef0c0618bc02984790412085e095821701b5084600280511d020594211802d03de180c317805300f602c47b28097004e0f2c108421781e24d4a108d27b09ba056c9a9420fa50e4e347454209812e0f2c98541f7a9c6190a0facf7901ba3daa0e0c27b038107b60f68bad04ea2f720f6c27304f630ea0e0c27f04d6324a0c7c045031d06de06d839d025a04c47bb419b833604eca7241a9a9ea06a409681371f1106ae8b091110272421a0d4d08320ce04c47bc414d829a110400341a389ba1a24914419f8682088485b419d96ee04546a2412b825604cc0978f7a83373f2c0998f88831f48fc1d183d8830709e413f82b082ef039406f900682eb10fc1a68006828f1bbc01c41458876181c003413d8622001a090c0a302e9008e0c182a7005e0ae4011829b053e0ac41b487b10f361e9c181809b05160a8ca1582a505660e4c10a901b046622bc98440238572087c09083030045048615c829f052e048409e879b051504f6153814905720d6c2c3821105660ae41ad82fd0f4e46f4a2182a2800f04f40038168827b1ecc0b58007800e1ec40a38007028a11f41c7809b0f3600040d4942b0336111c0bb939b027a0bfc285417784fe092a0a3c167000f001c0a2833716e2111c261858b029600042a887990f5e34ec69b942b1916144426e850b022a24b408c8dab0fce04f435088c508b612a41d98e3f1cde3a8c08280b50e420ccca96414582ee051c00381450f5e34da0bbc167028f051404d80070f620cda0a2c145005e05140038337071e067c0ce87a70f3608940d49457285622bc0cd83952036085413c818e828b059c0038b71000e0514645942b0f3234ea0a2c14b028a1e940038b7103460854000856d0b1616b40d5814702ee333c86e813d022606dc35086bf1b5634ea0dbc007094e0fbc03d837d04c604641cd8d3a82ef001c6988d390ac20d7ca2b88b7109205dc00386a10d7e249c69d4177896e1b0c25490b7094e110c9ad806f06e641740698fce828f06ac2d687a5000e34c469c81a306ea05dc66781b7028e54b20dbc58b000215b405080b3093a110c2d79263256a12a20bbc14b0f4a001c6988d390d862dc40d180c70b1608541ba80010ada091486e952d094a04f405080b305960e6c69d93c902ee1f8c2d7884708860dca0d5c7a5000e34c469c8b710346031c2c58375000215b406280cf014654b405080b3264e06ac66792d304aa082413f8bda8357515c24e88af088646442d78eb306f9068e0038279187105163d28167000e34c43398d38812706141d440078502412c049879d000e0e7c0a240938346001c1378ca2800f09d40d1904b000e31443ce81aa800f412c3cc81a320962e140038093038206dc0d18ce3070611fc6b24093a096068c0f685890002052c2b6837509b2155c22783b70502028c0498d62800f412c0d181ed170a0854000836f0cde06dc0a58545027a0c140fa8d6506b20184297800683eb068c82581c18f5207d20d5c2811899068e0d581a304ea2cba0d5c1ab04de068c0e041ab842e068c1aa82750bde04f40d18281189a1ad410b835504f611bc5d541a3842e0a040d1823d1ac1068e0d181b703563c9c0d181b70356083c1408cdf00aa09bc63841ab841e07dc12081a3036e089c40f88bd046e06ac09e4237873e068c0db81f70296000486e94d0844f07dc1cf81a3036e052c00088a7044e53420fbc1a3036e07140fb823724da04f211bc1c503ee068c0db88a7103e22f40d5ce1d035507de1ac820f03ee08dc09e41f7841e087c140826f03ed08de2f78b548347412c3d781a3041e0a041cf818b06de06341908145049e09f20d1c20f048208dc09e81a310421f6c8ca8ad71fc637ec0508669048609bc9098c988487208419d904a848309ec5e24237846e08f63d7904a846f083c140818b062a09dc13d8bec841f) (q (ReplayFast.packedGroup 6 0x38201bc167001a014c03e87a7005e0c5c01b813b026a037c0ad815705e603640729025210602d444d84c102f9037e09a813b019e04bc0ac811d01be3fda097c0df1fdd00de0b38317001a014c03e87a701c204bc16a8177023a226c264857702fa16fc22f8036825f0c5c0b380e1005e0034029807d0f4e056c0ab80d9025e226c05a8125824a05f2097d053026e408208ec00d06d60b540b6815c81c301f404980df0a6d033e0b3800d00fe1e9c1be807d021a04bc238848b02620c5c04994e6816b009444d92850362111c26081a504050036029807f01c20b841c9816700fa0dac01781c3054e02d41f280cf295a00340cb850705e6047404840cf829608540cc828b286e1cf499984b305d902d602980e105c207dc1b580cf019a0bc40518425016a076a178c53d0e7a474205ac15d016a5264a0e41f78386059c19841c382ce00bc02980e105c201f43d3831705e20c040fb804d0362070a026c203041601349fc41f7862e014c03e82f3023a037c0fb9287250a06c49f941f783ee132422f85bf09950c0617080e100a6050c0cbc39306d6052c0ab84d9032e4744a1c82eb0e8e134c0b9835085e315dc0a582f1000a0f22178c31710ba080c329862302e610a2070c05305c2059c3d3814b075602dc264809b05aa055c0ad842505e6047406c827904e2192422881830282117c2df8e2301c10b5603e82d485c301f417083ab05e2055c16acf7302760b52178c14300a50b862c7805300fa0bc41799463114a13848e8818702ce0b8417882f30cbe2294029807d0f4e0dac0a584970992026c1d583d701be1b24180815d0996150406085be8603056c32c42f380fa0eac02842f180a616440cb42e380fa03940d440b780fa02dc82d8157026e0364072902285c3163c03e805307ca13049c6875111590b5603e80d90cf9091e1c582072856091a164c26f050232f2143d16d22620a148b241f583ea0a1c79182251b6d0a1e12f820f1b7d07d60fa8dba835b1d2c07f834681c7052c275844f24f9030e1239429040d00de80580df01c63ebc8888069086a10c488a911b220200dc9969077105220c43e080c3255e431a01bd00b01c6444406f8faf038a10ac8848435223618342189101222a00dc0d684fb09fe426c99a8e9320ed06b62159109086a0a1c88d4037906a474c01b410b8592042c0d6824b22490b2689b9177046e454213ec27704fa08a2160c2c10a723a9a161c48d2a1d0a960129246852b45fc115915c84cf04ac1338fd484f7084410d42738a361d440ba421ba11604a485741f59e3e084479a41ed9faa09148a841e18b124cf426d830e83bf099c12f9136835b042c89e41a1a2263ecc122910a82a706c46cf81db0ea2115a085c2850456455a080c279058503f62d68174815706fc07e40378bc200dc05540dd86060c2c15240d7873208549ef40a78b12549a01ac2730f5e042a00ac035002a131c0b8407380e603741f581e10a0213f48514073814e01cc280850320ad01ce4ac902e806b00d403982d502a6066a039c45902a6042a01ac171033600542c587af00e61a8435c803507ca137c27b938d07a65044a268728806b02641d4803504f609fc0808d0480e700540cd87af04e61c2c06680cf034251340ed8073237e0cf406b812302d2028c9ea40d78b160f940c380d6834309cc7248168833711643d781c0830f1ccc1f2938d09ee1ae48c441018592353a053d05920c213fc81a409382ae014200ac1710ace023c29180150202014c18080a7030e0c940bb8fab012e093c9858092830f023c29180150202014c0538719030e05dc7d58647049e124a0c3c719052a0404a648187075237dc0b441878a460404029808f049e066c7e5827704fa061c10f81ec8337093c85d81a1267a1bd43aa829a830f3f647cb85ed030e1fc43f6889f10fe1c142da86ef0c723f6c3aa8fd2820305c426187af04e6070410a80a7011e05a41e780b902ed029e0cd845d014e09fc18387af1a09029e0588719014e066c22e8bcd020254c49db84d70752093c3cc821b17c9040605880a70e32040422e82fd011e0f540d68051058e0b04751801507ba0b820d6c4e71bc206b2053c19b0162117417e808f07821c640ef80a709560b049d58c230f5e09ca053cbcd00a64edc27a83a9020e093c08b8ac91f16029c681930b1ed1077e0cd827f060e34143d7845c833709ec140845d060a1ebc5ea40b18336077c5e683031785026604c828104f62c8200ac015016e05a40ab81f505c60c94058813920b50b8e00a816905c6085c172cdf702450b8e05b801502d2055c0fa812d20b5085e10b8f88802b01f417180b101b2039470c80b71936014c82d81370262408c8188157008e005403c843285c701f409d905a85c339f42558e450fde134490981c0806b548c140803517aa046459042db9fa209047e4409981322dda16ac79d04e500fe01f804306690b2e165824b04564502165d17b046e44ea0e0c5df03810a2604d84bb04f21142139c28904f609fc1398c4085130a2413c828117510a261448be280230044145927f05490aa680c822b201d047e7e48fdb04563efa04cc27f162d0236127844c808f03a4023808d004e0264154811e857b01bc99442b18b124822143c60d050d0aa617082a8854334140898b76853f0f8414f91070a06446214fc4ff09f1) (ReplayFast.packedGroup 6 0x31c04383750ada020c32d8027040a006c213927d2a5a08b433384dd0c8a13cc009823e803700340c88005098e15b42c58375042a052c21b83e507ce048c00d833d014e4c6c07691ad23ee18aa053c00d06ea54b407a822d09c60292034c011015a128c03480a728a601ac07481430111029e03480ad094613640aa4069801a085405684a30ada052c034846100360d0c05383ad04b9029605280bc814f00342c5856d0946118410a801b0686031c0a584a10932068c2ab4069801a004409180490752085405380ad0946021c1ba806903f608043d792051da602e405a88ab021217ec05b94ab26e102de00685ad00e502d612e825b03b60cf495993d4814f0e6c9df4069801a02b425180490022021c05a9371098e076c03483a902460a7c2c583750cb6081421b800501c606b4a969359014d02d600683a902460a7c2c583750ada052c8be825d0bb6042435c86bd0d6a05ec0db80a1088612240e48117022a0b3402f811b06c22db2056c01100920052053d3d50165027613e84c50da60a740c582cf0606092c88240878f4a003203cc5210a520ea4127829b047a053a009c6bd0c61004600687a506ea004c8db817d042a0e6400891f102f2096a008c00d0ada004c8db817d094a004406b80868023004c8db807902fa39140068375042a54b48db80ad002208ca03cc01300f2026e21e813c80f3003410a91b70ada129403c8399091e15ea040c501025a3e0a03cc17d02bd006e709825a802305f41cc8215056a006c12d8259002222ac25084970bf60512009c105002501c62f882ae8027003405a814b042a0e641ba83f1018201e40be86ab017202ec0098071013a16b41b3923d267501e600680c10f5e02d40a5821507320dd41f8804900f247b404084e71d3e029c947807104c6187405d931b017d02060068757029608541cc837507e201249db928f00e2098c30e80bb02f2026a03cc00d05b20dd410a814b00f21d7c27680b680f30e641f882eb0102094c1a8818900f2185400040c1801a1ebc05a814b042a0e641ba83f100920bdc39d8751017605f498d800d0b5a057c72284e7017f00341ba856d029602ac11c40bb801a02e429285ad089102de2d6815e816b0c6c02483752636022a055c58b26b5026e98d8238812f00342b6814b08d6295204ad1f70019022e10a93d32359016607e800c809b1114006404982ce003201fc06f00d61a4201bc1c703ce0732017ce4509e2053200ed18b00164d9a006d2110019004693086ad046100360b8816b00220034008801d005e11341b1837b05fe1e6c10c401d803a0044006401d8136007413f82a6803b026c00e81008047130412b8083015500763d3809b024a09c420f401182d60f0c008809b003a0402008c02f01362b4c0b58171074e0dac068803f006e1c8439987390e96008c2b984d909e613bc0758011285611d444b83df018a088c288801f077e0f4426a401182d605c4068803f006e1e9c04d83a5003a004201fc46302d500de2fb816a80470f6c9c182d0803b163c0a5857309b217dc28882d700b613bc8cb935b0b6d0046068802f0e4209e416e847503a900363cd87a7002200dc1be81150b0a026c017800d08ca371c3f191950046046400e81e505a251a4a2b80f7236e081a011c7a706fa00442328dc70fc6465401b8023022a026c01783a507b60ebc31e8dab28ae0f7c3508e49077208549da837926e100de04d802f007d007608c80f8802300441d5801d006e0a24087845527fe09441478152806f007401180110f4e0df41d5809b005e0494138832f082a1e6c72481d9125a1f8c3f39195118a515c71f80c30e420de496782f6803b008c00887a707560e9c04d802f1d261454147879b003a04948db824704e20cbc20a81d91fd6515a00ec023004a01ac044851501e200747498573024216ec05f40238f4e004401b836b001a00bc04d837d00460134092804911360eac1d3814b00b2196c13b824f1f963dcc05c8e4a80b30e0410581b905de0ba49b690cb00b1012608a809b04e21e6c02481d91f1a1b346d5404d822a048c3cd80491f1a1b3429d8dab06060e92024c65b049e3e2a01bc0110756026c0178289006e00fe3cd8279012900de1b581b1009a082c10193f900924362011c0110f4e0df408a83ab005e00347c28123004a008c0d881252801008e3cd809b04e204540ec8dab099e1b34127865b1f5900463d3837d022a0eac1d3809b001a0dac0a5879b0022008c6d68f8504fe060c01f8122804700443cd87a706fa0e9c04d800d06d6052c01b8023024500fe145863d007e0aca011c27f030609c414580230566092401fc21505da50da01bc115013600bc006814b1b4209fc0c1827105720acc06e80c1045e0322008c79b0f4e0df408a83a70136052c7078515002209fc0c182710516008c1598283286e030401f88388023383c28a879b0f4e0df408a83ab013600bc72d827f030609c400882b301ae032406682fa801b003405a81230ae600dc18c811c806f059c01b800d00fe1e9c1be802f05720a8c15380cf0b0a03640b087e3232a014c04580b70992026c0c1945701720982045c57302ae003405a80250246059c01b802f00a61e9c1b5814b012e226c751828f037e02ec07880bf1c8a50e4060808b046615249ad4037801a00dc09180b5875601f4028815701be)))) (q (q (ReplayFast.packedGroup 6 0x93c049844c80b7440c0998139214254f483f400fa2aa003c7ed808f1cea07e40ff81c5227643dc86f822700ce186c8b3805b0fd6209c10992bf20c2125c060405b811e07149cf826d0552087c55e400fa2aa08f4122913b22ce4d9c9d18165001e024c80c908f025242c475180d320c10166107825f0a59010e89b826722c101063398d42805300a401780590be21b9402a808726de1a52014c0290efe0104021806f07e6004c2d8404380521dfc061805500da00bc0fa814d09ca004c9ad40418052030c036802f017607d402d4029818600bc01485bd0bf60534037809107e500a600980c300aa00bc014814d275648fc0559507001e002c95a84a904fa3a8c0d4402984fa00bc037806d000200a417c85191c0e05549938043010e16fc020850d0672481437040418d2a22ac31a4029818600bc03780c90d2a1a641bb80b1011e02240e280b70052010c02080c6819301bc2e386650cc60fcc76b9371011e4cec35780290086071405b80c78066031c8b381472105031e2b182852266051c83d40c380aa00bc2f886e50eae021c34a81790cca030c0488356818717c491f80ab0016462a02cc02f016a171402c40bb810601b42f440b5817602d2060c295228902fe0348326817b09f48b18228817702f410780ba817b02f4120812b224502f6896822b229102ee05a824b050a447a05bc2870522083c1329138816b02d48959121048644d205ac0b5228e08dc8af40b5844e09948a7400d85320032059c2b1001902c60c7800c815b0b1c00640ab885e0032053c535001902962a8800c814703ec006409f8302003204ec5b90019026e22d800c812f176c0064093869e0032048d3b70019022e70b800c810716240064081899a003203cc4c3001901de3d9800c80db16ac00640698b52003202ac5a7001900ee2d2800c806315b400640278ad2003200dc25f22ed0046006856709d10016006856d029608541ba804900220014018801b28e6009ca9680b300aa0e641f881bd051e088c1a8854f266e0b7c442803b149d01561928123012500ee2f885f90ebd009e00d80c70145006e01d8049000a00440dd832500da01dc013801a80770034008806d00ee012400281bb064a0dd4013952c80630034002801100920dd42b680312a5a129441c803b037601dc192802680770034059864909c20782018c011006201ec03b84d92a2500c607f80b3003700141ba81050115001600280138f5e0032002c00d002206d40d8856d0296004c002801b00621d2408485cf0b1606da018c00d06ea15b40a587690b1a51fc2cb401b801a00440d880050246004c0da81b30092006c059879926360b12013d31b00a1006e00685530a9a00443d28375042a48148d684d303e607c4332869508da025c0a64005801a004c00881b50f4a0dd410a87330036001415b8027235a134c2929296804f00340088013036a1e9400d8005056e1ccc1ba80b9014a00342a685890ada052c9ad4005836a06cc1ba800502e6481452786410bf618641a486830a32026a00dc00d0b1206cc25183750ada052c0f892051da6024405c84e126b5005e00683e50c2d004e0068011036a1e940d981b109460dd42b6814b0026162400d8017077607e40f8875f1da602442fc84e102e618aa00dc00d0b1215b40a591b70c82479c26c85470aad005e00680130b1200440d984a3042a15b40a58017018e009c270851f0a3612341a191ee8033131c0064017801a00440248375002e196c8e38175005a4814106931b024e0b4a00bc00d0b1215b400887a50366128c1ba82150cfe00040a68e8f0ca63b4c04881af0d29004e00b80130022012400d8019005f16b4006401b801a005c0098011036a1e941ba856d029607e40f8875f240a3b4c2fc80b90d2a05cc3328030803300340d88123036a06cc1ba821502960e040b9855100a200640a691c7231601e200cc67f09da0a4a00bc00d002600443d283750ada052c0f792051da602e40554013802206c40d984a306ea08540a5854d0a9e4d641a8825509ba027a008c00d0026004400c80170eae502200bc00d0ada16b425291b7029a05d41f281a68023003400c85890026004400b93c309b216b413940178076003400b80130032162428f875104161ebc0438049042a4c6c2d6801b005e02fa01dc4d90031006e0068049263616b400680190b12004c2b6814b23ee37bc027818707ca22b200cc01700260044024801b00aa048c1d4803b00320b3402fc28100bd006e008812300920ea400b801301a2006c00c803b80a64ef400a401b8022048c02483a90026021c1ba811b022e04541668b5116da175c2b08093237205fa00ccf851f1602c49de824e802f0034009801100920c9400b85ad00321d740a64019a36e0dd410a867f0cb610fc00683752a5a15b43a9875909e6502426e83a9024602cc03a82e320b6020410b4017801a0124008832500260dd410a814b002e4c6c11884d303fa05d40a680c70b16013c1f4927c802f0034263800d009200441928013010e0dd410a931b046246b43f781fd01360064261817b0625004e0068087002201241ba806905fa02c425187af00264dc4044825d002e01ac03785db02f600ec98d801a807700ec0bc8ed2803700341ba82150cfe1ebc008815103c6042c2d6809c80270034024801100d202c43d784a305fa) (ReplayFast.packedGroup 6 0x1f9c4628e3f0e4201bc03884e123a213840a585d480e3518c045406f821a263c3f388c51c7e1c846d586a10092040c00d80070ba6003a020c067003a0124020406d80a6093c0178fcb054a429a01ac01d009200d4020c0d1047500d600e8049008201b410e803480db004c02480870d2e09e46218c1f28ae22bc022d191022224b41d44043863606c424d8c64808301240a58041010e00ae2c3804519fe010c08c872100560ea2022c19504f230b460f93c90fc2515a020c279185a0464249401d8092052c00281cf0412007402280d10082009c339838d092501060208d50803b001479380050296073c024806d263600bc00e8029000e06aa00ec04926360344104801d05ca00de85390670272425c1908014803b004c01b801b003901b681d800480d706fc0ed405d81720172031c14b00c500e60098281007101a60e7800480cf01dc0b44063a1ba001202fc0130d390116334804480bb0aac002405b80f2121202cc18d0581003e009800e809f004c04c404d873e00d2001c0130005012e00985de80330064394404781020e1a022c07904d100fe0098c068077004c5df403380263012016c01317c500ae03684be804f08246a08027075237dc04f8af0804f05a408c832a80430154a83883b21b100761be805f0a4d003e01a80050381001e3ae8007005e05d40478323001e0ea405a8045011201ac9b8875300e5003e3ae8007005e05d405a8045007e0222003c02f0066009c068875d004207d40a6802d000e17ec23680550026021c1d080770a9e01541e2819f00ea0fcc0b483b50325001e02a802d006600843ae8753029a07d400083d5089a093c0038e6f001a481c02784dd001e0a5c7519320801f06a4015827b0da217740078fa1003a3e2a019c021005a004c226824f04fa014c7e54021805a1d74357806f02de4c9c04792b50646025400983a9010e16c41278021017900b605d802f0eba07d4016806d08f500ae02c802b1fa500b63ac8753005a0c8429f8032806f34240898b7a806717dc26c85a3013900b6017875d005a023c0fa8510805b023c0098029000e1d741f7814d095609f40fa80010ea6021c0168315267a144c2a580ad013a011c11a402d8eba001c0a684ab04fa07d4019854b046a01b402585f7013a1a6c0c2401b8722028a006c1c5009a006c03183cb000201e401681c5009a006c01b937f088e015487983ab124200ec02d825f1f3200341da816880b743bc0e881d2807743cc10781eb03a500de03792e08037013403c8027038a4c6415e801b00f2053200dc1c50076006c026802d0c421b943ae8ac5085a00da026c079004e071404b809b009a006c98c805b07c61ab421c404d812e07149538079013607140ba86df0bea1874026865c80b7025c03c802726321ab40a2405782e60f34000402d805a071402b8de500b6017418f816880bb071401a802d838a015c03d805d25c2016c3ae802d0d6501760e28057004e01e403d805b0eba4c64994814c80b7071402b805b00ba018e0098e9e80bb071402d805700f2009c00d931900e211dc0528057267a37941cc807b0ea201dc02e814102d1017607880f305e9016e0e2802d00ae01ec03c802703d24b849949318805b015c016803a80af025c43d809a80872dcc67f82ad19a100ee00d82b5012900ce0ee8032807309bc65f400f801e3f6a015c21b026e075a00ec60b0c724964031400b8842048c14793f0800f001c017800b048a09348b04007800e00bc005914b04be07b2005c007005e3f1c7e7824103d9001e017800b077a099c02180071f9d006e013807925e5002e02b802b001600e400e802700aa01e42239347003617d4310804f0fee543c3ae834a803b00ac00e80399e8e3be42fa82ae803b00bc005801d03be44ba00ec00b0056015c01c80a7003900e6005802b0072007600e801a807314fc005802b00ae00e400dc01b22d100e60b28184801700ac02b8fbd1fba17d401c83d902ca01b40058185231500e66e28057088e02cc0468fd48057015c0158fbd1b8a3f541078fcf00723f8402a8487244100e67ea820f1f9e371402b803900ba02fc04640399faa083c7e786ef00f23f541078fcf1b8a18cc02b84ab1f3601b4aa481cb00723dfc02a848709d500ae1088225005e4582007c24f001e00ac01d806722b2016c165406784960a14894805b808a0224035805a807700ec7e4824b1fbd00ee126822522b100ae007803b00fa00aa01dc08d007602ec046402b805e00aa01dc00f005637446e7806d091a0272015c02b22de08947e8402b841e097c7ef400f849e003c01d8079088e1d7422683ef005617c42fa919a8077019c007824f00a637447e48dcf023e09047e8846901661132015c02b0076093409d910a8077019c034803b001e093c6e88dcf023e11a4904844c80d3068409d82da8057003c8c580790056003c03c8083055e019c01380ef0a1e036c028812b04be013c7df4067801e019c9938089008a0252033c24f00d601bc02dc5210899003e00780670c42023c73a820100de194c02d932726760abc095808501221244034902701aa3fca034c12d027201a484e4091a22604e4844406780a63f6c0338fdb1f7e04ac0178fd080d301a41614067801e4d9c2fa816500160abc036918b013a019c09b825f1c9e1234844406780da373c0c2400f801e)) (q (ReplayFast.packedGroup 5 0xe13a8002801f0e7c0b4801304ea2cdc009839f009e00942ac400b873e0112002c07702d2004c0058049000a004434e8013009203446a78b770296003c004811907d9003e024800f001a00b2007c013009203446a78b7703620c6c007810d25da0672007c00f051e161c1c881631b561f9c35088c5008638fc3908bbb08c63a8a008c01300922ddc0688d4f0b0e0e448db80f70022001c02e8009054200b403f80a8802302e42238f4900310016009800b00922ddc0688d4f0b0e0e443b2814904520014257827d010e011400d8d4d115e0ea40ce85610a66371c08c8dab18821f8c3f380090d420dd44628e3f0e42001c77d818b06be1dec3bc8e490cd2114c37f880300420afc26b8157002208d2003c14b00d10016009800b009200140438d4c800b004c114856100922ddc0688d4f0722011445785331882001c00d83a91b8e04643f38009118a38fc3908efb000a062c649835f04d61de41ae802c800f004c003800106ea01245bb80d11a9e01143e987cd002e032c6498005004a018c6fb8107011e048c02840178026014c0688d4f16ee225c0738721014217dc86c83a9033a03dc127813e8017019c024800b002e2dcc25b801d004e09c45a040278092052c00281cf1bee041c0918527005e00da012c00506ea012425182ab031a0c8498d82bb274e0a3200bc00b00ce005c024800d162e017400ec2791659005e024800d0032008c58b400b80ce002c00b802500920344006801d00310096024942b001a2ee4011801980aa01e40248001076a017a00bc049002e0094a158c8d008a006c45780070336021c64a80290ac219cc299945700321dd46078c6f02ae1bfc02c4025809203440124017809203441d48017004b09c464b4017822a0124a15892d02321f8c3f287e718fa46543eb88c51c7e1c840cd8c8d002e093c029813f01ee00640438c9480331584339853328ae1dd460784b518dd005e15f80870dfe258464a400b8026019c024814b001612bc25b827701a2021c00b8d43004e006c00283a90b7e00ac08a8667095a36ac27b86a10905005e06882770032006c018800d088e00f40328be5008e1af4173865b00ae005a00cc0d104ee0064006801d80462f9200cc3a904ee111c02381151b561a84035808a801f0c6c632400b80ce012401a80410f0600641d4800b001a045403680232a45002e03380410032007401a80550026111c03c8087009212b400587210e96225c06284a900b6088498d83d509e9002e77d8399001e0c6c5dd8c650046002c012828f03b6025a00cc035029600c403784d900aa147c3908897018a111c00c83a080df04346d5898f0d42) (q (ReplayFast.packedGroup 2 0x2e02a84d9003e02ec13940098026001c068800f010e0b24009822907060d642b086930072002c2f7881f115e002424a866b0ef20c6c98e818a800f012c026839f000e0052000c01301a20014007800d010e000401f80330b0e0d64137806100760024003804c8003001402a8079029614440118001076a) (ReplayFast.packedGroup 1 0x5050200141cf81690026001400780d10002001c0048025000600bc005801b015d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34614 : (runProg 6 (evenMask 217) (s34614,get4 s34614 0) p34614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h79 h80 h103 h106 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z6953,(R u1 Z3 1)⟩,⟨Z1035,Z4471,Z1035,Z1035⟩,⟨Z1824,Z5410,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6102,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3795,(R Z7258 u108 108),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4676,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1974,Z5526,Z1974,Z1974⟩,⟨Z2768,Z6362,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z495 106),(R Z4192 u79 79),Z7692,(R u106 Z495 106)⟩,⟨Z1415,Z5164,Z1415,Z1415⟩,⟨Z2199,Z5657,Z2199,Z2199⟩,⟨Z2964,Z6562,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4328,Z7833,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5273 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z5858,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z6760,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7042,(R u65 Z30 65)⟩,⟨(R u24 Z1099 24),Z4515,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1842,Z5433,Z1842,Z1842⟩,⟨(R u113 Z2604 113),Z6150,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3850,Z7360,Z247⟩,⟨Z1323,Z4708,Z1323,Z1323⟩,⟨(R u103 Z2022 103),Z5549,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6408,Z2787,Z2787⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4220 u79 79),(R Z7734 u108 108),(R (R Z560 u76 76) u79 79)⟩,⟨(R u124 Z1454 124),(R Z5204 u79 79),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2239 u108 108),Z5696,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,(R Z6604 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z932,Z4368,Z932,Z932⟩,⟨(R u24 Z1611 24),(R Z5309 u79 79),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5968,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 Z3300 128),(R Z6811 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7088 u108 108),(R u65 Z63 65)⟩,⟨(R u24 Z1151 24),Z4548,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1870 u108 108),Z5460,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2654 u60 60),Z6204,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3882,Z7514,(R Z297 u72 72)⟩,⟨Z1357,(R Z5071 u79 79),Z1357,Z1357⟩,⟨(R u103 Z2057 103),Z5586,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2835,Z6444,Z2835,Z2835⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4252 u79 79),Z7757,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),(R Z5224 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z5723,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,(R Z6644 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z986,Z4404,Z986,Z986⟩,⟨Z1725,Z5340,Z1725,Z1725⟩,⟨(R u113 Z2508 113),Z6008,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,Z6848,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R Z7156 u108 108),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z4587,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1946,Z5498,Z1946,Z1946⟩,⟨(R u49 Z2693 49),Z6260,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4151,Z7552,(R u8 Z366 8)⟩,⟨Z1392,Z5106,Z1392,Z1392⟩,⟨(R u109 Z2122 109),Z5615,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z6526,Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),Z4296,(R Z7798 u108 108),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5246 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z5784,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z6713,Z3105,Z3105⟩⟩,⟨⟨Z1003,Z4434,Z1003,Z1003⟩,⟨Z1789,Z5368,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6058,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z6875,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z6985 u108 108),(R u1 Z18 1)⟩,⟨Z1039,Z4490,Z1039,Z1039⟩,⟨Z1828,Z5417,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6118,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3811,Z7270,(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z4688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2006 103),Z5531,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2774,Z6370,Z2774,Z2774⟩⟩,⟨⟨(R u106 Z505 106),(R Z4200 u79 79),Z7700,(R u106 Z505 106)⟩,⟨(R u12 Z1425 12),Z5186,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2212,Z5662,Z2212,Z2212⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6574 u108 108),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z906,Z4336,Z906,Z906⟩,⟨(R u29 Z1565 29),(R Z5280 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z5865,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),Z6771,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7054,Z35⟩,⟨(R u24 Z1111 24),Z4520,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1850,Z5441,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3861,Z7371,(R u8 Z263 8)⟩,⟨Z1336,Z4719,Z1336,Z1336⟩,⟨(R u103 Z2027 103),Z5555,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),Z6416,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4234 u79 79),Z7739,(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),(R Z5209 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2249 12),Z5701,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3017,Z6612,Z3017,Z3017⟩⟩,⟨⟨Z957,Z4374,Z957,Z957⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5316,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u80 Z2476 80),Z5980,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3304 128),Z6831,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7092,(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),Z4555,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1905 109),Z5467,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2662 124),Z6214,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4122 u79 79),Z7522,(R u8 Z305 8)⟩,⟨Z1362,Z5077,Z1362,Z1362⟩,⟨(R u103 Z2062 103),Z5593,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u24 Z2844 24),Z6500,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4260,Z7770,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5230 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6658,Z3051,Z3051⟩⟩,⟨⟨Z991,Z4408,Z991,Z991⟩,⟨(R Z1737 u42 42),Z5348,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2512 113),Z6016,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z6854,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7181 u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z1205 24),Z4602,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1951,Z5504,Z1951,Z1951⟩,⟨Z2734,Z6272,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R Z7590 u108 108),(R u65 Z434 65)⟩,⟨Z1400,Z5118,Z1400,Z1400⟩,⟨(R u106 Z2179 106),Z5623,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z2880 128),Z6538,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4306,Z7803,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R Z5253 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6724 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z1007 24),Z4451,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1798 103),Z5376,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z6068,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,Z6893,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7002 u108 108),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4497,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5421,Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6132,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3820,Z7285,(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z4694,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2010 103),Z5537,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2779,Z6380,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z516 12),(R Z4207 u79 79),Z7707,(R u12 Z516 12)⟩,⟨Z1440,(R Z5194 u79 79),Z1440,Z1440⟩,⟨Z2231,Z5671,Z2231,Z2231⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6582,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨Z922,Z4351,Z922,Z922⟩,⟨(R u29 Z1569 29),(R Z5298 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z5930,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z6793,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7060,(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z4534,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1857,Z5449,Z1857,Z1857⟩,⟨Z2626,Z6182,Z2626,Z2626⟩⟩,⟨⟨Z283,Z3874,(R Z7381 u108 108),Z283⟩,⟨Z1347,Z4732,Z1347,Z1347⟩,⟨(R u8 Z2043 8),Z5573,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2820,(R Z6424 u108 108),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z574 12),(R Z4238 u79 79),Z7745,(R u12 Z574 12)⟩,⟨(R u29 Z1483 29),(R Z5213 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z5708,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3023 u60 60),Z6620,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z967,Z4384,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5322,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),Z5992,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6835,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7120,(R u65 Z71 65)⟩,⟨Z1186,Z4571,Z1186,Z1186⟩,⟨Z1924,Z5472,Z1924,Z1924⟩,⟨(R u124 Z2668 124),Z6228,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4130,(R Z7532 u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨Z1369,Z5088,Z1369,Z1369⟩,⟨Z2070,Z5599,Z2070,Z2070⟩,⟨Z2852,(R Z6508 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z671,Z4266,(R Z7777 u108 108),Z671⟩,⟨(R u93 Z1499 93),(R Z5235 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z5752,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6668,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u24 Z995 24),Z4418,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u106 Z1752 106),Z5354,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2516 113),Z6024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,Z6861,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,Z7207,(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4608,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,Z5511,Z1962,Z1962⟩,⟨Z2745,Z6280,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z447 65),Z4176,Z7607,(R u65 Z447 65)⟩,⟨Z1407,Z5139,Z1407,Z1407⟩,⟨(R (R u106 Z2184 106) u108 108),Z5642,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u49 Z2907 49),(R Z6544 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4314,Z7808,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),(R Z5258 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5809,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3175,Z6740,Z3175,Z3175⟩⟩,⟨⟨Z1018,Z4456,Z1018,Z1018⟩,⟨(R u103 Z1810 103),Z5381,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),(R Z6076 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,Z6912,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7020 u108 108),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z4508,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z5427,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6140,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R Z7346 u108 108),(R u65 Z226 65)⟩,⟨Z1317,Z4703,Z1317,Z1317⟩,⟨(R u103 Z2015 103),Z5542,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,Z6388,Z2783,Z2783⟩⟩,⟨⟨Z531,(R Z4215 u79 79),(R Z7716 u108 108),Z531⟩,⟨(R u124 Z1446 124),(R Z5198 u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,Z5678,Z2235,Z2235⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6592,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z927,Z4355,Z927,Z927⟩,⟨(R u93 Z1590 93),(R Z5303 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z5960,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6800,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7084,(R u1 Z43 1)⟩,⟨Z1146,Z4539,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z5454,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2650 u60 60),Z6194,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z293,Z3878,Z7493,Z293⟩,⟨Z1353,(R Z5062 u79 79),Z1353,Z1353⟩,⟨Z2047,Z5579,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6432,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4247 u79 79),(R Z7751 u108 108),(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),(R Z5220 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z5715,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3033 124),(R Z6634 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z971,Z4399,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5329,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6000,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R Z6841 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7143,(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),Z4575,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,Z5480,Z1937,Z1937⟩,⟨Z2673,Z6250,Z2673,Z2673⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4144,Z7542,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1380,Z5096,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5608,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2867,Z6516,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z710 80),Z4276,Z7785,(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),(R Z5241 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6680,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z999,Z4424,Z999,Z999⟩,⟨Z1761,Z5362,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6046,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,(R Z6866 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7244,(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4618,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1968,Z5519,Z1968,Z1968⟩,⟨Z2754,Z6350,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z471 12),Z4187,Z7618,(R u12 Z471 12)⟩,⟨Z1411,Z5156,Z1411,Z1411⟩,⟨(R (R u106 Z2188 106) u108 108),Z5649,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u113 Z2933 113),Z6552,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R Z7820 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5266 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z5816,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3181 u64 64),Z6756,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1025,Z4466,Z1025,Z1025⟩,⟨Z1820,Z5404,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6084,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,Z6946,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,Z6955,(R u1 Z7 1)⟩,⟨(R Z1036 u88 88),Z4476,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1825,Z5411,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6104,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z177,Z3799,(R Z7265 u108 108),Z177⟩,⟨(R u24 Z1223 24),Z4679,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨Z2770,Z6364,Z2770,Z2770⟩⟩,⟨⟨Z502,(R Z4195 u79 79),Z7695,Z502⟩,⟨(R u12 Z1416 12),Z5182,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,Z5658,Z2209,Z2209⟩,⟨(R Z2968 u60 60),Z6564,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z883,Z4330,Z7835,Z883⟩,⟨(R u29 Z1556 29),(R Z5275 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z5859,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z6762,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7045,(R u65 Z31 65)⟩,⟨Z1102,Z4516,Z1102,Z1102⟩,⟨Z1845,Z5434,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6152,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3854,Z7362,(R u8 Z250 8)⟩,⟨Z1327,Z4714,Z1327,Z1327⟩,⟨(R u103 Z2024 103),Z5550,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2796,Z6410,Z2796,Z2796⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4230 u79 79),Z7735,(R (R Z561 u76 76) u79 79)⟩,⟨(R u124 Z1457 124),(R Z5206 u79 79),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2240 u108 108),Z5697,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3011,Z6606,Z3011,Z3011⟩⟩,⟨⟨Z933,Z4369,Z933,Z933⟩,⟨(R u24 Z1617 24),(R Z5312 u79 79),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u128 Z2469 128),Z5974,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6812,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,Z7089,(R u65 Z64 65)⟩,⟨(R u24 Z1152 24),Z4550,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R u124 Z2659 124),(R Z6208 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z299 u72 72),Z3883,(R Z7515 u108 108),(R Z299 u72 72)⟩,⟨Z1358,(R Z5072 u79 79),Z1358,Z1358⟩,⟨(R u103 Z2058 103),Z5587,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2840,Z6494,Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4254,Z7761,(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5225 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z5724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R Z6648 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z988,Z4405,Z988,Z988⟩,⟨(R Z1733 u42 42),Z5341,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2509 113),Z6010,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,(R Z6849 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,Z7165,(R u1 Z102 1)⟩,⟨Z1200,Z4588,Z1200,Z1200⟩,⟨Z1947,Z5499,Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z6264,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4152,Z7559,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1394,Z5111,Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z5616,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 Z2874 128),Z6528,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4298,(R Z7799 u108 108),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5247 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5785,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6714,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1004,Z4435,Z1004,Z1004⟩,⟨(R Z1791 u39 39),Z5369,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6060,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z6876,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z6987,(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),Z4491,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1829,Z5418,Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6120,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3813,(R Z7272 u108 108),(R Z190 u72 72)⟩,⟨(R u93 Z1286 93),Z4690,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),Z5532,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2775,Z6372,Z2775,Z2775⟩⟩,⟨⟨(R Z506 u76 76),(R Z4202 u79 79),Z7703,(R Z506 u76 76)⟩,⟨(R u12 Z1427 12),Z5188,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2215,Z5667,Z2215,Z2215⟩,⟨(R u124 Z2976 124),(R Z6576 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z907,Z4348,Z907,Z907⟩,⟨(R u29 Z1566 29),(R Z5281 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5868,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3235 u64 64),(R Z6772 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7055,(R u1 Z36 1)⟩,⟨Z1114,Z4530,Z1114,Z1114⟩,⟨Z1851,Z5442,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6164,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3866,Z7372,Z267⟩,⟨Z1341,Z4720,Z1341,Z1341⟩,⟨(R u103 Z2028 103),Z5557,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2816 103),Z6418,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4235 u79 79),(R Z7741 u108 108),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),(R Z5210 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2251 12),Z5703,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,Z6614,Z3018,Z3018⟩⟩,⟨⟨Z958,Z4378,Z958,Z958⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5317,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5986,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3305 128),(R Z6832 u108 108),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,Z7093,(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),Z4556,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),Z5468,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2663 124),Z6218,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4123 u79 79),Z7523,(R u8 Z308 8)⟩,⟨Z1363,Z5078,Z1363,Z1363⟩,⟨(R u103 Z2064 103),Z5594,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,Z6502,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4262,Z7771,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5231 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6660,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z992,Z4414,Z992,Z992⟩,⟨(R u106 Z1749 106),Z5351,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2513 113),Z6018,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,(R Z6856 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7182,(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4603,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1953,Z5505,Z1953,Z1953⟩,⟨Z2736,Z6274,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z440 65),Z4171,(R Z7598 u108 108),(R u65 Z440 65)⟩,⟨Z1402,Z5133,Z1402,Z1402⟩,⟨(R u106 Z2180 106),Z5638,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 Z2883 128),Z6540,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4308,Z7804,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),(R Z5254 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z5805,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6731,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1008 24),Z4452,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6070,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R Z6894 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7009 u108 108),(R u65 Z23 65)⟩,⟨Z1065,Z4498,Z1065,Z1065⟩,⟨Z1833,Z5422,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6134,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3821,Z7312,Z194⟩,⟨Z1304,Z4695,Z1304,Z1304⟩,⟨(R u103 Z2011 103),Z5538,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2780,Z6382,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z518 12),(R Z4210 u79 79),Z7710,(R u12 Z518 12)⟩,⟨Z1441,(R Z5195 u79 79),Z1441,Z1441⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨(R u124 Z2985 124),Z6584,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z923,Z4352,Z923,Z923⟩,⟨(R u93 Z1580 93),(R Z5299 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5954,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6795,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z7061 u108 108),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),Z4535,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z5450,Z1860,Z1860⟩,⟨Z2628,Z6184,Z2628,Z2628⟩⟩,⟨⟨Z290,Z3875,Z7390,Z290⟩,⟨Z1348,(R Z5057 u79 79),Z1348,Z1348⟩,⟨Z2044,Z5575,Z2044,Z2044⟩,⟨(R u103 Z2821 103),Z6426,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4239 u79 79),Z7746,(R u12 Z575 12)⟩,⟨(R u93 Z1484 93),(R Z5216 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5711,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3028 124),Z6624,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z968,Z4386,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5323,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z5994,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6837,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7121 u108 108),Z88⟩,⟨Z1187,Z4572,Z1187,Z1187⟩,⟨Z1927,Z5475,Z1927,Z1927⟩,⟨(R u124 Z2669 124),Z6240,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4132,(R Z7539 u108 108),(R u8 Z354 8)⟩,⟨Z1370,Z5089,Z1370,Z1370⟩,⟨Z2073,Z5602,Z2073,Z2073⟩,⟨(R u24 Z2853 24),Z6510,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z694 u16 16),Z4268,(R Z7779 u108 108),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5236 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6674,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u24 Z996 24),Z4419,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z1753 106),Z5358,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2517 113),Z6030,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,(R Z6863 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7208 u108 108),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4614,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨Z2748,Z6284,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z452 65),Z4183,(R Z7612 u108 108),(R u65 Z452 65)⟩,⟨Z1408,Z5142,Z1408,Z1408⟩,⟨(R (R u106 Z2185 106) u108 108),Z5643,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2921 113),Z6546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4316,Z7809,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5259 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5810,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3176,(R Z6741 u108 108),Z3176,Z3176⟩⟩,⟨⟨Z1019,Z4462,Z1019,Z1019⟩,⟨Z1815,Z5385,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6078,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,Z6915,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7023,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4510,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6144 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7348,(R u65 Z232 65)⟩,⟨Z1318,Z4704,Z1318,Z1318⟩,⟨(R u103 Z2016 103),Z5545,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2784,Z6392,Z2784,Z2784⟩⟩,⟨⟨Z554,(R Z4216 u79 79),Z7718,Z554⟩,⟨(R u124 Z1448 124),(R Z5199 u79 79),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2236 u108 108),Z5679,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z2989 106),Z6594,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z929,Z4356,Z929,Z929⟩,⟨(R u93 Z1594 93),(R Z5305 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5962,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6801,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7085,(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),Z4540,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1867,Z5455,Z1867,Z1867⟩,⟨Z2651,Z6196,Z2651,Z2651⟩⟩,⟨⟨(R Z294 u72 72),Z3879,(R Z7494 u108 108),(R Z294 u72 72)⟩,⟨Z1354,(R Z5064 u79 79),Z1354,Z1354⟩,⟨(R u8 Z2048 8),Z5580,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2831,Z6434,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z585 12),(R Z4248 u79 79),(R Z7752 u108 108),(R u12 Z585 12)⟩,⟨(R u93 Z1488 93),(R Z5221 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z5716,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3034 124),(R Z6636 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z979,Z4400,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5330,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6002 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7145 u108 108),(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),Z4576,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,Z5494,Z1940,Z1940⟩,⟨(R u124 Z2674 124),Z6252,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4146,Z7543,(R u8 Z360 8)⟩,⟨Z1381,Z5097,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5611,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u128 Z2868 128),Z6518,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4292,Z7789,(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),(R Z5242 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3093 124),Z6692,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u24 Z1000 24),Z4426,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨Z2522,Z6048,Z2522,Z2522⟩,⟨Z3452,(R Z6867 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7249,(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4619,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1969,Z5520,Z1969,Z1969⟩,⟨Z2757,Z6352,Z2757,Z2757⟩⟩,⟨⟨(R Z484 u42 42),Z4188,Z7625,(R Z484 u42 42)⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4324,(R Z7821 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,(R Z5267 u79 79),Z1552,Z1552⟩,⟨Z2382,Z5853,Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R Z6757 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1029,Z4467,Z1029,Z1029⟩,⟨Z1821,Z5406,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6086,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,Z6949,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3547,Z6960,(R u1 Z11 1)⟩,⟨(R Z1037 u88 88),Z4478,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1826,Z5413,Z1826,Z1826⟩,⟨Z2574,Z6108,Z2574,Z2574⟩⟩,⟨⟨Z183,Z3800,Z7266,Z183⟩,⟨Z1254,Z4680,Z1254,Z1254⟩,⟨Z1976,Z5528,Z1976,Z1976⟩,⟨Z2772,Z6366,Z2772,Z2772⟩⟩,⟨⟨(R u106 Z503 106),(R Z4196 u79 79),Z7697,(R u106 Z503 106)⟩,⟨(R u12 Z1419 12),Z5183,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2210,Z5659,Z2210,Z2210⟩,⟨(R (R Z2970 u42 42) u60 60),Z6570,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z894,Z4332,Z7844,Z894⟩,⟨(R u29 Z1557 29),(R Z5276 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z5862,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),Z6768,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7046 u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),Z4518,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1847,Z5438,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6154,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3855,(R Z7363 u108 108),(R u8 Z261 8)⟩,⟨Z1328,Z4715,Z1328,Z1328⟩,⟨(R u103 Z2025 103),Z5553,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2802,Z6412,Z2802,Z2802⟩⟩,⟨⟨(R Z562 u76 76),(R Z4231 u79 79),Z7736,(R Z562 u76 76)⟩,⟨(R Z1460 u76 76),(R Z5207 u79 79),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2241,Z5698,Z2241,Z2241⟩,⟨Z3012,Z6608,Z3012,Z3012⟩⟩,⟨⟨Z934,Z4370,Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5313,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),Z5976,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6813,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,Z7090,(R u65 Z65 65)⟩,⟨(R u24 Z1153 24),Z4551,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1894 u39 39),Z5463,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2660,Z6210,Z2660,Z2660⟩⟩,⟨⟨Z300,Z3885,Z7516,Z300⟩,⟨Z1359,Z5073,Z1359,Z1359⟩,⟨(R u103 Z2059 103),Z5588,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2841,Z6496,Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4256,Z7764,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5226 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5739,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,Z6654,Z3044,Z3044⟩⟩,⟨⟨Z989,Z4406,Z989,Z989⟩,⟨Z1735,Z5342,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6012,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z6850,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7177,(R u1 Z103 1)⟩,⟨(R u24 Z1203 24),Z4599,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6268 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4155,Z7582,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1395,Z5113,Z1395,Z1395⟩,⟨(R u106 Z2170 106),Z5619,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u128 Z2877 128),Z6534,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4299,(R Z7800 u108 108),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5248 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z5788,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6720,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1005,Z4446,Z1005,Z1005⟩,⟨(R u103 Z1796 103),Z5372,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z6062,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,Z6887,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6994 u108 108),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z4494,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,Z5419,Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6128,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3816,(R Z7274 u108 108),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),Z4691,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2008 103),Z5533,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2776,(R Z6376 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z512,(R Z4203 u79 79),(R Z7705 u108 108),Z512⟩,⟨(R u12 Z1430 12),Z5189,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2229,Z5668,Z2229,Z2229⟩,⟨(R u106 Z2978 106),Z6578,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z920,Z4349,Z920,Z920⟩,⟨(R u29 Z1567 29),(R Z5283 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),Z5871,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,Z6773,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7057,(R u1 Z37 1)⟩,⟨Z1140,Z4531,Z1140,Z1140⟩,⟨Z1854,Z5443,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6172,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3868,Z7375,Z281⟩,⟨Z1342,Z4730,Z1342,Z1342⟩,⟨(R u103 Z2029 103),Z5558,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,Z6420,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z569 12),(R Z4236 u79 79),Z7742,(R u12 Z569 12)⟩,⟨(R u29 Z1475 29),(R Z5211 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2260 12),Z5704,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3020 u60 60),Z6616,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z959,Z4379,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5318,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5988,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3306 128),Z6833,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7099,(R u65 Z69 65)⟩,⟨Z1161,Z4567,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5469,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2665 124),Z6224,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4124 u79 79),(R Z7524 u108 108),(R u103 Z342 103)⟩,⟨Z1364,Z5082,Z1364,Z1364⟩,⟨Z2067,Z5597,Z2067,Z2067⟩,⟨(R u24 Z2847 24),Z6504,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4263,Z7774,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5233 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),Z6664,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z993,Z4415,Z993,Z993⟩,⟨Z1750,Z5352,Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6020,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,Z6857,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z7183,(R u65 Z117 65)⟩,⟨(R u24 Z1208 24),Z4604,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1956,Z5508,Z1956,Z1956⟩,⟨Z2743,Z6276,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R Z7605 u108 108),(R u65 Z441 65)⟩,⟨Z1403,Z5134,Z1403,Z1403⟩,⟨(R u106 Z2182 106),Z5639,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2889 u88 88),(R Z6541 u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4310,Z7805,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1530 93),(R Z5256 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),Z5806,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6732,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1009,Z4454,Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z5378,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6072,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z6909,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7011,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z4499,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6136,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,Z7344,(R u1 Z201 1)⟩,⟨Z1307,Z4696,Z1307,Z1307⟩,⟨(R u103 Z2012 103),Z5540,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2781,Z6384,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z519 12),(R Z4211 u79 79),(R Z7713 u108 108),(R u12 Z519 12)⟩,⟨(R u124 Z1443 124),(R Z5196 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,Z5675,Z2233,Z2233⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6586,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z924,Z4353,Z924,Z924⟩,⟨(R u93 Z1581 93),(R Z5301 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,⟨(R u128 Z3294 128),Z6798,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7066,(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),Z4536,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1863,Z5452,Z1863,Z1863⟩,⟨Z2647,Z6190,Z2647,Z2647⟩⟩,⟨⟨Z291,Z3876,Z7490,Z291⟩,⟨Z1349,(R Z5058 u79 79),Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z5576,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2823 103),Z6428,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4240 u79 79),(R Z7748 u108 108),(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),(R Z5217 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3029 124),(R Z6630 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z969,Z4388,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5325,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z5996,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3310 128),Z6839,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,Z7125,(R u1 Z89 1)⟩,⟨Z1191,Z4573,Z1191,Z1191⟩,⟨Z1934,Z5476,Z1934,Z1934⟩,⟨(R u124 Z2671 124),Z6242,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4134,Z7540,(R u24 (R u8 Z356 8) 24)⟩,⟨Z1375,Z5091,Z1375,Z1375⟩,⟨(R Z2082 u72 72),Z5604,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u24 Z2856 24),Z6512,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z695 u16 16),Z4270,(R Z7780 u108 108),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5237 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z5775,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3087 124),Z6676,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z997,Z4420,Z997,Z997⟩,⟨(R u106 Z1755 106),Z5359,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2518 113),Z6034,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,(R Z6864 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7241 u108 108),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4615,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1966,Z5516,Z1966,Z1966⟩,⟨Z2749,Z6286,Z2749,Z2749⟩⟩,⟨⟨Z455,Z4184,(R Z7614 u108 108),Z455⟩,⟨Z1409,Z5152,Z1409,Z1409⟩,⟨(R (R u106 Z2186 106) u108 108),Z5646,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u113 Z2927 113),Z6548,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4318,Z7810,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5262 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z5812,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),Z6748,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1023,Z4463,Z1023,Z1023⟩,⟨Z1818,Z5386,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6080,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z6921,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7029,(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z4511,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5430,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6146,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,Z7351,(R u65 Z233 65)⟩,⟨Z1321,Z4706,Z1321,Z1321⟩,⟨(R u103 Z2019 103),Z5546,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2785,Z6396,Z2785,Z2785⟩⟩,⟨⟨Z558,(R Z4218 u79 79),Z7725,Z558⟩,⟨Z1450,(R Z5202 u79 79),Z1450,Z1450⟩,⟨(R Z2237 u108 108),Z5693,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2990,Z6596,Z2990,Z2990⟩⟩,⟨⟨Z930,Z4363,Z930,Z930⟩,⟨(R Z1604 u79 79),(R Z5306 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5964,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3298 128),Z6807,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7086,(R u1 Z45 1)⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨(R Z1868 u108 108),Z5458,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2652 u60 60),Z6200,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3880,Z7495,(R Z295 u72 72)⟩,⟨Z1355,(R Z5068 u79 79),Z1355,Z1355⟩,⟨(R u8 Z2049 8),Z5582,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2832 103),Z6436,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4250 u79 79),Z7754,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5222 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3035 124),(R Z6638 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z980,Z4402,Z980,Z980⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z6004 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6843,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,Z7147,(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),Z4583,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5495,Z1943,Z1943⟩,⟨Z2677,Z6254,Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4147,Z7544,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1383,Z5103,Z1383,Z1383⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5612,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2869,Z6520,Z2869,Z2869⟩⟩,⟨⟨Z722,Z4294,Z7792,Z722⟩,⟨(R u29 Z1506 29),(R Z5243 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z5781,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6696,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u24 Z1001 24),Z4427,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1786 u39 39),Z5364,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),Z6050,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7250 u108 108),Z141⟩,⟨(R u24 Z1219 24),Z4620,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1971,Z5521,Z1971,Z1971⟩,⟨Z2763,Z6358,Z2763,Z2763⟩⟩,⟨⟨Z491,(R Z4190 u79 79),Z7688,Z491⟩,⟨Z1413,Z5161,Z1413,Z1413⟩,⟨Z2197,Z5653,Z2197,Z2197⟩,⟨Z2942,Z6556,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,(R Z7825 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5271 u79 79),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z5855,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z6758,Z3183,Z3183⟩⟩,⟨⟨Z1030,Z4468,Z1030,Z1030⟩,⟨Z1822,Z5407,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6088,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,Z6950,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z6984,(R u1 Z16 1)⟩,⟨(R Z1038 u88 88),Z4479,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1827,Z5414,Z1827,Z1827⟩,⟨Z2575,Z6114,Z2575,Z2575⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3810,Z7267,(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z4687,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2004 103),Z5530,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2773,Z6368,Z2773,Z2773⟩⟩,⟨⟨(R u106 Z504 106),(R Z4198 u79 79),(R Z7698 u108 108),(R u106 Z504 106)⟩,⟨(R u12 Z1421 12),Z5185,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2211,Z5661,Z2211,Z2211⟩,⟨(R u124 Z2973 124),Z6572,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z905,Z4334,Z7846,Z905⟩,⟨(R u29 Z1564 29),(R Z5279 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z5864,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),Z6770,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7051,(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),Z4519,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1848,Z5439,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6156,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3857,(R Z7370 u108 108),(R u8 Z262 8)⟩,⟨Z1330,Z4716,Z1330,Z1330⟩,⟨(R u103 Z2026 103),Z5554,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2805,Z6414,Z2805,Z2805⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4232 u79 79),Z7738,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1468 29),(R Z5208 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z5700,Z2247,Z2247⟩,⟨Z3016,Z6610,Z3016,Z3016⟩⟩,⟨⟨Z936,Z4372,Z936,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5314,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5978,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6830,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7091,(R u65 Z66 65)⟩,⟨(R u24 Z1154 24),Z4552,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5464,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2661,Z6212,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z302 8),Z3886,Z7517,(R u8 Z302 8)⟩,⟨Z1360,Z5076,Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z5592,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2843,Z6498,Z2843,Z2843⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4258,(R Z7769 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5229 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z5741,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,Z6656,Z3045,Z3045⟩⟩,⟨⟨(R u24 Z990 24),Z4407,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1736 u42 42),Z5347,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2511 113),Z6014,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z6851,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7180,(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4600,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1950,Z5502,Z1950,Z1950⟩,⟨Z2731,Z6270,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4156,Z7588,(R (R u8 Z375 8) u16 16)⟩,⟨Z1396,Z5114,Z1396,Z1396⟩,⟨(R u106 Z2171 106),Z5621,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2878,Z6536,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z819 80),Z4300,(R Z7801 u108 108),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),(R Z5249 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5802,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6723,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 Z1006 24),Z4448,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1797 103),Z5373,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),Z6066,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,Z6890,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6999,(R u65 Z21 65)⟩,⟨Z1042,Z4495,Z1042,Z1042⟩,⟨Z1831,Z5420,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6130,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3818,(R Z7276 u108 108),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),Z4692,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2009 103),Z5536,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2777,Z6378,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z513 12),(R Z4206 u79 79),Z7706,(R u12 Z513 12)⟩,⟨(R Z1435 u60 60),(R Z5193 u79 79),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2230,Z5670,Z2230,Z2230⟩,⟨Z2979,Z6580,Z2979,Z2979⟩⟩,⟨⟨Z921,Z4350,Z921,Z921⟩,⟨(R u29 Z1568 29),(R Z5284 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5926 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 Z3242 128),Z6774,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7059,(R u1 Z38 1)⟩,⟨Z1141,Z4532,Z1141,Z1141⟩,⟨Z1856,Z5448,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6180,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3873,(R Z7377 u108 108),Z282⟩,⟨Z1345,Z4731,Z1345,Z1345⟩,⟨Z2030,Z5572,Z2030,Z2030⟩,⟨(R u103 Z2819 103),(R Z6422 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4237 u79 79),Z7743,(R u12 Z573 12)⟩,⟨(R u29 Z1476 29),(R Z5212 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z5707,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3021 u60 60),Z6618,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z960,Z4380,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5321,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z5990,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6834,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7100 u108 108),(R u65 Z70 65)⟩,⟨Z1167,Z4568,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5471,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2667,Z6226,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z345 103),Z4128,Z7531,(R u103 Z345 103)⟩,⟨Z1368,Z5087,Z1368,Z1368⟩,⟨Z2068,Z5598,Z2068,Z2068⟩,⟨(R u24 Z2850 24),(R Z6506 u108 108),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4264,(R Z7776 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5234 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z5749,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),Z6666,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4416,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1751,Z5353,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6022,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,Z6858,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z7204,(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4607,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1957,Z5510,Z1957,Z1957⟩,⟨Z2744,Z6278,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z446 65),Z4174,Z7606,(R u65 Z446 65)⟩,⟨Z1406,Z5138,Z1406,Z1406⟩,⟨(R (R u106 Z2183 106) u108 108),Z5641,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u49 Z2895 49),(R Z6542 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4312,Z7806,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1531 93),(R Z5257 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5807,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3158,Z6737,Z3158,Z3158⟩⟩,⟨⟨Z1017,Z4455,Z1017,Z1017⟩,⟨(R u103 Z1809 103),Z5380,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),(R Z6074 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z6910 u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7017 u108 108),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z4507,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5426,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6138,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3824,Z7345,(R u65 Z221 65)⟩,⟨Z1309,Z4702,Z1309,Z1309⟩,⟨(R u103 Z2013 103),Z5541,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2782,Z6386,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z522 12),(R Z4212 u79 79),(R Z7714 u108 108),(R u12 Z522 12)⟩,⟨Z1444,(R Z5197 u79 79),Z1444,Z1444⟩,⟨Z2234,Z5676,Z2234,Z2234⟩,⟨(R u124 Z2987 124),Z6588,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z926,Z4354,Z926,Z926⟩,⟨(R u93 Z1583 93),(R Z5302 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2456 u64 64),Z5958,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z6799 u108 108),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7082,(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z4538,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1865 u108 108),Z5453,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2649 u60 60),Z6192,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z292,Z3877,Z7492,Z292⟩,⟨Z1350,(R Z5059 u79 79),Z1350,Z1350⟩,⟨(R u8 Z2046 8),Z5577,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2828,Z6430,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z580 12),(R Z4246 u79 79),(R Z7749 u108 108),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),(R Z5218 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z5713,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3031 124),(R Z6632 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z970,Z4398,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5326,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z5998,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 Z3314 128),Z6840,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R Z7138 u108 108),(R u1 Z90 1)⟩,⟨Z1193,Z4574,Z1193,Z1193⟩,⟨Z1936,Z5477,Z1936,Z1936⟩,⟨(R u124 Z2672 124),Z6244,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u8 Z357 8),Z4136,Z7541,(R u8 Z357 8)⟩,⟨Z1376,Z5093,Z1376,Z1376⟩,⟨Z2083,Z5607,Z2083,Z2083⟩,⟨(R u24 Z2859 24),Z6514,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z708 80),Z4272,Z7782,(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R Z5238 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z5777,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6678,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z998,Z4422,Z998,Z998⟩,⟨(R u106 Z1756 106),Z5361,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2519 113),Z6038,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,(R Z6865 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7243,(R u65 Z128 65)⟩,⟨(R u24 Z1216 24),Z4616,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1967,Z5517,Z1967,Z1967⟩,⟨Z2750,Z6288,Z2750,Z2750⟩⟩,⟨⟨Z459,Z4186,(R Z7616 u108 108),Z459⟩,⟨Z1410,Z5153,Z1410,Z1410⟩,⟨(R u106 Z2187 106),Z5648,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2928 113),Z6550,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4320,(R Z7818 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5264 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z5813,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3180 u64 64),Z6753,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1024,Z4464,Z1024,Z1024⟩,⟨Z1819,Z5388,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6082,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z6925 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7039,(R u65 Z29 65)⟩,⟨Z1095,Z4512,Z1095,Z1095⟩,⟨Z1840,Z5432,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3847,(R Z7355 u108 108),Z244⟩,⟨Z1322,Z4707,Z1322,Z1322⟩,⟨(R u103 Z2021 103),Z5547,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2786,Z6406,Z2786,Z2786⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4219 u79 79),Z7733,(R (R Z559 u76 76) u79 79)⟩,⟨(R u124 Z1452 124),(R Z5203 u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2238 u108 108),Z5694,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z2991 106),(R Z6602 u108 108),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z931,Z4364,Z931,Z931⟩,⟨Z1606,(R Z5308 u79 79),Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u64 64),Z5966,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3299 128),Z6810,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,Z7087,(R u65 Z62 65)⟩,⟨(R u24 Z1149 24),Z4547,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1869 u108 108),Z5459,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2653 u60 60),Z6202,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3881,Z7496,(R Z296 u72 72)⟩,⟨Z1356,(R Z5069 u79 79),Z1356,Z1356⟩,⟨(R u8 Z2050 8),Z5583,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2833 103),Z6440,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4251 u79 79),Z7756,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5223 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z5721,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R Z6640 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z985,Z4403,Z985,Z985⟩,⟨Z1724,Z5336,Z1724,Z1724⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z6846,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R Z7154 u108 108),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z4584,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1945,Z5497,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6256,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4148,(R Z7550 u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1388,Z5105,Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z5613,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2871 128),Z6524,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4295,(R Z7797 u108 108),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5245 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z5782,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6704,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u24 Z1002 24),Z4428,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1788 u39 39),Z5367,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z6872,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3794,Z7255,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4675,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1972,Z5522,Z1972,Z1972⟩,⟨Z2764,Z6360,Z2764,Z2764⟩⟩,⟨⟨(R u106 Z492 106),(R Z4191 u79 79),(R Z7690 u108 108),(R u106 Z492 106)⟩,⟨Z1414,Z5163,Z1414,Z1414⟩,⟨Z2198,Z5654,Z2198,Z2198⟩,⟨Z2946,Z6560,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4327,(R Z7828 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5272 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5856,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3195 128),Z6759,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1031,Z4470,Z1031,Z1031⟩,⟨Z1823,Z5408,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6092,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z6951,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34614 ok34614)
