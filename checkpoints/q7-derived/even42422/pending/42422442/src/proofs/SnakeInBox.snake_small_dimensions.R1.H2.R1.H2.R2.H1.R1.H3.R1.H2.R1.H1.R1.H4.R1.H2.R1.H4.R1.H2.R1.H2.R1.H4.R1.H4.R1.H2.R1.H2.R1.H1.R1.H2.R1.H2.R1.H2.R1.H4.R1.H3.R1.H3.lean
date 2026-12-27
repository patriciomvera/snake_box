import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s13097 : Store4 := (node (node (node (node (node (lf 1138823) (lf 4094074925) (lf 7986815033) (lf 864777995511398430)) (node (lf 14026940553) (lf 8560262138234951729288) (lf 3375437) (lf 8265042170506912530496)) (node (lf 12148121765) (lf 53332287332425) (lf 1008913530995081268) (lf 8560226106682844512324)) (node (lf 97318524526737) (lf 15638241445) (lf 7084261376612771282968) (lf 97318524526737))) (node (node (lf 7305658333200028598407) (lf 1564831) (lf 140753999085758) (lf 8264925065921484406828)) (node (lf 100615582834835) (lf 100949364644900102929465414) (lf 3473755) (lf 792711607997562894)) (node (lf 1044936279761125512) (lf 778315) (lf 8264825971336519286800) (lf 1044936279761125512)) (node (lf 1482805) (lf 15638241481) (lf 7084369463003828371480) (lf 1482805))) (node (node (lf 1417355) (lf 1026932878649893058) (lf 3326245) (lf 8264961095818015064110)) (node (lf 10268893321) (lf 6510223433) (lf 3449251) (lf 9076734907762302648328)) (node (lf 15906250925) (lf 15101321431) (lf 6641611572038928285712) (lf 15906250925)) (node (lf 9076653868811560468630) (lf 1957999) (lf 7896125281440327368728) (lf 9076653868811560468630))) (node (node (lf 711647915559436422) (lf 57729259986953) (lf 3359031) (lf 8265006135112823734324)) (node (lf 6509813785) (lf 1761367) (lf 734173610880778264) (lf 7969822198936891752496)) (node (lf 8781505959783715651726) (lf 1876163) (lf 7896071233846752313360) (lf 8781505959783715651726)) (node (lf 106115288703129) (lf 16309182643) (lf 7527055295275178770462) (lf 106115288703129)))) (node (node (node (lf 1204363) (lf 4228309039) (lf 1693418338862694456) (lf 900806792127774750)) (node (lf 1466515) (lf 15772262603) (lf 3490125) (lf 8265060184905422045248)) (node (lf 10847144912192639614982) (lf 6510288969) (lf 1008911880586788928) (lf 8560262136579375169606)) (node (lf 12953460909) (lf 16443547845) (lf 711652309645639704) (lf 12953460909))) (node (node (lf 10268778631) (lf 106115624272048) (lf 2105569) (lf 7379562415175108132908)) (node (lf 100615582834823) (lf 44535523156041) (lf 3473761) (lf 7969786148149640167432)) (node (lf 3154485291) (lf 1827027) (lf 7084261372214724771856) (lf 3154485291)) (node (lf 16443154611) (lf 15906726059) (lf 7527136356769936703512) (lf 16443154611))) (node (node (lf 1679533) (lf 127008023060679) (lf 3457325) (lf 864786791604420654)) (node (lf 14563877001) (lf 114912656949392) (lf 734170311808974864) (lf 1153018271159943182)) (node (lf 91277957880799342247591950) (lf 14967038111) (lf 7084360451406527102992) (lf 91277957880799342247591950)) (node (lf 4362543159) (lf 16040943791) (lf 1008889885857841176) (lf 4362543159))) (node (node (lf 783713206178758790) (lf 57730333745221) (lf 3522871) (lf 1008905279020630068)) (node (lf 4362280977) (lf 8191327264458147414166) (lf 900809545872900120) (lf 7969930285327948841008)) (node (lf 35737416622125) (lf 1892547) (lf 7896107262643771342864) (lf 35737416622125)) (node (lf 499755) (lf 16443547829) (lf 7527082316872943042590) (lf 499755)))) (node (node (node (lf 1597587) (lf 12953575599) (lf 2097396) (lf 7896125284738862252062)) (node (lf 1482905) (lf 12249124497688531386436) (lf 3539279) (lf 1008911876090396736)) (node (lf 12282290311) (lf 119311441666201) (lf 5829855753602429288464) (lf 12282290311)) (node (lf 1466419) (lf 15638257863) (lf 7379472332187444281368) (lf 1466419))) (node (node (lf 13490069641) (lf 565315) (lf 3350935) (lf 8265006130714777223212)) (node (lf 118209782210711) (lf 6510223439) (lf 3342701) (lf 7674728314962298044424)) (node (lf 15772016811) (lf 6241820749) (lf 711647911599128592) (lf 15772016811)) (node (lf 93696104730989123407855638) (lf 1941613) (lf 8265006119719660945432) (lf 93696104730989123407855638))) (node (node (lf 43432789811215) (lf 44535120453701) (lf 3457327) (lf 1008901980485697582)) (node (lf 253979) (lf 5839167571) (lf 783715955024183312) (lf 9002947934765865107470)) (node (lf 131403519221931) (lf 141302345490641) (lf 7084369458605781860368) (lf 131403519221931)) (node (lf 4362543129) (lf 1657385143260282928) (lf 7527046288075924013086) (lf 4362543129))) (node (node (lf 44531361898505) (lf 48933703852041) (lf 3375425) (lf 7896071254737473241142)) (node (lf 303139) (lf 9076798001593970114710) (lf 864780749256523806) (lf 9076770958549554233392)) (node (lf 4362477615) (lf 1925283) (lf 1008885487811280912) (lf 4362477615)) (node (lf 1007659) (lf 16577880279) (lf 8264952079822667284510) (lf 1007659)))) (node (node (node (lf 11208302727) (lf 12819292319) (lf 17249001663) (lf 963857187447930910)) (node (lf 47830836387863) (lf 15906480331) (lf 3539285) (lf 1008916274136907848)) (node (lf 15637880969) (lf 119311374549144) (lf 7379382255796850196496) (lf 15637880969)) (node (lf 16308936883) (lf 1908841) (lf 7084333434206809341976) (lf 16308936883))) (node (node (lf 1400971) (lf 1728707) (lf 3424537) (lf 1008900880974118956)) (node (lf 7896026205551489900690) (lf 5436448841) (lf 3506545) (lf 7969885227341442498568)) (node (lf 11068532865974057410602) (lf 6510338079) (lf 7084324422609508073488) (lf 11068532865974057410602)) (node (lf 9076653869361651925158) (lf 15906726061) (lf 7896107267041817853976) (lf 9076653869361651925158))) (node (node (lf 96216999387271) (lf 48933703852103) (lf 3391797) (lf 7527136372163099492404)) (node (lf 122058542669974) (lf 12544200349672429731908) (lf 900809545336029200) (lf 1153022669743390742)) (node (lf 131403384971407) (lf 140752589619408) (lf 7379562399781945344016) (lf 131403384971407)) (node (lf 12953526455) (lf 16443662547) (lf 8264916051025648255006) (lf 12953526455))) (node (node (lf 44533509398537) (lf 128107668971721) (lf 3506497) (lf 7527172407557188288576)) (node (lf 1400995) (lf 6510288983) (lf 1008895937332641822) (lf 7969885260326791331908)) (node (lf 3288702993) (lf 7315726437) (lf 6346391613663047041048) (lf 3288702993)) (node (lf 1466539) (lf 16577650871) (lf 8264961087021922041886) (lf 1466539))))) (node (node (node (node (lf 1204359) (lf 4362592311) (lf 7986683961) (lf 7896071241543333707806)) (node (lf 14027202705) (lf 8560262142083443769480) (lf 3391821) (lf 918839882334961728)) (node (lf 15369347237) (lf 6510288981) (lf 900825489529700416) (lf 8560262135479863541828)) (node (lf 12953460911) (lf 16443613413) (lf 7379409281792660979736) (lf 12953460911))) (node (node (lf 1122313) (lf 1581121) (lf 140753998954686) (lf 7084360466799689891884)) (node (lf 118207768879251) (lf 100949364644900102929465358) (lf 3375457) (lf 936826796073680910)) (node (lf 1044936280432230536) (lf 680011) (lf 6346391609265000529936) (lf 1044936280432230536)) (node (lf 11363716799950966136882) (lf 128108541542600) (lf 7379517368183718068248) (lf 11363716799950966136882))) (node (node (lf 1679499) (lf 125357748953282) (lf 3326247) (lf 7379562416274619760686)) (node (lf 12416393367) (lf 5436416017) (lf 3539321) (lf 8560262102494514708488)) (node (lf 15906218149) (lf 1843423) (lf 7084333429808762830864) (lf 15906218149)) (node (lf 1515577) (lf 7449960495) (lf 8265060162915189489688) (lf 1515577))) (node (node (lf 783705509597364358) (lf 48933703852101) (lf 3408183) (lf 8265042163909842763828)) (node (lf 4362330129) (lf 103367511432038939215151126) (lf 878288798956634136) (lf 8560118009296671146032)) (node (lf 8781505959783715618958) (lf 1876131) (lf 8265006115321614434320) (lf 8781505959783715618958)) (node (lf 12416622745) (lf 2007157) (lf 8264925058224903012382) (lf 12416622745)))) (node (node (node (lf 1335435) (lf 4228309023) (lf 13872483031964266987576) (lf 900806792530427934)) (node (lf 1728659) (lf 1053954476615417994) (lf 3539277) (lf 105558754050112)) (node (lf 12282355879) (lf 6510288921) (lf 1008913531800387648) (lf 1153049061244076102)) (node (lf 106114751766673) (lf 16443547813) (lf 7895918115857467949080) (lf 106114751766673))) (node (node (lf 110511187370119) (lf 1153027620231119024) (lf 2105537) (lf 7527136367765052981292)) (node (lf 118207768879239) (lf 53331750412365) (lf 3490145) (lf 9002803816279254106120)) (node (lf 7181033515) (lf 14899888330) (lf 7379409277394614468624) (lf 7181033515)) (node (lf 16443187381) (lf 16040943819) (lf 864774696573861912) (lf 16443187381))) (node (node (lf 112161729937546) (lf 118210990497927) (lf 3506477) (lf 7896071250339426730030)) (node (lf 14564139161) (lf 123159329734800) (lf 878285499884830736) (lf 1153022669206519822)) (node (lf 91277957943850287122169870) (lf 1826975) (lf 7379508356586416799760) (lf 91277957943850287122169870)) (node (lf 3825655833) (lf 16040911023) (lf 6641602572536254922782) (lf 3825655833))) (node (node (lf 1187857) (lf 48933166948361) (lf 3391803) (lf 7379562420672666271798)) (node (lf 6509764625) (lf 9076798002144061571222) (lf 900827138058944536) (lf 9002947953457562779696)) (node (lf 26941189365777) (lf 1892515) (lf 8265042144118633463824) (lf 26941189365777)) (node (lf 516147) (lf 134706416615604) (lf 810734799580200990) (lf 516147)))) (node (node (node (lf 873787397950750854) (lf 12953575583) (lf 2097388) (lf 8265060166213724373022)) (node (lf 12080840850) (lf 12249124504285802504266) (lf 3375445) (lf 8265105220901695832128)) (node (lf 100617059360903) (lf 123709622395033) (lf 6346364587667236257808) (lf 100617059360903)) (node (lf 3691421747) (lf 15638257831) (lf 7895981166252251250712) (lf 3691421747))) (node (node (lf 13490135177) (lf 1614019) (lf 3449251) (lf 8265042159511796252716)) (node (lf 118209782145159) (lf 53331750412305) (lf 3408241) (lf 7969876220142187741192)) (node (lf 8633859947400709554314) (lf 1826911) (lf 7895918111459421437968) (lf 8633859947400709554314)) (node (lf 135802102669491) (lf 7315497005) (lf 7527172385566955733016) (lf 135802102669491))) (node (node (lf 43433863553039) (lf 48933166964805) (lf 3506479) (lf 1008901980485746734)) (node (lf 1302559) (lf 16309215443) (lf 819744752043212816) (lf 9076734911060837531662)) (node (lf 105015240155303) (lf 123709958062288) (lf 7379517363785671557136) (lf 105015240155303)) (node (lf 106115288719541) (lf 1657385142991847472) (lf 774706002561171486) (lf 106115288719541))) (node (node (lf 5435957263) (lf 57729796874249) (lf 3408193) (lf 8265006136212335362102)) (node (lf 319523) (lf 1777753) (lf 878307491057238046) (lf 9076843016143592292400)) (node (lf 3288719377) (lf 1990851) (lf 963849490866536464) (lf 3288719377)) (node (lf 94905178124558540946620442) (lf 16577880247) (lf 7084369466302363254814) (lf 94905178124558540946620442)))) (node (node (node (lf 10134610055) (lf 1564855) (lf 17248936159) (lf 1008893184392724510)) (node (lf 47832447000599) (lf 14027432133) (lf 3359063) (lf 1008918473160114252)) (node (lf 828759099600830600) (lf 761939) (lf 7526956208386795044880) (lf 828759099600830600)) (node (lf 12282388627) (lf 860263) (lf 783709903281045528) (lf 12282388627))) (node (node (lf 1663115) (lf 1613893) (lf 3440927) (lf 8265105209906579554348)) (node (lf 7896026205551489900678) (lf 6510223437) (lf 3539313) (lf 8560181037701221892104)) (node (lf 11068532865974057410596) (lf 6376054863) (lf 7379472327789397770256) (lf 11068532865974057410596)) (node (lf 9076653869361651925142) (lf 15906676941) (lf 8265042148516679974936) (lf 9076653869361651925142))) (node (node (lf 96217938927759) (lf 57729796874311) (lf 3424565) (lf 864790089736650804)) (node (lf 122058542669966) (lf 12544308438262711230546) (lf 900827137522073616) (lf 7969930271034297679894)) (node (lf 7010555477762724118670) (lf 1892581) (lf 7527136352371890192400) (lf 7010555477762724118670)) (node (lf 106115288719513) (lf 16443662515) (lf 6641611579735509680158) (lf 106115288719513))) (node (node (lf 11879456911) (lf 119311039013001) (lf 3522881) (lf 900825483825446976)) (node (lf 1466531) (lf 53332287348761) (lf 1008913529518686238) (lf 8560181070686570725444)) (node (lf 4362477585) (lf 6778560549) (lf 6420178589958019465240) (lf 4362477585)) (node (lf 12752142506) (lf 1112522164304265398) (lf 7379562407478526738462) (lf 12752142506))))) (node (node (node (node (lf 1335431) (lf 4362592303) (lf 7047159865) (lf 8265006123018195828766)) (node (lf 936845489248256136) (lf 8560262142083443753096) (lf 3440973) (lf 918839882737614912)) (node (lf 15369412773) (lf 5973385289) (lf 900827140743299136) (lf 1153049061109858372)) (node (lf 11879702673) (lf 15906676933) (lf 7526983234382605828120) (lf 11879702673))) (node (node (lf 84122371432583) (lf 4362543153) (lf 140753462083774) (lf 8264952087519248678956)) (node (lf 100615985504407) (lf 100949364644900102929432590) (lf 3408225) (lf 7969633025762309292040)) (node (lf 1044936280432214152) (lf 1007699) (lf 6420178585559972954128) (lf 1044936280432214152)) (node (lf 11363716799950966136868) (lf 16040960235) (lf 8264961083723387158552) (lf 11363716799950966136868))) (node (node (lf 1417361) (lf 125358017388738) (lf 3391789) (lf 7527136368864564609070)) (node (lf 14563877015) (lf 6510223377) (lf 3416479) (lf 7969786151448175050766)) (node (lf 1062946280693907620) (lf 15101321375) (lf 7895990169053459496976) (lf 1062946280693907620)) (node (lf 35737953558581) (lf 7449927727) (lf 963853888912998424) (lf 35737953558581))) (node (node (lf 783713206245908618) (lf 57729796874309) (lf 3424567) (lf 8265060178308352278580)) (node (lf 6509813777) (lf 135804250415315) (lf 864780748853870616) (lf 9076626843361478115376)) (node (lf 8781505959233624260750) (lf 1925351) (lf 7527172381168909221904) (lf 8781505959233624260750)) (node (lf 12953526425) (lf 7852433461) (lf 7084360459103108497438) (lf 12953526425)))) (node (node (node (lf 1597579) (lf 4228243487) (lf 1693418338057388088) (lf 8265042151815214858270)) (node (lf 1253523) (lf 1679437) (lf 3359055) (lf 1008911876090347584)) (node (lf 11745419399) (lf 5973286937) (lf 1008918477656555596) (lf 8560262142076933308496)) (node (lf 12953460881) (lf 16040927463) (lf 8264852997332330070040) (lf 12953460881))) (node (node (lf 10268844169) (lf 140750441922744) (lf 17248821441) (lf 864785692092792876)) (node (lf 118209782161559) (lf 5436465229) (lf 3514795) (lf 1153018270757289992)) (node (lf 11745468587) (lf 6510321749) (lf 7526983229984559317008) (lf 11745468587)) (node (lf 16443154597) (lf 16040943787) (lf 864774696976515096) (lf 16443154597))) (node (node (lf 1171471) (lf 127008023044231) (lf 3522861) (lf 8265006131814288850990)) (node (lf 119309428007049) (lf 123159329702032) (lf 734173610343907344) (lf 7969930266636251168782)) (node (lf 91277957943850287122137102) (lf 1843297) (lf 7896017190651223769104) (lf 91277957943850287122137102)) (node (lf 4362543157) (lf 131407344877742) (lf 7084324430306089467934) (lf 4362543157))) (node (node (lf 1140973577) (lf 57729259970569) (lf 3473723) (lf 7527136373262611120182)) (node (lf 6510092313) (lf 9076770979996205891734) (lf 1008895936929988632) (lf 1153035865627951152)) (node (lf 3288719405) (lf 1990891) (lf 918813494458548240) (lf 3288719405)) (node (lf 516139) (lf 2023543) (lf 810734799982854174) (lf 516139)))) (node (node (node (lf 4630814725) (lf 1581247) (lf 1999084) (lf 86867056377886)) (node (lf 1237015) (lf 12249124504285802504260) (lf 3391829) (lf 8265060189303468556360)) (node (lf 15637880999) (lf 123159866687688) (lf 6420151563962208682000) (lf 15637880999)) (node (lf 12282405043) (lf 16577847527) (lf 8264916047727113371672) (lf 12282405043))) (node (node (lf 900803498022609030) (lf 1630403) (lf 3482023) (lf 8265060173910305767468)) (node (lf 6715326495144419672198) (lf 5436465169) (lf 3457393) (lf 8560172030501967134728)) (node (lf 59926672416805) (lf 6510338135) (lf 8264852992934283558928) (lf 59926672416805)) (node (lf 135802505339063) (lf 13429720636300764741676) (lf 900803493592891416) (lf 135802505339063))) (node (node (lf 43433863667727) (lf 57729259987013) (lf 3522863) (lf 8264961099116549947444)) (node (lf 2080563215) (lf 14430134419) (lf 864780748316999696) (lf 1153040261392826382)) (node (lf 131403519221927) (lf 140752589668568) (lf 7896026197850478526480) (lf 131403519221927)) (node (lf 12416639157) (lf 1657384043480219696) (lf 774706002963824670) (lf 12416639157))) (node (node (lf 44533509398543) (lf 57730333745161) (lf 3440961) (lf 8265042165009354391606)) (node (lf 1351843) (lf 53332287348821) (lf 900809546275553310) (lf 1153040264211398712)) (node (lf 35737416605713) (lf 1990819) (lf 1008885487811330064) (lf 35737416605713)) (node (lf 1564851) (lf 16577781975) (lf 7379517371482252951582) (lf 1564851)))) (node (node (node (lf 11208351879) (lf 12819226783) (lf 17248936127) (lf 8265105202209998159902)) (node (lf 47832447049751) (lf 15906513101) (lf 3424599) (lf 1008918473160163404)) (node (lf 1044936280432230564) (lf 761931) (lf 684626313834856464) (lf 1044936280432230564)) (node (lf 16308953267) (lf 860233) (lf 8264925054926368129048) (lf 16308953267))) (node (node (lf 11476787339) (lf 46734412161093) (lf 3473695) (lf 7084360467899201519662)) (node (lf 1253401) (lf 53331750395921) (lf 3408249) (lf 7969930263337716285448)) (node (lf 11879686315) (lf 6376054815) (lf 7895981161854204739600) (lf 11879686315)) (node (lf 9076626847213796245654) (lf 15906676909) (lf 918817892102406168) (lf 9076626847213796245654))) (node (node (lf 96217938911371) (lf 57730333745223) (lf 3473717) (lf 864790090139303988)) (node (lf 2080579601) (lf 12544308436063486623812) (lf 1008895936393117712) (lf 1153040261929697302)) (node (lf 8781505959783715651750) (lf 1925349) (lf 864770298527350800) (lf 8781505959783715651750)) (node (lf 12416639129) (lf 16577880275) (lf 7084333437505344225310) (lf 12416639129))) (node (node (lf 14026940559) (lf 8560262142083443769540) (lf 3547567) (lf 900825484228100160)) (node (lf 1351717) (lf 5973401673) (lf 1008913530458210348) (lf 1153030369411907652)) (node (lf 11879702701) (lf 15906709733) (lf 6641539518842936737816) (lf 11879702701)) (node (lf 4362575925) (lf 7986913369) (lf 7527136360068471586846) (lf 4362575925))))) (node (node (node (node (lf 1597575) (lf 4362592287) (lf 1693418338862825560) (lf 7527172388865490616350)) (node (lf 1237139) (lf 5302231115) (lf 3457357) (lf 7896125303430559924288)) (node (lf 1026919682631049378) (lf 5973385241) (lf 105564055650368) (lf 8560226107782356140102)) (node (lf 106114751783057) (lf 15906676901) (lf 711652309242986520) (lf 106114751783057))) (node (node (lf 9731907719) (lf 11806208975238779568176) (lf 135255903944894) (lf 8264961094718503436332)) (node (lf 118208171548823) (lf 1712209) (lf 3440993) (lf 9076437670186895654920)) (node (lf 1400875) (lf 104576584825608356753915930) (lf 6641539514444890226704) (lf 1400875)) (node (lf 12416622771) (lf 15906726091) (lf 7379562404179991855128) (lf 12416622771))) (node (node (lf 1679505) (lf 1630279) (lf 3440941) (lf 864786791201767470)) (node (lf 12416393353) (lf 123709085524113) (lf 3383707) (lf 8781442890692871716878)) (node (lf 1433647) (lf 1827031) (lf 8264925050528321617936) (lf 1433647)) (node (lf 3825655861) (lf 7449731119) (lf 1008889885857792024) (lf 3825655861))) (node (node (lf 783713206245908614) (lf 44535120437257) (lf 3506487) (lf 1008905279020580916)) (node (lf 6510092319) (lf 118211661586583) (lf 878307490654584856) (lf 1153022671488221232)) (node (lf 1450033) (lf 1990887) (lf 900799095949033488) (lf 1450033)) (node (lf 864792845495992472) (lf 16443662517) (lf 7379508364282998194206) (lf 864792845495992472)))) (node (node (node (lf 1335443) (lf 12953575607) (lf 1693417238545760312) (lf 918821191039942686)) (node (lf 1482899) (lf 12249052440094493458500) (lf 3457359) (lf 963875879145603136)) (node (lf 15503581351) (lf 123709622509721) (lf 1008918479804039244) (lf 1153040265822011472)) (node (lf 864788446912544912) (lf 16577798375) (lf 7084324427007554584600) (lf 864788446912544912))) (node (node (lf 110511187435657) (lf 140750441922736) (lf 17248821441) (lf 7896071249239915102252)) (node (lf 118208171532435) (lf 44535523155985) (lf 3539297) (lf 7305793433487435923464)) (node (lf 11745452171) (lf 6510321741) (lf 711647911196475408) (lf 11745452171)) (node (lf 1499191) (lf 1071986469458493610) (lf 7896071238244798824472) (lf 1499191))) (node (node (lf 25840603766799) (lf 1646665) (lf 3359023) (lf 8265060175009817395246)) (node (lf 972878684850667656) (lf 1728595) (lf 878288798419763216) (lf 8781587005880947834894)) (node (lf 97318524510375) (lf 12986944728738600517712) (lf 8264952072126085890064) (lf 97318524510375)) (node (lf 3825639449) (lf 1657385143260479568) (lf 7379472335485979164702) (lf 3825639449))) (node (node (lf 26939175854089) (lf 57730333810761) (lf 3350935) (lf 864791189650931766)) (node (lf 6510092305) (lf 9076798002144061472918) (lf 1008913529116033048) (lf 8560262124484747264048)) (node (lf 35737416622097) (lf 1925315) (lf 8265060158517142978576) (lf 35737416622097)) (node (lf 417835) (lf 7986667575) (lf 7896017198347805163550) (lf 417835)))) (node (node (node (lf 4765048839) (lf 12819292335) (lf 17249001711) (lf 1008893184392675358)) (node (lf 30238650343447) (lf 14027432139) (lf 3424597) (lf 1008916274136858696)) (node (lf 15637881009) (lf 123159866687640) (lf 7084234350616960499728) (lf 15637881009)) (node (lf 12148170899) (lf 16577781959) (lf 6641611576436974796824) (lf 12148170899))) (node (node (lf 1171595) (lf 1663171) (lf 3547567) (lf 1008900880974069804)) (node (lf 7895918115861830975622) (lf 53331750395977) (lf 3482023) (lf 7674737322161552801800)) (node (lf 11068532859376786292772) (lf 6510338127) (lf 6420241635954756255760) (lf 11068532859376786292772)) (node (lf 7010591510958326464662) (lf 15906726093) (lf 900803493995544600) (lf 7010591510958326464662))) (node (node (lf 96216999387275) (lf 40136939708425) (lf 3375413) (lf 7379562419573154644020)) (node (lf 86441664369572064459407374) (lf 1089988771729391762) (lf 878307490117713936) (lf 1153018271696814102)) (node (lf 131403384971431) (lf 140752589668560) (lf 8264961079325340647440) (lf 131403384971431)) (node (lf 101717107974297) (lf 16577896691) (lf 7895981169550786134046) (lf 101717107974297))) (node (node (lf 5435957257) (lf 128107668906183) (lf 3473729) (lf 8265060179407863906358)) (node (lf 1368227) (lf 5973401685) (lf 900827138461597726) (lf 7674737355146901635140)) (node (lf 4362477613) (lf 8929278100447367282850) (lf 8265105194513416765456) (lf 4362477613)) (node (lf 1564843) (lf 16577781943) (lf 7527091324072197799966) (lf 1564843)))) (node (node (node (lf 13356032135) (lf 1564847) (lf 140753999085790) (lf 7084333445201925619756)) (node (lf 87421443301523) (lf 15906480325) (lf 3490135) (lf 123151745450062)) (node (lf 1044931881714614408) (lf 778323) (lf 7895891089861657165840) (lf 1044931881714614408)) (node (lf 8929043885775664726162) (lf 15638257865) (lf 8264952076524132401176) (lf 8929043885775664726162))) (node (node (lf 1187979) (lf 97926681115941660810297348) (lf 3490079) (lf 8264952088618760306734)) (node (lf 10330573028832560988168) (lf 5436448785) (lf 3424633) (lf 8560226073697495678984)) (node (lf 15906218155) (lf 6375989279) (lf 8264916043329066860560) (lf 15906218155)) (node (lf 9076653869361651826838) (lf 1067481769849749676) (lf 918817892505059352) (lf 9076653869361651826838))) (node (node (lf 96217938911367) (lf 48933166964745) (lf 3522869) (lf 7896071253637961613364)) (node (lf 4362330137) (lf 12544308438262711230532) (lf 1008913528579162128) (lf 7231952435987167510576)) (node (lf 8781442908838841073806) (lf 1990885) (lf 864770298930003984) (lf 8781442908838841073806)) (node (lf 12953526453) (lf 16577880243) (lf 7379481342685233922078) (lf 12953526453))) (node (node (lf 11879456905) (lf 7969930299079227113608) (lf 3342661) (lf 7896107289032050409536)) (node (lf 10773348927598900822020) (lf 5973401625) (lf 864786796906020910) (lf 7969930296323065118788)) (node (lf 106114751783085) (lf 16443580645) (lf 6715326495137909162008) (lf 106114751783085)) (node (lf 4362575917) (lf 7986815065) (lf 864777995108745246) (lf 4362575917))))))
set_option maxRecDepth 524288 in
private def p13097 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bd4041831906820d5a26dc38307d613661b683be897b04e40f781a289130e0c194413d812a05dc2e74095827a1e3402280948817125c16d422982e21b9a04ac095027a02f427b84f50a5605ec077860d0c16179c0fe81cd07ca102c113847308b2068c0c982288877044c05b440b89ee13d41018229830217d209ec0950bf6025424d8583008a14ac075813d0c19069e0ec82288317121c16d831f069d02563b8818b012a169c21d8785009219e433e833105e60c3c0d3867f09260b443c382da834f1414281848f0e4619ac0c0c3430852086c2098423084a0ee43c140fd850e19ea04ac0e3030201240d380450ede136426d85650f121e042b381fd06620f9407e8553032607143be81a3012a02ac22b856908c20fbc24440fd81c606040d380450ede1e242b383e50092159419884d909b61e040fe80a90e360bcc18780c90ad20b440e682db093208c421b84bd034a03f408880b902420fb41cc840a8e371c6c3b7477d8efa07f4179830f0ad20b441f281cd05b6068c3bac4370931069e07180e70ee906060c080e701c61dd40c081a70f1b01143b74789808a02442a541a7808a069a3c3c67d01220f9432b472385e60c3c33f867d067a02741f787228f0b0d0c2148354830306040c587710b4e141428187818082023400941818316060421dc68101ca01142ac418183161e043b885a70092060432181c3008a156402780910196195c0c981b10f0a19fa0d8c20b067a02741f780d70362119421d4181825a1e1c0c080590f111e2e21484128f13043410f815a8f0f15640728681034f01240658429034d1e060c587710f0e1e042d34787808a1dbc07181dd0aa51e161a082c906a51e0e1ca86e48ceb077433a478183ba19aa3bfc33f00aa035a0c5c49b031504f609e876a8efb00a4067449b842a126a3bdc215085608bc3bcc14108251dde1f284088eeb01142b5477386820c3c1aa4359850e0a8a0d9c01d0025069e164835883171dc43b9818b0a3203942dd813d842a0d0c216813d084608b41ef8089034e06cc07d47738ee21dac2dd80e5008a14623b8c04501be03742ac818901ba03842b580df0ed615623b7c76f01c6037c28c476f8b0603a4295476d87b20faa3b5c215085a08ba3b4c187042208ba3b3c09b03611d962168215010608ba22ac45509211d7e122832a8e5b042c0ad472b841e076c116471980361c62378c08901f5131e0248106898b04cc0fd41f388a207ca193c435064d0d9e1b3875e89830d2406d44b787b603ea1d6c03b051504ce1d6813288ff0f341aec36d06ba0faa218c36706b60faa1d7c29308da0c9a144c289075d03c623f843101e104fe09f83a9875212aa256c3ad095700e4099438d871a0bb2250c21b03f512560fc81c0863b00fc00940ff863a0a52078c0f101fd12260e2872c81af034406b447d843a1caa234c47d08d1121e25684aa890712b4244446d896e121a22dc4c108b50eae26283aa88d713142414461898e1182193c4a1064d07ce23681f2875711ac0f9428b846e0eaa0bfc21102fd04ce07c8132848b08dc145410781ea041a0cfc233048903ee07d819e85af08e416b446f84361bc2120c3850481110e2378442847f1294118c4c509290426118823e81e703cc08441e78356079a3b1c34306ad1d36110874c8ec30df4194475f86da0f323aec0c900691d2e10a8716848308cc12041b5834e07ea0d9c1b3036a04f2120c29f04810ca61d283be85df087c0fd42ed874a0f320fac13103f506fe110834b084506f6110874a827b04f40fd40bb85da0ca417740678466019a05cc1bd03ea06fa001c0bb000602e2224c4b70891113623e844c8eb704a40a54759868a036a3abc1b5036607ea05bc217036d021e04380b68eab0ad402983c70d9d1d4e15a82c5057e1a6a3a8c08701251d3e01b804a8e9b0d2c06d43d787ae0faa3a5c34b01b11d2610a822e88cb130423247478e8e1d2407780e50b011d263a3858d01c616c23a3c0dd01d603a43024401806e01821ffc3ff08011d160328020892f130424b474386ee0f7419544bf840a089a219c433097d1d061c683a287b30f64195473f8696088421240a584320292378c34707f2108a18ec215068610b4211839508260e94372429586861bc2148c291063a0a52379c32d06020d3a378c42d0ddf0854212449d893a10ea372c41108260f5c1c1837687570eac145443980760a5c025417f82fe08a2201c4c10871100637786e308061bca1ffc3ff0dc2100437843ff880a0ffc372473d843e109a39dc1950371110604481fa886310c4220414f82a6053c0fd473986720cfc31b4737886a10f2246c48d098e128a24dc1e5031208a222fc4c7091910de21b845e891f131c24d4435886a123a222c4c50889127e256849e893b10cc24e473183061cc239ac12d02b91cce1c783a2896b10d425a473183ca08a2397c0f901f607ea396c2030e391cae02f80da8e5311cc22cc4c508b11c9e11b823906551c9617b82d105b51c8e16882e28e4304b40fd453b82ee05ec29d471f859e0caa2f3c5830122179a38ec1930361090e0ee80ce814b029406c40678712090a032c0650002019a23dc43708f5115621b84548e3700a405480ce88a312dc228444f898e113a38cc087002510fe256843e8e2f077c114471583da04e2389c36d06ba1054388c09107d5) (ReplayFast.packedGroup 6 0x42c275815f03f2056a05bc4eb03f202da0a6c19b016d00f60ac803c829305340f681488a1f04240fd41f3832607ca261c133045907860f084f488d30f2429b416183fe04e20aec0970dad00760b0815d003a1002161c2b505861a5a21dc43b0b4a182221dc5a50ce50596093816486db05ec0bc863086cb0db41b283fa835711a4261415b882e06aa07cc0f901ee057200dc1130876006c0af406180c2056a0d5c157037104ce0d58410807b00f409941bf882606fc1d2873e8a1b0fbc3b341758a1a143c009416b82ea05ac32643a9875207ea0b5c16f02d618c2335c3ef05a20bdc04e82e2803301040a080190025195e1a58726828b04b40be81448ca306ac20a41bf837e1cfc1a583950ac9190e02486888c83013c364462984aa1ada304c1cb0b61066610f81988b9f0fe4213419987960f240cc45bb876204e22b2c7270dc90f0e0358564825704ac1e1814a8b730e741ea41978156092c05d405f832e1c8202ec05f00b9006608e8019024916de028868c8b6b0d2c05245a583a207242d24505801a018202ec05d00250666390872f03320dda1fbc3f70a0911f623e80430b67023c00945a7840e080c2fc417582de05d4310459180ca164436445a3840a080c32045918b22194402885e28b23013c02986168acf0a74165456585961d4c376454b86960884213453787960dda282c3f306ed0e1e0828124839f0cb42e740d5843603520b1c02902c5009e02c802683530aac0e7410f82fa043a083c387020d04260d48108877710541dd83b706560b4c1bb410f843e0f2c0878734816f042c05b450382e212fa275c2170e5912de0fc8101028906ce0ae8161006e06ca083c143020d042604484b6819b00541bd8108806b00d4066811c88cb038406f850a87cf0df41df43dd889211da1d6c26901290e061c0817102da14e21c0c53702ee150a1abc365077d086608581dd024507a6232847482b703e407b815a835b06b40fb412f825e05820e7c32f0ad104ee1f383e906ed02c610c834901620362053c349014e036209bc13b03d204da09ac7010d7e095c38340c581ce138a04ac0c5012903f608880b8818b04d41ee80c5070210a407e4095826a073c06f80c50b6e02542c881ff0ede081c1ee838101fa16d402385b306620a1c1d685b906820d5c1538177076611bc2d181c9044e116e239846b05250eb609a80c507ba0e0407e82e1063214621c5c10b0381009e0138085830a02120e7c3dd026a03141c080fd085210441ee8135018a169c06e8559070203f404a81cf008e0fa41a1878508520c6420983bf074a0e9c20f82e50655073e0e783dd026a03141c0873101f9073e1ee8135018a169c06e8559008e19e432b81cf071602541c080fd0c5208041f182a700fa19ec1d982870cfa024c183833101160a4c242848b08b6125c22681a305b612f40c982d10c8619ac33f810b0682057c1d6832a87170f7409a80c50b4e03742ac838101fa020c398438181c2039c2d340fd8d02037c2dd40c587ba04d404a80c501fa039c071856b0c6605dc0238695076602443318699034b07340d2422583fe05a411240fd8d0203942ac80fd008e19e207ec629076603f20fbc38b020d058e0ee8111023503f633e80fd0d020aec197829308d6129419784ea82bf058c0fb815e844b04a409c40c58e460f7404a80c5044a02442828503008e00fc046867d0cf2004c3988025066218a432b8201054e020c33d83b3050e0a4c245844d097a190c08681230702046a1aac10b01710896048834308521cc4209841107061592062c7310a9604d43918429018903561fc8608818b0d0c1aa8567044a020c03e86c901aa031436b456780fa1b2c06a80c50db1152e09a80e30122152c1a181fd026a038c0e682070e460f7404a853b0852089c1aa86e708ea0bcc0c784330ace087c3b283ed08451dc61f1813c8edb02ac06743818702041a3b2c1cd0eed1d8e0ff8177044d1cc61a1842906ad1c8e06587848e370a7420946f5830a01f40b041b180a206c21a9c341061e0d4a117c215085608ba1eec5df07b9182e10887308c1302b40dd451986860d5227ac215085608b2275c339057613d2274c05508ab052c22a82a287bb025409a84e901ba03842758519042a10b41a1845306aa108c21c832b05ca0b5e04583dd05ad14663b2845289d7181c2b544e989d216ec07286070a3113a627584e901fd160e1ef86f088a710b43b1443f887e114a295c29306420d3a27bc32d09eb0c0c1a741e5830608ba09ac13503ca18342fd84f509ee03fa0f2c1350bf610ac10a822d03ca04d42fd858301d614ac303c2150beb10ac2f3c18d045d177e215821503ca08b22e7c30305b512f6094816d027104d604a81350ede14ac05e80ef0c1a179c0e685cf0a5605d425e456588721db225ec4bd027a0ec43c544bd87ca182a0d2c3e5027b07fc0d24135812a173c0ff84f709ea04f405e85650c1a182c19683030bce011c01f81cd07ca02343038013004a04d41d981a5834a11cc11381ed03d604e40d1845b088d06962228459097904d60ff816702d2177c02c8085054e182419b8287069e129422c846b034a04d41494569850e0a4a2b2c429027a025405e85e70342011c2a9c41109b7136c209413d812a160c076860d027a160c0e880470852160c20884130c16136c18381ab0dce)) (q (ReplayFast.packedGroup 6 0x5fe00383f681f3001c07c4175800e1e0209ac007077503fe003818081b7001c07f40c5800e1b92052c00706ed004e003801280230c74003c00704b20042042c4970909001e0088007080205d4042824e80b70d2402d40638686107a008c007080205d432b80c4800f04d40228006801b0be41a74007814a036c0ba8261026a001c006874d00c600440bf421388561bba09ac36f06c208d4109829d0269029627a842b03b60872042c0850a960d2c052421d810a0854212825b02a308542104135843a04d40428215085608cc0a88420843b036c0ba82510cae098209ac3c3043a10f412a8134843b0874003875d04a3011c128425581b60b040ba425186de0d8411ac3bf042710ac20940db810a0a52008c21300220dcc09680fa80b7016c06d415186221cac0a840fb81f607ea119c23504660da2127c24f04a902160428047010a0dbc1b08727008a106c1284085880205d432b82610e4e024420d808508210f0e32b809486d300cc13f426d80b61d32062c26d018a139a136c0ed07ad098613084e301d6133a130c0e501c2132a12ac4d701ca13ca09ac235046609b409a825504c21ac2136c23504661bdc136870686a3129423581a8849f03bc07384ce814b0294127425b868e054212cc091010a096420a417584b605d4215850a82eb195c0ba430d808e0114128417582ea140411184fb01221194277417584461c9c0ba84df069613120bac1cd06de0d840088007001a011402384fd02ea0efc0bb83b30ee2105212fc3e50e49096e00c841309be09661b78361008e096a12bc2ad0ad1094e0c6874a84a30efc209424f86d20dcc1fd80a78442029a11bc42b00310876127836906c20e8c1288253043a08dc12c421d84a20874184830d09dd087610e802d04ad097610984c084af16dc129c251046a122412b825304d2098c383425984660964129825d0e09096611a82330dfa09a43854257846a08cc12b86fb04de1bda12bc25d04b21c02128c23304ae097c244825084bf0874127808108020b3212dc045077d095e11a839d09121c220adc21b02b5094612886ff04aa1c32128c25b04a21c0a10ec233046a0874244825704be09d413586fa84730d1c195421d846608d4127836906c208741e183a30d8508761b08369049e08d411c8253043908e61b08369049e08cc35982350d5e09741d186b4843b09a41d186ba81b7087406d4237846e08e41a8832a8913093c21ec36906c20e8a136c26d0c5110061a1872686af0d6c1ab409f82b21d1c290856301be14d202ec21d06961d3406c809f00b90ede0e2822685130edc14443f3867a19aa06bc20b01ad06ce0ee872281f303e40d943d781c213ca132c6b304ca1b0a14fc0ed09c1076607381d880e701dc03986a680db1b0403686d284570f5c3744079853e08aa037c06f07ae01e435243d780de1b321e2c00900950ea613686fe84af0ea438182570e110f0e1d486b304aa1ae21d4c26104da1be21c2c32f065a1a121b6c32f065a15b2199c2f90606186209dc13b08290b0e07a80f7024108b607a822c85730c2433f41b7832a086c0db422d81ee046a115c385033d06e610d83f30371078e0ca84a080eb0be4181868e80df01bc03a86bc83b303842724189861606220ccc309060619f20acc34d0e8e056407080ed0a51062618185ac82b31444073851682a30dcc1b483fa81af0cf404e80d682030ae42dc408586e60d841f54061805a021202fc4110912104a00ec0a9022602e200cc1bf00d605440b38189078a0db410f8061025a07ec0ac805f020212dc3a384c5003a078c0cc837d003105660a88189078a087c1b681bf0d2a05640ec842308420ccc1a383c102f619cc34685a50d26082c04e80d7087a10d42e7864283b30f1410f836d025a160c0fd4159843605440b3822b06da0f1409681fb033a13ac33d810b00d606fc03081d90e7e07740ac80b9020602a4282846883b3086c0a8816704560db41e2812d0cf60f24275806b037e01843a3815902060fdc0bd850a82b3058c2004151837e06243a38091037e05440c4822d0e8e01ac2088413070607640ac86c9058600cc356807107860a74376415980ca087c0308159084108b60c48151037e0b0c3a3803303ba08b4085821902360e8404884c7078508b6035859082b305640fd8609096106263a48151837e05443a180910e8d05462088413070606fc0c481d90dae087c397842102a207ec1ed84c508d10766208841307060f5a0c4c4110826085411681830312076408483a88e870854261473f837e1d1a0efc0e30be103ee0ec81df01f50b0e03582cd05861bb2262c4fb01c6142a0cdc009033613120dfc2210e5e06fa39ac7270e851cb607d81fa87bf0f7c07d472381420532390c1fd03451b660fe81ff0c491b5e03586d6828305040c746d78ef2063a365c00901251ade0c181890751083e10781d9045912c61ed846880c3002c0028060878b05ec0b9864c87370f141cd83d288130fbc17b84088887110c2584697873a1b8a1f0c3e105aa03ea0fcc69703f2198234bc1cd038e19ca0dcc19d03711a560bd86048cf705f408582170e6918261b9801101f5069e10781a6823b03d407b811c8b9f0a1c15782a28377066c0dd41e5885607922dbc24f059916962db860483cb08440f245378436173a115c1d9045507e60e4865482b7) (q (ReplayFast.packedGroup 6 0xd1c29b4389849600820cfc27f05060e840cf42eb83f609d41ef82ea86ff013c029858684eb0f840fd426984ea09a4358437d80aa15721bac37d06ea17fa1bec05100a617721bdc39101750dd6027864685df0ce419b852e825b04b4177437188620f321b6c0ab01460c121b5c3b906ba10521adc3030a610b561ad838f033e0a020e0c1950381002600482d50ebd0c6e055831a85670acc15e868286c70c0c300435f865a0cbc30741978622065a1acc2b10a5d05160de81450ef605620a2c1450c160d7c02481bd06c6039c19c855f0ab60aec27b84a5012208c404680410a92003c1f2834706b10d8e1af8145025a01240de85290a5a14c4048808d0082149c00781cd07ca0d1c10f835903f612640c884370e410d7e0a2860b01ca03bc02481bd0c0217f4048808d0082179400783e5068e0d6411884a5031617fa1acc0ab06060cb40e782df059e08f417480948637028c00743138a4a038428a429f8a36038429641458ef6051208ec311001e04743b64145837a0564048814483170cdc15584f6828b06f4024829f06da051407385310a5a149429381fd060607341f282bb0a0611cc23c8231031505160de815900920a7c1b6855b0abe1524294833906060f940468041001e02ac1a382bb09ee1294118814505b608f4167855905d30c4412582e8861b0aac2ae429f81de06f407280490bfa18042ee85ff057a0cdc14f848d09ed0c16020800e85b30424378841506be13620fbc29b03ee104c208820f021208bc10a86b683ef10ac14d410783ee041c20a429b853606f416c8037061a038c07483050b150c3601b829b037a0b6430180dd0b5e0c1604884290302136c12c429b837a0b6401b829b01c603a42c5817b012217bc0e684290f0a1de406586e685370b640de80370c0603742d780910cbe10a412c80830f0a05fc3bc8413086219c418980cb05360e0c1d181c70d2e025216ec30507ca103a112c3b304490b6601b82d90d26038c0de861c85b300dc07280ef037a180a149c3b305250b5e1d9813885870f1c3ad429f866e014c14ec3c706b10a6e0b9817b0c950a561d98100851f08f4147425b8392140a114c3130591060e1ce840c806f06f401b8533030615840738577045210a43bc42298a66060c2b080e70aee00dc0bf818e83071dec29e842b045202442a6857307ca080401b872b082615541d88193038e068c22e8183089212f42a242298a66147c06f80e10ac215dc1a1829504b6114c13e82d7065500de01b829f0a9a0a742b0829b039a10a43c2817f019608a42a2429f812200de14d829d0ac2147c06f80370a650a763b5829b8aee08bc2b080e7037a14ca14bc12d0cf613ac1e0804d06b10a2e05a832b074e104a130c1b30052003a128c7290775090614d8078846702ac116c043001d01ce20b8072843b0dfc1be841480cf019c120841481ab06440ee80d483b70284054801083b3076c27a4005869600120ebc23f069d06f60de80070e990216147808505b1060639884290e3505fe10f80fe82eb06540eb80d4806f088401b415d843603fa0a2c2dd06360b7a09dc5f30aa203943394015811a0042005c015001504d6022804706ae104a002c00502b904ce002822c800f0014003411d800a0942081c00504c101ce002807281ff001408e4011800a004202ec00500b903de002813a81eb001439a40f1800a08ca06dc005043903360028180818b00140bf40b5800a1592052c0050269020e00280fe80ff00140ba4069800a036a01ac0050189004e00280a4801f0014009400b819a0dec0784005816a003c0c68035001e061403f800f01ee0dc41b5800500160f340348083071101fe081800f06e20d8c0228091008e04cc03f83bf01ea0b0a081c10301be03b401a80f709f1040e0818035885200d2081c4ed01ee076414f40b98206051200fc01f017109f601d8297051500de3978036846b0a6411a425583961432116c34702bb0854215829d042504762148254816b003c1b88363008a011c1df80b501eb10541b183750ca20faa05ac36b06c6047413e822c806b003c1b883630619003e3978215001e03dc1d2400f806a03dc26684d50e5e0014007842904b2087c10d8413075e13440a084d3016a13240b8815c806b1cbc07a803500d608841d243bb838a064c390413386e20d8c1ba83e707d6105201ac4290e5e087c01a80f50dad00d60358411001e0ebc04981330e621e1401a822c875f0d8c1ba8710874b0e9427884cd01de13e21d2c3a501ce039426a43a58a12038c26e439580aa0f1c15686ce871313fc27885070a1201541e382b10d9d0dde1e3845486d307541b4427d80620e8a08cc27f023209f207bc2210e5d03d610a872e806b0dac1b180f7000a03d413d83a300690dce23d816103da089a1b7c0d1067e0a1c1d74359855a0d621b4c10b0e750d8615882bb0b790d2629782ab0a59027604e81c707de082c38e4345851e0c8c16c428982620a2218ec169097d084610881830e2d0a76039842284c30fd41f880a484b70d0c216821508450966214841084ab0d0c2118073084909460158012806f0d143ac80d9000f00dc0034073872a104c1d280c480db01cc036424f80fa1d3a03cc079033e0e2420a4235874e00ec1224007800e1c6202ec00700b904ee003813a8467001c2d9421d800e11a20c0c00708f9) (ReplayFast.packedGroup 6 0xecc346826d0c0a0cfc15682870122076c00a86910cc2009402c811300420cc412382570902121422f84970542097c1e083a50d250636318864d025205b40d68673041207b430280a70e9a1a4c026818d0d1907b6318816182c219320d6c6310c9a16d43028161829a1a32030c04500c1043602a829c80c30204119825d00c206f404885d9002a041c312863906620164012833f040e0ab414381610c4e07b422b845d08c211b404e81ad0c7618cc055810d071105860e681fd00b200940ed81130042091c0b0822702cb059c0b1416188e211cc22f82310542097c1e083a50c75018612e821f04da0ecc048801504d60ecc1568287040e05940fc80610cd20cc422d876280c301641d9817704f611cc23b8445096a05841e88061024e0f0437a4165867e081c02c8025076605dc156828703b6044c010824704f2059412b833104f619a20b2c4810916117c226816484f707343b1427988e211cc22f844502cb0a840b2816084bb06f412e85d90c421ce404880550c4a0a740fe849108f608da12ec3b304ba0534048826b8be2069430d425d812218fc32981a582ee069211bc1cd0a0508ce04080910c6e199c34f821382ee0ecc0d241ed8c72189c0e0c3e50775051e0488552816f077405b414386fe166c028857a8103050c0348080828702040a3804501061e14398842904b2079c164827b04f21de40a18412828f06f40a3418d86760a1c156837682b7063425e41478102051c0ad81c102fe16620e0c17f0a2a038c2bd415b82b602020d6c331050e0aa414741a787260e8a0a3c1470b521614071815b0a35051e0ad81a7009600ec0a385810af207fc09483b3068609643c2813906560f8c2c482f3088e0b3c198840a828f012c01d874f028e063c0d381c101c6144c1a1871f02520ecc0d641c18a2e10a432041ad81c6058422382590f0a125c1f1851d05e60cc416d41a782e205b42c7418d87ba0a8a0adc15b06861e143988429058e1044209831907d20d5c194806305ca0a2a0adc4290aa5022610b80930ea202241c54081810206343038080829b0ab419f840c827b0f7c2134081827a0114040813d8a4203e60de87468103069c2ca85c30766171c15685950b6209b42c68207030a087c0bb808108761d8c2398477088a12d40b083d1024e0f0422080f8810306142ca8177021604f40a684110dda06b4040811a827b05dc0e181d50b3e04f41f285c8829b06140ad8059000e053400841a78b8616c42ce859503fe0ecc25e844509660c742e3408f811e00420c6c2370a4105f60c284ea8173095c2d5405b8e021c3413586be800b0ef405c40038162000c0de818c8007016c058803d069a10ac002817d06160c5c00181f70dba026c04c85f680b706f402d4165878205920c6c0ed07cd016e05880ed01c20a7c02d85fc830f11c4227875a82fb08542f3410584660e02058c0ed01d606f4058817d007a038430182fb066a173419783fb076604141a7417d842a054401e817d05f603841a6842b026a0d2416583170e1d05f610a85f5006d054621584c2826b085421584130ed213d409a82ed027e05440fd87570b0502c63bd80e1008a06f429440af82fa0a5a02dc18d034d00f6057803d030e16a402d80ef0a35016e057803d030e16a405880e700b616120c3c0ed007a02bc05880e101d617f402d855a82af0b0433c403d815e00f40588187045d02be0de813302b204cc057836102ae160419780450af207fc1d98177080206a4245846b08f6113425284b302c20f540f68227066e10141a7418987820e920abc0e7067202bc099815907c201140c4858f07660cbc1a7812f894a11ac0d485aa81e3087c0af812f021a03c2059c21f068e0fe41d281e30792055c00481c101660042057c0af02660562082c4a508d604120dac10b024102be076813301c202bc185832f07ee06d2057c0af094906d61d7834e820b06a42ff40af88d601142e680af0bfd015e02b8059001d03ee02c810d02bd03de10f83c107920f2c1e780f707320efc0828387023e055c0da40d98216125427540af876606a201ec145053e08541a380d9015e097421584f50426108c01e83f101f502c609980b0882f0ecc15d83d7089612f214fc29f01ca03ac2c2431386260394075857a881b05b4094820d050e0f1c27443d7865e121c241852a8787063438b431d855a0c721b4c2b307850b5e0bc82d6846705ec1eb40a3814608ca0cdc21706d102c60cd80b0880303b4073858687ef0f8407083f687f70f8407081bd07ef0aec2fe40b181620fd615882bb0d050f862d482ab0b550ebe19b83390bfd0d46197832d0b7d0c761e383b307c10a8e0ff831c816302c40cdc0e701da06f40ac80450af615e40b4812903fe16140cd857f039212fc239844507660582058c2a301620564022819b84360d1c29b819b095a078c04942a3854603841fa82a301c20ebc19781bd0bfe011418583370b9a0d3c1d9835087eb06f42fe43e182da0f42151c3af0b3216ac19b85a9050e168410483c70546160402280550b1e04a40b68454854716ac19b85a9050e0cbc3a6804d054610d425483e087cf03842fe43e183120d3a1d7c3af028a1d3a1ebc17302f2187a1e1c30d0ab50ebe3a68158874f09d411c43a3843a0e8a038c6c500e21aa20a1c14302490e3e1dc875e849309241c780ba874b)))) (q (q (ReplayFast.packedGroup 6 0xdc2f4860f0022005405583e5011a07fc02b8177004e02dc2fb402784a202ca008c0e7006e06f401680110666009c30c82130bdd009e01681bd06be00dc15d8335069e12940138335069e12bc23d84a5088a07fc0bb83b30e2a09ea013c23108d617b439283e3082a0ec40d485ea802317a4307861106660d7c09781cd066a0234008825f093208c423d84a505460d3c2f082a7004d02ce10183b681430874062402d808e06f401680550b9a039429c405581ce049a016c047014202cc072855d006e152410080d1037a0d34083808d045a03c4082818f00ca150c0b1820d0252015409d802d0d4207ca078c08d045a03942af832d05620ce4078809507ca13dc25282310e4a073c14d82cf01460d1c17440f181ca157c1588339069a0c0437984a7086603ea059c1bd014202cc2ee8047031e02341168037020e14a40bc80650bfe0dd41e381630d921b1c20e8367095a1cb2059c08d045a02840de8601065a010c01b80470bca0d3405980f101ee0f9425284a7046210cc16f872504760a6c07d8095023a0c44125811881f70f941ce82dd080e070c0e383ed003a04ea059c601065a0d3421c8567082a0f8c07880f7094a08c416d8725059e08e414d40a1808e03bc0de80e70a620cb401b852703fe02cc17780f1069e07341f284a5095e116423d81a303d609ea017c02f030a05f408581dd043204c40dc80a080e70cdc03940f7875e03dc1a740ed838e0fbc08440eb83ae0b6a070c34f01a708fc12f40cd825205a40fe81c500c20a8c1dd847307c611142dd841481630fe4058408f87ca023a058c1dd06a9026e2528369069d023e0e38408806f023c196832f0122026c01b8047016203ac070853081631624072851c8137000c2df4037812206840588036811f03b4048808f013502c61a580cc811f0244023803d0006068401b80ed01a604d42c085790b1602c42c2817705760cd41a783b3095212d40c283d1011e0f0407d4135812206841368036825f17f4077852c824f03bc29140f186b603bc1b140ed83420244108803681a7039c070833901a603b409380910b1e16a42d683b3057604bc27b40b1807a0be409a40718b120bd42c5406f80de01c411540a1873e0e840094037806e02240de80ed0142039c0588159008e0e142d485ad066a0aec27b84a3094a123c11883f30e4a16841f181e3027e1052050c0b101e2085417c83c3069a028428840f185f20cd40ac8581008e0d7c2c282bb069e12940228445044a15e2058c0b101db08540a840b181da03840ac8047016217f201bc13901e202240de813701ca00dc022813701c2039401b81e10b26011c2e0814d0b8904de0a18611012204da0a1c04703ed04e609980f0826f02c42c541358006162a093c047017d03c60de80f1026a03b407381270122162a09ac1270c06038404885ae824f011c048803c8247000c2d7411f8576055a07bc2b10bfd03c60de80bf81220562059c2c506b1022604481bd0bb6039c31e80e50c0e1502044c0910112165c0de80e10bb502260de808904a60c4a050c13308560c5c03281430da902260de809b008e022400180e70af5026e0de8158811316640588644810f05b4161407d85f20ae2039c2ab069d0166106877e809b02740d58408806302840dd402d80aa0b0a00dc01b0047008c134805a8047098c13782710d69006e13286bc80170e940ba843108fd001e0228607000d00260168242800f001c05e8030800f06f400586310b62011c34483b30c0a001c3398097009a10ec004808f0d22016418383310d1a0ab412b848508d6100c25980bf0046061407b80f08013001c00585b1008e013410f86730c0a18c408f82d903ea07ec093801b0d260d1c00480928037082c068833d003501360058631008e1a240b08604803708040c98072800f002c0238605010e001c1fc80b30111001e0058605010e006c00585b1008e1a4c17f86050132021c344868d055a001c3a8804c800f001c03e83170db5021e02381ed0d1101ce1f7809b05fe095423184670756127c19282e2803706540cd81d5030a042c03981b70036021a08fc1350cc1042617e818281af01541e380d7087e1d6a06cc25b03d20272062c07305120312026c10b030a0364039815e8017011c0de804d0016037c309404d844600c6023804c8017002c0a5811e8017088c146804d029605dc1d981ff017a00c421d81bd0b4e17e4113847108e611dc230844508d612d4080815b026e04e42f1812703de087c0fd82550212187420a8617046a0ab412b83a705220cc40d0800a8063052c018811f837a1762018c14b04460a3402681d102ee0ecc0ff8031096612ec222837280630ecc08081bd0c2e1834156831d07aa178c1cc810b030a00c408f812303aa041a0adc1ff02b5036610b80d88297088c14680df0099044e1f9849d01ad018622c84730545013603086890102044c30980450c6a05dc0ff826d0e9a16d4327804d0d36168c33b8129078e052c228847704b5044e02280610102044c31a818d0cee1a2410381c90ec611cc22c8186831b076c00a8059016d061e048869d03821992089c0610c9e1a2431a817703fe081c04080910cca1a6c11b8055078e061a05bc185016d01860408061008a063408986310ce60ecc04886910cc207e419883e50402064c0d1845d08da095c34641138c62) (q (ReplayFast.packedGroup 6 0x14c15780a7059601943aa801986e21b42004c003011a0c141b580490a9e158c2ba83e5000615c42b78547000a07dc05380090a6a0194165824d079a0e52004c003039a07f400281f706da05c4026802708ea155c21983f9001202ea009c0030031002600182f30622103c1ce856a800b024400880090c16000c0028661037a005a002c0090c16002402e800500260074001802501c6176400185f90b4e00bc13d4025800607e433981930049007600181070062038c30d80030bb20024001801d034a0ecc3094031800618143468691000618c4100800905a200c4344801d83ba06cc021822d04c2007405081b480630ad41d9833104ae0dbc24581f1089a0b5a009c0050026000c004812d03f2064401280e30bf205ec02a802f88ea10cc0184025800619cc30281b10d19004e00480490026000c096819101c6186c30981cd07ca0cc412f87750e41004e0018605067a000c34686890d220cc412f80470925001600185350ac600140838013000614fc0e68207001209ec23a84330aea000c1f282f7081e0e641ce81dd036a00cc2b54005800614d400280138aae00942ba4005801204b40ce836b021e001400940098012005604880108013002400a8091005d00560de8009002a000c0488668803f000c2ba40158012007c04880030a9e195400a85f0803f00240ec801f00060244330401f8122005e00181df0a9d00260de80090342005c00880030bc6038c2a34017802e0684008c4290021005e0018009003e013423a8433002e17e4018c08f0c35005e0018009003e14d40268477096a11c422f844f02de08140d7861706760f1c02982b5010e0a741e8814907a604ac152839b06f20ed400b844301e5007e00181fd01c6007c06c8556803f038c00185750436073402683e505ee11cc23a845908661c843b2819107da07ec018813f0e2612aa004c5df0012000c0d0804903021a44083818f0c0a010c046800f004a058c3394015809e044a008c41108260e0c1a1873108620d741f580b507b209f40314009801200443bd8014802300443c282290e61004600180650676181434485630c9a1a4416580d100a20abc14382d1066200f414e40098012004400ac42b028d004600480110852051a008c0030d190026004877b0d15002600480650ef6000c346864706ea10a40b987790d9100263bd80030ac614a404180250aa1000e0de8003001200fc05f4009837a002401f80030022152407285e48023039c07785268013000c01f81bd02b200240a2829b0092005407380ef05f204bc29882bb002100560de803f02b2007c0398009028a012414d801500220acc1864057800a0faa018c1dd00620c1405480fc808f117c057403f83ca10ac10a8411082604fc107850e807b1a8c193403785960a12006c10d0e6e0162001c0470c0e00dc030800301ce16a4022858f07660cbc05c8061000600dc07385a900ae0aec197833908d61294006403780c2000c01f803d037a16142c5858900e20cd416882bb069e12940228231006e0b6c1f2857c80c301140044057807a048a02ac1fd0165008e1798022809b07f411b403f86a20202017c0890c7d000e05e8002805b0e5c16a40218516107a008c32d066a0382004c5df00120044016862b037a17343168339057613dc2528231002200b4004862b065e00dc31181bd0b9a039429c825f010a18bc0558094803f0c0c0394009801200440de8073060600b40088009037a00dc025803b003e00e40398015065e08e41678021067203942a483e5057603aa010c5e50a52080415e83b302f2105c1eb85dd0972087c1e88189074d007e0398015065e0a6c0308075003e03942a4825f0462026a00fc32f0bca14a412f82bd03ad00562fe80e50ab5002600a8009002200b40de80ab0332025402a808506720cbc15b834f094a11ac1d981a90d1500560048011005a06f42fe8339015600fc00a8095063600dc32c868507ca06641c2811f073a0d1c1a784a5094e08c421981cf080e0b7416783ed0386071c178801f0cd900260048020804b0f940e3804c801300dc0de802d002200240de8011006e01d4046802500f61a3c32e83b3057608041eb841708ce192404e8057005e19ba03dc037037a0044016807500c201ec1fa832f069e1294235823107ca0b6c191829280f70cbc1d982bb09ee129423582570cb5009619780610bca180c30082bb01a613da010c1bd012a06f40088061006e00b4004832f00fa0adc1a784a7086612a425a8011006e041c00a80850d1e19741d980ed020205943374009869a17f432c8687020e0e14342801504be00942498461013a19b40ed816303ba0444004807b0242008413b831480e7157c072860080c30cd419c860280ab180404285fa8023039c00881bd00aa00440de80610bae00b40de85d101561754042809480c300440de802d0ba20cbc0de80370b96175412f8231094a062c2e9401181ce06f400880ef006e149c03082130a610046073802d002206f403080ab065e02540428309016e01cc30a40b7895212d40bb829481570054012803f0636023403c8311023a092c13f8281049e04541c44085865e0adc11e8301015612941a78321063e0212055c46b04620d12030c0e7005a06f4097802d037a00dc2f480110c1e07341f280ab0bc20184066872101aa17da055c02d037a) (ReplayFast.packedGroup 5 0x6a00fc06905350076009800c802301ac008401b800e00460de800d00260244215809e801f0044006c01f012206f404f800d003e074c27a400d801e007c00d80910019006e00e81bd0035007606f801c803f007c0de8001013d007e00f813303ed007e00f81bd00360b8400282f7062e003404c842b0ea21b72010c429082609641c180ff04360d0c1df835700be008420f82e506c9008e111800a802310ac009400f801e0794011400f8ef600440de801b004a082c11781670266003c06b81f68007000c04040258006155a011c0030a8d007600185628037000c29a4019800616c200bc0030cc10046001853e801f000c2b8400d80061482005c0910001002619f800c800f000c00340018022003c000800503ee0324060821d0066008a000c009011a003c10e8001000a07dc3a0800b082a0e8c39980a7068e0e441c983570e7a028c3a2822c8017003c0048431074500260468001000a07dc018800503ee0c44046800f043a00040538347002e105400c80c30492002c08b8115003a1d3c3b0802b0036057c20c82cb001201bc1fe806c803b105414c80a4803710543a7876102be007416580090d5601dc3754019800a07dc188808d019e0474051803b04720b2c173819e802f0d1c1ae83eb02060f640cb803b045a0912007c003001e031c065802f00ce000400b86810cc61a6400c802507ca009c33a4017859a006a007c00503ee029c0018017018203240178067011a000400281f70052003c01d8039047200dc01a802d03f100de10f80b104e900d6082818f0dc61b7c1d686e0802f00bc0468001000a07dc08383470242005c0c7814f02a6042c0aa813c80631044218835d006a065c1168146805f00140fb8311011a0d1c01780c70062092c1168079006d00c61418241050100be00281f70622023408e803b00860cac03c8033019e0b9c140402387461ccc1bd401b8036008c017805b04ce1c0a017c2730751002e05683a501620e340058414805b0fe40588105031e0ffa00ec01d000605aa015c3c5009600e4175402580061b6200ec0030ac614fc0b485468033000c29d8680802f046c0d381248003126c00040098006151c2b78535072a15c2000c00503ee002403f804906a60d04187807906d6000400281f7059209140cb824b005600b4140821d01e900260048049000a07dc1a38017082a0ef41dc81030e7a036c1698041071d005e09683db00ad0026001801d001200140fb80a7002e038c2f1401780060124165800503ee029c032801d00120dac00b80e30c26185c30d82bf00a61d541f28018803b000c004836b009200140fb864d0cc21a2434883e50d1a))) (q (ReplayFast.packedGroup 3 0x160bd81710a490006002800b000100160028000803703fc000401982ba000200bc17f000100560c0800080270964000400f88520002006c3430003005400e800d0026068400780010031004e0068013003610ac00b400d837a088c035800c801f01ac00780bd01f10076215806b00d20072008c2210049002e217800a801b0034008809e800f008400340118022000200ac00700190016002877303ed00260068009003e03fc0bf815d0442150c2a8852906fa044a004c00d085211bc2a88015037e03fc28b8529043e025c2a180270ab600242ae402783020032010c045085214640c08020800301ac000402581fe) (q (ReplayFast.packedGroup 2 0x1b2c003808b06d60914005400580020014001c0150005001e00383c4800b0374002401b81d20012004c173000b00fc0038009000a001c0114005802a000c06f8007037a005400181d10446006c009800f0436087c002801d800e104c0a081e70dcd0026004855e801b0004049400b801a0caa000c0070001) (ReplayFast.packedGroup 1 0x280010005001601f8007001e00440098019002e006c00280bd0be617740e580090039001e00a80bd001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13097 : (runProg 5 (evenMask 217) (s13097,get4 s13097 0) p13097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h78 h80 h84 h103 h106 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s13097 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1505 29),(R u60 Z3061 60),(R Z5261 u106 106)⟩,⟨(R u70 Z392 70),Z1868,Z3671,Z5712⟩,⟨(R u84 Z920 84),Z2253,Z4452,Z7742⟩,⟨Z1230,(R u113 Z2552 113),Z4926,Z1230⟩⟩,⟨⟨Z139,(R u127 (R u93 Z1595 93) 127),(R u127 (R Z3259 u125 125) 127),Z5426⟩,⟨Z541,Z1998,Z3738,Z6123⟩,⟨(R u84 Z1039 84),(R u45 Z2303 45),Z4746,(R u84 Z1039 84)⟩,⟨Z1307,(R u84 Z2670 84),Z4991,Z1307⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z1761 u66 66),Z3496,Z5527⟩,⟨(R u74 Z593 74),(R u56 Z2047 56),Z3861,Z6861⟩,⟨(R u70 Z1137 70),(R u109 Z2409 109),Z4813,(R u70 Z1137 70)⟩,⟨Z1412,Z2787,Z5023,Z1412⟩⟩,⟨⟨(R Z348 u103 103),Z1828,Z3572,Z5603⟩,⟨(R u16 Z784 16),Z2189,Z4054,Z7636⟩,⟨Z1198,(R u113 Z2509 113),Z4853,Z1198⟩,⟨Z1451,(R u113 Z2939 113),Z5226,Z1451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1564 29),(R (R u60 Z3075 60) u64 64),(R Z5269 u103 103)⟩,⟨(R u74 (R u65 Z440 65) 74),(R u109 Z1905 109),Z3677,Z5720⟩,⟨(R Z960 u20 20),(R u60 Z2259 60),Z4534,Z7776⟩,⟨(R u84 Z1238 84),(R u113 Z2556 113),(R Z4930 u106 106),(R u84 Z1238 84)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1653 u80 80) u94 94),(R u127 (R u126 Z3293 126) 127),Z5454⟩,⟨Z546,Z2031,Z3761,Z6822⟩,⟨(R u29 Z1044 29),(R u109 Z2318 109),Z4773,(R u29 Z1044 29)⟩,⟨(R u74 Z1343 74),(R u113 Z2714 113),Z5003,(R u74 Z1343 74)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z1799,Z3531,(R Z5535 u106 106)⟩,⟨(R u74 Z606 74),(R (R Z2079 u103 103) u120 120),Z3974,(R Z7117 u64 64)⟩,⟨Z1171,(R u109 Z2421 109),Z4827,Z1171⟩,⟨(R u60 Z1420 60),(R u127 Z2828 127),(R Z5037 u106 106),(R u60 Z1420 60)⟩⟩,⟨⟨(R Z352 u103 103),Z1832,Z3579,(R Z5633 u106 106)⟩,⟨(R u16 Z794 16),Z2237,Z4082,Z7660⟩,⟨Z1203,(R u113 Z2513 113),Z4862,Z1203⟩,⟨(R u29 Z1470 29),(R u126 Z2990 126),Z5238,(R u29 Z1470 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1581 93),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z5279⟩,⟨(R u78 (R u74 Z497 74) 78),(R Z1947 u6 6),Z3688,(R Z5733 u106 106)⟩,⟨(R u84 Z970 84),Z2277,Z4734,(R u84 Z970 84)⟩,⟨Z1254,(R u113 Z2604 113),Z4956,Z1254⟩⟩,⟨⟨(R u84 Z186 84),(R u49 (R u1 Z1669 1) 49),Z3328,Z5459⟩,⟨Z557,(R u56 Z2038 56),Z3817,Z6840⟩,⟨(R u93 Z1083 93),(R u45 Z2334 45),(R Z4777 u106 106),(R u93 Z1083 93)⟩,⟨Z1383,Z2734,Z5007,Z1383⟩⟩,⟨⟨Z309,Z1819,Z3540,(R Z5561 u103 103)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u45 Z2084 45),Z3994,Z7149⟩,⟨Z1178,Z2469,Z4838,Z1178⟩,⟨(R u60 Z1432 60),(R (R u56 Z2864 56) u64 64),Z5213,(R u60 Z1432 60)⟩⟩,⟨⟨Z360,Z1836,Z3614,Z5657⟩,⟨(R u49 (R u1 Z840 1) 49),Z2241,Z4210,Z7671⟩,⟨(R u56 Z1210 56),(R u113 Z2517 113),(R Z4878 u103 103),(R u56 Z1210 56)⟩,⟨(R u29 Z1481 29),(R u127 Z3037 127),Z5242,(R u29 Z1481 29)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u93 Z1591 93),(R u127 Z3244 127),(R Z5292 u106 106)⟩,⟨Z519,(R u70 Z1960 70),Z3715,(R Z5769 u106 106)⟩,⟨(R u84 Z1035 84),(R (R Z2292 u106 106) u124 124),Z4741,(R u84 Z1035 84)⟩,⟨(R u93 Z1287 93),Z2628,Z4968,(R u93 Z1287 93)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u113 (R u65 Z1705 65) 113),Z3434,(R Z5489 u106 106)⟩,⟨Z561,(R u56 Z2042 56),Z3831,Z6849⟩,⟨(R Z1119 u6 6),(R u45 Z2386 45),Z4802,(R Z1119 u6 6)⟩,⟨Z1408,(R u126 Z2769 126),Z5015,Z1408⟩⟩,⟨⟨Z332,Z1823,Z3564,Z5599⟩,⟨(R (R Z773 u77 77) u80 80),(R Z2158 u10 10),Z4010,(R Z7352 u64 64)⟩,⟨Z1190,(R (R Z2487 u80 80) u110 110),Z4849,Z1190⟩,⟨(R u84 Z1444 84),(R u113 Z2927 113),Z5217,(R u84 Z1444 84)⟩⟩,⟨⟨Z372,Z1861,Z3618,Z5708⟩,⟨(R u113 (R u65 Z875 65) 113),(R u60 Z2248 60),Z4234,Z7734⟩,⟨(R u56 Z1217 56),(R u49 Z2523 49),Z4922,(R u56 Z1217 56)⟩,⟨(R u93 Z1493 93),(R u127 Z3044 127),Z5253,(R u93 Z1493 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1554 29),(R u60 Z3062 60),Z5262⟩,⟨(R u70 Z395 70),Z1869,Z3672,(R Z5717 u103 103)⟩,⟨(R u84 Z922 84),(R u60 Z2254 60),Z4514,Z7748⟩,⟨(R u84 Z1232 84),(R u113 Z2553 113),Z4927,(R u84 Z1232 84)⟩⟩,⟨⟨Z141,Z1606,(R u127 (R Z3260 u125 125) 127),Z5432⟩,⟨Z542,Z2001,Z3758,Z6139⟩,⟨(R u84 Z1040 84),(R u45 Z2306 45),Z4769,(R u84 Z1040 84)⟩,⟨(R Z1330 u10 10),(R (R Z2675 u120 120) u124 124),Z4992,(R Z1330 u10 10)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z1762 u66 66) u106 106),Z3506,Z5532⟩,⟨(R u74 Z594 74),(R u56 Z2049 56),Z3864,Z6863⟩,⟨(R u70 Z1140 70),(R u127 (R u109 Z2411 109) 127),Z4815,(R u70 Z1140 70)⟩,⟨Z1413,(R u56 Z2791 56),Z5024,Z1413⟩⟩,⟨⟨(R Z349 u103 103),Z1829,Z3574,Z5612⟩,⟨(R u16 Z785 16),Z2212,Z4056,Z7637⟩,⟨Z1199,(R u113 Z2510 113),Z4854,Z1199⟩,⟨(R u84 Z1453 84),Z2946,Z5230,(R u84 Z1453 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u29 Z1565 29),(R u60 Z3076 60),(R Z5270 u106 106)⟩,⟨(R u74 (R u65 Z441 65) 74),(R Z1920 u103 103),Z3679,(R (R Z5725 u103 103) u106 106)⟩,⟨(R u84 Z967 84),(R u60 Z2261 60),Z4536,(R Z7786 u64 64)⟩,⟨Z1241,(R u113 Z2557 113),Z4931,Z1241⟩⟩,⟨⟨Z176,(R Z1654 u94 94),(R u127 (R u126 Z3294 126) 127),Z5455⟩,⟨Z547,Z2032,Z3762,Z6826⟩,⟨(R u29 Z1057 29),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4774,(R u29 Z1057 29)⟩,⟨(R u74 Z1349 74),(R u113 Z2719 113),(R Z5004 u103 103),(R u74 Z1349 74)⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z1800,Z3533,Z5536⟩,⟨(R u74 Z607 74),(R (R Z2080 u103 103) u120 120),Z3976,(R Z7127 u64 64)⟩,⟨Z1172,(R u127 (R u109 Z2424 109) 127),Z4828,Z1172⟩,⟨(R u60 Z1423 60),(R u127 Z2831 127),Z5209,(R u60 Z1423 60)⟩⟩,⟨⟨Z353,Z1833,Z3591,Z5653⟩,⟨(R u16 Z795 16),Z2238,Z4084,Z7664⟩,⟨Z1204,(R u113 Z2514 113),Z4863,Z1204⟩,⟨(R u29 Z1473 29),(R (R Z2996 u106 106) u124 124),(R Z5239 u103 103),(R u29 Z1473 29)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u93 Z1582 93),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z5280⟩,⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z1948 u6 6),Z3707,Z5738⟩,⟨Z979,Z2286,Z4736,Z979⟩,⟨(R u29 Z1255 29),(R u113 Z2605 113),Z4960,(R u29 Z1255 29)⟩⟩,⟨⟨(R u84 Z187 84),(R u113 (R u65 Z1695 65) 113),Z3333,Z5468⟩,⟨Z558,Z2039,Z3827,Z6841⟩,⟨Z1091,Z2382,Z4778,Z1091⟩,⟨Z1390,(R u56 Z2750 56),Z5012,Z1390⟩⟩,⟨⟨Z310,Z1820,Z3542,(R Z5567 u106 106)⟩,⟨Z724,(R u109 Z2121 109),Z4002,Z7150⟩,⟨Z1179,(R (R Z2483 u80 80) u110 110),Z4839,Z1179⟩,⟨Z1440,(R (R u56 Z2865 56) u64 64),(R Z5214 u103 103),Z1440⟩⟩,⟨⟨(R u16 Z362 16),Z1837,Z3615,Z5658⟩,⟨(R u49 (R u1 Z846 1) 49),Z2242,Z4212,Z7676⟩,⟨(R u56 Z1211 56),(R u113 Z2518 113),(R Z4883 u106 106),(R u56 Z1211 56)⟩,⟨(R u29 Z1483 29),(R u127 Z3038 127),Z5247,(R u29 Z1483 29)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R u93 Z1592 93) 127),(R u127 Z3245 127),(R Z5293 u106 106)⟩,⟨Z522,(R u70 Z1963 70),Z3716,(R Z5791 u103 103)⟩,⟨(R u84 Z1036 84),(R u45 Z2298 45),Z4742,(R u84 Z1036 84)⟩,⟨(R u93 Z1292 93),(R u60 (R u56 Z2633 56) 60),(R Z4971 u103 103),(R u93 Z1292 93)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z1712,Z3463,Z5494⟩,⟨Z563,(R u56 Z2044 56),Z3832,Z6850⟩,⟨(R Z1121 u6 6),(R u45 Z2393 45),Z4803,(R Z1121 u6 6)⟩,⟨Z1409,(R u126 Z2777 126),Z5016,Z1409⟩⟩,⟨⟨Z334,Z1824,Z3566,(R Z5600 u103 103)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z2159 u10 10),Z4012,Z7370⟩,⟨Z1195,(R u113 Z2506 113),Z4850,Z1195⟩,⟨Z1445,(R u113 Z2928 113),Z5222,Z1445⟩⟩,⟨⟨(R u70 Z382 70),Z1862,Z3619,(R Z5709 u103 103)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2249,Z4236,Z7735⟩,⟨(R u56 Z1221 56),(R u49 Z2532 49),Z4923,(R u56 Z1221 56)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z3049 u124 124),Z5258,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u29 Z1555 29),(R u60 Z3072 60),Z5263⟩,⟨(R Z404 u80 80),Z1870,Z3674,(R Z5718 u106 106)⟩,⟨(R u84 Z924 84),(R u60 Z2256 60),Z4516,(R Z7758 u64 64)⟩,⟨(R u84 Z1233 84),(R u113 Z2554 113),Z4928,(R u84 Z1233 84)⟩⟩,⟨⟨Z172,(R u16 Z1623 16),(R u127 (R Z3261 u125 125) 127),Z5438⟩,⟨Z544,Z2002,Z3759,Z6741⟩,⟨(R u84 Z1041 84),(R u45 Z2307 45),Z4770,(R u84 Z1041 84)⟩,⟨(R Z1333 u10 10),(R u113 Z2708 113),Z4997,(R Z1333 u10 10)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z1763 u66 66) u106 106),Z3528,Z5533⟩,⟨(R u74 Z595 74),(R u56 Z2050 56),Z3875,Z7111⟩,⟨(R Z1143 u94 94),(R u109 Z2412 109),Z4820,(R Z1143 u94 94)⟩,⟨Z1414,(R u56 Z2794 56),(R Z5030 u103 103),Z1414⟩⟩,⟨⟨(R Z350 u103 103),Z1830,Z3575,Z5620⟩,⟨(R u16 Z786 16),Z2218,Z4078,Z7641⟩,⟨Z1200,(R u113 Z2511 113),Z4859,Z1200⟩,⟨(R u84 Z1456 84),(R u60 Z2962 60),Z5236,(R u84 Z1456 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u29 Z1567 29),(R (R u60 Z3077 60) u64 64),Z5272⟩,⟨(R u78 (R u74 Z486 74) 78),Z1924,Z3680,(R Z5727 u103 103)⟩,⟨(R u84 Z968 84),(R u60 Z2262 60),Z4602,Z7797⟩,⟨(R u84 Z1244 84),(R u113 Z2602 113),Z4932,(R u84 Z1244 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1655 u80 80) u94 94),(R u127 Z3300 127),(R Z5457 u106 106)⟩,⟨Z548,(R u56 Z2033 56),Z3763,(R Z6828 u64 64)⟩,⟨(R u93 Z1070 93),(R u45 Z2330 45),Z4775,(R u93 Z1070 93)⟩,⟨(R u74 Z1353 74),(R u113 Z2720 113),(R Z5005 u106 106),(R u74 Z1353 74)⟩⟩,⟨⟨Z300,Z1811,Z3534,Z5537⟩,⟨Z611,(R (R Z2081 u103 103) u120 120),Z3982,Z7145⟩,⟨Z1173,Z2435,Z4832,Z1173⟩,⟨(R u60 Z1426 60),(R (R Z2836 u103 103) u120 120),Z5211,(R u60 Z1426 60)⟩⟩,⟨⟨(R u16 Z358 16),Z1834,Z3594,Z5654⟩,⟨(R u16 Z796 16),Z2239,Z4102,(R Z7666 u64 64)⟩,⟨(R u56 Z1205 56),(R u113 Z2515 113),(R Z4869 u106 106),(R u56 Z1205 56)⟩,⟨(R u29 Z1474 29),Z2999,(R Z5240 u106 106),(R u29 Z1474 29)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R u93 Z1583 93) 127),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z5285 u103 103) u106 106)⟩,⟨Z512,(R Z1950 u6 6),Z3708,Z5756⟩,⟨(R u84 Z1024 84),(R (R Z2289 u106 106) u124 124),Z4737,(R u84 Z1024 84)⟩,⟨(R u93 Z1281 93),(R u113 Z2612 113),Z4961,(R u93 Z1281 93)⟩⟩,⟨⟨(R Z189 u66 66),(R u113 (R u65 Z1701 65) 113),Z3335,Z5476⟩,⟨Z559,(R u56 Z2040 56),Z3829,Z6842⟩,⟨Z1108,(R u45 Z2383 45),Z4779,Z1108⟩,⟨Z1393,(R Z2759 u62 62),(R Z5013 u103 103),Z1393⟩⟩,⟨⟨Z320,Z1821,Z3543,Z5593⟩,⟨(R u16 Z729 16),(R u109 Z2122 109),Z4006,(R Z7157 u64 64)⟩,⟨Z1181,(R (R Z2484 u80 80) u110 110),Z4843,Z1181⟩,⟨(R u84 Z1441 84),(R (R u56 Z2866 56) u64 64),(R Z5215 u106 106),(R u84 Z1441 84)⟩⟩,⟨⟨Z363,Z1838,Z3616,Z5667⟩,⟨(R u113 (R u65 Z866 65) 113),Z2243,Z4214,(R Z7717 u64 64)⟩,⟨Z1215,(R u113 Z2519 113),(R Z4884 u106 106),Z1215⟩,⟨(R u93 Z1489 93),(R u127 Z3042 127),Z5248,(R u93 Z1489 93)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u93 Z1593 93),(R u127 Z3246 127),Z5298⟩,⟨Z531,(R u70 Z1966 70),Z3719,(R Z5797 u106 106)⟩,⟨(R u84 Z1037 84),(R u45 Z2299 45),(R Z4744 u106 106),(R u84 Z1037 84)⟩,⟨(R u93 Z1293 93),(R u60 (R u56 Z2645 56) 60),Z4974,(R u93 Z1293 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1723,Z3464,Z5510⟩,⟨Z565,Z2045,Z3859,Z6856⟩,⟨(R u70 Z1124 70),(R u45 Z2395 45),Z4807,(R u70 Z1124 70)⟩,⟨Z1410,(R u126 Z2778 126),(R Z5021 u103 103),Z1410⟩⟩,⟨⟨Z340,Z1826,Z3568,(R Z5601 u106 106)⟩,⟨(R u16 Z782 16),(R Z2160 u10 10),Z4030,(R Z7382 u64 64)⟩,⟨Z1196,(R u113 Z2507 113),(R Z4851 u103 103),Z1196⟩,⟨(R u84 Z1447 84),(R u113 Z2933 113),Z5224,(R u84 Z1447 84)⟩⟩,⟨⟨(R u70 Z383 70),Z1865,Z3620,(R Z5710 u106 106)⟩,⟨Z883,(R u60 Z2250 60),Z4352,(R Z7740 u64 64)⟩,⟨(R u84 Z1228 84),(R u113 Z2549 113),Z4924,(R u84 Z1228 84)⟩,⟨(R u29 Z1501 29),(R u60 Z3055 60),Z5259,(R u29 Z1501 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u29 Z1556 29),(R (R u60 Z3073 60) u64 64),Z5268⟩,⟨(R u74 (R u65 Z434 65) 74),(R u45 Z1873 45),Z3675,Z5719⟩,⟨(R Z934 u66 66),(R u60 Z2258 60),(R Z4522 u103 103),Z7770⟩,⟨Z1235,(R u113 Z2555 113),(R Z4929 u103 103),Z1235⟩⟩,⟨⟨(R u84 Z173 84),(R Z1628 u64 64),(R u127 (R Z3263 u125 125) 127),Z5449⟩,⟨Z545,Z2030,Z3760,Z6746⟩,⟨Z1042,(R u45 Z2312 45),Z4771,Z1042⟩,⟨(R u74 Z1336 74),(R u113 Z2713 113),Z5002,(R u74 Z1336 74)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z1765,Z3530,(R Z5534 u103 103)⟩,⟨(R u74 Z605 74),Z2074,Z3881,Z7114⟩,⟨Z1148,(R u127 (R u109 Z2420 109) 127),Z4821,Z1148⟩,⟨(R u60 Z1417 60),(R u56 Z2797 56),(R Z5031 u103 103),(R u60 Z1417 60)⟩⟩,⟨⟨(R Z351 u103 103),Z1831,Z3578,(R Z5627 u103 103)⟩,⟨(R u16 Z787 16),Z2230,Z4080,(R Z7642 u64 64)⟩,⟨Z1201,(R u113 Z2512 113),(R Z4861 u106 106),Z1201⟩,⟨(R Z1462 u124 124),(R u126 Z2979 126),Z5237,(R Z1462 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1580 93),(R (R u60 Z3078 60) u64 64),(R Z5278 u106 106)⟩,⟨(R u78 (R u74 Z491 74) 78),(R Z1946 u6 6),Z3684,(R Z5732 u106 106)⟩,⟨(R u84 Z969 84),Z2275,Z4604,(R Z7802 u64 64)⟩,⟨(R Z1251 u120 120),(R u113 Z2603 113),Z4955,(R Z1251 u120 120)⟩⟩,⟨⟨Z185,(R (R Z1656 u80 80) u94 94),(R u126 Z3306 126),Z5458⟩,⟨Z551,Z2034,Z3764,Z6839⟩,⟨(R u93 Z1082 93),(R u45 Z2331 45),(R Z4776 u103 103),(R u93 Z1082 93)⟩,⟨Z1360,(R Z2731 u125 125),Z5006,Z1360⟩⟩,⟨⟨Z308,Z1818,Z3536,Z5554⟩,⟨(R Z616 u80 80),Z2083,Z3984,Z7148⟩,⟨Z1175,(R Z2456 u64 64),Z4833,Z1175⟩,⟨(R u60 Z1429 60),(R (R u56 Z2861 56) u64 64),Z5212,(R u60 Z1429 60)⟩⟩,⟨⟨Z359,Z1835,Z3613,(R Z5656 u106 106)⟩,⟨(R u16 Z797 16),Z2240,Z4104,Z7667⟩,⟨Z1209,(R u113 Z2516 113),Z4871,Z1209⟩,⟨(R u29 Z1477 29),(R u60 Z3009 60),Z5241,(R u29 Z1477 29)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u93 Z1590 93),(R u127 Z3242 127),(R Z5287 u103 103)⟩,⟨Z518,(R u70 Z1954 70),Z3710,(R Z5763 u103 103)⟩,⟨(R u84 Z1033 84),(R (R Z2291 u106 106) u124 124),Z4740,(R u84 Z1033 84)⟩,⟨(R u93 Z1286 93),(R u113 Z2615 113),Z4966,(R u93 Z1286 93)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u113 (R u65 Z1704 65) 113),Z3339,(R Z5483 u103 103)⟩,⟨Z560,Z2041,Z3830,Z6848⟩,⟨(R Z1118 u6 6),(R u45 Z2384 45),Z4799,(R Z1118 u6 6)⟩,⟨Z1407,(R u126 Z2768 126),(R Z5014 u106 106),Z1407⟩⟩,⟨⟨Z329,Z1822,Z3563,Z5598⟩,⟨Z750,(R Z2133 u106 106),Z4008,(R Z7342 u64 64)⟩,⟨Z1187,(R (R Z2485 u80 80) u110 110),Z4844,Z1187⟩,⟨Z1442,(R u113 Z2921 113),Z5216,Z1442⟩⟩,⟨⟨(R u16 Z371 16),Z1852,Z3617,Z5675⟩,⟨(R u113 (R u65 Z872 65) 113),(R u60 Z2245 60),Z4216,Z7733⟩,⟨(R u56 Z1216 56),(R u113 Z2521 113),Z4889,(R u56 Z1216 56)⟩,⟨(R u93 Z1490 93),(R u127 Z3043 127),Z5249,(R u93 Z1490 93)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u93 Z1594 93) 127),(R u127 (R Z3258 u125 125) 127),Z5420⟩,⟨Z539,(R u70 Z1969 70),Z3722,(R (R Z5818 u103 103) u106 106)⟩,⟨(R u84 Z1038 84),(R u45 Z2302 45),Z4745,(R u84 Z1038 84)⟩,⟨Z1304,(R u84 Z2664 84),Z4986,Z1304⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z1736,Z3465,Z5516⟩,⟨(R Z589 u10 10),(R u56 Z2046 56),Z3860,Z6857⟩,⟨(R u70 Z1131 70),(R u45 Z2397 45),Z4808,(R u70 Z1131 70)⟩,⟨Z1411,(R Z2783 u120 120),(R Z5022 u106 106),Z1411⟩⟩,⟨⟨Z343,Z1827,Z3570,Z5602⟩,⟨(R u16 Z783 16),(R Z2162 u10 10),Z4032,Z7633⟩,⟨Z1197,(R u113 Z2508 113),(R Z4852 u106 106),Z1197⟩,⟨(R u84 Z1450 84),(R u113 Z2934 113),Z5225,(R u84 Z1450 84)⟩⟩,⟨⟨(R u70 Z391 70),Z1866,Z3641,Z5711⟩,⟨(R Z907 u20 20),(R u60 Z2252 60),Z4378,Z7741⟩,⟨Z1229,(R u113 Z2550 113),Z4925,Z1229⟩,⟨(R u29 Z1502 29),(R u60 Z3060 60),(R Z5260 u103 103),(R u29 Z1502 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13097 ok13097)
