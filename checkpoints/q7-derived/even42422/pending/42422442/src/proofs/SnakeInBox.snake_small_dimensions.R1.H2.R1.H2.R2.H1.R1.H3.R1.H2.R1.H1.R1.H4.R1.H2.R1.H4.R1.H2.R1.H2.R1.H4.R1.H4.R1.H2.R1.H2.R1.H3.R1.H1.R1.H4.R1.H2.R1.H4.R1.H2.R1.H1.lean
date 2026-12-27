import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s29128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819747494782369827) (lf 129757942218856) (lf 57349)) (node (lf 128104447385737) (lf 7895981169550786134046) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465229) (lf 900825483825446976) (lf 5436465229) (lf 5436465229)) (node (lf 16443547829) (lf 140753864188020) (lf 16443547829) (lf 16443547829))) (node (node (lf 13490266249) (lf 864791188510081078) (lf 1153051261475323992) (lf 13490266249)) (node (lf 134702859460757) (lf 7527082322370501181480) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441764553) (lf 8265105231896812109908) (lf 119311441764553) (lf 119311441764553)) (node (lf 9408965512754617893054) (lf 8707908112678497615880) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136283283) (lf 123151745400899) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009373) (lf 7527172396562072010796) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 1130533258775068692) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 130851816718356) (lf 3408193) (lf 3408193))) (node (node (lf 1843359) (lf 7822203199355556839452) (lf 1843359) (lf 1843359)) (node (lf 1035937878814244998) (lf 7379562419573154644020) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 16375832692) (lf 8389501005) (lf 8389501005)) (node (lf 13086867491) (lf 130852890460196) (lf 13086867491) (lf 13086867491)))) (node (node (node (lf 1335443) (lf 810742501865848876) (lf 1107994367903711300) (lf 1335443)) (node (lf 1417261) (lf 7527091324072197799966) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 1144019866924728384) (lf 16309215443) (lf 16309215443)) (node (lf 17114783975) (lf 675614715459846152) (lf 17114783975) (lf 17114783975))) (node (node (lf 11610988677) (lf 900825483422752832) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 9371810772940340330536) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 10402988040) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 108861046964236) (lf 3318163) (lf 3318163))) (node (node (lf 47830836371475) (lf 1135024766928781398) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592303) (lf 9298122878036193493036) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1130517865746268182) (lf 15638241445) (lf 15638241445)) (node (lf 3539279) (lf 1153040261795479572) (lf 3539279) (lf 3539279))) (node (node (lf 88255274414891845003001860) (lf 7527091322972686172188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 7896125296833490157620) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 138004682096708) (lf 1957999) (lf 1957999)) (node (lf 864780749122306076) (lf 11140628518) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 11074117765) (lf 1135001672419401772) (lf 140753058463812) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 9298059819944828796958) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426915254343) (lf 1008916274136858696) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985321) (lf 8707610875103090622472) (lf 17248985321) (lf 17248985321))) (node (node (lf 9961593105864873598982) (lf 109962102161480) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 434217) (lf 1008898681950814248) (lf 434217) (lf 434217)) (node (lf 15101321375) (lf 1130484879725854732) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 1153011674090078222) (lf 3391773) (lf 3391773))) (node (node (lf 188437) (lf 7379409283991684235292) (lf 188437) (lf 188437)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 1130522264732368932) (lf 16040927463) (lf 16040927463)) (node (lf 3342691) (lf 134150485868566) (lf 3342691) (lf 3342691))) (node (node (lf 30239724216359) (lf 9371846795140289593372) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 9298167918430513791028) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 1130538759688732742) (lf 7449976913) (lf 7449976913)) (node (lf 1008913529384468508) (lf 7969930279830390702118) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 13355786375) (lf 98966985883700) (lf 1153049061244076102) (lf 13355786375)) (node (lf 12282405043) (lf 9371954882630858309662) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 8265096220299510841420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 140746615717896) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1712265) (lf 954875276826345539) (lf 1712265) (lf 1712265)) (node (lf 2056383) (lf 7527082324569524437036) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 10403037198) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 675621312529612820) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 6641602571436743295004) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 963865983540903982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 140748629696550) (lf 15638257865) (lf 15638257865)) (node (lf 3277175) (lf 8781623039076013375510) (lf 3277175) (lf 3277175))) (node (node (lf 8486322024707362447522) (lf 8265105201110486532124) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 918834384776822838) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329300565) (lf 140751985139800) (lf 68727329300565) (lf 68727329300565)) (node (lf 878307491057238046) (lf 129755660517446) (lf 878307491057238046) (lf 878307491057238046))))) (node (node (node (node (lf 1106053) (lf 900812295390167080) (lf 134156257230956) (lf 1106053)) (node (lf 1044928033423917192) (lf 783713201815928862) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436448841) (lf 9298059838636526469184) (lf 5436448841) (lf 5436448841)) (node (lf 139104664330421) (lf 639585918440816648) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7453250302387237781643) (lf 918834384642531382) (lf 1153055660864077932) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 9297969753449839362088) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564384969) (lf 9371954912317672259668) (lf 14564384969) (lf 14564384969)) (node (lf 17249067233) (lf 1153052355618258952) (lf 17249067233) (lf 17249067233))) (node (node (lf 117110136283269) (lf 963886874261880899) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 1130538756333289492) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 936830091722784788) (lf 3547567) (lf 3547567))) (node (node (lf 1843393) (lf 9371729701549977747484) (lf 1843393) (lf 1843393)) (node (lf 44535120453701) (lf 7896071253637961613364) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 2097307) (lf 139104127639757) (lf 139104127639757)) (node (lf 756690503801831452) (lf 972867685371641892) (lf 756690503801831452) (lf 756690503801831452)))) (node (node (node (lf 872488965) (lf 900814494413422636) (lf 1062963868517138500) (lf 872488965)) (node (lf 95119232770189) (lf 9371765731446508404766) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8781325793804024987656) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758734477) (lf 105558351306816) (lf 13758734477) (lf 13758734477)) (node (lf 1107989974220161174) (lf 7896107275837910876200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794709) (lf 891797947497889800) (lf 794709) (lf 794709)) (node (lf 3547567) (lf 972854491232108556) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 1135030259721961539) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 7527082325669036064814) (lf 4228309023) (lf 4228309023)) (node (lf 1099008067021611172) (lf 1130531059885998102) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3539287) (lf 738672806824542230) (lf 3539287) (lf 3539287))) (node (node (lf 125905692598437) (lf 7527136358968959959068) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333810761) (lf 954862082686828596) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449731119) (lf 17181139012) (lf 7449731119) (lf 7449731119)) (node (lf 900805692213452828) (lf 127554489745446) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 1543577607) (lf 864786790463569966) (lf 8707800060372300988486) (lf 1543577607)) (node (lf 131403384971431) (lf 9298077834343338311710) (lf 131403384971431) (lf 131403384971431)) (node (lf 1540279456911376406) (lf 8265096218100487585864) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 140753999134952) (lf 114358336749576) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11745353871) (lf 954873085252239432) (lf 11745353871) (lf 11745353871)) (node (lf 516147) (lf 9371900844932887904296) (lf 516147) (lf 516147)) (node (lf 1144037465621446814) (lf 747682759690207244) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3473695) (lf 129751902421006) (lf 3473695) (lf 3473695))) (node (node (lf 729111) (lf 9297870667660967264284) (lf 729111) (lf 729111)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 137999849914406) (lf 16577847527) (lf 16577847527)) (node (lf 3342697) (lf 936831191234412566) (lf 3342697) (lf 3342697))) (node (node (lf 88859811120682653817520134) (lf 8265060165114212745244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249747592) (lf 7527136373262611120182) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 202317522370664) (lf 1130522267685158992) (lf 202317522370664) (lf 202317522370664)) (node (lf 1144003926019784732) (lf 1153051258119880742) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 11208417415) (lf 954862082686738484) (lf 8560262142076933308496) (lf 11208417415)) (node (lf 16308953267) (lf 7527046293573482151976) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 9298122895628379537484) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703804) (lf 9002902895471056437256) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013707411) (lf 1008918477656555596) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 9297969755648862617644) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1130531059349127182) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 90169885884436) (lf 3457325) (lf 3457325))) (node (node (lf 1288063580368977934) (lf 774704903049543708) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1630279) (lf 9371900848231422787630) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 13288824902) (lf 15638012073) (lf 15638012073)) (node (lf 3219847) (lf 1153052356557783062) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 129756131049612) (lf 9298077847537477845046) (lf 129756131049612) (lf 129756131049612)) (node (lf 13724936101522781667380) (lf 1108013062084804712) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 86866653634590) (lf 118761215164496) (lf 86866653634590) (lf 86866653634590))))) (node (node (node (node (lf 1597573) (lf 963862690173468712) (lf 17181818990) (lf 1597573)) (node (lf 3154485291) (lf 7084360459103108497438) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 7896125303430559924288) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975260759) (lf 666607516205088776) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 42334217805837) (lf 1008906383028650038) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 7822239234749645635624) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 9372081014206750490710) (lf 15101272265) (lf 15101272265)) (node (lf 17249050817) (lf 6125057699778824273932) (lf 17249050817) (lf 17249050817))) (node (node (lf 954862087049461892) (lf 1008922877850550356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058205) (lf 7822338316140471222316) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 747682760361295894) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 7969885233938512265236) (lf 3293509) (lf 3293509))) (node (node (lf 1351843) (lf 810733700068573212) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 7527172400960118521908) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590573) (lf 114359611818052) (lf 139104127590573) (lf 139104127590573)) (node (lf 878296495806578716) (lf 7969885242734605287460) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 2483134469) (lf 94563235029036) (lf 1044953867785797700) (lf 2483134469)) (node (lf 846771849111306380) (lf 7822284265248361283614) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 9298167925027583557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 8560027915313891016712) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112711552966797) (lf 1008911880586788928) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362526773) (lf 918826688195428392) (lf 4362526773) (lf 4362526773)) (node (lf 696397) (lf 1130522262853320712) (lf 696397) (lf 696397)) (node (lf 3293449) (lf 6051198666989325418510) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145159) (lf 1144052852273938499) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 9297969756748374245422) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 1107970730551590934) (lf 7047274567) (lf 7047274567)) (node (lf 3440993) (lf 747680006079299606) (lf 3440993) (lf 3440993))) (node (node (lf 125906229502117) (lf 8265006121918684200988) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013063) (lf 1144013269854961716) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773452463) (lf 972886381565771846) (lf 140203773452463) (lf 140203773452463)) (node (lf 85767142006812) (lf 17181229094) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 2617368583) (lf 1008901980485607470) (lf 8560262136579375169606) (lf 2617368583)) (node (lf 1071952929991475342) (lf 1144001175227056158) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 9298167929425630068808) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753864818904) (lf 134149546344456) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 9597722761) (lf 1008916274136809539) (lf 9597722761) (lf 9597722761)) (node (lf 1564861) (lf 9371954888128416448552) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 137998105083916) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 972855590743736334) (lf 3195173) (lf 3195173))) (node (node (lf 729097) (lf 7084306414808068325404) (lf 729097) (lf 729097)) (node (lf 140750441922748) (lf 900815588220796974) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1130522264866586662) (lf 16577781927) (lf 16577781927)) (node (lf 3457393) (lf 7674737329858134196246) (lf 3457393) (lf 3457393))) (node (node (lf 127005338443943) (lf 963856087936253980) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 1130534362313244752) (lf 7986913395) (lf 7986913395)) (node (lf 774706001822973982) (lf 14496235588) (lf 774706001822973982) (lf 774706001822973982)))) (node (node (node (lf 1122313) (lf 1008905279020490804) (lf 8707908152260916215888) (lf 1122313)) (node (lf 7852171315) (lf 9297933724652820332584) (lf 7852171315) (lf 7852171315)) (node (lf 6510288983) (lf 963886874261880910) (lf 6510288983) (lf 6510288983)) (node (lf 210015244632126) (lf 8707800026287440527368) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7748434236364146507923) (lf 1135019269370642508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 7822239236948668891180) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1130493676355878932) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 9076536755975767752724) (lf 3506479) (lf 3506479))) (node (node (lf 1288063580368977934) (lf 9297933718055750565916) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 98531217785703672605851654) (lf 9371954891426951331886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545496281130) (lf 14496784472) (lf 1630363545496281130) (lf 1630363545496281130)) (node (lf 3539325) (lf 8707610890496253411364) (lf 3539325) (lf 3539325))) (node (node (lf 7046766631) (lf 7379454321087469649950) (lf 7046766631) (lf 7046766631)) (node (lf 61028331806735) (lf 7896161326730020814902) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662549) (lf 1130537662727225452) (lf 16443662549) (lf 16443662549)) (node (lf 1008895937332641822) (lf 134154378182736) (lf 1008895937332641822) (lf 1008895937332641822))))) (node (node (node (node (lf 1597575) (lf 1134999476013858856) (lf 1044943972181000260) (lf 1597575)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 123159329734856) (lf 954868679756595264) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798700558169410289718) (lf 8559955857719852957704) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13758472331) (lf 1135007169977540662) (lf 13758472331) (lf 13758472331)) (node (lf 65424633258023) (lf 7379562412976084877352) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 698140414741495816) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075))) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 16980091037) (lf 7896161321232462676012) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 137998776172566) (lf 7852564517) (lf 7852564517)) (node (lf 3227975) (lf 8707800032884510294036) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9298059832039456702516) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598572) (lf 127553751547972) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 810733699330375708) (lf 1153040262869221412) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 9463472261) (lf 1008900885470511148) (lf 140751984590916) (lf 9463472261)) (node (lf 1062952877763625100) (lf 9371810767442782191646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098997070630109332) (lf 7822338331533634011208) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577896665) (lf 747672309497905160) (lf 16577896665) (lf 16577896665))) (node (node (lf 9961448981879698046982) (lf 1135012667535679552) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 532535) (lf 9298077839840896450600) (lf 532535) (lf 532535)) (node (lf 630813) (lf 1130537656016338952) (lf 630813) (lf 630813)) (node (lf 3211535) (lf 6125057700878335901710) (lf 3211535) (lf 3211535))) (node (node (lf 963870385950048390) (lf 6420178592157042720796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 7896026214343152943150) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1130494776941264932) (lf 7449927719) (lf 7449927719)) (node (lf 3539297) (lf 118757322850326) (lf 3539297) (lf 3539297))) (node (node (lf 8412490009117514285188) (lf 900805692616146972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502125705) (lf 9371900851529957670964) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654017663150) (lf 1130533262130511942) (lf 139654017663150) (lf 139654017663150)) (node (lf 954870333855924252) (lf 1044926379994939430) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 4765048839) (lf 878307492533633076) (lf 9076770970644182138950) (lf 4765048839)) (node (lf 1466419) (lf 8265105202209998159902) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1008918473160114252) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 972852292208853000) (lf 2056427) (lf 2056427))) (node (node (lf 1712271) (lf 1144024269602144328) (lf 1712271) (lf 1712271)) (node (lf 2056381) (lf 8264925065921484406828) (lf 2056381) (lf 2056381)) (node (lf 17248821465) (lf 1130484879860072462) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 7969930266636251168782) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 7895963154052764991516) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 7822338317239982850094) (lf 1663171) (lf 1663171)) (node (lf 7047274569) (lf 1130534359494672422) (lf 7047274569) (lf 7047274569)) (node (lf 3277173) (lf 7969930271034297679894) (lf 3277173) (lf 3277173))) (node (node (lf 100617059360903) (lf 7896161312436369653788) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 1130533263338471512) (lf 16577880275) (lf 16577880275)) (node (lf 819744752982736926) (lf 2097220) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 13490004103) (lf 1135014320561684532) (lf 1153052360450097232) (lf 13490004103)) (node (lf 7852171285) (lf 7822203205952626606120) (lf 7852171285) (lf 7852171285)) (node (lf 5973385289) (lf 1135024762163740750) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099734106334) (lf 8707836055084459556872) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5704687637) (lf 116561319460942) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 7822284272944942678060) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 16845537300) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 108861583835156) (lf 3391803) (lf 3391803))) (node (node (lf 1302685) (lf 7084333436405832597532) (lf 1302685) (lf 1302685)) (node (lf 118210990497927) (lf 819754093462863924) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 15838961772) (lf 16040943819) (lf 16040943819)) (node (lf 3441023) (lf 114360215797796) (lf 3441023) (lf 3441023))) (node (node (lf 7046766601) (lf 6641602572536254922782) (lf 7046766601) (lf 7046766601)) (node (lf 1504262754050629646) (lf 8265105215404137693238) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 16980549861) (lf 1130538762373087342) (lf 16980549861) (lf 16980549861)) (node (lf 1144001175226966046) (lf 129756868477016) (lf 1144001175226966046) (lf 1144001175226966046)))))) (node (node (node (node (node (lf 90119) (lf 819747502097350696) (lf 130857453863016) (lf 90119)) (node (lf 92919873962120) (lf 8264916051025648255006) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412361) (lf 7822320312737077985344) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443416757) (lf 140754334679156) (lf 16443416757) (lf 16443416757))) (node (node (lf 900812293645844612) (lf 878307492667850806) (lf 1153052360986968152) (lf 900812293645844612)) (node (lf 134702322458773) (lf 7822230227550390878248) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384981) (lf 9298122900026426048596) (lf 14564384981) (lf 14564384981)) (node (lf 17249067261) (lf 9076842994153359736840) (lf 17249067261) (lf 17249067261))) (node (node (lf 99516339626117) (lf 123158389325902) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107757) (lf 900814488709169196) (lf 8389107757) (lf 8389107757)) (node (lf 1597603) (lf 1130534358286712852) (lf 1597603) (lf 1597603)) (node (lf 3473729) (lf 134150351650836) (lf 3473729) (lf 3473729))) (node (node (lf 1581213) (lf 7895990175650529263644) (lf 1581213) (lf 1581213)) (node (lf 8486466154191170060422) (lf 7527136372163099492404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 16846323828) (lf 8389500973) (lf 8389500973)) (node (lf 711654507528044572) (lf 134151425392676) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 1597587) (lf 819749701120606252) (lf 140750776483908) (lf 1597587)) (node (lf 59926403915789) (lf 7822239229252087496734) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 7896161332227578953792) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 7674521149379438624776) (lf 17114783959) (lf 17114783959))) (node (node (lf 13758472325) (lf 900827140743299136) (lf 13758472325) (lf 13758472325)) (node (lf 135801968320663) (lf 7527172394363048755240) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 16845438984) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 114358605185036) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 1144031961552699459) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 972862741730230294) (lf 16443613413) (lf 16443613413)) (node (lf 3178833) (lf 1153052356423565332) (lf 3178833) (lf 3178833))) (node (node (lf 88255274414894044026257412) (lf 8264961085922410414108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 8265060178308352278580) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735147) (lf 138005084799044) (lf 8523735147) (lf 8523735147)) (node (lf 864776894858919964) (lf 108862791794726) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 11074183301) (lf 1144008874291871788) (lf 140753326932036) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 918821190637289502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 1135017065582280776) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985305) (lf 1153012773199069192) (lf 17248985305) (lf 17248985305))) (node (node (lf 11745222795) (lf 109956397858883) (lf 11745222795) (lf 11745222795)) (node (lf 532521) (lf 1144006672785195048) (lf 532521) (lf 532521)) (node (lf 17114587351) (lf 698140415009931276) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 91268994875406) (lf 3359007) (lf 3359007))) (node (node (lf 5972877333) (lf 7526983236581629083676) (lf 5972877333) (lf 5972877333)) (node (lf 17114325167) (lf 864786791201767470) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 1130537657895387172) (lf 16577798375) (lf 16577798375)) (node (lf 3178857) (lf 135249997512726) (lf 3178857) (lf 3178857))) (node (node (lf 30239724199943) (lf 918820091125661724) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906121) (lf 9371954894725486215220) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944145) (lf 140750777180230) (lf 7449944145) (lf 7449944145)) (node (lf 1134996726765027356) (lf 8560226090190170095654) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 10134610055) (lf 98961281540148) (lf 1153051260267364422) (lf 10134610055)) (node (lf 12148170899) (lf 9372080983420424912926) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 9298113888429124780108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 7674737322161552801800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 114358739894408) (lf 954875284275494988) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466539) (lf 810742496161595436) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 16845488142) (lf 843843) (lf 843843)) (node (lf 3326247) (lf 7674521155976508391444) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 6715389547731715719196) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 1008901980485697582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 140754334040102) (lf 15638257833) (lf 15638257833)) (node (lf 3342711) (lf 1153040261929697302) (lf 3342711) (lf 3342711))) (node (node (lf 8486285992611741450374) (lf 9298122869240100470812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 7822338321638029361206) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329169461) (lf 140754334449752) (lf 68727329169461) (lf 68727329169461)) (node (lf 900806791725080606) (lf 134153707094086) (lf 900806791725080606) (lf 900806791725080606))))) (node (node (node (node (lf 1138821) (lf 918826693899681832) (lf 135255768875116) (lf 1138821)) (node (lf 127554691580040) (lf 8264925058224903012382) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223437) (lf 9371846814931498893376) (lf 6510223437) (lf 6510223437)) (node (lf 134705544077493) (lf 7969633025762309292040) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1155085) (lf 954863187500105782) (lf 1153055660998295662) (lf 1155085)) (node (lf 1098977826827436180) (lf 7084369471799921393704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622493385) (lf 9372081013107238862932) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249067201) (lf 1153055654153191432) (lf 17249067201) (lf 17249067201))) (node (node (lf 810733704834072708) (lf 963886881576763476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559197) (lf 9298059827641410191404) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 140747891441684) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 972858889278619668) (lf 3178821) (lf 3178821))) (node (node (lf 123158188507292) (lf 7084360458003596869660) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166964805) (lf 8265006135112823734324) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127639725) (lf 2097403) (lf 139104127639725) (lf 139104127639725)) (node (lf 878294296783290396) (lf 1044925280483311652) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 2483101701) (lf 900827139401121836) (lf 1098992666072973380) (lf 2483101701)) (node (lf 130303739125925) (lf 7379562407478526738462) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610181) (lf 8265105220901695832128) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 1153003977105915912) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 954868685058244672) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107986125593821334) (lf 8265042157312772997160) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794701) (lf 1130512367248523272) (lf 794701) (lf 794701)) (node (lf 3383707) (lf 1044912086343778316) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488007) (lf 1135030264486920288) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 810743595673223214) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 1071941933532561430) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 7305649325995941199894) (lf 3211609) (lf 3211609))) (node (node (lf 99517145063557) (lf 864776895597117468) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852041) (lf 963869282075787316) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 17181925444) (lf 69826438324303) (lf 69826438324303)) (node (lf 900827138327379996) (lf 129753513033766) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 2617319431) (lf 95668451000366) (lf 9002947965552190685254) (lf 2617319431)) (node (lf 131403384938639) (lf 9371864810638310735902) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540295949653041174) (lf 9371900862525073948744) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 140753999134936) (lf 118756383326216) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 96217938911371) (lf 963880277192015939) (lf 96217938911371) (lf 96217938911371)) (node (lf 516139) (lf 8265105207707556298792) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 10403020812) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 17181032462) (lf 3490079) (lf 3490079))) (node (node (lf 172041) (lf 9371657643955939688476) (lf 172041) (lf 172041)) (node (lf 175926223028284) (lf 9298023799943902789678) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 891803996086911014) (lf 16040911047) (lf 16040911047)) (node (lf 3457387) (lf 972859988790247446) (lf 3457387) (lf 3457387))) (node (node (lf 88859811120685952352403462) (lf 9298077833243826683932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296258696) (lf 864791189248278582) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 202317522370640) (lf 1044949473161969744) (lf 202317522370640) (lf 202317522370640)) (node (lf 1144000075715338268) (lf 1153055656166457382) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 13355901063) (lf 963869282075697204) (lf 8707836094666878156880) (lf 13355901063)) (node (lf 16308920467) (lf 7822194198753371848744) (lf 16308920467) (lf 16308920467)) (node (lf 48934106603593) (lf 9298167931624653324364) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 1153030365385375752) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1008918473160097859) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 9371756731943835041836) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 698140415546802196) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 7305649324896429572116) (lf 3359023) (lf 3359023))) (node (node (lf 157232243326990) (lf 7822194192156302082076) (lf 157232243326990) (lf 157232243326990)) (node (lf 47834058006599) (lf 8265105211006091182126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1049465172316979368) (lf 16845946950) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375485) (lf 91270471270436) (lf 3375485) (lf 3375485))) (node (node (lf 2751782949) (lf 9372080982320913285148) (lf 2751782949) (lf 2751782949)) (node (lf 129756332400780) (lf 9371864823832450269238) (lf 129756332400780) (lf 129756332400780)) (node (lf 13724904574675183108148) (lf 1130538761970434152) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 954849988058832926) (lf 127557308317776) (lf 954849988058832926) (lf 954849988058832926))))) (node (node (node (node (lf 1138823) (lf 963877533915988008) (lf 17181884534) (lf 1138823)) (node (lf 11745468587) (lf 7527082316872943042590) (lf 11745468587) (lf 11745468587)) (node (lf 14027432137) (lf 8265060184905422045248) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 7305577260705321746440) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9887797121270128132100) (lf 1008906378532118582) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691307031) (lf 7896026211044618059816) (lf 3691307031) (lf 3691307031)) (node (lf 1008925627905638600) (lf 9372081019704308629600) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17248821441) (lf 90169349013516) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957683957892) (lf 1135023662652096579) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 8560181044298291658772) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 7822230220953321111580) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 900818886755680308) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497500845) (lf 138002668585028) (lf 130307497500845) (lf 130307497500845)) (node (lf 783712101566103580) (lf 1153030367264423972) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 4630618117) (lf 954857689941966892) (lf 1062968266563715140) (lf 4630618117)) (node (lf 1062952877763674276) (lf 7896071241543333707806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 9371954901322555981888) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372058511608756486326) (lf 8707601867903835865096) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7527046286980775231620) (lf 1008911876090257472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421737) (lf 7822338313941447966760) (lf 3691421737) (lf 3691421737)) (node (lf 1024085) (lf 1130531058946473992) (lf 1024085) (lf 1024085)) (node (lf 3326217) (lf 8781316789903305113614) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 1144052856904466556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 9371756733043346669614) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1130538756467507222) (lf 7047274535) (lf 7047274535)) (node (lf 3473761) (lf 7674593214670058078230) (lf 3473761) (lf 3473761))) (node (node (lf 125906229436549) (lf 9298023790048298139676) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035271) (lf 7896161325630509187124) (lf 128107132035271) (lf 128107132035271)) (node (lf 139654017663206) (lf 1130522267014070342) (lf 139654017663206) (lf 139654017663206)) (node (lf 107212853329948) (lf 891803990382641190) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 4764852231) (lf 1135002771931029550) (lf 8707836089169320017990) (lf 4764852231)) (node (lf 1071961176664260750) (lf 8265096195010743402526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 9371954905720602493000) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 17180983304) (lf 2072827) (lf 2072827))) (node (node (lf 1171597) (lf 1135017065582231619) (lf 1171597) (lf 1171597)) (node (lf 1548467) (lf 9372080988917983051816) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 1130517865075179532) (lf 17248821471) (lf 17248821471)) (node (lf 3260709) (lf 1044913185855406094) (lf 3260709) (lf 3260709))) (node (node (lf 1261056275651919880) (lf 7379454319987958022172) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 565315) (lf 8265042160611307880494) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1044926383417786406) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023))) (node (node (lf 100616656707719) (lf 1008892084881047580) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 140751448268880) (lf 16577896691) (lf 16577896691)) (node (lf 810737553727979550) (lf 15570108484) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 4899282953) (lf 1008913530995081268) (lf 9076843033735778336848) (lf 4899282953)) (node (lf 64324987412517) (lf 9371720700947792756776) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 1008922871206674510) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884563640382) (lf 9076734907762302648328) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 1144026463994478659) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 8264961094718503436332) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 747682760227078164) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 747678906567671828) (lf 3522863) (lf 3522863))) (node (node (lf 10671546511) (lf 9371720694350722990108) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 7084369478396991160372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 16846094424) (lf 16040960235) (lf 16040960235)) (node (lf 3359103) (lf 1153012775078117412) (lf 3359103) (lf 3359103))) (node (node (lf 57727112241161) (lf 7527028273677414498334) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197523471) (lf 8265096208204882935862) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662517) (lf 1099009161364930670) (lf 16443662517) (lf 16443662517)) (node (lf 1008893184392585246) (lf 135253889826896) (lf 1008893184392585246) (lf 1008893184392585246))))) (node (node (node (node (lf 1204363) (lf 1144006675268616232) (lf 1062958370958917700) (lf 1204363)) (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 963875879145553984) (lf 14430150867) (lf 14430150867)) (node (lf 17114783987) (lf 8781316786604770230280) (lf 17114783987) (lf 17114783987))) (node (node (lf 112710479093899) (lf 1135014320695902262) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 7822284270745919422504) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1130485978969063432) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 9076536751577721241612) (lf 3195139) (lf 3195139))) (node (node (lf 3691241495) (lf 1008923970718318659) (lf 3691241495) (lf 3691241495)) (node (lf 9298023808193998979228) (lf 8265096202707324796972) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 9002947938064399990804) (lf 3293511) (lf 3293511))) (node (node (lf 29140078370853) (lf 9371756723147742019612) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 138004279394372) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 878300893853155356) (lf 1153051257985663012) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 10000343173) (lf 1008900880973979692) (lf 1062977062656868420) (lf 10000343173)) (node (lf 1433647) (lf 900806792127774750) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 9298077857433082495048) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249001705) (lf 7674593206973476683784) (lf 17249001705) (lf 17249001705))) (node (node (lf 9961593097067773902854) (lf 1135014321366990912) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 450601) (lf 9371864816135868874792) (lf 450601) (lf 450601)) (node (lf 1024029) (lf 1130538755527983112) (lf 1024029) (lf 1024029)) (node (lf 3244303) (lf 90169483231246) (lf 3244303) (lf 3244303))) (node (node (lf 963870386419851398) (lf 6641539521041959993372) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 11007123492) (lf 7986798663) (lf 7986798663)) (node (lf 3162467) (lf 127553416003606) (lf 3162467) (lf 3162467))) (node (node (lf 8412526037914533249156) (lf 7896107269240841109532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147913) (lf 8265105214304626065460) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017630382) (lf 1071965573368102982) (lf 139654017630382) (lf 139654017630382)) (node (lf 963856087936163868) (lf 7674737338654227218470) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 9597689991) (lf 900818892459933748) (lf 1153040265150922822) (lf 9597689991)) (node (lf 3691421747) (lf 9298122870339612098590) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1135019264605536332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1044909887320522760) (lf 2072701) (lf 2072701))) (node (node (lf 1155209) (lf 112155421147203) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 9297942734051098345516) (lf 1564851) (lf 1564851)) (node (lf 17248821457) (lf 1130485979371716622) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 8560226076996030562318) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 8264898035527627112476) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 9298077843139431333934) (lf 1728707) (lf 1728707)) (node (lf 7047258185) (lf 1130537658029604902) (lf 7047258185) (lf 7047258185)) (node (lf 3309941) (lf 8560226081394077073430) (lf 3309941) (lf 3309941))) (node (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 8265042165009354391606) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 1130534362850115672) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 819741998096760862) (lf 114362497499206) (lf 819741998096760862) (lf 819741998096760862)))) (node (node (node (lf 11342520453) (lf 1144013272338382900) (lf 1153055658985029712) (lf 11342520453)) (node (lf 99517816152213) (lf 6715425583125804515368) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 1144031961552699470) (lf 6510288969) (lf 6510288969)) (node (lf 9445881521099734106302) (lf 8781623031379431981064) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 46732801187861) (lf 117653516173379) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 137998641954836) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 114359142055956) (lf 3522875) (lf 3522875))) (node (node (lf 12953313437) (lf 7379481341585722294300) (lf 12953313437) (lf 12953313437)) (node (lf 127008023044231) (lf 8264961099116549947444) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 16846258284) (lf 16040943787) (lf 16040943787)) (node (lf 3473791) (lf 118758262374436) (lf 3473791) (lf 3473791))) (node (node (lf 92919941079177) (lf 6715389548831227346974) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920481182758518798) (lf 9298167919530025418806) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980549845) (lf 140753461534830) (lf 16980549845) (lf 16980549845)) (node (lf 774711505823563816) (lf 130856380121176) (lf 774711505823563816) (lf 774711505823563816)))))) (node (node (node (node (node (lf 548871) (lf 864783498371137576) (lf 17181769832) (lf 548871)) (node (lf 127554691580068) (lf 9297933719155262193694) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436465225) (lf 7896107289032050409536) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 140753998405750) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1006739467) (lf 900819991971561526) (lf 1153055659521900632) (lf 1006739467)) (node (lf 846776247694688404) (lf 7896017203845363302440) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622509769) (lf 9371909876321398472788) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304359002337) (lf 1153049057083326472) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 117108525670533) (lf 138546787237955) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107741) (lf 7822320301741961707564) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 1098963531162615828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 17181081620) (lf 3506497) (lf 3506497))) (node (node (lf 1843357) (lf 8264925057125391384604) (lf 1843357) (lf 1843357)) (node (lf 1035945575395639430) (lf 864790089736650804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 16510050422) (lf 7315497005) (lf 7315497005)) (node (lf 878288799225069596) (lf 17181212708) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 7158066364012550996100) (lf 864785697394393132) (lf 972891874627551300) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 8264961087021922041886) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309182611) (lf 8265096213702441074752) (lf 16309182611) (lf 16309182611)) (node (lf 17114783927) (lf 7969669054559328321544) (lf 17114783927) (lf 17114783927))) (node (node (lf 11611119757) (lf 918839882200670272) (lf 11611119757) (lf 11611119757)) (node (lf 855784546461073558) (lf 900812289685913640) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 85221278515208) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 134149814779916) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 1144031966183538774) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 1130522263792844822) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 1153055654958497812) (lf 3424599) (lf 3424599))) (node (node (lf 99517413531813) (lf 9297978754052024352796) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 9298077846437966217268) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735119) (lf 135250333057092) (lf 8523735119) (lf 8523735119)) (node (lf 878307490923020316) (lf 114360350015526) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 1105927) (lf 810743601377476654) (lf 7969930297422576746566) (lf 1105927)) (node (lf 11142328850567594819598) (lf 7822338308443889827870) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254295) (lf 1144024264971239496) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443580633) (lf 9127362568) (lf 16443580633) (lf 16443580633))) (node (node (lf 10671480967) (lf 109964249645128) (lf 10671480967) (lf 10671480967)) (node (lf 1405158271735988264) (lf 7896161319033439420456) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14967038111) (lf 1130485979237498892) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 114358739402766) (lf 3408159) (lf 3408159))) (node (node (lf 188425) (lf 7822131141761518780444) (lf 188425) (lf 188425)) (node (lf 17114325151) (lf 7822284274044454305838) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 11141341222) (lf 15638257863) (lf 15638257863)) (node (lf 3211625) (lf 17181098006) (lf 3211625) (lf 3211625))) (node (node (lf 56628540203047) (lf 7822338307344378200092) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874766045382) (lf 9372080995515052818484) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315726417) (lf 140754334302278) (lf 7315726417) (lf 7315726417)) (node (lf 1134992876326379548) (lf 8560262118987189125158) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 11208351879) (lf 107214463942708) (lf 1153052359779008582) (lf 11208351879)) (node (lf 16308936883) (lf 6641602578033813061672) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 9371900864724097204300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 7969885227341442498568) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1204243) (lf 963882476215304259) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 7822230229749414133804) (lf 1466523) (lf 1466523)) (node (lf 942147) (lf 137998239301646) (lf 942147) (lf 942147)) (node (lf 3375405) (lf 7969669061156398088212) (lf 3375405) (lf 3375405))) (node (node (lf 846763051944411276) (lf 7084324429206577840156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 1269828) (lf 15638241481) (lf 15638241481)) (node (lf 3449251) (lf 1153051257046138902) (lf 3449251) (lf 3449251))) (node (node (lf 8486322021408760414342) (lf 9371909845535072895004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129756332400842) (lf 7896125297933001785398) (lf 129756332400842) (lf 129756332400842)) (node (lf 13724936101522781798484) (lf 1130534363923857512) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 900827138461597726) (lf 135253218738246) (lf 900827138461597726) (lf 900827138461597726))))) (node (node (node (node (lf 1204357) (lf 92369916117032) (lf 17181802604) (lf 1204357)) (node (lf 127554691563656) (lf 9297942726354516951070) (lf 127554691563656) (lf 127554691563656)) (node (lf 6510223433) (lf 918839882334961728) (lf 6510223433) (lf 6510223433)) (node (lf 9298262528114529304756) (lf 5534689829625983565832) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24740957888523) (lf 963870386754863158) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857884217955877012) (lf 7379517376979811090472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 9298167937122211463254) (lf 15101272277) (lf 15101272277)) (node (lf 141304358772929) (lf 6051198665889813790732) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 954848892909928580) (lf 1008922875703066708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980123837) (lf 9371846803936382615596) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 140754333892628) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 1044916484390289428) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 7379508363183486566428) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 108862053597252) (lf 130307900154029) (lf 130307900154029)) (node (lf 774708756574732316) (lf 1107975676206022692) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 4630585349) (lf 918828892922937388) (lf 1107999865461932100) (lf 4630585349)) (node (lf 130304812884133) (lf 7527136360068471586846) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972254741) (lf 9298122889031309770816) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 6125057697579801018376) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112710479093893) (lf 954868679756505152) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220062870) (lf 9298059825442386935848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1024097) (lf 1130517864806744072) (lf 1024097) (lf 1024097)) (node (lf 3178761) (lf 7969930265536739541004) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532423) (lf 1144037459110920259) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 7822230230848925761582) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1130534358420930582) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 1153011674626949142) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 7822284264148849655836) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 1008905279020580916) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 936857584546742342) (lf 69826438094895) (lf 69826438094895)) (node (lf 918820090991370268) (lf 134151559610406) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 4764803079) (lf 107214061289518) (lf 9076734941847163109446) (lf 4764803079)) (node (lf 855780147877691534) (lf 954849988058923038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540295949585793046) (lf 8265105225299742343240) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 135256306680024) (lf 127552476479496) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 96217938911367) (lf 963880284506996808) (lf 96217938911367) (lf 96217938911367)) (node (lf 417835) (lf 9371909852132142661672) (lf 417835) (lf 417835)) (node (lf 193520556769360) (lf 16845471756) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522847) (lf 891790796243107854) (lf 3522847) (lf 3522847))) (node (node (lf 5972860937) (lf 6346436651858344083484) (lf 5972860937) (lf 5972860937)) (node (lf 17248559295) (lf 9371810776238875213870) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 1044917583901917206) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 9371864809538799108124) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 202317522337872) (lf 1130531063778312272) (lf 202317522337872) (lf 202317522337872)) (node (lf 1144021518205829148) (lf 13288128580) (lf 1144021518205829148) (lf 1144021518205829148)))) (node (node (node (lf 13356032135) (lf 963877534721294388) (lf 9002983999846767853648) (lf 13356032135)) (node (lf 1482805) (lf 7895981175048344272936) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 9371954907919625748556) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563640382) (lf 7969930263337716285448) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 1008918479804039244) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 7084369473998944649260) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1130485979774369812) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 7969732111551181389844) (lf 3408175) (lf 3408175))) (node (node (lf 157234323775510) (lf 7895981168451274506268) (lf 157234323775510) (lf 157234323775510)) (node (lf 98531217821735768226848834) (lf 9371909855430677545006) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 13959913552) (lf 1925227) (lf 1925227)) (node (lf 3391869) (lf 747687702660694052) (lf 3391869) (lf 3391869))) (node (node (lf 57727112241189) (lf 6715371534432717832222) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806791) (lf 954863182198456374) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936101521842143284) (lf 140754334580840) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 954870333990141982) (lf 129756331606096) (lf 954870333990141982) (lf 954870333990141982))))) (node (node (node (node (lf 1204359) (lf 1008898686447255592) (lf 936857579513495620) (lf 1204359)) (node (lf 11611234443) (lf 810734799580200990) (lf 11611234443) (lf 11611234443)) (node (lf 15101206733) (lf 9298077853035035983936) (lf 15101206733) (lf 15101206733)) (node (lf 13798732086116386390102) (lf 7674512142180183867400) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10537246859) (lf 1008913531129298998) (lf 10537246859) (lf 10537246859)) (node (lf 7986405415) (lf 8264961092519480180776) (lf 7986405415) (lf 7986405415)) (node (lf 1827027) (lf 1130481580922486792) (lf 1827027) (lf 1827027)) (node (lf 1157564759124213952) (lf 738667309266403340) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 954862087519248516) (lf 1135023667417153620) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12684992669) (lf 954857684640317484) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 10403102742) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 7969930269934786052116) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 7896017197248293535772) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 7822320306140008218676) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 118757658394692) (lf 139104127393965) (lf 139104127393965)) (node (lf 878297595318222876) (lf 8560262117887677497380) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 4630683653) (lf 954857684640227372) (lf 1098997064119550020) (lf 4630683653)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134154915848402) (lf 9372081002112122585152) (lf 134154915848402) (lf 134154915848402)) (node (lf 17249001717) (lf 1153011673687425032) (lf 17249001717) (lf 17249001717))) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 450613) (lf 7896125290236420390952) (lf 450613) (lf 450613)) (node (lf 696349) (lf 1130533257969762312) (lf 696349) (lf 696349)) (node (lf 3195149) (lf 82472901722126) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 6198817663272125448220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 140747891458070) (lf 7986864231) (lf 7986864231)) (node (lf 3490145) (lf 108861718052886) (lf 3490145) (lf 3490145))) (node (node (lf 6641602578041397330052) (lf 9371810766343270563868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614601) (lf 8265096207105371308084) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 954852741669879836) (lf 936839987327434790) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 2617434119) (lf 819754099167117364) (lf 8781623065464292442182) (lf 2617434119)) (node (lf 1071961176664227982) (lf 9298113863140357341214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 9372081006510169096264) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 891787497708224520) (lf 2089211) (lf 2089211))) (node (node (lf 1171593) (lf 1135017070347386952) (lf 1171593) (lf 1171593)) (node (lf 1548459) (lf 6641611587432091074604) (lf 1548459) (lf 1548459)) (node (lf 141302345441489) (lf 1044920335097200652) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 7674737325460087685134) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 7527028272577902870556) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 9371846805035894243374) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1130531060959739942) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178869) (lf 8560181045397803286550) (lf 3178869) (lf 3178869))) (node (node (lf 127005875314855) (lf 1134992876326469660) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 9371810780636921724982) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 140754334384208) (lf 16443662547) (lf 16443662547)) (node (lf 810734798842003486) (lf 15838576708) (lf 810734798842003486) (lf 810734798842003486)))) (node (node (node (lf 9740205152082650513412) (lf 1135006073083625524) (lf 1153049061915164752) (lf 9740205152082650513412)) (node (lf 3557072917) (lf 7084333443002902364200) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332425) (lf 1135023662652096590) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953199) (lf 1153035862943596552) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3557007381) (lf 1144026468625399884) (lf 3557007381) (lf 3557007381)) (node (lf 4362575917) (lf 9297978762848117375020) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1130494775867523092) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 7674593213570546450452) (lf 3277113) (lf 3277113))) (node (node (lf 14966579351) (lf 6641611578635998052380) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 7379517383576880857140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 15570526312) (lf 15906726091) (lf 15906726091)) (node (lf 3383707) (lf 11006410788) (lf 3383707) (lf 3383707))) (node (node (lf 2751766537) (lf 8264898036627138740254) (lf 2751766537) (lf 2751766537)) (node (lf 1504262754050629702) (lf 9298113876334496874550) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 139104664576213) (lf 1130537662861443182) (lf 139104664576213) (lf 139104664576213)) (node (lf 1134993975838007326) (lf 17181573200) (lf 1134993975838007326) (lf 1134993975838007326))))) (node (node (node (node (lf 1335435) (lf 1144021519011135528) (lf 1071965570347876420) (lf 1335435)) (node (lf 15771984011) (lf 9371756724247253647390) (lf 15771984011) (lf 15771984011)) (node (lf 16309199059) (lf 1008911876090347584) (lf 16309199059) (lf 16309199059)) (node (lf 16577880279) (lf 1153002877594271752) (lf 16577880279) (lf 16577880279))) (node (node (lf 112711552835723) (lf 1144014371850010678) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617327796375) (lf 8265006128515753967656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 1130493675550572552) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 1153011673955860492) (lf 3219847) (lf 3219847))) (node (node (lf 5838725143) (lf 1008923977362178134) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733)) (node (lf 3359055) (lf 1153035863748902932) (lf 3359055) (lf 3359055))) (node (node (lf 24741763391493) (lf 7084369465202851627036) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933703852101) (lf 918833285265195060) (lf 48933703852101) (lf 48933703852101)) (node (lf 1135037413930401964) (lf 138004547862596) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 819744752848519196) (lf 1153052357497307172) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 11074084997) (lf 1008913530458210348) (lf 1071984262045827140) (lf 11074084997)) (node (lf 61026049777679) (lf 7822320294045380313118) (lf 61026049777679) (lf 61026049777679)) (node (lf 134154915848340) (lf 9371864833728054919240) (lf 134154915848340) (lf 134154915848340)) (node (lf 17249001689) (lf 7969741112153366380552) (lf 17249001689) (lf 17249001689))) (node (node (lf 9961593105863866925062) (lf 1144019866924638272) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362510377) (lf 954855485617061928) (lf 4362510377) (lf 4362510377)) (node (lf 15101321431) (lf 140747891343368) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 7969732108252646506510) (lf 3424537) (lf 3424537))) (node (node (lf 7896026205551422750854) (lf 6715326497336932417564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 16845668388) (lf 7986798631) (lf 7986798631)) (node (lf 3195235) (lf 129752439291926) (lf 3195235) (lf 3195235))) (node (node (lf 8412526040113556504708) (lf 8265042150715703230492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668971721) (lf 9298122882434240004148) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712696983726) (lf 1130537660177088582) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 1008895937198424092) (lf 7969885243834116915238) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 10134560903) (lf 900827139937992756) (lf 8707908146763358076998) (lf 10134560903)) (node (lf 3691405331) (lf 9371909846634584522782) (lf 3691405331) (lf 3691405331)) (node (lf 8191327264458147414166) (lf 1144026463994495052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037500) (lf 1062924286098440200) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14026907785) (lf 112163272900684) (lf 14026907785) (lf 14026907785)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 1153045214564909264) (lf 738675560569667598) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 8781623034677966864398) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9371864819434403758126) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 1107976778201088038) (lf 7047028777) (lf 7047028777)) (node (lf 3162487) (lf 1153035863883120662) (lf 3162487) (lf 3162487))) (node (node (lf 127005338427527) (lf 9298113862040845713436) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 1130537661385048152) (lf 2007157) (lf 2007157)) (node (lf 878301993499017246) (lf 118760544075846) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 13490004101) (lf 1144013269854871604) (lf 8707908156658962727000) (lf 13490004101)) (node (lf 134702322573477) (lf 7084360464600666636328) (lf 134702322573477) (lf 134702322573477)) (node (lf 12691792317210438565960) (lf 1135030259721961550) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445881521099733975230) (lf 9002983960264349253640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99516339626131) (lf 117660831105102) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074909) (lf 9298023798844391161900) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 118757188632596) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 7527055294175667142684) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575462789314) (lf 9297978767246163886132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 15973179502) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506559) (lf 127554355527716) (lf 3506559) (lf 3506559))) (node (node (lf 128104447402149) (lf 774706002561171486) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 9371954895824997842998) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 1108019659154571380) (lf 16980549813) (lf 16980549813)) (node (lf 783718705078321192) (lf 135254426697816) (lf 783718705078321192) (lf 783718705078321192)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307491728326696) (lf 130857722298476) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 7084333437505344225310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223439) (lf 8265042170506912530496) (lf 6510223439) (lf 6510223439)) (node (lf 139104664461493) (lf 140754334695542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9597722763) (lf 900827140072210486) (lf 1153051262549065832) (lf 9597722763)) (node (lf 1098981675319574692) (lf 8264952085320225423400) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272279) (lf 9298167936022699835476) (lf 15101272279) (lf 15101272279)) (node (lf 141304359002305) (lf 1153051256106614792) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 117110136348821) (lf 138551552344142) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559221) (lf 7896107278036934131756) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 891794094777991188) (lf 3522881) (lf 3522881))) (node (node (lf 15101075613) (lf 9297942725255005323292) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 16846340214) (lf 68726792233005) (lf 68726792233005)) (node (lf 756694358065217564) (lf 891802890871013412) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 1089541) (lf 864785690951942188) (lf 1044949469739221060) (lf 1089541)) (node (lf 11068532865973856059404) (lf 9297978755151535980574) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 8559964864919107715080) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758603405) (lf 918841539252813888) (lf 13758603405) (lf 13758603405)) (node (lf 1107989974220161190) (lf 7822320299542938452008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021966727823514) (lf 137997836648456) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3482023) (lf 17181016076) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532435) (lf 1135030262339436640) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 7084360467899201519662) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 1044920335768289302) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 90170020102166) (lf 3490135) (lf 3490135))) (node (node (lf 95119098552453) (lf 7379562406379015110684) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 9371864822732938641460) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 138005219033156) (lf 8523735087) (lf 8523735087)) (node (lf 900809546141335580) (lf 118758396592166) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 1006706695) (lf 819750800632234030) (lf 8560226107782356140102) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 7896125284738862252062) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426780905495) (lf 7896161336625625464904) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248887001) (lf 108860778528776) (lf 17248887001) (lf 17248887001))) (node (node (lf 11745222791) (lf 954873077803057219) (lf 11745222791) (lf 11745222791)) (node (lf 499755) (lf 9298113868637915480104) (lf 499755) (lf 499755)) (node (lf 17114587295) (lf 738675560435449868) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 118756785979406) (lf 3440927) (lf 3440927))) (node (node (lf 5972877321) (lf 8264852999531353325596) (lf 5972877321) (lf 5972877321)) (node (lf 9371810785588483047582) (lf 7896071250339426730030) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831)) (node (lf 3309929) (lf 891795194289618966) (lf 3309929) (lf 3309929))) (node (node (lf 88859811084653856798556166) (lf 7896125283639350624284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819656) (lf 7379562420672666271798) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1657385143260479568) (lf 972891879123910736) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 1135014318951071772) (lf 1153049059096592422) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 13355835527) (lf 954862087988478004) (lf 1153055658313941062) (lf 13355835527)) (node (lf 12282388627) (lf 7379472340983537303592) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 8265105227498765598796) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 8560181037701221892104) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10134659219) (lf 963882483530252364) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 8264952087519248678956) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1130517865209397262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 1153003977911222292) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 9298113871936450363438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241449) (lf 2056260) (lf 15638241449) (lf 15638241449)) (node (lf 3187075) (lf 9076870023447705403414) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 9298167905236374257692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 8265060179407863906358) (lf 114362968260748) (lf 114362968260748)) (node (lf 13724936101522781798452) (lf 1130537662458789992) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 918821190502998046) (lf 17181491270) (lf 918821190502998046) (lf 918821190502998046))))) (node (node (node (node (lf 1335429) (lf 107213658636328) (lf 134156391448686) (lf 1335429)) (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292552) (lf 7822338327135587500096) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888517) (lf 963877534855512118) (lf 24740957888517) (lf 24740957888517)) (node (lf 1098981675319459988) (lf 7527091329569755938856) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564368585) (lf 9371954913417183887446) (lf 14564368585) (lf 14564368585)) (node (lf 17249050849) (lf 6051207673089068548108) (lf 17249050849) (lf 17249050849))) (node (node (lf 954862087519248530) (lf 1008922871206674499) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058221) (lf 918828887218683948) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 7674737328758622568468) (lf 3260741) (lf 3260741))) (node (node (lf 319523) (lf 7527082315773431414812) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 138001997414468) (lf 139104127590605) (lf 139104127590605)) (node (lf 774704902311346204) (lf 140748494766116) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 1409392645) (lf 918841537910636588) (lf 140751447654468) (lf 1409392645)) (node (lf 130303739076749) (lf 864777995108745246) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433477) (lf 9371909865326282195008) (lf 7852433477) (lf 7852433477)) (node (lf 140204310323415) (lf 90169080578056) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 112711552835717) (lf 963875879145463872) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 9371846801737359360040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794653) (lf 972862740790706184) (lf 794653) (lf 794653)) (node (lf 3211529) (lf 8707836057283482812428) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 1144037463741677664) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1130537656955863062) (lf 7986815079) (lf 7986815079)) (node (lf 3375457) (lf 91269531746326) (lf 3375457) (lf 3375457))) (node (node (lf 99517413499013) (lf 7896071240443822080028) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1135006070466002996) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 1130517868967493702) (lf 140203773485231) (lf 140203773485231)) (node (lf 918841536836894748) (lf 135251071254566) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 1543626759) (lf 1008901984982138926) (lf 1153035867104346182) (lf 1543626759)) (node (lf 1071961176664260774) (lf 1008893184392675358) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 9298122893429356281928) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999036632) (lf 129751499767816) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 783713206178758790) (lf 1008916278633300040) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1414164371881738282) (lf 9298167911833444024360) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101321433) (lf 85221546950668) (lf 15101321433) (lf 15101321433)) (node (lf 3178789) (lf 936826793187901454) (lf 3178789) (lf 3178789))) (node (node (lf 729109) (lf 6641584557038233780252) (lf 729109) (lf 729109)) (node (lf 17248559293) (lf 7527172397661583638574) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 1130517866820010022) (lf 16577781959) (lf 16577781959)) (node (lf 3375473) (lf 140747555242006) (lf 3375473) (lf 3375473))) (node (node (lf 96218610196615) (lf 954848888547295260) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874766045320) (lf 7896071254737473241142) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1990771) (lf 1071971070926241872) (lf 1990771) (lf 1990771)) (node (lf 756694358199435294) (lf 13959299140) (lf 756694358199435294) (lf 756694358199435294)))) (node (node (node (lf 7305658333200028598407) (lf 1008905283517022260) (lf 1153040265822011472) (lf 7305658333200028598407)) (node (lf 3557187621) (lf 8264916056523206393896) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348809) (lf 9372081008709192351820) (lf 53332287348809) (lf 53332287348809)) (node (lf 210015244697662) (lf 8560226073697495678984) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14161207443) (lf 1135019267223158860) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 7527091331768779194412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 738675560972320788) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 8707601874500905631764) (lf 3457327) (lf 3457327))) (node (node (lf 157234323775502) (lf 8264916049926136627228) (lf 157234323775502) (lf 157234323775502)) (node (lf 98530627489893313900199942) (lf 9298167915131978907694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 16846028880) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 8560036937906308562980) (lf 3416479) (lf 3416479))) (node (node (lf 2751782921) (lf 7084306415907579953182) (lf 2751782921) (lf 2751782921)) (node (lf 44535523106831) (lf 1008906378532208694) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549875) (lf 1130534364192292972) (lf 16980549875) (lf 16980549875)) (node (lf 963877533244899358) (lf 130855843250256) (lf 963877533244899358) (lf 963877533244899358))))) (node (node (node (node (lf 1335431) (lf 1008898681950724136) (lf 972886377069330500) (lf 1335431)) (node (lf 15772000427) (lf 7822230222052832739358) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 9371864829330008408128) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386390070) (lf 7969660047360073564168) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 11610988683) (lf 1135007172595253302) (lf 11610988683) (lf 11610988683)) (node (lf 7986405399) (lf 9297978760649094119464) (lf 7986405399) (lf 7986405399)) (node (lf 1827019) (lf 1130484879457419272) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1144030862041055299) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1008900880974069804) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 16845553686) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 8560226080294565445652) (lf 3211591) (lf 3211591))) (node (node (lf 1466531) (lf 8264952078723155656732) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 8265042163909842763828) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930598604) (lf 138003205521476) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 810737553593761820) (lf 9076770951952484466724) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 4630814725) (lf 963864884029186092) (lf 1108004263508508740) (lf 4630814725)) (node (lf 1062952877763674252) (lf 9298023791147809767454) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 118761551708308) (lf 918844280381472840) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577896681) (lf 91268592222216) (lf 16577896681) (lf 16577896681))) (node (node (lf 43433863667727) (lf 1135012670153392192) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362526761) (lf 8265060171711282511912) (lf 4362526761) (lf 4362526761)) (node (lf 1024077) (lf 1130534357481406472) (lf 1024077) (lf 1024077)) (node (lf 3162383) (lf 1153003977508569102) (lf 3162383) (lf 3162383))) (node (node (lf 963870386419851410) (lf 6346391615862070296604) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 819750794927980590) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 747687708499165220) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 114359276273686) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855906) (lf 7527172387765978988572) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906183) (lf 9298113875234985246772) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407344877742) (lf 1130531063107223622) (lf 131407344877742) (lf 131407344877742)) (node (lf 954848888547205148) (lf 972868784883269670) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 4764917767) (lf 864790095440904244) (lf 9002983994349209714758) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 9371900839435329765406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 954875276826361932) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 936823494653018120) (lf 2056435) (lf 2056435))) (node (node (lf 14026924169) (lf 1144024264971190339) (lf 14026924169) (lf 14026924169)) (node (lf 1548443) (lf 7822203208151649861676) (lf 1548443) (lf 1548443)) (node (lf 15101272273) (lf 1107970729880502284) (lf 15101272273) (lf 15101272273)) (node (lf 3326245) (lf 7969885230639977381902) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 7822176177757792567324) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 918829986730311726) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841)) (node (lf 3195253) (lf 1153030366324899862) (lf 3195253) (lf 3195253))) (node (node (lf 127004935774343) (lf 1144000075715428380) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 900819986267308086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662515) (lf 1130531064315183192) (lf 16443662515) (lf 16443662515)) (node (lf 878300893987373086) (lf 15972810820) (lf 878300893987373086) (lf 878300893987373086)))) (node (node (node (lf 11342520455) (lf 1135006070465912884) (lf 1153051260938453072) (lf 11342520455)) (node (lf 7852171301) (lf 7379481348182792060968) (lf 7852171301) (lf 7852171301)) (node (lf 6510288981) (lf 1144030862041055310) (lf 6510288981) (lf 6510288981)) (node (lf 141304358887615) (lf 8560262102494514708488) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5704491029) (lf 116553870327875) (lf 5704491029) (lf 5704491029)) (node (lf 4362575901) (lf 7379562415175108132908) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 10403086356) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 9932668948) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140077751713934) (lf 6715398554930970476572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 7527091336166825705524) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 16846225512) (lf 15906726059) (lf 15906726059)) (node (lf 3408255) (lf 108862657576996) (lf 3408255) (lf 3408255))) (node (node (lf 7046766629) (lf 9297915704756752678942) (lf 7046766629) (lf 7046766629)) (node (lf 1504246261309030414) (lf 9371900852629469298742) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 139104664576181) (lf 1108016360619688046) (lf 139104664576181) (lf 139104664576181)) (node (lf 1135014319085289502) (lf 127557845188696) (lf 1135014319085289502) (lf 1135014319085289502))))) (node (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1098987168514752580) (lf 1597579)) (node (lf 8633859947400709554314) (lf 7084369466302363254814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 1135012667535769664) (lf 14295916691) (lf 14295916691)) (node (lf 16577880247) (lf 82472499068936) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 1144014369366499382) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418967) (lf 9298023796645367906344) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 1130494775062216712) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 9395798028) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 1135024762163740739) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 936833944711200790) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 8781623037976501747732) (lf 3457359) (lf 3457359))) (node (node (lf 88255274378863047984037892) (lf 7379517370382741323804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 7822338320538517733428) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413527748780) (lf 130852286480452) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 819740898585133084) (lf 1153055656032239652) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 10000375941) (lf 1135001675037114412) (lf 1108013059601662020) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 8265042151815214858270) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 963880277192065096) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 8560036922513145774088) (lf 16577798361) (lf 16577798361))) (node (node (lf 9961593105864873598986) (lf 918844288233209928) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 532533) (lf 963862685006020648) (lf 532533) (lf 532533)) (node (lf 17114603743) (lf 140754333794312) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 9076536752677232869390) (lf 3375389) (lf 3375389))) (node (node (lf 1543675913) (lf 7084261378811794538524) (lf 1543675913) (lf 1543675913)) (node (lf 17114325175) (lf 7379562416274619760686) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 137999715696676) (lf 6912794663) (lf 6912794663)) (node (lf 3309923) (lf 130851950936086) (lf 3309923) (lf 3309923))) (node (node (lf 1368103) (lf 9298059818845317169180) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 9371909858729212428340) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976937) (lf 1107994370387132486) (lf 7449976937) (lf 7449976937)) (node (lf 1008892084880957468) (lf 1153030367398641702) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 11208302727) (lf 918833285130903604) (lf 9076843028238220197958) (lf 11208302727)) (node (lf 7717969971) (lf 9298167906335885885470) (lf 7717969971) (lf 7717969971)) (node (lf 9076798002144061571222) (lf 7896161338824648720460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719085) (lf 1107960283043233800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1712269) (lf 954875276826345507) (lf 1712269) (lf 1712269)) (node (lf 1564827) (lf 7379508371979579588652) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 747682759824424974) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 82473304375316) (lf 3260711) (lf 3260711))) (node (node (lf 1279055281468375052) (lf 6420241642551826022428) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 97926681115943860034904130) (lf 954858784151945262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282128667113555558440) (lf 1130538757541249062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3252619) (lf 8560262110191096102934) (lf 3252619) (lf 3252619))) (node (node (lf 6715398561535624495238) (lf 9371900838335818137628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329415253) (lf 1130538760896692312) (lf 68727329415253) (lf 68727329415253)) (node (lf 864777994370547742) (lf 127556637229126) (lf 864777994370547742) (lf 864777994370547742)))) (node (node (node (lf 110512261111941) (lf 864791194952532022) (lf 1153049062452035672) (lf 110512261111941)) (node (lf 103915996881045) (lf 7379508369780556333096) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509781) (lf 1144037459110920270) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445881521099197104318) (lf 1153040260990173192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117108525670547) (lf 123156241842254) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107765) (lf 9371810775139363586092) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 972862741596012564) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 129752305074196) (lf 3375425) (lf 3375425))) (node (node (lf 1581215) (lf 783712102304301084) (lf 1581215) (lf 1581215)) (node (lf 963880284776317062) (lf 9371765743541136310324) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 16846274670) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 129753378816036) (lf 3539327) (lf 3539327))) (node (node (lf 128104447402121) (lf 7822194193255813709854) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 7527172407557188288576) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547861) (lf 1130538762775740532) (lf 16443547861) (lf 16443547861)) (node (lf 810740302842593320) (lf 17181638744) (lf 810740302842593320) (lf 810740302842593320)))))))
set_option maxRecDepth 524288 in
private def p29128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f28f6c5730cbe165a3a4c7490d6547ae37184e70dfa1d028c7c06b231d11661ab806b08b20e0a39ec1ef009614f439e51e983fe020a8f3c517086217aa35bc7670d6d479601d80828eeb05cc09a46f78eea1bdc16751e387e6475c8f0c53707e60dc21c0c3570a8a0eec1c0472783261c9a39ed1670ba2186439e86e2a3bf18ac15551c980b247228eec3090461476e3158460a3b30dc48ebc0bd23ab1aec38c51d389d616da8e8c49d092e116a8e7c2e30499473616a824ca3970a4c0e451c9a34e468c8b3c18f22cd463e2a28357076e463a8e3c45522ed471627b84f90049470e1aa829b232646b48d1d1a30e35446e1ab8543076e446a8e0c61b0a0946fe02691a68e7b1bf43b147118ed21cf427341e5832607922f2c02d085646642f286a18d421c423aac7550ebb1d9c3ae51bd803602ca8ddc18f0096459e29e9166a37315cc2cd51b786a600b41b251b58ae616da8d9c5410b6d455610d82ee8e1b455438651b182c6044a8d7c02d233146b60c7853f039146ae38d91a3038d46a60b0803f226d469e1aa853b08820dca8d2d0d50e2d468e39686e0a343125c1f24363805a0d8a8cfc5490c6613ec2de519d8abe0dc48cdd1470e8546661a9851708560d92231c173026d1186230849508c5175e03685d6a32f106c22f5195885a0d923afc29b0ebd464e29d844706e505d60ba9176a3231cb4358518980ba020a156c54f00c20e0a155c2ab05b60ab23afc18f23111b7636e86bb8ebe1aea8c7c4550705463600680090265462e0048134a31314cc02a81c886fb0d5c1be428f80ce0e02145c28f05a60a2a8c3c331230b19bc8c1d0a102d91c9e036872682770be417982f515d104de09d8015026d4476312911ca303064402081b48b3f039c085459d8b3e13ac2ce517f88220faa374c7530dd145f6298855ea2f70844121517986760a928bbc0e7026942be85782428e931bf43a4419f831a00c4111819ea2eb039c0885173820e0a228b8cfed1fde16fc7f5516f8326079e2a881e6a2db0cd487246fb8efe0b3c38486faa2d710742ed47578ed21d5a8b4c195042a009238ac04d0e29459e14a81c8a2cb005c28251638a7e0dc61aa8370a2c30d5402c8372a2bf1b4c3acc74d0eb1457613082eea2b70b5c1748230a2b3064c2a68504a2af16ec35651558ed21aba8a9c5bb0e851c8e8a387228e2b0d541b880750e2a1d9c3565151875a0e4c655514f84260932683c2751a0d176628286570bb2129a8a6c18d21a6068a8a5c2f90cb945261a9836286db0d541b651478ece1c528a2c4a507cd450e14a8a8ca28306340cf513f85fe19722eac6570ba944f61a9850d073e0d8a2eac5d5094d44ee28683a30abd44e63048664a26f039c0865135898e0d1433f51338caa130c318867ca2630ca408d816ca25f0cb405b816ea2270c84889468d8e6a1cdc38246678caa0ce425f868d0cfa152418686670ae60452895c4bf225544b632985fb0cd144ae32a868d22530ce433f512788961a7635286c6822b194c33286670ba6148c282410f821e003408a469b800e1a7434d438580d60e12892c6550c3619f424a85da8ecb427c39746bd8eca1af21c2c35708b2153c1c2512386861a02890c52103fa15aa88fc50f033d44161ab9104a23b0cfc33d511b88a60e0a880c0050002440288cc26905dd445e301864ca22b0984153511385f20d2a888c01b026943fe0aa90fea21f039c09c46818caa1a0237ac74d0de90dfe1ab837e8eb7106c25346a18d421d6a886c6d10e89442e39687108da31da4368437f88aa0ec41bf51098766441e2a290f0a20b11541d88382a20703a417746d781ce010c14181108d471a8c36b408982b60222880c50d0abe43341b250ff894e0b640b250fd86ae0dfa878c357070143a60c990e88baf0d5c878427d84fa149c2eb860ca1d307942a3855307951b0e87486c2a1f7168412950f987ee43de35386c8a16314942cd471fa1621c7a87ac5730b6543ce32a81e70a9a154434050f18aa60e02877c55103c943b60c981e6a1d7039c099471d8e3a43a63ba872ea1cf041407f8024a1cb084c12950e386ae0e12870c3570aa60e1286fc1930aa6079a86ec41107cd436e344868b0d0630c286cc7750e39435e3298666a1ab1da438647278aa60792353c6a70e3d1b9e3b786e68e4b1cdc39346a58d4a1c92869c7110e5a1b52868c569079d1cae38687690e5519ee32a867aa19f0014000850d06c6157c866c70d0ed21d12865c5730b3143263b985caa18f15242d950c58426093a0d4c2130b2606a411950c389ea13ec2d950c189d213ac2d947738ee61dd43a750bf8b961d463538750a17b0abc1718256a17706540cb82eea173084c11b50958b4a425236cc6d90ece1c2a85bc653062e165433446c18ede1b0285ac1a5061e08c2859c35906b6129a39dc2610e0f084c18782ee8d57160c2e5874f0d561c741fc45bb8ece1b622dcc5b909e616ea354c6a90e0d1bce35486f28d331a6439d84e6a15f42bc33850b18ea61dea857c77b0ddf1d4c37746eb8eea1baa856c41b08711db63b7876ca1571bfc854c7750d85429e2d290a58662428e338816f21431df4365c7370d95427e3ba8772a13b0b4c153509b8ef61a9c38f83f8a1330c441435097861e08ca84ac3250ce2424e1a590918ee61dd437f508f864605b2846c3d107c9) (ReplayFast.packedGroup 6 0x454e04283dd22a548961998350a4273df491284df00a63de41f7802f00be0e1c29883710e321aec914854d0102036c0f1823b242602f2914cf79244f170c7c0521984c20a12905c55103c503061348514809f3ca474a804f241502fe10d85048007030400180bea33b14c4286919ca3c313cc2cb402f9d7600bc7b541198c0610d2017d2251ef2137c1c3802f1e4e3dd406d91e10e2e063c02983ef06aa486474980850066046434d402fa3c21c5c0c7805307de0d5402e80db24323a4c0b3808522ee04d477480e5005d48967bc84df1eee0eec0308f7d0b863afc7c0522382ce486e265818aa39710d408851a5867e0bba776d0c30c653bae02e91769d7f152c871475380aa472a26fcebb234a017c3b0875309be3de490d81ff0a8e020c0f18027007200ec11d8f2b1dda0fbc77581431d7e3e42776cf7909be1d4c8d2805f0ec2486c0ff8083004e00e42a381e304763cac01d8aa51dda19141459222a2a702f48a98360a4470b045c94f2b9e563ca474783ef00a602141ee9221a44202f290dcf7909be1d4c8d28f27009e017c3b08f7707de486a90fc10101e1486e7be853101b60dc4749871721aa47247ba52178a16157a8e4c033242d469626f91a51e4e05248d18f7aa357145c1b251a59d761d4c7bc8f6d040a486c8798aa497af30fc08f8bd6a2732aa408e89f09ddb05040a48eec8ea71d4c89c91a38c8e3e1289ccf6d22723de23a9c7531ef10dd638d811d06e9466e5b08123166d3e560198531242e46941b94f8b886e1da624e83e68ea71da403087531f163e241cf8f94a17b07fc2b54f6d80c243f275ec0610ea53ae626381769d630f4c0444e91867642f235cc69f0dc1137e7bc805d1d72003401380390076466c8d1813502ce472490f80bb1d62053c75e86471d8102ee1f78053243202ec877854703c608ec06086b90d76435438c837109be14ec7c68e9b07ba452205dc05307de3a447b691ab010a02ec910c6b90d76435438c914909be0dc290fc05d23361d4c7bb521d8a3a15aa8d1c05d23361d4c7bc87690c8e3de47c983891f1d466e7bc91a323363aec90dc3ef1eed466e8e4805d1d72003409a8f7923362a940bf82c31801486602991e10e321aec05d9213810a3a4a8e4c07b1d7146ae74883dd1ed9468e02e90fc9f170ea41ce8f8aa32b42a40b651938a620dc289cd1ab1eed3ae602e8f7921fa464c75c918903fe191c89c8ebf232a191c0f4921305223dcc8b191a3235946561f78ec0a273017487e8ebf07123dd284ed09d06a13afe3238f929d733de48c9805d21fa020c0f481ff23fe465489c83ef1d7a3ae48e48ebf0c763b028ffc7691ef1464e02e808300ba43f48cd91ff1eee07a48c983ef1d75485e1ee913ca3ff466c02e90fd040a44e48ff91770e7e05e490ad137222e167a8ffd1ff07de3af40a78eb0a27330fc89c9177030231042388f7aa42704dc5eb817f057230028ffcf91029e3baa8e1c2b916f5466e8cd91ab87260e247c5519b80ba465687e8f76a3273df42988f851d76190c0298f8306e2466c8fa402f805e1a6a89ccf7b029e3ba2895c5670c7e19142ed8504812b0254012511f8a8243d236ec0bd0dba071a879cf7d03e23daa3b7c54d03c51da63b48f9107123e223b4c39d07223e1a3b3c291026d1d862a983828ea715141c14427a166109a2f2c3a50bc91d3629991fe8e9714dc8d54741832643ca39fc06923291cf614a873c8e6f01648e1473586aa464a396c18d223d1c2632991388ccf199c89541a3831a068a0d0c18d03410d7e1a9835e86c30d4c1b0436786a60d9a0e5c18f03950dce1aa8372838f063c0e3436f86aa0dba1bac35506e91b3638486cc8dfb1cdc39a46b38dfa1aca34fc72d0d3d1c6e396871a8ae31d4c2b842cf8ede0b3a37cc74d0ec11ad63b486b4800f1d9c00345718e9615c2273c74109cd1a5e39f84e6859f1be416740078d2e001a34fc69f000d478629f805907de0dc28dfc05323c146b602c91ac855b0d5c156516b873246fa147c357051d145632b916a833f14540cf516380b2458a894c65522510dfe035837ea20b01ac88251218a8e4482078c15901e1176e32b85da843f065410f46798caa19e233ec6550cf919fe32a867e83c7064c0f141e1832607821ebc35907ad05960aa8164837b06440de41bb832206ea0dbc191036d06e60c881b883bf064c0ef457d8cb215f2332c6530cc9198e32986628cc3194c330438386ae0e0a0dac191036905de0ab81768cd3194c33450ef80d243ba22cc54f08b144ce19f9132a26b195489a50df80da437a908c2e305ba0a9a907c41b08b5454e35b870aa19b0e8c86642398bf61a520e4c533031e454c0e44235846a0b5411c520d80c243c2905c0850179482603092078a9643c2902c3b906ae114c15652038ae6165a39dc33b0e7546560739194a40309b408846e38dfa1b8a8e5c1f1239546561518138a277130c89150cd806a44ec8669194a3ff07c48b39153a2a6157a877c193054643ba5ecc297088e2f628cac3530a1a46528fcc35523f1109e2ea84a701de109a1b2c35306c947f60c781c8a397063c29991caa357063c8f0823d2355079e03481930546079a8fdc161021547e6221837286c70d4c2868362a3ef019c87151f58a1645f28f9c5730cea16ca8f8c7470d631cb43588074a1c301b487051efa19a)) (q (ReplayFast.packedGroup 6 0x14d66b28c39194220b46b883a5004e003c008819f0a3a332c6b6914507ba4b9c29a85730adb14142cb85cf0cb617bc6c085170bc914d66b88d6506a6147417284a11afa3624320863b1b0210d42ed8d850a2e10ac8cc85d10a0a14d446f870b0ada1a62973cc3901c60ba416f815b02ae15042a3824f019d30e653c81e9033e30e48f7c82d1ae130e66b2803b19ee332c2508467085a10dc8f78d6d228a0f741ce807d187147be233851d093612841e0856b0a8a150c6b48d8508b60e2c2208c4694f33594013819f0a3a0ba416b882d1ae229e42b992e7194200f401d82311a7633dc2cd851b085a0f641b387130d4647ba973c82d25cd4ba60a88ca094f320b453c8ca125cf05446b850bd829a33da53cc82d1ae235940cf851d094200ec67b8437085a4b9c1e08a790a8e42f253ccd7d05d20b7c6a2824f01ae338411e807b14f14b9e6b2882d1ae200ec67b842d094210dc6658d6d228a0f7403d8ab2a5cb15cc895856aa5c7191c33252df852a29ea0cfc19f1ac920b63238d88833f332c6bc882d033e088c96f8d3a833f20b40cf92df807a010c6508967829633da0cfc4a507d2332c6bc83e10a2620b401382d705d208dc4b38ca11a760f8428981f5033e29a436a820d221645241c3838f220e35a24b3cd3b02aa259c013803b19ee03d40aa81a30daa442c96f8366a5c30ec490352df81ee259a96ec387075a48d46da52db9b620e946c652d981aa094a96bc54703c54b5622982a8a5a3056c0ab80ce905b0b5c1748237094a35e466592d107d234ec111882d07c23592968cccb1af20b5c1748237094a05640ad8191105e00941f48d6503d20d5c1f08513006635a496988bf229202043898ca10d664b42969c38d071e35d41008ca0905f05640ad81b9032213bc012482d82b2056c416882f0049114602684508e931d2403a52d1809a01d2967c11d02d54b363398299047d1c261898708a597148c21a52c9898a18ac097845ea58f19642bc84a6a58b06540c9824ca5870424301843ca583049c0968024a57f106c2408436a57b0864129460786b20f922fbc5f70c0e141295dc3cf078e151487152b98d861332056c0ad02c94ade24e849708bd4ad68138e6f071e411a959c68f0bf64ac618c8664a55f169c80352ad839a080a955c2f5044d49be16a82d1039e49ba954c06708c94a9e1a182558c46130c33e425184aa0b7412852a5839a0aaa951c33b039a4a86908824ea507160c941529f8a4206f294ec40125054246848866e83c315440f0529b884603c294cc30d21ad090e10880b704854a5e2d39295866219c284dc5a5213649b2379c2430de60fe287dc0b521f54a4e3788242a52314940db528f8c4a19f2378c6cb0de14a3629385250cd1089e1088226a5170c6486b52898d1e4a1e2fe8664a50b148c8dc5283864a4322940c57f0cd11a7e0ec91788d2f1a7c34b4725864a19ba225c725089549e60509278a4ff084c1a18252a4fb0cc4936527b8b4e19c293cc097004949de0d28202a4eb17ec3b95273822e0aaa864c5a521911dce18b868f0cc9171e3b985c6a4e30764937c0c7049949b62d2867082e302dc0b8526b8a4a06ea934c1a5050d499e0328024a4cb169c8645263815208da864d0c90ce1498687b83f89ddb1524776471f8e3e0fd292fc5ad0ce149761718232a4b7106c21a525985ba08ca92bc6130cdd495613986f6a4a703241295251a1823ca2927c54703c11bce37987208e4b1c943be524d8a9e4832925c527036d492611882170b2d06d602181b4a48f045c30782a8a48b073412652438a4206da920c06b21f948fe290923d807a06e275ec3bb1d7948ee01b922921a6466291cc0eb004948de29f81c6817b019405e477580c61dd291ac067240d46ae21891aaa4671ac4370405780ca015a3a4c7490abd1c6628d8718a36300fc8d852318086149c14181ba88a3143403a91910e8e45f2227c451089e129a74bc03f02c246a42cf842904da3a5c1b2522f89624522747c1fd1d1d48a613b9228a45b01ac883522b8a364522900c5452401455e29c802922ad48a628c81a08afb0f442be522184c20aa2909c067220d455e11e807522ae071a900c3b3051d47e62a981e2a3df00d413a81a0a3af11547b6510d806e0e340d0910d22f94756130833b0551469e27490f0a2a700f40414f9789d206e27c6c0a907d53cae02f80829e5315042b54ef18a4206e274dc0370a363a5413a8e978e261a8c0d04e95885a0d92747c5470a423a360f281e303761cec0dc438180c20e023b7c03d03691c6601b8365034210a490046bb8a6607cc0e344df8a1a47bc8e440bd849602ee2a690ec80af092c3b7404f80ae47e2017c5ef0a09000e75d802f242607fc02f80db0a8e078c11d84df07760f0c1c38f7924520fbc0298003009e02ec74b808507ba00cc91040bb80be07fc2a381e30476036c1f7804f0176052474740bb80a60fbc0428033017a3cac35d84430e320dba027c0531e52013c8ea836e800748a40298f7907de00bc90981ff00be036c2a381e30476137c1e1838721de000c74b8f97010a14ec8ec400380a60fbc74a8e8d22ee059c00180bb0d7600cc38c91a71d353a36746805307de021401980bd22a61aec2168719234e3bc274ac0531d2a3e3404291d7234d3a360a78e8ca453484c26f83bb1eed3ca67c484431e51) (ReplayFast.packedGroup 6 0x18c0328045094a024c01480750d5a451c68a87351b09048685e8dcb073636b2049ccd51986332466b839b0e6d01be0148120800f455c6b4800722ae009c02284a51aea0e6c298806f00d2048401480750e2a1abc356919121aa1ad48a3874719c2009c0348d790a4a005c004801905ca128404283f3031a34ac2b9854d22b216dc2d981cf037606e4110809307b2165c69a85f70cea176a0c6c0450e6a06340df85511af2367c6d291f31b5106360df8531003214348a483d90aa212946bc9217033d04860a28cc280df29e41cd8531004e011425280750d5a451c1b9843f0b7601c403781571a8a1d9c8d640b98a1a4522003d157004e0ba416f8a771ad2456c11d824d03b201a40e78d7506aa009c02284a5105a01d435686b7228e14c41b9818d19ba331c6878085017204840918801000d06360138045094a01d435691470a620dcc1aa86b70d5e06346708ccb1a2a021434d81210171456e4169157094a456c53b8d6919c235d46be852d07e61c528add157105a456c0138045094a35e42b98a771aea359403a850d0d5e43548a485b707b213a48dc413d827a35d20e3c539038e08f467051579aea332c013806719c201b46a28045094a04f48ab8d7d05be009c03382e900da09346bc92dd8ae64b6e2a585b6894b12946bc52d383f235d2252c4a519424b4c0a28d14a5a712940f492d323f23284013806903de35128fcc04123f14b4e2528ca103ea34ea968c6a123cd35766ae8dcaa3f3149411781b8a3df01e48f144a581c2036c252519b847a0fcc8cd8a089abb35746da45d387e6174a8f6c15902b613f427f8024a3c7036c0134c378a9216da252c4a507ce009c02d80611ada33846658d651ad20fbc61b51d9807604328e2c41901be0fa28d9c0df004d45160ac815b032601b40124c3787ba0e2403c8c368dbb08f429c83f10db9433e0638026a17b0e5496e482f808620ba702c54f07052a966b683ed1ad129de6ba839b1ad127c65528a77016e27c2700c06d23f11ba637487029bfb147400b801905ca12842a092e49bf702d40714df78c46116a6f9c4db0cc936661c9839f1b1936062b991b29ac31a0c3324d5d8712366261cc2e905be30e2667c51d0ae6237c2cc4cbd8bde176a61cc24f25a129e6014802d199d26de96d8399071e365246fc2d70b9d20b60158029198d20262a085b28e27191c65e46a38a9247ca2e9c05323b115462a8854d0a9235722a8cdf70aa2355a297c04d06e50ece0ac8155008604320cfc19f1be637f48f98e00833f148c0cf8df723da38120cfc5230ba618d46fd8d61022715cc8ac4027804e4ba40898d75004e332c17482d7033e14bc0c88193046234ec6a282050062143c0fb85330766157c3fd8745012243548a48d648a5f044c6ba8027033e14bc233815902b600941ab86a30d6703841e246a39aca044c6ba8027033e332c25280e11ada0f9c1ee88be8a5f00f401d8d651a7633dc0fb8e9a876705540c8878703da34ea0cfc3a31ac90126297855e804f044c6ba819f004e07e4650803d0765009e0898d75004e0124650813d874e359203fc4f30b3501266b2839f01c235b2013c1131aea067c2f28027199612940aa8049007a00ec0708d651a7633dc6b683e723920f7438986a3034203d44aa807f136d01260898d75033e009c6b88ccb1942012409e80748bcb14346b2456d835e08c209ed1910e8e1abc86a8d650a1a47246b6855f0a5a14c46be92e11ad101260ac8157009a012c0248d691a8a34542a9910508aa04f41518d651ada36141ee852f219d0ece0fb8d3a833f056c0ac8d710ada00941ab8d69033e044c6ba8d65071a0384650804d0a1a332c01983b308520d9438986b303f201d21d9cd710766067a2b6c19f1aca044c6ba8ccb05d20b5c0c882310ada0e9c0708ca08adb35d40c88d3b032635140f6815501c2081c40487fb0f0e0244209880a876705640aa80e11942052c0868cf6833f067c0ad81590766009427884ff05ae0ba40c882310ad90ece6b681131aea332c0cf84a505d20b5c1ab84ef09fa35941f38d6923920e7c298870f21aa1d643a2859b0b2e3624118865b0cbe36041d981e9242d0ece6b2850d09de06ec13685e70c7a17446c241139996067c252815902b60ecc08980251aca17946b683e707ba47bc6b284fd0a3a12842338d890b2e197c6c084350856238a2f2c15b02b20ecc08980250a6a067c2f28d7101c24ba22f2c3571ad2359427e851d05d20b5c16f82e5077a15ac32286470c7e19946c28599046244849698d45054e0a544434113833e147417482d7032213fc11881131ae216642e7c64525c5044e1d9819f032635140c88d3b05ae0ba411884ff0a3a05640aa82df05ca16642e786650c6e17ec2fe82a71b0a044c14a8cf704ea21522e7cd6508ce064469d82d705ca12843208d81086a0a1c215827710cd15b68a2859a8a6b05640ad91c48767067c28e8ccb05d20b5c008800f1aca29e40f48c39194220b46b883a50a6a173c1d984f30b3608c402190bc876732846b28d71074a173c28e856b076615b46b4857301b2179234cc3a50d5e1ab486a9147235e45ac6c086371b0917960268ce1010a17922e7c51d0b9e104c2b545e599c20ba416f8d7d04a6478c0f1823d1a89173e17482df0a82151c2a28d7d1a8a093c6b4804b25a23384042823d23c5))) (q (q (ReplayFast.packedGroup 6 0x46f630081ad0515456e95582f50dce456a8d8d0b30229079e0cc8286817b079c05e8d6ca35f073415351ab9002491c0b6519d893a0fa28c8c1971b6143ee94a90fb02dd463e32c821705dd45e618781b122e7180414351658b060844112515b8e020d2a8abc1a5040945160ac82630e0d45062b286010c9944f608180aca27701a40f1513981fa040c0125127a1560d2a88dc31122e5443619083231415433e2b982328e830c3c171827b0461079e0f3874100ca1a6a864c4e923a502f605e874100d205da85ec2e305aa0ba405f4f9585c60b541434eb997f204745124e9584ca176a4f8d2d113e137f61438289008606e241ec839107a1412589c583162537a613285f32249372e25b84bb139136fe187810702ca08bc1454db58c4644ea6d8c263004936b630086489b4b0c3c38390bb04ca141268acd150869367e897832d252536660e780cd04a102fe85d80bf05dd3656191831f14493636190831f1675361613282ee9afb0bbc85d82170a0935e60d882349aeb006c09c4d71879e0f1403090e2986f1c5461b91349adb131c1a286809ad3041c0b24d658b6214126aec41d0869355e10b857c9aa7123c21e4d4b862a02c411b4d458b5e15f269dc6a9069534d619e82ee9a57048c0b64d15893a0f9267bc30f020e3386058816499bf123c083843c99bb06b41064cd78a0a33540ed82a68e23098466145df8bbe1c4266ac61f0c521412667c1a504191b7619792648c370e3430d405180a21b7228dc51b2219137e1c984de99970e4c7ca4cc9871a4672416c6031059331e197927a86e70dcc6ae4cc3861e49a201ac0351d2930e619592568e270c4c3894aa5806e48aa53cc059246d29de1d291ae93e300d48d54967840248fa3b0c06d0ec1237e19890a9213e20040b6860f022e117a426c4072191212e0828164905b09848b94801866219ba3b3c1cd22f11d7e25f833f0cf91cd620387348e97449c0b6474785ba0b441194737823a05b239ac47109991cb619d92448e330c949324715898e0d1433e47138bfa198a35dc2e305a606941194087849e094c04392668d6f0c3c92e82868d6b165486b46b18c42470234dc3451d711a6629181128c3714c4286917d005a1d143a190d5228e0d942f2c46d0a5d05ae87c816a82c700fc0b191bd2361154686a86d10e3114d602e910e812705640ad8092894b15cc0e4c54b0b65033e14981c880df17ec332402980c6033a003c007194201bc8f1806101c200a41f1c3e31b6236b41ce8d8c87c70f8c6ca83911b210f8e1c583891b8d01be01484a523c6126c250815700c201e402e807708ba44e468a402980de00a403091e286eb02a42cb402980de00a48f143739b3236b41c68d90805303840148373094a0b7c02f82e900b609340ab8d691ada33841c9807713e100a60148d7486e747bc03741c780b21d2a037c007194100a6003802907861c4a014cd790a3a001c01485470ad607fc38940299af2147403785410052333c2b58027045e067e06d820280df35e428e8007094a01ba0c6c0370a364502037c2e905be093c17284a1194235a46be8d4500de06340138c39007233848f6853507e608f42b5884b109a44aa0c6cd6900b235f40ab805b00ba33840e38d1507e608f43708375141104f600c916480df14dc29f8d568053005c00c851d0ae6150428285b309360b7c17284a10c3619f432085da800f35e400380291afa15042b9806f1ad204f4252849b05be35941b98d710b6618fc323867c805300a40c6806f1ad204f42528537154a1c520c6c06f1ad204f400384a51aca06341de8d71005a067c6b4418d9af2001c6b2802d00de35a409e804d094a06341f1802700ea0dcc3568d71228e37f46be91bf01b233820c6c06f1ad204f40038d65094a06346b88373805a067e026869900e9063626b8418827b0e3c6b2406f831a01bc6b883a51ac901be0c68387027a01ac68a806f000e15140ac8155027e33dc086848306f9063609e806706ae01bc8a28d450096001c2528d79031a35c41db8dfd1afa071c37080290d61063609e806b06e504f61ab806f228a001c2528d7902b2056c013802523da00a46b2813d031a35c40cf8373828e34520cfcd711aca064469d851b004e3a6c74b8cf6831b351416f82e52236463c1db8d85055e345414d8884827b14741d083a51ada35c41f188df0b2d01be004806f004d048606980268167126c16f86850cfd001e09e80071ae9024e0c88041004901be01f8966800f001c014806f008200fc2528d3b1aca179467b80d319c2011c03a86af21aa1b44090836480df001c01480b301260d5c8a284a5033e35e435790d500dd02ce0498357228a00a400384a502aa056c0598221031a1cb436a9191033f01d4025804701a6337a0c6cd7902b60554059822f1a75048607c81a0812712946b4804d005201d48c887470bca45f2037c3d907c635b489e8d64805300b46b24007804e001c0328d45004e001c014915714ee35d4031806f0a66009c02284a500ea1ab42dd86bb012635a42d487148127009c03181451a5500a600380d91af215cc013800700c601948ab84a50242433c0148db51aa6349c39b8c371bd100a68ab80070242009c02284a500521b848c88a7900e900a62529157000e04848678d790ae6009c0318065186e00a46a58d1b0ebe36fa014c027000e) (ReplayFast.packedGroup 6 0x1a029fbcbd31a5630b29fac193040546968229069073639b2316c33f0c5a4e8a7b7c2f705ea0be44b84e318caa09848d24e2d9c6207e40f88e2c9c6338c40f581f51c5938c67b781ef1c613ea69fa8fa903f238da9fac1ef03e239329f9c06300ca4bda9f8c4ad095629229f7c4ad095630526d8d0bb1b620bba7fdc23d1ff5318e25684ab0952318a9f6ce4b02963bf29f5cf391c9604fc77e53e98dfa13326bac0131ae943ee84f90a904260cec87d53658be24d9298cc34526314f9e192832314c14f960c18996a7c70cb439b5335a66a1dea942d2b1250a4a2a9f0c211047d4606948918107d54f7e0cd8f84a7bb096c9dc4eb98a3a148c3244a5994b23ae29edc51d21954f660e692110e594f5e7f982951f4943b603490eca7ab17147fa51b1868a055432a8319217646c29e9c1970042005c09a82aea7a316442fc8662a79f09dc13a8f02a633055c32a90bb26314f362bf8718a797066c54e4ce184ea3e12425c31519c102ae18a80ab109519ce0b2923104610cae1958672836b492c9489181036a4d2a9e4c62b02694f1e1868333272d4f16186806ea78708f47d853c1808608c29dfc4b318e54ef61338766a3870afc8e145d98a9e17629ddc32906622ff29dcc21105f60b3a8c2c33b039a0cc43b39185054d4ede3b6865d04e71b9c1678273044909be10883030dce0b3c1379164a76b18ac241864aa7672c4c635858516452c4e2c08b128d6b0c5c35a40af834e02ba9d8c3170bde19929d7c31705dd4eb61188573275714942cb53918c464e429d4c6250d014e9e37c86168483090415540af815e08c29d2c3390d160d429d1c269054d4e860e6833b21454e7e0e6833b2189109621285daa73b0d0427c84ff0b664ce29cdc65704d60bba9ccc569091e0f3a9bec5fb216d090605a8240859b06440c98204837f06fc8ef4259859a09649be52e7a72a4b9c5b853978d220d429cac5a70b4a2d8a9c9c26705514e462419196848306fc120538f863e0c945fe538d8d624e2e2c785f90cc148fe19f923e805f435c33285890b1e00ba9c4c5450a094e1e2fd8660a70b1a0c9325383a13e331a983c33d260d3a460e68e90a70315a410552a1867607349c086cb0efa200494a860f0b424a829c0c331269e05b405a811726ff4dfc396509d86661a2c312909ca6ff0b8c3b3537d854e06fc11f537b839a484495281730e5909162928244a6f30764126537784ce0bba9bac2330082145629081ba859717c428a4245807a06ea120c245059609029b9c521046917fe2ff85f11ac94dc628f860ca6df17fc328536d88364db287dc33121f54db6307845e9a570ca4695536b8c4215aa9b4c32b24d94d9e19a8350a6cb17fc28245ed86b610d22f4c041007e0a12270c5ed09c217a29b1c32524d94d8617a82249acb16bc6b2412b82561a6a9afc54d0b654d76004810ca6b70c4c9868668a6b344dc99953578512010c14353558076080a9a9c33102d94d4618986090cd14d3e198816ea69b042421b534b87d2127421d5349925e16944815347a66600f41425257a4ae2f4415d8a9c9c8707c4721534586ee0f3204dc21901363ac252cc11f023629629a1c5a1016a09429a0c41b086d4cfe095869ea67b148c2cc410382064cee0d9828aa67306540c9824ea66f076434f806304a14cd63a885c8a6670a1498981b8a4cf499c89853318a4a1662339c6130ce54cbe13086010be6335a8aac65922a94cb620d848108694cae2798598a65304ac0928024a64f4c84034824ca64b169458b4d858cae3612991c03f00820a2a990c253049a15340f2531f86264c762fe8d60a363055494591b10ae644d298dc5fd0d064ac298cd0d70b1246c289ec31122794c5e17a834aa237182488d531581e6054a92ec33d24b923a647488ed00494c3e301930e83cf17740f351ab866242a484f91aaa51f0cfc9475313850a149c1445311867a0a9a69ac2611a69367e1088d9e841f0a1c1778199041e0892987c10721594c3614385251bf91a5e3be8672838b0c941a541c3838a070c34b50ad890642b2985c4c502ed4c2631282a883c309840f05307898a04bc0bb53058c6248826cfc5a91b3d38fe0fb8fa89c5b38b40fb8e3ea607127c21b5301898e42ca97fc05b00be09328d8c6530e2a44d426385492361496692c8350a5fb13dc27e85b2a5570c3c0d792aaa5f70044011810ca30b183c08b9184a5a7108430e85f31d29460e1989183252932869698ca0a5f30e3473150a38662428a97bc26105494bd67298f05027e3d1270ec1431c394bce65181f91aed4bc602e8132a5df0b8c11852ed9bda07e465f52eb8d961df440052e9866230e40919182a5cf16a463f52e584f60bba971ce4303ea3dca970c2610c4a0a9a968c05d02714aae01c8230a147084c12690c5016a1684851529383621ada905c05f24154a06129824d0a9a49ee02f81e4a4d33fec7fb85bf1ff102ee106820500be02ea74bc0371d2d499e85092949b4b0d0c6d252658c4a1c5292ec62b03c304bc15441df83c2437c0ef806908c147be13091790e76195c8f751f381e647ca92bc2c305722a52923d15f0bd502f626383450179491613180e7050948fe3188680a46f0bdc17a896ea4574a0400351f38116057a8f7c2610e760cec32c8cd6a3a7152431951c1834a08d2891c5b1224536962d885af1b49)) (q (ReplayFast.packedGroup 6 0x147429085070c6e18fc31d819d1ff23f54582838b03d6393c7f08fab26ba3af20cec19d033616141118b990e1e1a847ec839d1ffd1a867f886a11f9d2e660fa8e451ca21a861b386a109c11c3e38780dd1d3d1c3e1b3870f0eb2138406e8ea495ef3e3c7cf842b1f3129b6722842b1ca1058e28e86370c761982048c4310ace147429085650c6e18ec5368b9918122a649458713270e497c331938b134e2e046018af717fe03ec0cd80910b0a3bbc0b18e98973329b42b3851d0aca18dc31f863b17322ab49c3925f27162a9c5338c0515452e6631d863f0c6e159428e8a6d0ace0af45cc871305862ab25cccb99270e497c9c58b9515be2e44602c5851c8129b621885670a3a14842b286370c7e18ec5368c051eca420453f82b716e942067b2863b0c7e18dc2b285210a3a159c2188a6d180a42041588a8ca10318ec31f86370aca148428e8567086229b415e8c049ecb18ec31f86370aca148428e8567086229b4602860f0c4a3d9484082bd155d420631d863f0c6e1594290851d0ace10c45368c050c1e42427b2d091173530165c08c050c4a302c60090c10b4a3e7413b908a980b2a645c082b3178d29b6a018a6d178e0aec54c4a6d953218ac1308c0522f20a1c57b8a6d0b0642048318f9b088643bc7b2540385720b0c3078a8d0c4a2abc848c32521220712580c5211f323e3c7c983a51d7a38d2536c2d105a611643b082a48863147429085650c6e18fc31d8431160229b27dfce450716391a536d45714da516c1608b9894db500ca0c80e1031229b4a2b8fbf28b65174206906ea8bb2c8c5e08c6b033610247bc5403a8ae062423d8473191a18ac15d8bfa96272c4c730510ba21607ac71a510ba5c639843b0838b1cd5422624e84349f9710d47b8c49509b93906a0190889c673dc471981eb1c813dc60fa81ef1ee12c160fa8f7e960310c428e85210c762c04582945d1d0e3efe07080db07d5068e01b81eb03463f2c36a842b1613442c1b34b058c7618fc58086370aca148428e8b0520d9068e0d181eb04ee3f2a583cf9303d63efa582c583210a4684a2f8b0908e211dc583925b1609517e23d847908e62c6c92d8b1ea29b00dc215827722992c4e0fa8f8e960341b428e85210aca18eca2f81890b0616045898a6d08f62c02589ca6d162541ee7bc902f20f6518c01b842b229b45341b354639ef209dc83d545f8a3a18ec8064fc980be078a7cdcf9b03d63f22a2ec1f51f354d763158726a0db18fc31d8ffe95033e640fa8e7e8863159c28e85210aca18dc31f863b20da2a048d08430a4b300549ae4a6d86124962218c63b0c7e18dc2b285210a3a159c8368a810a0e10c4a2e858328be11dca2e858328be42145338a6b08de496c536545f94de4216054823488630f6481c908528be10a481c85e308623e641ec803703421b548858aa51e42518473f803b010600540c1810ca8c30e3c0a2905b08b23d8aa2fcf99210a00dc91490d3a1a60d9a540c18915021604840858128bb42247cd904324760e2c831845902923d92540caa3156e11ec8408f99210a160c13b8a690d6e2a02a01d0810856410a836c6370a3a18ec2b385210aca18fca01818928ae2ab4567847b28ae2ae4556841908123de4835906d204a161413b835d031a51668af84e0a807159c31b851d0c76515c31f9459159e5174563843d086a12741f4816128055176a2b84a9159d516e183942f06a1516628e863b0c7e468620a91a109b93e4e7c9838b1f1d515e1868662a8ab1a4494c54318bfa50c2a29c5cb0ea21cca9c6c683270e1c542c4938ca78b1a449e25451868619eaa27d18103363de2a26c54506f9512e3b284cca86b123c2b083c48afb16242be46058b1e181433453d1816e498237dc2110df6331a99cd435074e0e6c7e64cdf8c06337a92fc31727a1351610d8d449b9712b46e5482d865e497a212c31110590ba6135842485af0ba4003857f05ae08da043d339010d44ae2b1912aa73711ec23b8c02a58705649cd52938a3e4a4a91cc6030bda4b0c08c923908795126238847b08ee311a8d2c47b08ee2a9a7fdd41d234a3b1e72c839f1ced14a67638ffb1f4d06ce0d98528a88f1d9494a544585a20aa2234d443119a11a4464544388de11d4485544193424ba44a1543f895e12ac4aa543d86461cdaa1dc06922ed50e60358382a86f154c2824ab3895612a455954359fa60e3c7ef541fa83a3964a0f8e76a8673934722838d1c8d50c618986689fe739247d28ff30e7a3fc2a17c2db05a20a1a075c0eb0219508e0c89422a85b12b42558ab8a85712b425789bea85300341318101266535a61888d68a43f107c90f5427874e409269ac1571a6933269798cc8a84b190c144541da83a40c41c79050a84706541195421a83a3964a0fc38d1cc950761cd83a7202d506e25584a9181d2d6625584a916b1506672581f51ef533266b58ca31aee33246b35417895a12a448a41c585f20712664c04d19915056188913902c9504e2bf8006a823147c2908286a81f12b42548c26a81b11dc2388c22a81712bc25584a91389502625584a911c517de18985f70cd1501e188919105120a1c0c89138a7eb06449fa54058146009290fc263243d500e25684af12b948f6292923ca8030c8c1a553ff8c160a1a9fec4ad095e12ac4e54d7d861e35f29fdc4ad095e12a44ee53f985a2) (ReplayFast.packedGroup 6 0x32cc1c3806122a51ae60c8852116a90dfe1d283a11b9a375c1bf8cd08d5b195c32a854f0d71015639392d50ec1012e02a8d6b0322012c1f985250aa607f46bb8d7b0cb219542df85b31afd0fce32c865706ae50da02ac05519460da402581fd00aa0fcc6d2804b03fa0fcc02683691b3600b436b86ad228e11446f28537237e0dc467483ed01b23732288c5111bd51b5e02581fd0e35114632c865526bd0fce1cd81e907e600b4228452f885223321f9c3f31b4605440a581451b2e33ec68c84330dad0fce1cd8531009a012c0f48d25242e1d0c8a3852f06e210fc32c86550296051467d8d190e7e01a4073917702721dd49bd81d519ca16f41f98da09a4b07a41cd804d005a47c48fa4ce7873614c486a8745242d233628683a7236d221e32c82eb05c219542a59235049a16f2025c0550096082a38dc05503d2369403a404b8ac6012a370c4db1b91012e0c8852116aa339c02a86590cae14143708d8f005a012c06b86471b89012e0f4804b0c763712025cd4d0096370491991ba8dc31264170865505ce127c370838f0e360a9c6c3856911b2221c14a86131ac62334323845a8e371b841c7849f0c7618dc31f8569086a23246f1842b1c051b863708da70c7636aa370cd4903d246ec370871b22d6365c3238daa99cf01546514cd3997618ec65f4b558cb2195c1ab938894ef05446ee47538a8a082a283c5a516a9114e025874c819f012c1ab86590cae19540c885050a0e149c3a98cd1019e18cc2298a76819f033c6994a778a66012c067855f1a3234bc6928a770e8933460a28d2894ef435453b47538cae19543a98deb1b3618cc1d284531bad1d4e32b8655075e0e9c6d38d970d73114c319445787360d7e1d38d8e847737146d5838f197d071e3098d5f052634ca06bc0d7196236cc1c78d9681af035c65383991b1d035e1c583a51955015606b83870476015492681c681cb03946cb839f1b91071e29f920508ae0e341af40559bda08ec06b81fb0932127c02a8e3508ca14fc2dd81c71ad60e1c1c68d191a921d4c149844709ae1b7c0a084930df233ec30c84330ba2368a0e3cdc1071a369a072c3a30752364a02acded0476035c0fd81e901c201841ab803d0cb20bac25182e10caa064406d80d5049a022401280e500aa071c668405586a60e7c6908d4f19a6339c02a8753031e00cc04286b899a335246688d9319ca368404280509bdb035c1c38ded1ca2115622a92409ca3035c11d8e459ace0e8c6b94ded8476035c53cc0e10b7716ec1c9839f1b1d16ee6d7838d1b2514fe29f838d072e365a29fcdb30746363a22bc63d1b890d7e31e8daa81af035c11dc2011aed035e72281fb03d2035a0e3c54b0b79035e2dd8d470a661d4c68b8ded0e8a435406b8d87052a459c8d68d6b038e0ee48eb41c79ae6359c000803d219a44048cc8cf90852360c141917481af16ec6f6874521aa1d4c68b91470cb2128c17684990322035c6b981c71ad60d5c22c85d9076a14942938d671ade35ec1af8d82838f195453c91ad0a7e08ec148843f233e35fc0e380d519c5035e8a385bb0caa481422b8d6b14f246b48b1823b0522467c6bf81c707da338c06b8d6e9c8b07ec10081e90e8635dc6f68d469c8335fc2e18d6e9bdb14cc2af850d1acd144631e8dec86bf144421583db06bd38d629885331a9936966db8d9b071e32ca6cfc50d0a16368a602c50d071a45f25ccc42b0a2e17aa589c4410a7618624f8c27913e11da63b4843a8d2f0cbc89785ad0d961a5a584c0b71b3d2c1e32a8da4812302442a1856a96030c4c9444afd861e1c1c8c785b68e1f01748f246d98db21c3c7354a6d8c7618fc1c38afd08b229b257ec63b0c7e2bde7ff81491e89068e0d1904f20460e7482d4a8184ea09dc7924a6d9ffe3f9c1c58fd88e1f408c1d2905a8db31b6473f838f20711b661c583991cc1068e0d19039071241ba0d1c3690722068a36ac0a707d51a860f58fb08a7f14fc8b041a3a05e0e2c8274163a0da024428e863b0d42058c821838b20c5058e350906d0346058c04885210a0e18dc31d8f930e1e0e2c01b906724521b6421586d50b022c22387d0230722038481746a18a86068c2b2920c834718fc31d81a3207218ec31f81a31cfe18ec31f8565012251840d1c1630122147429085070c6e18ec0d181510d423a2c71a86d9806e10ac13b945924511a8631d843182a239821b3d15f0341068e0d18e87074a410a0d1c1510b06160471a8e8b1cc210ac0c6803721a5058e04885670a4215942a1863f0c76058c5898a81074a0e2c8858e350c5607ac9718e6b00da07920b1c63b0c7e3ffc31d8fd902c610c42c185810122159c29085650a0e18dc2a1863f0c760e741c5907b0d4218ac93d8b0703463dcc22c806101ba48049038af71d3a3b0479680551f3a00cc149823d0a720d9c36c81ca8d430e2c2838ebd1602453483344318122159c28e85210a8618ec8218f9b0716017c0f290630c563af20cec36b183d058e1618163086214742908637033a2bf435b82c11719067629080910c7618fc218816305863ffc387819d0d422e340cd82b31eea2f4c1c5862b1d7a3dda0cec5210c6e38bc536819c8e1f07d41d28f748d4318dc290942f1f2a0a2c1618163012210c42b385650076020c02d806100ba017c12692f716962f4c0e08fa307163e820cec0910ace)))) (q (q (q (ReplayFast.packedGroup 6 0x32da025c03501c232aa019c033008b00d46b54033827a35bc019850906be0ec405c83b10aae011402582e105ce07e41f9910500aa0a946968d59151a0a5c06743f38aa6153c6ac84531bf10d7e09e86590caa05440e48dda827b04f46b741f3807a01841da86d6827b16fc019c0351ad61ae46bb86590caa072401940b98bae221a019c191006602e41f985251af502e66a381f301c2328a019cd67006614340228d7f0a5a157a019c04500961d1486a8d7b23f2333401980b907b2037201ac13d0cb219541af88091aee00d411d80dd0b8a35ea288c65905d60b8432a85b30b72153412644638a9a16f2228c1f11a8d0d7e6bf85c106bd10b602983ef23250d7e01a823b01ba35ea09ec0351add037632c8653275500d6022804b0cae0b6432982e7027a119c216835f0a6200d4293923126061834228861b219a325c9a380dd1a1218d468640dd88ce0da424c849f0c1e110422d80dd1551114601a813d009648c467d80e108a1037632c86530826165c06e4451829a329a01ac35f0a6210b409e803506d201146cf84630abe1d0c8a3845101c21794653445188ce127c21a845088c70d7c216813d0c36118c21580e11971118e09e8467093e10d4216803506d21146022804b154e03841e5442d806a0384979413d9ae6118c22880450a220efc09e852b197e142c29892170e8a4354216452b827a14441df803525d910b62958daa827b14441df845108c6142c09e80450c7a369c2168cbb180a1d1486a852a8a23118c09e80450096194c28884d50a5e18f4216c1f903e232ec2168d5e8a23118c01a851103e24bb42168d628a23118c2288dab0a1614c4022855f0e8a435429580e1197d118e09e80350a22375a228c13d08a2118c6c1452b805a48bc8db4463827a190c31c8e0688a3377c6ee86351bc510b6025842c86c72ab455385e314fd04f602286590caa04f46c5836308a2365c6d086431b3e4d7c2a1445186c6118c6c5813d006a011402580e108a214ac26a865325e614be5568457895a2aaa228c50d008a194c32a8ddb196e135432181f908ae1a546fa8d590ade339c297436388c604f4307803506d20114025849905c20b9c24f8dd71bca11441b18d2908ca0aa45ec44518c1e0b841738cb308a2355415381ef2285118e6c5813d0c1e00d402582e10ca61954173853709aa190c1df8695091e0d242318de51bce32cc2288d55054e07bc28982950dbe2a5c54886f50bc60b12231c5371b16123c32a865309aa1a541df8643027a1964231856f26be36822b7c6590caa4d7c0228df5196e17444f88d03008605146968183226d118e6c585370c86367c24483bf027a0114231856f08ae35622b7c6550b71150e22b8d4888c70b9c170860f054e0bac22b8c9f028a344c231824c8a6f04f401a8dd71b2e376c295c50d008a196432a845726be354222bc0590e990d8e01e83bf231104f66c58d7306be183c2d0803506d204f42aa84e90c86367c1b185bf1af50d8e01a804500961964329859706c610b601e83bf1e550d8e1ec92f322fa1d1486a8ca306c6359a1afc0351aed04f66b9835f0096064432b86590a0a004409e803506d210b432a92f3103a1694664442d877e020a1afc0350a4a35ec2df8d76806b012c32c86570322148422b804d0a560ef4209835f0ac2141409e801f0022145491c8035085a37743208de2885b195432c85b31bb6064432b842d0a0900d60c886570cb21484282801f027a012c0088515247219542d9804d006a150c2b7842d8a6e0d540228653085a16942d18371120e23e43c087170bc2177a2b7c6531b4237bc21588e30b0224522a1c5430c7618dc70145439bfe1904703403586d2126432a849f0c1e110422d8035124a169447e451383de46ea01ac045009636846ed8def1bf200b4289916b0e2e43548cc80351bea48c4681442d8096194c32a88f5126624642c08d9d1bb210b42158d01246237c2295c0d90a5514ce2d485a7188914ae06f8ccd0096148479480450ad644842958d7f1a8e338c042823d0ba5115e070845681bb0bac16c80dc88af115c6698cb9194e14841b480450cb2195c24c849f0322183c65f8647086a32c422d842b0882311c48585610a09115e02592310c8a325c0a78cb086bf196432985968477012c251805b87ce47e41f2404580b6011406b835f0c8e08ea1afc35f00b601146d2437f88ae0dfc65544e7a2a232b41cd8dae86bf016c1af839b06ff0e34653435f808a016c1af8caa81bb037411b405b808a35ac1bf804501c216ec02e805f00b6006432c86570322139c29085050a66345c24c82e105d6093432a85b902ee0b9c24f8d7719c6351c6bf8543055e11948cd4533872635ba273cd9b071237321bfc3870a65072e0e5837f1b660e246e4437f873a0e2c6d741cb9b1e364c1c88d96808b359c1ab865905d6128c32b82ed09320b8432a82e703220d4c1bf850d074e139c1f985d90a0a14ac2a5856f008a01ac033806106f6326c1578257192a327c65d8cb7053608f40c78b39166e2cf40e585ab0c2247aa2b7c37f074e0e1c65185338096454a273c37f07460e9c1c385270a4a13a4286835305c20b9c14791a7008a01ac03680611936327c6588cb5197232542998887196e15bc11e84e719760a9435644e7831e174414d84e70dc6072a36bc04b01050dfe02586b906fe) (ReplayFast.packedGroup 6 0x241c49984010b4a37446e7846a8a7712ec27e84ef0b2e13dc2d981850f9a1ecc3d785a50b02401a295c02b07e6181c27784fd0b320d64260c0a907cd11ae295907887e713f427783f3082a165a1f9c01907e610be8d9836687e700cc17582d907fa062420b82331146231446a88d9250620aa0d1c35703461acc1e541a38056068c0c488a2834700ac0d183f306ce194c46a84bb030a1eaa1f9c019236508ee25e845a834700ac0d188d9097e114c26e81550d0a071646a84bb0f55068e46284fd09ee19ac2d293630b661dfc35481a30ca6071446a41a383460d5c859852b098241e42b7906483470d5c0ab8dcf0ade36ea06ec23b1fb9035e7f08f7704463a8205cc335229d00ae06b802b070e13dc27781a301ba02e41c8842f08d615ac32081e903fe18ec8158fb5205a174402c85de817310bc06e81a301ae00ac1c384f709de0d5c235901507e615ac320820103fe18ec80f80b91f66408413b8295081a21cc2f2889481bb035c0158387003200441c5839d085e03740414517897624aa0d1c42f0345144e7ef83a31f99068e1ab81a288d70d5c235901907524052235c3970722409a06bc46b085e035a237c0d51db111ae1ab8fdc885f0384015435f871a3f4206bcfe907123f4205cc35723fd00ae1c384f709de0d5c21786d70ad60d5c21786d70d5a190431d80b90cd6035c0fe81e90abe00aa162cfd1071e3f72015c02b0dc1035e235842f06ae0b1482c90571f7a174428982950a7a035a162c38f206e40d47db853b0ba2144c14a80d7a74e1b7a015c0d70cd611ac217802300323e54162838f206e40d47c4853b0ba200ac91486cf0eba185430b8447052204e47a542c581ae09b42358357085e26dc01180190022405c82c90571f2200b428b85d124521b4c3ac85eb085204341888e310272051423740b986ae10bc36b86ad0c7619040f4846b06be008c00c8011017200b41c7905920ae145c2e885e71f7a07f47c8922904ee1be4369865b0dea1d6434a91e70bd60d247888429058a04340a282910e1a11ba2f3c35720ae1744289829502961b6c36f8f110eae1bd406b826d0bce0b1432d83490d29035e011801106b6472a05cc357085e1b5c31d864108d626dc06b8023003200441ad9017206e40d405c8f891d1e3edc39e814b087e111c7858f4b027204d419e9115239502e62358357085e1b5c31d90370c8240d42e8835f00460064008802b2452146413b86f90da6196c37a87590d2a17ac1a48429058a051405c82911e960434386c17b02651be601592290a3209dc36987590bcd1b86217814b08d60d5c05c838f1e2111d608d811f0fdd11be235842f06ae3d4c1c78f4a88d70d5c21786d706be0e1c27b84ef07320e942b586d914da1904810901f08de11ac27e84f706ae157c9a485b3203911be2e881e9074a0e641ab846f08ea1cf47d981fd1f0e00ac28c922904ee491a36bd41d07320ebc1d290188d5b0d5c36c461187160e5c72d45ed8bf617b2217c357085e1844a1086d71ced184621786ad06ae0e2c1d186d71ccd10be1af842f087e1844235c5ed08d518461ab8e65085e18441b585ed11f118461ab842f1cca0dac1af84a9120510be2f6842f12160d7c254891c885f17b427b861106ae39f435684fd06b61b8422d84c30b6639ec21788f90b4a2462370c61106ae50845368e768c230d5c356838b1cd20d6c21a86ad08560d7c308446ba886247423589108d5b39641ab8e55072e396c35686d78c821b62356ce5908f239641af85ed0c2311ec488455f8986157a1afc35701ae18441af86ad07160e6465283668d730e8c73346ad8c220d7c1ab80d70d5a32a41b346ad8c220d7c1ab80d7136e0d9a308c35701ae18441b383570d5a396473283891cd91ab61ab86ad072a0e8480b46ad86ae40941c790448c230d5c4db8cae8b47101c3d9456f91b223143f283ef07da42921f1c3f306ae0d641ad83e30b56136426783891b86371425343e387e60d5c2b7861107c60ff426d85a30716370a2b7c3f306ae072c1fe84db0ade0e2c6e2461186ae0d641ad852b0346134425343f386ae0d641ad83f307fa18440d184d303960f8c253461189b2133c6d58da921651796a17911481bb0d7c1ab81e9202a0e8c82382011ef20d5c80a83a3208e119c0d1864114da412c82682770ba203722efd167052a1b7c37c8b1286bf0d7c1ab85de8bc30e9c97c45df8bb239541c88e568bb30e741c58e6286bf0e941af45d3857e22d22dec309274916ee23d84cc8b57135c26c84cf1ba6375485945a39b8e136c6f0456f8dc2378a2afc35706b637da2a1c41307d50fce2a184db07e5150e8178d931b2214aa29bc4d9205d14b625989108a57134c8594509880e102c46e44538caa12fc85943f39b5236ac1b3c4d121650d7e1ab83ab0732405211dcffd088e3ce20f9c0e11fd107261d6850d005a45243868046827b15cc2bb825280ff13a403f40dd8a3200dc1b38b98819f03e407a895680eb2a0c07b894e808f011c1d680748173052c7854055a1d20cec96b404ba67250ca022c03706c900d60ae818a806700d401986b91ad500ce0228035006636dc05c85c51b7101160228d7700aa02e432c804b1bdd02e601983fd0476037202ac5c3006501166bb85c50067011435c80331aed012e32a81c8806704f46b780330cb2195402581f30392)) (q (ReplayFast.packedGroup 6 0x462a1edc0110c5a35921adce7102963c621acc35906b63ab41ed8ea886b70f7c1f0902486b341ac75783dd20650d5e064818a843f30942368c2a838b16144b740b393a6429c4f4402b905a428489740198d6a190c85b401186b2004400c818102f2140410f802b08ce123c05980c90682439425787c70f661e943e687ab0f220c9420181a3899a1ce4354931681670044015848f08ce00640c0850102f2087c05987b30e9a1eac3be840327d102ce00c8181095e1402015c01902f200441ad8469086d008e064834121c9006600c846b003200443e3818b0346008c0e240198166004424187c70346062c280802b0032228c43984ab114d0066008870d020e068c280802b00320afc42e40b386ae0044059848d0a0102ce3e384cb01650d5e3e381a30a0202ce0c584c90d5a20aa008c3590022145c0d184d9099e114c16f867e80470d64059845280230d641ab80230022145c0d18181030a1364267810d0eb21e142f680f70fda16ac47c478583460d641ab87cd0f0a1ecc2d5c5a50b56429c1f790648eb3343468590b28b9f0d0492945178eb21f1c28087b903160c641ab84a9110650244648517005603842e7804a8f7314040bc87b88eb3505c28045ed81ee2462281c4bf0cf1007e06d83e68033140c011801900220d6c00f8883091e48e421b85ed021621cc3ac4883a81221cc3dc45ed891e17b2439c4130a2d21b619888658e6e11c495c485986664882409cecb27864042407c3352189201e05282308fef1a1c89447c78312140425781890a02060c3fb84ad278a1f1a3fbc1890a02060c3dc47ef960a393a3eec3310e6d1f5e7be81f51c991e5687981eb1c7d1bee19786fa8f030c349cb474d8f661f3441687948e7f088c7f646c381a6094a303c0331a8234fc2158d428abf0bac2af45e787260eb472a45a381924c1a0b2c5fb02220592284c307244911d673086c31cd50d661ac85e707fa11d4280850907ce029c25785a28a1311d428085090bcd145e1ac851688eb179c1fe92fd08ea181ca09845288eb11d424885e70e7e101420488dc8e7f179c45f840111891b8619193168d870e34742446b88d6087a33dc0a502c9179e97e821f0b5611d22efd4530999157e01982328a5b0cd437044fda05e413c1c6907489ef0c4c94344ef8d0e0c3439f421f843e140223ac1a30a02087c97e4469804600441ad92fb0232042a10fc52d043d0ece0a58ee4843f006401183b30266221c10f874d10561a0c23487dd056a1f5a234c82b08d2220c15a885888d311a415f886488d3101c00c80230266132c23a87ef1eba42a40c580e10e5e0c6425584cd0e6a01bc23488e68767087c3a684fd09ee008c00c833f0c4a0ecc12a867b026a16dc95285e70abe203c40384ef1025157e160885910da2194277c6c328790ece3a68683076613bc2568781117513be34184ad0fed0ece3a686550996130c2ef818a843f1d34265821f0622062a10fc74d004600644398683111e195427e84f709de008c00c8011003e0cfc31286db222a098409a855f0906190c144828707663a3410f8e30911f04cc443882a90e71d34011801910e60b6c19f8133110e20ac98d870925f61b7a443c35706b6130c311846490f342ac889447588ea223c08e87dc90e709543a684cb105620f698d818a905712b445d87f70f03241c49087810d871b0c39a47efa2621fbc19188828e9b0ce4345871706721a2c0c18351061a1d3425687c688d30d5c2338469103b104c1e3474d8d160ce41a8830d0046006412a81350fca12ec3a648098d160ce438b47efa2621cdc44747e58672189415482d30fc31a2c91245d3862a174a3dcc4af09521ee23e0d1350c7a35b23d7c39b1cad1e6e34186b48f170d240c54781a87a2482296c1570a591dd61a282548eb312b425588f08e9b226c15a88788e7f0ce41a84717860e0d42370c30906a11ace2fe86912561174e05290b88a5b19549804517814e0f9a280c5170f8214b4280892b05f21c5a280c501116a145c37045018a2e1f0429684fd09ee13bc01180190022140400f82f305ea21cc41e80a50d6635a447484b1122114b628b87c10306145c3e088b50a5a174c439931b0e9914b645a82bf1256145c3e08873096e23b40538d690a591cf60538d688a2f1cfc28b84bb0e7a24aa39fc15d0a2e22d425d892b0e7e0bdc98f874d925e4254481473d916a0ae415f889510e61b4e13086de8a2f145c495830d0e7a21cc369835106660ad444a45178cb6145a39fc0230022042a39ec73d060e05740118011021a1b4c28b86df05b60d4239ec4bb278a24aa38dc0a702c91c5e0c188b48e1b0d6c21b46f98632059237ac34321891b860c187c08dbf17f418982888db7098419f93088da71a4428b46b386b2165405483e88d5b194c2efc155216515be130849b86660a921f1c1a5051507161f1848b0389087e0d281cd043d0fce19f92e086cf08040dd41a3834600ac00c835906b60fcc329868f0bda2c0424d84a7097a0d9c0c481850ade15a495d80db21ba177a2f3c7d7057e1f822efc5df0f4a1e6c15e878a8bbf12d425c88e28adf232425a87aa86cf00641f9868f06ce126e24d91b309b90d9e32983668a770bdc84a442f897e1a1426e43f387e6195400c842f07e614ae25f868909b911ae0aa845287e714ac01583f309fa13dc2d9853b11e2) (ReplayFast.packedGroup 6 0x694141922b0942508c234803f228a0584069818901be093408684350e4e0cd41838351091e191c1b98ca10a5d1f5e06f87c70afe001c39d822f066a084c3f684e90b221474069824d0fae20ac93d8727079607dc0c4852f0bb31b5c7fd85d910bb184472a482b8fda147441547d784260cd418387ed0b26034c126851d09d21f1c2bf80070e7600fc8a2808706a208bc2d087d71057036c66747d789b2119c93d8727079207dc0258aa31556102c2ef41f78fae07dc0fc8e2e8fdb0cd43e3857f000e084c1838d85007e451404385730466034c05c47c7860e0b9c01982870c061f1a3e6c2050f2a1fea3e3c335060e0d440c481830f8e0b9c01982870cb20bac32986430c8218d43e6855f06ea08c23e6c2e700660a14143865905d6194c99e87cd0a2e17a48d480db01a60434910820d002a4c823e6c6530f9a35cc25d8b2308ee2c723e6c96b095225ba3e3c2e7006645ca3dcc54b082e43c22bec21b0af91ece3048dbf26a11eae855912e822b045433e40ad86320414056479184261e423d2c21321ca1e4612690b908a608c23c2c5fb08d51d769e8912e845b08ac11682ee8d9f48a42e886cf0eba18623afc29705263eba3accf43052a3cba27ac4f304c213d427484508e8748f41f546d1862e4ec492f90d70b16071a08ac54921ae15cc08a46b18c4a1d7a34cc06721f919e62b9854b038d199e17c94008c3712f4907401180224e32306c011280d181e0088d7c8bef00442fb45ff802246422c3c011282915460088db08a7f004489c451b80224d92288c011265100be008802e8a0b004499744e78022359226fc0110bfd128e0088b06817f004405f449f802242f224cc01123dd021e008808688c7004435840938022024a089c0110225115e008869888a3004466b442d802233521f8c01125810dfe00890e686cf004493c4363802244aa170c01122d108ce0089158839700443334115802204520e3c0110a0900960088024831b130c311867881f703ec76e83ef20a903ee1f683f11dad039601e8366808b072c0728451008a155c6c5803305c20b9c31e8643054e08140c680fb00660b9c16c8287046629ec15f8a8a81f700cc17382d9050e194c69c8d5b04ee136407d418d85c200cc2ab820505ce0b6414382a708a21a4c0e382331a72356c13b818c84670a546c341c78ca62a5c2568a9481cb072c2ab803301ca083402281c725e6194c5568d8b09b2115a072c1cb01ca038472040e581ca08ca0e3c1c70396175c53c42338cb2195423141c78396175c1bf418d8ca603ee54484ad150d039607280fb00ae144207dc0451b16136407281cb0bae155c17582e10ca6094c06a92f301b2139c29740e58396155c01982eb05c2083496c80110cae19640c981d10a0a1954860404f81ce47ea022cd7301f6072c6c580e5038e359c0fb923b009e011430d8d6a808b143c32b84990ca6127c6558cb90a3645f4136874521aa1b440228aa5031a10a430685230c6a32d422d8cbb0b0e1104627404f83ee48ec287804f1b7a08cc3a280490c6a3702119ce9b19fa0d8c0a48d1c809f07dc74d850f0a6245f43a28743228e013c1198cf906c6038469042338a1e45f43a28743228e137c2168233198a33041b1c0e700761542119c0d119b63a5c66c41c7806634f2072c5d701c903ee07281cb0bae14fa072c1cb01ca03ec0e38cb10746329a0e3c3af074e365a07dc1cb0aae00cc072820908a20b6417380fb050e29fc0e382770f09071e53b8cb881f7072c2ab803301ca082422882e705c2362c31a82a7151a03ec15c8a9881f7194c5568d8b0d26115a072cd8b039603ec0198557040a114407286351c8a195455782e105ce0a945468499093e117c0e38aa881cb0b8417381cb01f60a940198557040a114416c8653093e0a1c21a80e5151a0d8c6ad82931a5d03960e580e101c903ee0198557040a114416c82e7093e1c3c142843701f609e453f8a830a7e116430340fb8e1e127c21b803305ce0b6414282eb0946195c24c86530c1a148c11991890072145c1f490ff14ca29ac5348a67129a0d7407d8cfa8c0f0b9c17082a700660b6414386070f221e942158d5b0eb237fa3d2c2e705c20a9c6a887591bbd1e4617382e1054e35246d3875983d64b7a0e5cd771b16072c3238d8b0eb2190424f84351ae6360c3868ca31ace10ac1d28b948f0b32740a88d408eb300cc16c82e70e9b1904143470d806634f413b8d8284f300cc3868d4304f233c2386c2771a0d1ab628e85988a2f00cc69e8ccd044635ea0e5cd7705d60b840e585170a8e07fc89d80d50a22094a2f6c9c10b5712d462545179b16072c17082e70a2e18ec1534533928212d451e45178022017432c86570a6616ac04185630ace060428b85048b5706048c645338cb2195c32986550a6646340bf86948a67004402e80830ac6159c34a850502fe145e01081328397362c3238d8b0c760b8417382a9039613262a381ff24f5072e06a8499093e117c0708ebd03960bac170824d0caa14442648d7e8a0f036c11845018a0216a42d28b6c8a0331ec2d38b60899314cc2838b5088d7106c23f843488d3004419d821304c21cec8a2815b05ae17a401293f326f1033e17182d50509027e008809928090256008809f012901d60678074843f503410f44538022149408943e18022024c01343df801a))) (q (q (ReplayFast.packedGroup 6 0xa041688599054e0fac18588d51dfe3dfc7ea8fed1ff20e7474d430b904a0ae441142938bba005c01381ed0326065c3cb818b0e2a0c2c329829305a20a9c111c88f0fda088a149c4ff09f24e742da8021001e042c0ca819703220bbc19e829310aa211c44e85a70f190c2e27f84f9273a16d40f684f10b320c6c3a6881f0616210a3a6c017004e06540cb85170fda0bbc19e831c82cb038406d81ed0326005c0108197030a05e40b282d106220a9c0998337063b2154111c2bf10fd059618e81650e9a088a0b2c00f004205923a6c1ed09fe13c42cc83eb11aa216c17282bf095a22c218ec4ff09e217f42cc83eb044623548064223863a20fa0f6c1ed06660b44111818305250cde3af8758844707b41688223032e06441998823050e0cd44238339113a13fc27c84f10bfa0cda159c19303221a847c242238566088a19bc5b5118a1664957431d895a20e2185c7cd0b4e4044320900e844707b419b82230fa60cdc19982b50fb1088e11181ed067221ec19982b51139088e0f68223066a1d32111c30b03da0ccc18e8777044620fc9ee887484471e5c9e2818304461ef43d3c4b51219088e0f6831d044612a49ee88668eef225c9e2888b096a060c3ce430b832607b43bb831d0d8a0c2c0b7478d9f0209d4780430b816a0c74338834d06151d364228333066a0ad4423430b8b42204a159c4ad0f2e07b419a8333066e0c7441c87f11122213c437825b27721b148984223906612d43c641ed86161e5c11182d90ca60d4415981ed059a1c3640c86bb895a2052159c4ff09e2194c2cc80450326065c320863b0ad20a9c15986530e1a1aec6bd42b390421fec15988228617088c16c819703220c2c3a6835086170b3411181ed0ca60a9640c8183117d07b60c981911aee34f40f68d46844706540cb8223061a0bbc003857f28a9088e15287a7044620fc18584bb0f191f360c981910f99088e15282230f4d23562c1858511dd1e9e0ca8017032e478c1774223869e0a943d380db044523162c1889684473a9c0c882231f090dce75282231f050a96152830727ea0dcc46242a586a206540cb834f054a0bba3d3c0070f4e42ea464c0c904991e9e18387a706e70b040bf8373057621523d3c8c9118a0c2c18384ff09e20d3c16687970ad2166446a87bd11b21e9a46ac4bb11a9216e437885b11b30384206907691ab12bc49348cd895a1ef2464c1930322080c462c819061622fe25d87869177165418b9422916b0cdc18690ba8f6b03d43da47a18f4221ea453c193002e00840cb8135262204e2430c85710f64254430449b880a4a0a1b9c193002e00840cb833306e6064c0cb849a910f1a243ba47d7886e05841f347a18b4a21823cbc18503121e5c0c487a10fae0afc25d88b68faf1f5c3d0c887030a062425a87978f421e5a451c0f701f21e5a44dc89b11463c3c1d08f0691470e3c1ca8f089137384c70883891c29221e439848d1146219a439c18510e6003c010810b110e226c25a88a383120afc455489b913621ca443c68f110d226e0c487a1857e1e82443c5fb0872221c7b8489588221372447c85505260c343f64873830a1e5c43984b510cd21ce00780212566042c43948878d1e13fc27886610ee610542cd48838bf642b2439c5fb091a10f2415c4c327210a4e01087c7002e0a4c099817f0fdb0ad415c88568527008400787c702160a940c98195032e1fb414982ef056a0ae442b83370fa6046c76f429399ea0a4c676480f895e21ba3f6c2b50f8e1e5c15c80f710ae219c9e287d7897621d2152c193001e005c010815702aa1f1c08582a502661f5c3f687d30f2e046c6888ceb052a052c0a780f71a6232646918867240a038431f848f1a36347c693839310b51fb6010801702ae0a94099819303221fb413a8d0f052634da3f6ccf3052633aa3ebc021002e055c1528133001e05543e3810b05be06443ce885501ea33bc67582bf04ee052443f8d0519fe190c1a842a585be055c0c980170042065c15247c7801e00840cb8191050e0a14301810c8d77160c43a44a3a32a1bfa152c2a506e74f2415342e590ea0afc45b427b85a20a92117c40107f106c62a291f68243073488a409382b2056c01281212589019619a830706a2084c13d806505ca055416b828505120694049864125fe32840c480a901a6037c12680690a5e50fc55b84011581019603280a90f8e0cd4109822f212e06c403291450082021c25185a106e61cec0bf86bb080e102c5f08a4324ce317235dc2130f8e019419a83072176451413d80db01a6037c1b3824d00d214be2978e2302963b8a297c141028a3852117c065066a084c1838d8504f608bc145852301a61286129811304990dce19a830706a21a4403283350f8e1c1c18390bb228a084c1a884a1212e1aec0d88041010e14bc794864701b6037c1b38373078d14be10980650f8e0cd48a28307217614bc06d80df06ce0dcc1e4452f80ca034c19a82130f8e1cec38384a10d760624126932100be01b40c1804b18a212ec4de44a180ca02a413d8065045e0a2c29183350b2e034c09e40658f8e1cec19a870704260c1c85a8231035e01942ff80c3264101961838213066a361403280c70f2101968b68065101d09ee10987c7060e0cd413d874105ae0bba1b9c06700da093213dc33504261f5c84b83070f8e09ec177809325fe) (ReplayFast.packedGroup 6 0x65e0078450832b003c2164193801e0fc20c8c00f06fd035e0078366804b003c1b14021801e072a00ec00f038d005e012800f8526035c0c98197001e0a9c0cf81ed0d220dd2007c193003a06443ca80d70c820a4c00b802105a250bc3cb82a5033e0cf419f82ab026a062c0ca81910cfe1e5c0c9801d0f2a035c32081e909fe13e4278800f004215ac34a87d30b361c6c9968110854b0d3406b4293832600740c887950c76035a0cfc01d05860aec43f417b8286053470f40d785660076178817b003a003c0ca80210322067c15290b50462042c18b82e501ae06446708f0481af05ec0ca801d054a42d4178819f032208c418b82e5001e008408582cd052610f406b831b1e0622dc2f188aa854b0a940bd419f82f6064c0c8819f10510bc60bd801d032a064433f42a5832606440cf429b8c4635b2140c32f215d05ee0bd880505020a6c40c88230d750a6e0bd88050502065432982bf0ffe0c4c69a82b9100505ee1408447103212ec0bd878685030a94140880503da22ec0c4880b09562052140c7cf0536206c386832303260d2c37f90a9213e0a043fe802b10190a6e152870d0f9e0c8c0c9834b0dfe42a434182f11f62200c847829b1a56404c31188108e1b06540c882f505ee1fec33f878685e30cfc3bb42a5854a061438642a5854a2014178818a905306540c891dd03d91eae3d5911287f3101c2d480b707f120962fd932c8eef44cc31292650eed208e0be82f08c1b0d0c3064821897a4db240fc51b10270dfc85641af8d1e1982066c1af0bfd032e06680cb004a14449de42a1841600f4102429d85420a74177480f8322009410c82e11f2e078a403c26725351fde30f826905511fc624b849507ce47cc21b47ed82c64dba3ecc64b14da19423e9c3190cd11f36006800902711f2601e8f2a89470c8c25193168f8f05641b382d68f4f0cec32b865521ca1964109824d218208ca3d2c33b042609340ec8653062e1e941b3815926ed1e9618b86530676084c16b91190f4919f626186230d060d0c33e4403814a35a20d1c6f3034650fc5598319225a15fc0d184ab0de650fc559831906462ac4426879d1575068e37984a9095e0c8c2018957063202c453581a30cca4c5c37f909f0f4e2af20d1c3230952100c25789570de60c640588a6b03461c6c91887c70afe197c98b86ff215244c439b8a91158a44cc564884d1579068e1fe8413234a068a3e3c403095212bc4ab80a7157a1bcc0588a6b080e1f0e7bc873f8e7e3a8a3d3c6f309524d8c3418ac8816302c44258595216e48c411a44038692100a116c033045918461cc86108bc30e7c2f0461b88fe186a358c3332229013e01f804e85d70b74175455f8d121ac2072c52101c90ed616c855e859316346ab4273876a48220e1c2fb04e5063e0c781c284b30b2412c445186761142339c3150ce5141619d85048e0b0c848ad45bb8606459224fc51d25250bae175849e88071bcc91183190bf642dc20186ff057e1b8453281070e35100e91186f30bf642dc18c879d064642a43d38a730dc21cdc3828acd0dfa4cb45618aaf080616ea3d3c6f30bf61e9c3dec41b0f6b120c21a47a7864642a40b6909f24fa047455f47a18986045618683390229176e13485da822b1a1c08a87f68f3b1a0c037478d86721a2c12a46f3895a12a4563942d095e257405381831ad22a7c15f8a8887f30c841fc86f30e420b1c69d477783264f4a3afc3170b2a498a1bac30906e91d6632993ae8e271c4c05c474d86860bba389c0d3046119fe18a880686eb13fc2788195032208c41ba94228c1b12fc33f444782ae194c45a43738b4e460a18ed33525290b9642b82f1101e0b9218dc2e5095e0bc43d382e486171a2412a42f18f2e1f1c18782f10586007440c42f189760b963e182f105ca1e5a178c8cd0f850b960c9819705721f1c3ce82d1054e0fcc30790910f910b3632382cc852719041664281a69e4d0c94a42239cfe3d8c09f8f2083e712f423f84dc82cb08f47d240d791461ed4433401d859a15a406b86470c8218ec9fa8193002e0084070801d03e604cc0b2818127ae088c203840d1181088e0f682b9116107ce16680d70c7615a432093f501c2035427f84f9032606540cb81910e5a0a9ca17833f0f2e16d40f98223119e101c4604223881a101447f41f383223de47f78ff104ee1e820b2c017004204cc44281811122103423d81f2803b07b40c9800f002e065c0c8801d05560cdc172860d050e1e7418984bb112d035e0f482cd27ea15a40b280d501c207b427f84f10326003c01081970322035c2cc92b10cca13dc16882f105ca042c15386250c56000c9e7886081af07a416693f50ad2059407080db03da064c00780170042064400e82230c7e0a0414982e50c1a0a2c389810d09060fac4538ebd11aa0cdc79e80d72016111c44642e58fda0c72149c2cd0c7e064c0078021032e064415382ab05a20cf4a17833f114e198c3cb82e5276a062c18181110e36218446a93cf1efd0a060c981970322209418582bf054e50bc410422383d20b349fa856902ca035407080db03da192c1118a6d1051088e9fa81e9032e06441f5828106e6235438988730cc64ac4111818b05e2499492e800304ee2182140d0091efe3f547f68ff9073a48ea0b2c0e101b607b427f84f10326065c0c886450c6e059414987c70bfa)) (q (ReplayFast.packedGroup 6 0x165442f477782f21f42368d31705720c9415f87a48d9b1a741aa84490e521aa43db87a90f4612b43e286cd0f960c9425585fb0f5a42dc98b878e8d9b12b43e28783095600443d6469d86aa112439486cd0d3a12b436887b70f464f143e246d18da2060c45646d18da2060c3bb46d1830622e435bc3190f3918360cb87bf032e18340cb869d0861161e2c381970d6e12a43df46b78952065c306c1790fe5161e0cb869d09521efc218c1831165065e21881890d6e18342188189115e1b4445e8197114211cc2c387290d9a44c42af88808c1b121c218835503121b4445e87e303021f7c45487e710921f1c26d91330c1a22042d087888fcf0cb433c47c7831210c436888bd085e1f1c45c47e3831210c40cb88a1080a22a2368c431032e062445081810fbe22a41aa84050da11f3e3d187a982fe1e0a386c80d12611afe130918488631afc0c287a903021f3c218852b0e1a23ca218c41508611f3e2338487091a1ff43fd470d882a06143d48181032e235c3e7847908e6245c49181f30d1e1c3449847cf8ff21f2c25a869d122e248c0f9868f097624c23d4c7a90cd61f9c0c281970fc61fa43e787fd097a121c26e868f10061ffc25d87b08ffb1a7448484b50ff91fa63f187a90cd61f9c0cb848d0fd212f420d81f30d1e237c37f866710191fa634e81971016232a3f1c181032e1f8c40187e88f5306140cb880509761ea440187b0900b065c33587e708ce061440284bd09ba1a3c406c8d310062412402c66b032e204417b880d100920463dd84730f51203623989231017200c47d48059186425446b4803880a171a3f3c6bf07fa105447985c711b51f3e3e788c68eab1a3c35a45c786aa171a218c6bf08621f9a2f5c7550bd51ff634e87ba8fa320dc34e87d08ff71fec3c147cf896a1ea235fc7cf091a12c43e784670d7e1a7424389088f9f0f6435f818508611a762c3869d28791e261fa90f722611c7e15c879e8d7f060435f81850f051afe25d81810ff919e605b87f0886319e435f84b90f8a1c7c21887ca8f0f0afc43e4431885e1a141a980e1086240e235fc7ad05ee0c8c25a88e106961bfc854909f064605b408b87cf287a44c425e91970f0e18c444441978d7e065c0c087890ffb1ff43fa47ff8f8a12d448947fd96020afc3ea47fb896a1faa3cbc26124b91afe0c481970d6f06043ef41978f2e1afc0cb8491082e10bc35b4797832e12443cb8417085d1fc61aa90f902dd1e5e19184170d7e065c24887970e6e248c25e87d78d1e13723cbc6bf030a1f2c17b8417032e124436286c1096a245c34784dd0fe212e447946bf832e1a3c20b8491032e137425e879706621afc46d88fb0d6a061441887b106021cdc36284b50d821fc447b46bf8922137425e8331030a1afc25a87bb0e6e11b43fd46bf8922062426e84bd06621f5c35f90a9213e1cdc9b188ae8faf12440c28189032e137425e879706621f5c365877d0ffe1ff49b187a28fff4d8c45247fd8922065c198879709ba12f40c481850fae1b2c3be86b50ffa1fc417b8301104d1ff60c4936311591f5e3e787370d6a22bc3dd883712120bd43f847cf8e6e23923cbc1970f2e06240c284f709721e8c3ccc2bf0f311e5e34781968b8f171c9b1471f86aa1ec420086d1a4fa171e2d2871e889b1a9c1fa4197882e11340cb84910b8e1b4426e8495092e12fc25d84b70f961f5c47946d189ba12fc25989168b8f1f3c368811d089a12ec2e346d18cd611349a986cb09761df436881970922113425b84dd092a125c3cb81870fae229415f8cdf10bd1e5e22684b309761e5a3e7c197092212f426e46938d9a05b2226c1970922113448f84bd0d2511362268931097e065c2488693882e1372226c11d0ffa460a0cbc16706aa1e2434489310f9e247c08e8693117250f415f92e923061b1c85488771132169c35286ff04c2214c22685870dc20cec307846d108244541548913038e45e403483df059647b40cb47cf8f121a2449887cf0d961df494a87fd8b4a24123e7c4bd0f121a24498849126a644c408b88990c56465c48984b50f9d1fee36386a50b0d1f3e0c287c48f13062425d87c7030a12dc25987ad0f6e104416187890f9302049cc47c7897606143d147a590fa109444f47a18b4a1ec23cbc1850f6d1e1e47988e510421c923bbd35302da0c8c45e470d89761f2a368c7cb24fa1ec235dc4350f6d1ade0c488bc8cf312ec25b87ac8bef1ca436687dc8b8f06143dd458786aa0474224453f860e457228dc1612782044228ac195244114462a3801c83df3a140f78fc6849f0cec0e6824f05c646121cdc39b20820e3c830439b874e0e6c8114505991212d44f445038bf610f227fc589003913e60f59166893f158c0d29097093e1adc10b85f3003913d672981ef1f6113c610c808889cf053c70744df8086145224cc0c904a111a6344850288c710049b185a50b8d068692381a088a307ec3e444478a4615d400e400f801e207a216c00f1025032e00780ca87e3003c3d243db801e1f1a08ac00f02290dfe00787a086eb003c33c4367801e1b421b1c00f09e90d360078468812b003c04a409f801e027a18dc00f07b50046007801085e3003c2fb42e5801e161a166c00f0a7d0ace007851a854b003c288402f801e00ba149c00f0a0907b600784e68397003c26f41c7801e12620cfc00f08c5) (ReplayFast.packedGroup 6 0x1e1e00a800902211e0e2a0825081d30554109851b01d21d623bbc58903291ce6208848b078d01be18b806e88db11b41264729833e514238fc4a90956317a388c267002d188618c868325624e2c01785ef03da1884a2843f7883e0fda386c5a922f51b4625784ab138d1b362c8858b00391aee11682868d6717f4388465185e61392117c5a9045d024632587d90122194234ec1f91c8519ee208848b1a29063e32b9118800b00140c7467181ea03dc5d9462789b6135c81c41c38eda070c8a5461d85860afc5424615895e278a2e3c85928761ac2281c5a9016e44bc87b822e89cb0c948498cc688db03b4034813887ef03fc21b42b18a9e0ac2083c3f70039001608384af000910c6301932c870b115c15542b1a1c60e14033869a84d309a465e41978c4e187400e4107832e11b40cb82b1020e24a2158c19709ca23ac21888b3056224b419285030bf642dc98b883a8a071bfc84f8197056224b421886d11165139625c80048863065c218890f020e4f1449442b1832e0ac4236c90f086312d4002442180fe46d2158c197020e24a49e288b30f3a0c5c41d82d10d0617ec1699125263e21c49c384210fe60ac44498625223a240458488511d7207b2210c197020e24a49e288b3263e21c49c282b111250fde2108e94848735b420d84c70d360fdc22f41158b520cb41214107897600160cb8115020e243c00284b3125100160cb8115020e243c3df800508ce0c64218847908da234448d841309ca00bc2b08377078913960cb81150f7e0014083890f08da246c34186b3125910c6083869c86a70c5433d4107822a065c1a989290ce2065c08a87bf020e1c6c188871e820f065c08a87bf020e10c2262c41307cd10ce262819302ed041e0cb81150f7e041c30a4353832e04543df800508ce140c083872910e1045608a800508ee1edc23887bb0836119c25687c50bf61aea08ac353022a00140c184e508ee10ca272c47711590d4e08a800506a611dc48b4353800a12b408a84e506a60d5423b847112110d561aa8683031a09542b9834325b50d56341928a86a71a0c1a983552045139623b8912822b12b400281150b8e24c4238891f09ca4c3c36645c786321e742fd847b08e2235c9968922822b12b4002811508e211ec23385fb278a1c3499688af0b8e23ea386d25b11951b562098587a1120f9a08ac11508e2247a08ad30f10ee060c15f88b8800b1b5425686d5022a161c002891f063212ac47284a903061c6c48488af020e0afc435460d880e07c6a25927c800b04540c180050daa04540f888b90cd612a4489860d020e1b3615f88768c1b4afc38641f1800a1b5408a860d0d9a1ce43bb84a903e210ce2e388f683e30ff41a984330b8e10340f847778eee1c74266872f213e0afc9b188628eef1334254872f213e4d8c47b4739895612a4470871d057e217a366c0050daa22a42d284070d99183608a83190e361b54441860c8dab001408a8587032e246c36a86b3832e1ca443886b30bfa22cc15c82c31126205c130925d19861fcc41d91850dc221449c186fe8e53065c15f82b511664f1c449471f90e20afc21846d5832e246c0cb89290daa21c415a82c10966224c40b890f0836120c96489010fe600ac95088508dab065c98786d48e3b106c304810708751b469b189008d9b1b343684679867e4c121fbc465090248d20f0c3450c6207820f8c8f7265a230a002c1150b0e065c00281f107ee1394256891b0f1a22ca272c91f0f1a22e21fbc4e5123e1ddc1918905032e24a420384cd0cf21cbc42990d91b6a16841fb44e5832e12b448d84e50ce312dc47544e5832e05e43f9871d09ca19c41a188508e3b065c08b882b0dab12cc4874671814e19540aa8197094620ec18a884b09ca214410982ef0e82185615f887089cb065c3d5890087ef0d541fa41f18b0e04540028931032e12b44964005800a1a0c0f883f71245138e20d85fb0f690fde1fb8917261e1e1a1fbc197095224b2002c319032e01bc002892d0952245a002c31900de065c002891b09522422002d2b1000a4a2a0f8c6910d0622f2002c5ef0a4613941a9800509c60d543118255031a0d0c1ba84571b0240847d990190c2a1d8c371829503e247f208ac1970f7e045433887830daa0fda338c115066219c236ac5c70f6119c633881148da30d543684671832e1efc1aa87a10ce21dec35387b10da3101c1fa43f782fe1e8a08ac5870f761f2c26183f70f46065c3df84ad022a1f121fbc7cb07ee1e0c19181970f7e0d543d884070fce13343f887930e5e1ce405a834321b21aa41fa86e10b4243943c743f78f620fdc0cb84070f7d0fde2c387bb02fe1e8c0cb87bf099a1ec439790d907ee02d4983871e8d9b1c7426643f786aa0fda34ec1970c1a243c25888ea8c1b12a425588e08b0f1a7408e85870f9e1a742c3811f0f3e045c30687b10b8e1f2c36d87988b8f101c2e3458782f2161c34e8183023e04743f587df0fb60afc21287d4886710cc36a865f20711a762c3860d0d9a1a74368817903061f7a368c60d095a161c366869d0da21ca435b87768e5305e43f546d18c1a0d5422484ad0956161c39486a90da2245c4708913064a0afc43485fd216e4c5c41a46d18c1a12b42c386cd0d3a1b443bbc1790fe91b463068355089212ac2c386cd0e521aa421f83190da20afc89687770f66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45d49c9811085db184c225427d90b21ac41ef806922ee4cca134c1d900ee080a12bc653061e055c19e82611a6a463c10a85fd22f24d5c0ca82a52441072e77582aa838f01e40714167838e0bb41a640ff82ce03fc33e8c631b6a106c24181cb086903fe25588370f42059c13e80ff04ae12a44304257a61e218a07fc10310a603fc3c982bf15c2211c5ce40ff8632194c19d81550836120c2fd8883225a09a407f807f2596166c1758573020a095c0ec829d085a02543d248538206214a431c2bf10c5040e315833b02aa0c441b1826125a647543f99155003a04a414993130206005c143821904fd214e15f84ad174909f60b3883704fa19f46da85af0b2d09f60b38213106e02943d0816b095609f4074885290d716948c1427d84260294265869510a6084c0528315046e165c2b984f310e600cc0aa833b0c561cec9cf82ef10d609f4324864b09124872429c2bf05860ae45bb90b5151d20ee2d28c0c8f4320dc0b584ab1102059c255816b106e1e845e484a9181e4c3c42947a18c56221433e8c17181a20ec93e85a50ef6460ca0d86a7022e0fd424187a0910305e4516483782ce12ac41b888101924c1c2578888911b12b45f4483782d620da445c2b917d5222615c89a0910b12b460a488182d6486a43fc69109ed05ae0c1816a90fb1d9493e420d8356083243dc2b912c521de19d915c8b2f0c5405290b90b2e21d618a8213014a1492439c2130cfd21c6090935a820b041407f886f8186031c00b4759839a02049c040e98eb20c64329833b02aa029439d80e90df11d6619d815504260fc43ac80ab0e23030c063871090d70c5410980a5015619fc85c852524d6165c2b9939e8fe30cec0aa8315042602942e9818f0a4a12820e0c32703824f82039c0731c5d081e03d820686ff263c15a89a082d721c49fe4167895605ac0b3886b02ce12ac0b5817f095a1fc420385a90eba292c1bf93f08fe3316c1bf8c5c82cf05ac0b38b59278a1fc20b3c4ab02d612a4256816702fe1e649e293f082cf059c015886f278a315a438d3c528150016002823e90df316c0158a4890d71e345ae486983062732433c0690265217e903845a82cb3fbc0b28ec490ab153489d484f8c16042499d47b59412169450747a9825e1ed213fc27f0f5114fe199853e908f0bd484a431f86460c7a134c61f04d1102e109872c82430cec090436386760d8a049c2df01250d36187834c82d7211c205885f109e05ac5ab8a4310aa1f2c62e84e505ea0bcc1618b0f173a1acc558416b880e05aa42fc85f108f102c423816a90c70ae45bb486185722f8a423c407108d217e205884f02d605e434e840716ae270c62e885b85ee1392205c40b02d5215e20389aa90a70ad45c1484f82d620ee203840b181905ae0b587f1109e05ac41d84ab16b21c7415f8b28907720ec90d4719895e12ac4be416b82d620ec42984ad09561c649f88c6f0056316a38cc85710b612a4255885f06322184272871905e615fc8968b9e90c34f34a18485f805612ac25789c290b712ac2578799128617ec9e687d290af12ac52583f918b9214e0b5883b095628b460b802b181905ae42b87f110ae214c26184ab0c4612b4631841b1056120c08b845b18b60da405b816a90af215c341825505a21e745ac48578956214c42787cb10ab0fe415c8be090a7213c41d84ab27e21f2c15c8a20909f213c2558b4090a31a0c0c640af834a44540ea80ae909f20ec2558c0d145a212689780b70b524982423c4ad18b520ee41d884582f24ff2421c4b713a9210615c89a4907705e441d483f86424c5a41dc4e328151e5e15c879712ed20e69b18988906f12ac25789a8906b2f2c15a8b84906712b46374831a5a6180400e48298c8e08120dec2cd0df101060de804300821be2413c481232d090e09786310485208e01e803b019e4aaa057c0af0b6d16d60a28e6c85c30b8411841a98ae615042da40af842e433a04ec213015e084c0d481cf03da4b0c04e48218a3a4dca40fcfa91c020f3240dc2e301e20b8240cc3d501111efe8da87be902f130c91f4815828a3d623dfc7bf0b6d204e11b85250b2d201e094880690234dd411b480da5a611d2273d3ed02a2139a405c4e923c1201672581491c3d200e8ce845a8fff056488147fda49208d23fdc1a51f2a42d23fcd0df22de11823facefd02823ce209fcf151cda04fc7ac4525846e149411845d58baa4dc23f9c1d90262477a3f8c4ad09562d6a22ec4650c7a11723f5d0df0c8e18ec2a390ed08c11fa61d783a31cad1f9e20d848302311f6e2fe87db0dbd1f8e1bb85548fbf0984315833b24420a243edd357226d1f668c691368fab040421b47d18836116c0359196863f0c9418f8a288f9f1e8c6bc47cb89861a0c94747c7895a12bc4d947c5895e12a44d647b58c621ed23bacc03096a269a34ec6830ee9027634e809d002d1efe10b82368e9b1954109874c8f77175c7e047b7846e08d402182e08f6b11846b692350d351ece0988129002d1e8e2c9858d00391a763d1801683df1a740f747b187a20fa23d7c5fd216d1eb631a82888f5300cc97247a581124adc1ea81968ac34ad42f087af202911d62b0856500390e6e1cd84748f470b84758479389521e4a3d0c36908c11e7e60a84b3181d1e6625484ab14891e4e2558c648f1f0de41e34789834a42d411a865f1f29) (ReplayFast.packedGroup 6 0x152231cc60926591526438878b098e055c04d86530d061a740088715226a4e2c0878549033e46d41e88661084e18e434d80d509cd21c645f866f8f16071404d88710cde0cf40ab88b706260984a1891551183163c39448a98192073439693d90932086c863466f8f16026c454833d02ae48dc32988c506424c5c38086e70cde22dc25a831304c250c42bf88b90c12083a45ccc89212a31ca45bc8cd11534e143c54871a46e4e144608c6c8fef066c4fa478b81361e2a374c6e914311ca62fe8261032a21c2337c9e909ca26122bec9851612274a1c2c3430d064e2c1c2802f05a619bc0f6857d003919be34185ef22490e1627985b10e51057619f86830c4a35843fb911d070a435a04dc09b02f2280c0ae8b25118e19bc579415d81364c6c45b409b82ba22a40bc88b902f24f9c98b86ff21520bd404d9131037b2ff484a8bee813705e49f393170dfe42a4053816f02da02d408b88cb118a026c0de48cd857e23320dec2bf119a098434f81bc919b0bd45e190951759232e17a8b0909ca31fa462c2f516e242545b148a982ba07144548c6c9183425462c415d82ba230245fc1c5117b0ae45f3415d82ba05e498d8621857e28620aec15d0c424c6c15f86e9965e2c245d6415d82ba22f2178c58f05e11616108883f0dd24d820e2c1c50b0a12e44b74585838a161459288c515e622fc463c11b264a460a462c1c50b0a2c9433788bf82f2280a337c66f15b222cc45bc2bf15cd22ce13085fd0d7e4d6a337c325252e169c272877b23060b1c3778117023a08fc0df8b1e8b0b0c643ce84b1163507162c288bf038a19bc459929d0972274a337c179117e07149c78585262e1bfc85488b3253a19ba459c2b917f919be45c913117dd071633788bf038919be0bc866f117e4f9c18c8585262e1c0437388b704c217f4081828703324d8410888b2916f22fc45c88bf27ce4c5c37f90a90cde18ac2c2816d022e22dc95288c305822f0c94e8bac91872b4494e8ac0916f0afc45b48b396e24a745b1466f917e4f9c18c81550b0a0bd432993170dfe1c0485486e70cde09842fe820f050e0cec0cc936104222dc450587dd16d519be45f93e7262e1bfc84f90a905ea22e439b88b3191e2eec9a780b50cdd22fe45f88c109720ae44d148c1a636470a45fc68307b24c7c88e9285097222ea45ec683263e447494288bb857e265a0e2c4b9038922e6527884714c107160e289e8916722cc5b548b7965e2b9c5e188b585ea1392337cc8f0cde4d4c94a860f022e16841608e9115950abe8e782ae80830c6494680409167139464748b185b622be17188ad84ca1282455c02b162d22a64238c58914f197c98648a5a4fa3072451cb490a063072450d095149d07160e2929d13a5227e2d39010810f0c5c10990b9068619548a280870b6216bc178489d867e4ea2117c0b7045d215619f91152442215434042818b5a02dc1404897826e3d12446c33b039a06549d146998d320df2445d0e104a10906983812f048121a68139069074a39ba34cc69910d12176a0f86d710b921a62a585d704a1218e1e78545078d0a36290828c9067055418a874c8f331a24953471f8c4611a22fcc59b0bf112ae1bf816b263e08b20b5c71f095605ac9f782b911190dfe38f84ab06fe05e40bf879910c62e0a3ccc4af057e26a21bfc8330e3e08b4255837f0632060c3ce886328350dfe38f80ff026e08b425584cb0d061e64422818b278a043c77380f706fd20ce41993fc908b047c08e8a208f332f9415a8ba08e3f1e6438f822d26361e6438f842518c520ee30782588f3312a4255822d0e3e20ec3cc83191ac217ec60782bf173d20ee38f88338956060c25693ef057e2e923ccc1830e3f08b49fe93850e3d1e4e07b898f01f2271207bc0f501ee2e7a38fd3fd09961c7c0c5822d0d0e142238fd3fd045a12ac257898f057e26a438cc30d0d0e4892368c6251ada0fcc2a6826102ae0cfc32a8afc845b12ac11686d1182e222c11684ab0da2305c41982bf095e2e9c4e688530f251b46255822d095e21a2116c89d045a12ac07f86d10e320bb4257817913410bb623882ec8e3311c42558719095e12a4a2082bf0e3e0bb451087dd25d242a45f186ff1ad21b840528aee8e3f284c9748b768da3225c608422d908a227411686d102f212ac38c871f10a61e6408e91830586169c0d186bf16b11c7e25582bf142604748c185a517391c66516811d1076460a368c4ab113a08b442280ff182212ac07f82bf1742214c38f422d8da22274422865309561c640ab833d113e0c4c1308d35045a502a44fc4ab113d1c6644f84af128626a408e91830586169c0d186bf0e31227e2578899913226a2368c0ff0da108b69a886090aee0a1c11690b0913b05fc42284ab01fe227444f84ab08e212a445082ed1441228697493c517c5227e9e284a918bd22769e388448dbb101c36e4845908a12ac07f84ad27e231a408e91830b4a316a176cc39023e0bb244cc2bf131d225e15c8be49127086400b48918b520702447c2b5179d17e61868d61223a17e48dc9298910b44741f988550db5220e18492249103047c08e8a1e90c30b0c5384345868a11b434d485384c2446a41bc68b0e2d1e9615a899c8ce319c44ca80f913b11e86187931c8b370c243f0444b814a069485a80cf042a0b3403b81d324ed10b6329834c8223)) (q (ReplayFast.packedGroup 6 0x1d6c21884830fa2481c8e84125824a487a0b5c16b05421ebc25542a1854212bc0bc943112e615fc41f89d70e06101c2d490be8543216c18985fd02f219a42bf823f86421394426823e82d705ac257817904b909ee3e7801c84e3180c20f8101284a10e20b5c27110b605e4256816b015212a416189dd12ba180c3fd423988f611c423b8c5504723242138c179095e09c445a825c84e312b44b8425d895a27aa12bc4ad095e266211fc2f512d108e62188c8a844f12a45d442259d72432a110c2fb04220cb492a85ba8437073419d86250c5a4f6495292a3054e07b406180c701da159c1508016841f0884806929127bd05c6196817083af3de494883ea838b46d427490ca83770bfc9db4193891e0f9c1e883eb267a1b52074c11101d105d689a863b1ad9044608887e910d104461ce83a90756396a014c063222200a2074cec71cd9023650187f71431006603e8079002d0016002808d00321654a2a4019811a00143d78005011a42dc0548595046a149c3af8215042e05d40748179062e42e435a8019225a17bc32086350b724b9c0878111003a00f40dd808100ee07ec8ce881b0aaa064c92041118222053c0a88e1a82233c7c0a58e7a81d3001418b808d0152165485c86b5216e05d4a1885b904724b9c00c863501d21e1c08787b71a96003407382dd02220fac07083e9256e296471481511ec103a6074800482eb00143cd808c81d30d4c0c5408d81d205fc0ba8005011a03a412b925682f74fac0bd8edf028e383a074c08d09ee1a44074925702eb023400285fd07c6330c3fd8263014a0284086870926a218243c48cc301ae099403b86cd03ae49da074c08d000a10b49e3818b011a001435980e9146a0b0c4fa40e9800a02342fe87d30afe4c7c35981c50586230c55b408d81d2023400286910a5903a6046817f01d24f1c15a8b3b02ea28920dfc009021503a65d181bf165d0236046820f1716304c343800501d219ba107c08d041e470c002835707e1083e046800501d2470a046c08d041e19bc5c5420f811a470a0dfc20f143105d65f3850317dd02360ba808d1826152451a408d82ea02340df82bf132e14ec5d641bf82f2286417988a082eb0714046821b0662169c2729297057e460c163877b022e04743778bbb037e08fa0aec5b9113d02360ae808d18664e1451a408d811a4e14310415d800a0c5c0ae8c3318261e742588c2482bb001418b81750f3a057445d84b5057e2ed20aec005014a057437c417596e231fc2818c6c82bb0c5c3ce86830f964a3c3c3817502b9086e15f8b2e841f140c5d641bda24e44ba07cc0c32579026e169827a811f27244e983ff1379023615f8bc2800b026c07c800502fe2bea002c0f902fe09c407c809b0cda05e44d88005011a172c04784e3096a3092047cc33183a1694a18858f0b122f441a080c902f226c4615811f0c260cac3bc85fd0d7a12d46129257011e430c2d991d3022612842a082e30c9a082c36f846700e24c52047c4f717a230ac08f83410192023c6ba87cd1b3204e42ff81010dbd023e0bb8f67092a18f408c408d81f2001404d827102f226c418986531a6a086c25c8c13118250c2002c09b01f209c4336817913620c046198b4904220cbc2d394310afe30741078bd1037a1b943a78227044a023c04686fb198e172412f825d0ef6143c37785710009083ea18857f18662d2419782110626055c3298261067a17f4107857d0dc919b698f827181f205fc04d8b8b0cde026c5c580f904e21524609838511521a72330c48f0da909c604d8b8b0cde026c07c938518662d249ca85b9270a30cc0bc8b8b136203d417d8f01021e17ec80782710df5172e07c809b182615260bc868681f3152407c8a0301362bec2fc8b2511562b6207cc5cb01f217e619a878081f3172c43f80f88afb427c37586f7107619b207cc5490afa298450585a70b9628649e28a5301f216e40c1810f1e0115f62be887f0b9515f62e5830d0afa0cd49cb457d8b9615242fc8183278a043c37485b9272a15f407a8f008bf315245b88b0918fd172e2a4809b146a30cc2fc86610136152451a809b186622cc04d85ca8cc3026c2a48c33146a19842fccbd10bf244c2330c09b0a9230cc51a87150cc1172e2e58b488e2b026c5c58c330c561c5460e478b8c561c660e693d901aa080a38acb09169216948c18117254a1a761608a9c8cc328d461587dd0bf31b2c3be88a48a93026c2fc84ef0a92026c3308b490d3a0e14609469d81364c6c343c4b91361198604d8a350b972c2460e45498136152457d8ae70e320ad457945498a92026c2e58661070a1ba2330c4ef0cdd172e2e587190069172e38c809b0b96152460e8b09070a2d222fcc4ef15f515262a486610bf212e415a8be68cc312e45d145f981361c6425c8c128a93026c33085490bf2060c337c2b517a117e615a89a28a93026c2a489b10d0e17e22a4c09b0cb61522330d3e51715172e51a8183128d152686d9285223907164518c128383158c00e41bd8b5a427c37592cd0ded026e0de809b246e07045929095162d070615f931f15cd06f604d92370cde070415c81bc8383070433781c5070a22f20e0c66f013648dc2a48d8d119a4c5ca1886ff0e0615fc37586610ea212d446288b927062ff463f85a90b9607041fe840515a21f24629466193d24e0c4c24549a63e) (ReplayFast.packedGroup 6 0x15f427083412862163c06488af0b1217f4189849502f2229c36f87db050e4d5c08680fb03f718ec2b182e9003903ee06485c92892132c249834102ee125c0bf81790c9a183c351849903f6507c1a280df084216d407d8bd688433d7c7b085c31eb10d16a2483e707fa132c24984cd283e1cbc79c909f0842047c1a2872517bd1726209856901020f222bec26d00920d04265817f0d2a0c4ca18858f019222bc0bc87db261515c660c85a5185114d61a081570caa06ac177869b0f82124ca1282490a6a4e020dcc1b9114e3e54456456da642155417193568aab224c9904345823e2f1a0d5c2e304c20d12067c1ab26aa033a294c4ad12b9149e3e6935908db0b8c236450b860e4d9a270c0c90682438424c824d218643042a582ea892b03241a0815704260c3c01180a91b0a1e42225c13d26791096109830f0ad9108662384b513750ece10c8eb0853b106c9a6429989da13a431940ff87663892024c0ff009208ac14c832d0e6e1b2c3be84af095a21fc4048183198e27aa14cc04900220a6443f829d084a152214ec87f09290a66024801101fe21fc40484ad144e0bb45314199885a2752058c3110e3501261158011009202c40cc82990a9212bc25683f913a90a6620184ad09520b0c15c8ac708962fd20ccc7c70806503a058c0490022132c0c580b10955012607f822b002201240cc921a847310346044199833212ac39e832d0e6e42a437f84a9095a503c41f8b1c833312ac0b7c73d0929012600884cb03160664369822b02de0cb414c80ff0022132c1168471023a1cdc11c84a90d8e0b743a586a508920da436980f3023a0cb439b86c70d7a054c0389431062617f413084f7114e214c0aa8653087e01248bb829d00c64e041058493035214a20ccc29901fe11c4115816f065a1cdc08e86c70d4a11241b486bd0e9612a4265822d00221cf421f813709ee17f418980498c1e196c21f8f4101ba138424986470eae0e1c79d871b0e8a142c079804903f2054a0b7c2990bfa50c42bf831301fe08ac008816f0842098414381990872161425489fe88430044115852705721082293ca1f05da28e2210c9fb116a28a214cc011099620f211cc32d087e04743a5860f244250ec88a416f8e7a12aa07fc0ff02de21fc0c183fe82df03fc14c822b0f1a12b40c1816f016e21fc210416f865a05bc365877d0a4e21fc94b82388a4f0cb40b786cb0efa42a43978527099a12bc19e8cc70c7210344e0452782de42a439784cd095e101c4ea43578b52169c528429981fe004443f8495261e1522123c299048d0cf625784a913be00ac4e742f3983200ac614423f895e12a44a240ff895603fc1158011047e0bcc19e835687ff12b430a435787f212b463c433d8f5e4c7c19e84af13ca22d44b6433d8e7a12a458c88b519090bce19e83130bfa4c7c3348c2f0afe0bca11fc23f095a296a11fca330f5e4c7c50088b514b903fe115801107fe03fc1ab83f9099608fc2548527095a31d2210c4af13a908fe1fc83130bfa1ebc98f86690afe12a421084af0e7a08fc4eb442198ee22d458a435786ae12bc24a873d084115262578420892b12b42548a5486af0c4c2fe87af263e19a42bf849506ae12bc39e894a892b0c84272884d05ea27f21abca5114ae11dc1ab43ff87fe03fa218d4110c990ffe008822b092a10c41ff84cb281e149e39e818a8a1f169c18e43ff87fe12bc4d5802b13690ffe18985fd0cd2163c9698589032e4c3c1ff8467273611d43264431a63e503c2618623086212c620d84830fa2116c8839116892b125424fc4af127d12569878439895228c2216d12f080e4ae2210c4ad12910ffe38e83ff0e5e0bfe25482ff09990ffe19690a9213e44bc0b68cc71842045c08d867917950fc62038a2e87d3261c9e2898086ff12bc2548980845708ac1ff822b06fe4f141f4437f84562c9c1bf83f116660ffc1158b2b108e2b5425490b70bf62cb21f8c22b095e25d41f883ff895a2cc21f8c22b06321e741f4c4a9165908ae115887f030612b425789868457004490d84ab07d21cf4115873d0f5e12a45a28b6915ae211c5af43e989564c7c39e822a85f74ae4898422b895a12a45b340b1815216548e080b08453101c5a140bd845608a41f54011802202f40bf8179056312bc4bc40bd82fe02f40088179095e262a14dc7950ede3ea20bac2b11d7e35b205ec29b002205e40bf82fb017a1b44257899d0576254205ec6d1017a05d21f1c55d0b990d5e20385a90bbd0bee0bf82fb02f21f1a19ec4ad18590cbe07083ea865706b49ff4175834a08140ba8d81093d0bfe2038c1885e71b7460d429b802212bc0bf829b02f226d419794310afe21344d5429b82f205ae25689b2825716a4610401182d60044257817912e900460b5837f05e604ac0bc816b095e004414d412b895e05ac09542f3895e05ac095817913360bcc4ca899105fe20b2179c16b02f2138c14dc4a9132504ae0bc84ad13310316062812a82d705e40b584af05360bcc2568986853705e414d898312fe20e417fc7650e690a6e0bc879682d70a6c0b542f3862617f434187a105e50a6e14d87a105360bee18985fd0d060bce33191352632108214dc29b095a1b440bc84af10810a86209848f1f150a6e257829b064212b40bc8f6f13c627541a5868d0e690a6e263865502ae05e4311829b27f6))) (q (q (ReplayFast.packedGroup 6 0x664265821f281e12ac0cc8683070a10942408a32898f4fdc51b4481983610b45a34019898a0f4c00c43f780c2038a00cd2bf09020fdc00c878f032112661a981050fe1066627780910306095c2568183033212bc24c419989de12b40cc8183095e1e344f14199895a12bc0c1898702fe11c40cc8948826b017409a443381aa000a104c5a104b1007e020871b0f0e43ac232849d003e08247168a75086627ba24cc49504360b042944495856a269221dc43b170911b60248979136a262c25586b512ca26ac584893f24ca1e92225c2d32889109635b86b52362012421f8439033e10cc212419fa3620c6438d86b70f0e45dc94585892562148c0cf85ef223a044c1554433906a10cc15a843b96122b72219cb0915d9109611582b516691086262848f07a20acc844441f880e0ffc257847108521334397909f03f620b44f593c513690ffe15f801087d302a42ca831721710d8e20987c886af0afc4ce4345898e2272095c5a702550cbe4d588571091021e32a834306264514043886f0afe164445880070e0d040e2908102827b122409e429b83d20a6a195c039065d04462338110863f13b444643138142109217dc22b165d01261368048815f0484057409d84960272178c51b021d0bb60f4881e834314640d042e98702118216ac3570f690b2e1a18625235d0a762568a1a853310342038c0084e32594138898a8373277c0dc896a84f7211c5264271a89e2542129caf91536075e0cd81d6843328544fc8847143907ee1f4897883bb213460d4123985a048c5e941b9908e273a0d5c4071841068e18f834a827b4b4c3118db5228207b2081c1fd05d503ee32a8343228a0c3c05480fb05ae1d32048c10301221954136804906864514255813d106603ee18782130152026421282370a4a06e400b4091899609b4024810300ca12ac07d818b19ee040c255826d00920c3c10980a9046e163429290b50132132c03287af0d2a04f4425867303460b340488493018e4b4c0cb827b0c9207743c1413d84da012408184cb00ca04f20d1c0990162029c16680c7018505de16181a282df0b0c4ae413d81f6062a081c4ab095a040c0bb81ab016203f439e816f227a0c440aa813d03f603ec136804909960cec1309155052604241438219002e076434f83f3222a045c77586950c1e06540b181ef230e06b4569410384da012409e817703561cf408184ad03f712a4a0782b917e905be07d8177027a05ba0d5c18302ef03ec265818b04da0124210813d03f605dc129813d01f609b40248271254206ac30784ad095e461c08e89e284e312b425783ff05da26920bbc17704a507ee257825c82ef4b4c136804904e20d8c31581fb003a19640bb4271827a4fec301932d095a12bca1589a508f6103417d4253827a03ec2a441fb8c560984183860128221f7c2419116827b12ac09e826d00920c4c2fe86690b121ca443f931f03f61cf41298271057212a45fb8af1108e2fb2138c27104fb12a45e64271823612a461482638ae2460a129c0fb0e7a10e415c84a9144507ee43f80fb2435074685586e0838f107c3ea40c38826071a04cc21901860f4c04c80888373031c45741ab84c20c1c13e417784c20cd418386b110b2076c0ec8129017e027c013413d89d213ac178410984c221dc019828681f712ac1368049092a03ec2554101a83e217436b86110d7103ee136804901f60a7406486030682132c08481b903f604f434d81ab1aea05dc08091351bd207b419591bd24de443a080c3410c06032408481d1002e107c080843a83a349bc6cc832b03da19d4165417784da012499382d505d250a42b692d100d23ea4379413d8682180c064810903f606e414e817f0d2a04f40e882e304c611b41268177039e125c00b809f011107461a08603019204240fd829d03a204046a9828b05120b541268253224212620e8c0c904e249bc0e842718682055c8aa8289050e09fc10c801700ee10ca0fdc0c904c2049499f81d1868a005a09ec13d0b9e0b8c16a8298827b04f424c41b98682180c064810902ae194c189870926a21e743028271115e06e41778219002e01dc6cc81d121e90426084884f03f6112c21d841d09410a76241829d024d12667768648853337f40d982991b5909c6131827088970424991934a886736640e885b288431a2c28541d183a2158c10540fb81f612aa1dec0db0e850ece8aa8292825b1914145412781920d04985812d024e10cc1a2c09f0765083603d820c81f705e407d42eb84a209342a082ea85d30b8c16a81b283f70b8c16a935681f703ec27b93fa836750446fe413d8a824f6c9288eed0b66192c1de908c8273052c78e40fb84da0124265817902fe03ec09c931f27f504e613084950d2a0c4ca1888a9114d03ee09c826d0092032407d869b263e12540bc8341089604f42cc93310d5a0d147ca9326827309b402480fb1a8a032434d8179099606cc174863b0c82158c2b381fb003a09949698e950f9a04e4075926f05110ba6064869b068a067c6b681ed0be64b4c174864d027249bc29a4345a37a337401d9136836709b402480c901f61a6c24a817906824c9c16a81b305c619049ab9358836709b40248341019203ec34d932705aa05e424a85271a8a1a6c1a092d31b6a04b409385b103da155441881b2803f038400f40fb84da0124265817f0d2a) (ReplayFast.packedGroup 6 0x642a44073857e1f1a024c049278a12ac00883e90082007c03988a9057e12ac00c88571356254426682710b4a1ccc209875107c6269a055c019244501ce00c921a80934f1c00c81fa808312bc00c801f04ba007c00c82bf278e26d2017c8471725006600c8073008200bc0488049108e0d52024c049008200bc04884ad15d101260398041015a007c11680a700220264017809102f20d4c439849901560124082819124d6073c12884ad0b42286c9338b7c80e701040178091003e12b45e240418032007c1168011005e02441f481790432007c1168073015a0044048802f003203041f480410572054c4238b7882a7007c1168099014e1be40c8826902ed030600f822d07d20c9418c912d0afe21345714073815a004400f822d014e1be4082817907d20064017809115d6287437082b90dfe2dfc854908f287a045c0398bbe815b024401780ad095212b45db40ad803200bc04880c102a612a40564153803e08b400883e9005e02442548ae48183007c2548bb88033060c017809105e2060c0178091003e08b42548b87018211c423d8b8900322e02060c091030600bc00f822d09522e1c0bc8a11171e029c2fd8661170210340f88b84815b211c5d4402f857e00ba039c48300320cec31591db0bae0aba017c183095a00ba024c315217100be0bc80ad005e01cc02480c117a628dc08d91830b4a307a060c4e3111d02b601782b504f900be0bc80730092007c1168011005e029c24c80ad146e064c604823908f6133443e8c1e815b029c04c8319015a181437c85fb225a06442bf8589032a030400e815314660cc40ee415389061ecc1bd91da805f004419d8073012200bc0a98a37146601043c5816a82a70044048801f045a0cec01780a702a611dc9cd84130eb23064203825282a7007c02484a90ae2511c17f40738092007c1168011056a01cc5e983e902f2287c2548153179901ce0bc80730092007c116809100220264053849902a628dc02086f9032209a40b5c2c113dd054e00f822d014e21b40a981930471054e05385fb0cc20a62039c1790092007c2548a31023a098a024c4ad0092007c0c181aa8093007c0248183056a2f52024c1530122007c11680110306029c61a8c2f07d2010431580490e322a82024caff0336012420980e100e6302a0a9c01f02a6060c0bc8a3882a711c426687310d7a1cbc8548091003e08b4008811d259e02d40c180a70fe230d437c804101e6054c1608071255a2a82024c1e903ad00be4398033005d00460cf804900220afc0b581990561089e2d28b4283f70afc3e24199809205fc0cc8049002205ac11384af198e07ec3be86fd057e215c4d784cd0f8e11ec114c825134d089e024801f095e0ffc4d584ad083e1f120fdc4a9057e26b20cfc17f00910666024817f009200440b582bf003e12bc4da416b82f201260b58049033212bc49c419982d601241158183057e281a024c4ad03f6067c0cc816b0092089c49d8a1b278a216c508422783f605ac11382bf093d089e0fd819f02d64f142a441fb895a060c024816b03f628440cf81990956286c27282f526fa27e20fdc19f033205ac15f8183095628bc41683f10efa1bf4266847108f628cc00c8a2a833f05ac11f816b0092067c0c182bf087106660b5801f033212b4531419982d6007c2548a57278a06620b5c4ad095e089c0b5829d085208ac15f81fa844f05ac113829d04560afc255818304520bcc00c8b43167e101c23d81f085e7060c179422984560afc114886c853b0a7411542f384560afc5a3429d857e12a41bf81831689089e0b5801f044e12bc4c4422782d6007c1158183057e2d320b5c4ad095e05ac0158227053a2754015804913220afc9e2832e853b007c19e416b844e007c4f5816b09564df44b98b0913ad089e113829d00560124255838505e60fe400c82bf1726331c23d840d28950fe63288baa870b00ac0c184ab05e60e1400c85a70532300494a847b28950e160c18c1a85e704741b94227853a00ac17982bf0092089a179c183003e12a4179429d8306012400f829d07090066053841300310e1600f812b1842101c3ae429d857e0fe45d841998092007c50e82bf147105ae00f84af0952277a00fc091003e05ac12b816b003e06640bc829c8333007c0b58199070a12b400f84ab177a003c2548bb6870b0e142038354870b0c8c4324199803e06640b582f0813b0d0c32a809d005d05ae0b58385095505ae00f8011009205ac14e801f009200440b584af12761adc0cfc4a9142d05ae0b5801f045601240cf83f9003e0d562568bae833f05ac2558683095e012400f822b07f2264415c8b790f96067a0b5c01f045600440cc84ab009228440b582f1895a2e320b5c79b0875007e25782bf0956007c0cc82f1070a05aa178c199003e1f1c00f81990cd61a0c236421f8eb6120c1e892db23a1007e15f801e813b0d0c053831506a602ac439821321720414935824d013a49fa017c31506a6084c3ff82f0803f12ac10f800f02f2007a007c6230986055432a841b0eb6120c22d83d107a61f4400781910a964fe438d401f8332503c10f8623098612ac13681990d060c643e588510cfa0d54017879b0a9a150400f421f82f2087a0c9c4130325087e256821f0d6e066451b8c2d08e2307c21684071696133439790a9098e086c1608a9e843f)) (q (ReplayFast.packedGroup 6 0x5e425d82988bff0afc1ff45f9830a25ea2fbc2ff14e22c045324111822217e45808b210bee3dbc2ff8181140917fe2fc8b0109ca2b6c19292e915ea098419d91ab0bfb1bfc1a545f78bf22c0459085f702fa28149748af50d7e21822fbc5f70bf300141ab45f796022c8456d8cc702fa1df450286cb27c5044625d82b102f212ec1588111030a0d52088c4bb0562199c17c84e5064a1bfc854909f02da1c9408b860f0bee47540c281108bef061428d42b18bee24dc0c082b08bef0ac42fb818912c917de2fb89730bf20ac45808f6f09ca0ae44af89630d7e0b0c4a645f9857e25822fbc2b1097e1a24947887a8bdf12ec25982688bdb0cd4183826107660a1a2efc523050d13a6274932a81ff135c07f8151029e3832173c2e700660a122cac005030616522edc1f1083e02dc17d45cf884a02dc27045cd845a0ad40f845cb89760972083c1ad020d1726080820b1f52094a2dac32f0aa30ae41ac40cd861e0bbc2a880cd014216222d8cdcb09dd0a5625d82948b2b07742c6c4bb0859162616992ee8afb160c197437d86fa1d843a944f9853a00ac11c4295897213da04ec0fb0139000614a85d10d9e186400087630dc613e2008c0112219023e008808e8ae30044973400580220012282c0110a0902ce00880b28adb004452c455580224eea2a4c011276514d600892568a6700446ca45298022436a293c01117f1146e0088ad88a330044505450b80222dba207c011081d13de0088c6a89df00444f344ed8022316223ec01108f9138e0088c8089c3004459d44cd8022268a265c01116f5131e0088be6895f00445ed44ad80222f42255c01117f512a60088bfc893f0044624449580223182240c01114a511ee0088bf288ef0044612447180222d92236c011190d11ae0088b1e88cf004462644638022278222dc01118cd11260088c2a887700446464439802228fa216c011128d10960088a24883f004450c440d802228d2205c0111861101e0088c1287ff004460343f980222b9a1f8c01117690f8e0088bba870b00445c5437f80222f021b3c01117850d660088af286af004459143558022280a19ec011162d0cbe0088afa86530044565431980222a1a17fc01114dd0bce00889f485e3004454a42cb80222a72159c011159d0ac6008896e855f00444d8429d802227a214cc011137909f600889c884e300444cb42698022276a131c01115a10976008895a84af004455b425380222aaa11fc01118f908e600889d2845b00445f7422b80223072114c0111581089e0088984843300445b5420780222d220fdc011149d07c60088bac83bb004452f41d7802231420dec011186506ae0088a60834f0044649419980222dc20c8c011164905de0088c5281ef004462040d380222e5a065c01116a5007e3ac80d3273e049c18a830905a6084c85a840b039a0cec91a81ab034e06642ab8191046a0b2c0658767054e007c31f86370402167c21e8177037a03dc44d417786b2075c0ee847302ed07766388c851846320c2c0846283af11e40bb41998332073410540f781ee22620decbff057e2e420d3d39f01a6069c11a81cd2406147410341ab81b2102a0cecf091e2e0e34787419981aa102a0bbc533274217b2069c0d30815049e10993ad2171048e0088c310332048c2438c2c824700446188177037a2f4c194843f024606640938c090e6e1b1c352819d035506f60938c09033a004461881990abe30d408e85f70357119c2244199824e30240d58c2d183e0dac0cc8a37080a06f408e81d7208a49047ac41bd824e30242338473185a06ae0088c31030a26cc0d580111862049c604846b03ae07cc0de80db0c8202aa0dec0111862075c20d8437030212f40938c0903ba0f9c1f583d307a24b2c0de819708be186c91690eb015600ec3d941dd802230546188185097226ca0ebc011186206144d98415097230520dec011186212f40cb87d0833f18bc8914127802230c40c28c1f0022067c08b8c31030228dc093886b1869067e0088c31033e121420b81bd030228dc25e8827183e14ac61a85a50c56460c08d8bd2824f0044618819f090a049a0dec9b3035712d4613419f802230c46168153183e30d40cc8a37023a21aa0ccc011030230c20c8c51d240505de0c08a3682d7195c32c801c82a71244093c4170a5504460088af30c262c7a074c011137a12d462440c186460bdc0de40ad80224efc63e40ab81d204440558869074240c2055c3ad284d028e0088afb27962e2a046c0110119024625b879e80e7187c2ed40498d1e0d9a020c01118fd007e31591ae8033169c1134011812212bc00c804104ae010400c8011131605fc00c80410022262c024801f1275012623b93c51325007e00c801f0082266c30689908023010400c801109560fa44b0801f1336211c4c84041895e012402084ad09560064008801f13d611c423b847b13c627744df932d0826275403984210566028c84681270afe2524198884c80e70ddca1a4049802217e42578041003201cc15f8049135d01ce2388040809311dc23d822913590106257804900820064055807302fe1522039c04100e502ae00c807302fe4f1411f4073856a00641ab4049808200642578049095a1252024c0110bf202aa020c4af009201cc020817f01590106024804100224a8416086f280e7012400c8072815b) (ReplayFast.packedGroup 6 0x2340c180f901260034059802702f2023c0e681d8811f0624002859d01f20cec0c18179011a093406c80d50212082c10186410a82010c2a4835b2702191c147808f087a03d444d80e8821316740848fa924861524719410984ba12e412b408d84924842013c093001a027c01380b301f20cec0f0824d0e5a076c04681b709d60422046c72d067609340c78189000a05fc2d0818301f207dc070803b065601f42bf93db08ae09043b480e90d1614142ae8f7d063a02320fbc189000a038c209824103ee1a2c92841e18126003404f80b3031200140c180f901b2035412581e107d6080c9ed829b048107868c0820b27b60faa059c189000a05fc2d0833b0306084c1ed80d7031e42e411885250f22114c18d80b50b2a429405984bb034d024e0c180f901260b8c133801710de02643968189000a05e40ecc2c104ba12e4160825682f30dfc25d827082131a2c2d9409381260624002817f0b420cec0c180f9054e0aa40e6824b0492045c2cf82ef031e195401987a7024209e4320810901b607dc1204121883e460c1b3410988ae145c14440f9867601941838261030614240c4800504be05e435888590242076407c8249021248c4320824103ee036c01d8027226e45540c7860b046503e60bc86b103b205fc12f85c710b20984183833b01f21ecc2f48043004e17b20bcc50903c20a8c13f817885130d5c25d82b084ff078412f8509060e01941248635021307340ec8261050e20bc08441e184be06240bf850906764bdc31591771dd601ac31e863b03c109a6315917684bf0c1c28482610f5a0c1c130828924320cec35881d907c20eca120c5cb056507861e585c882f3098499b817904c21d9c42c856f0312060c183833b0f5a18d4143935707c209fc407921f0bdd068625d829c82f321640c4800502fe07740bc868b034d05e6307833110021df431586cb0e6e10ea0aec7f5029e052476f41579fee0d7c7ee40018a7a0002097c12f02ae41cc1c4903e82af0e4c1c6902c825f4134810839f20bd04961c282b50959034e2ff80d2819f12d4062c2b5099900c62c784fe804709040ae84bb03c20c840ae82f902ae09b40678023054a160c10881792226161438284cd0dfe1c0425980310dd61db437b914b04be0684448823880470d040028345018a055c0bc8023019e05742598dcb04d2049404f81c507d6104c097434183c2057417c817909ca0a720f0c02303c205e411342a582f20ac20abc15d02fe05e431c84bb0941044e34a849a819f05e40678dcb02b9033e0ae817f02f218e40f08179057e09c4187815d004602a417c817f000a08e484a829d019e1efc279854d0a8230dc32b84cd056e455c12e40cf868a033a064c2bf0572132a011c241054a05fc06480230b6a06442d181110cc1008e0648241068205740ab802302f2084c86090c31192044c1da86630e76199c335c2bf06cd199e17c82bf212a07c2331c4bb019d0a960ae84bb048205e4064829d108e08e213ec2bf099503260ae84bb048203240bc80cf85721332064c15d048205e4064869b03c212dc13e8099054a128406782c304b9128615f8270891f0b0c17f40cf839a033c396446d85820e12120c17f02f20abc0f0c4bb02b905d615f837e82bb07840bf8005081605740ba87590ccd05d6002866282bb05fc002850b02ea1a540ae81a682eb0014285823f0b5207840bf840b094219ac0408569000a1894062832102f213bc17b834b0dfe1bac12084b502ea11b424783ca8cd700140bf86698816199e16182b28cc70ae42554659897a121c3eb45938b2645fa32bc3f30d2919462d4822c8c2f081c15c84e08c2b02c40c543d5800a0f540ee45eb8256102a2f3c0b712f111a60a9936b08d1130620a84c08bc30ee47b6456187be4622281c5030ac217842f345d1823a26ba2adcf5b1eaa0e247a645599c2238541cf8e188a67211408d8a46818303040ee45038ac2140c1d083891ccd140e72d8395203113de2998207065a1032095c4b7080d006600c812b16990306277850b018208fa1eac23f09ee140c2854089842a025c04483d510250e6e25f871f0c4614ac3e887b90c35090e15f82fa825f07840978179097608e2097c39b025e1ea430280c5068a481c0f084050ab205e412145599fb63f7407081511c8d124e06b882088e712cc23b412f873649943238605080a03141a2920703c204bc0bc847301c2012a239c4051fb6090e25d861483c30e6c0028605047e101425080c502fe102c1a2920708e610ec097c1e1048605e4983812f021e035406c852e88e7189493282910c0a19ac21f836b08e63f743218647092610a47ef8fe51fc615642ad85d1057e17ac30b44a182fe001425582b908150e6e0bf80050d2a0e6c24dc5710ca10e6e00286950682032432b90c12186126c109824d0942175c302839b210a10643068ff487371144890839a893700140bc849b0c09195e30281790046001424dc6570cb20abc24d82b08cc30fe415f832e8cb312ec32bc40b047e0d5c42381a6893708e424d829c8ca316e4808463989760aba319d369095918be80693d52009188611582b904590bae0ff82ea8c3308e42d2829c8c2b08e41b584628c271a5480846118a92167420c90770c1b101420484ec858b0b147df8e4a858b0b141d283991f99182683583991ce118160c0800503ae)))) (q (q (q (ReplayFast.packedGroup 6 0x54c2a0856b0c020a32126c6230d12121c18582db05a2193c1428153040200840bd922d0db1022601080890a9643c4906824580d605ea0fbc4790041065e9089115054e0b4c408406380c64aa20c0c68f000904ce26682b504e1037606e844308823d0a073cf3501ba11147f240b381ce09a4099406fa2e202cc8b885c30b8a401a003c06f01c2001a07fc07b00ee005a003c00524ea001a024c86f04a1001e002806f09a2001403783171be6001403784db000a01bc18b841503ee01240c2865321ae15fc2c58181000e065c07f8b01021d065e21383d70026444207fc1d701fd0126002806f09ae0014037841700420c5c26d90d70b16164402481970c9e151436c41f7800a135c037400d801a005404140d781ae0b820dbc5f51ab906764028151028a3ce209fc1b702a22052055c13f0156050c0a68e2282bb0b5408e850081573c5477181471c2901d605583cf004101be0028b010d1e01bc0c2810f0eaa0c5c86b86590ee6012412680750c6e19142a3818109ce091406d8231242204dc0ae4075830a043c0ce90e10a9e193c24880211eda01d40fb419d821e06740108491078909360028b010d1e158c126864f0a9e043c1e2819d0041093632c8b010d1e12440878021033a3db41be423388120082112c1491eb506760ce8793081213f20ebc1410292051470b40759f5201d20dbce6d0292388a0c3c023031505de016850d074e1d22057c30f067e447431280af1109041e0d282db05ba1d1c8bc810682af0dac01041318302008a088c293051504062f981b281f70f342ec802081ef032409240d38792140c01040cb82020082047c35d004101162d392970df61dec3778258805f11fc1cd4021811e00bc02280cb18121dd4017808f00420ffa047c189011d032e02280f6811f011408880050976075a022c185005e060c1ff402f81a601140178c3d011e12e40ab4045805e023c0658c55082a196402240cb819603de25d811081a703ec047402f811e034c07b8131097600bc5854131836e04c40bb80d305ee0c9487d85fc8263034c17b84e5026212e45a741778c0a034c04784bb005e2902098c0d305ee425407b80d305ee2c0c2728b5107d212ec62140f781ee034c25c84bb011e00bc61d40f78c0a034c19284bb108e4c5c37f90a9011e10540478a3b18861cdc32c8c3e81a7055c04740cb830a023e0478177000a075c0db860508720c8c06984670e6e0b0c85482530dfe086c88980ca81a7034c24f841b011e05dc0db86310986205c41584830262217a069c0050966075a047c60508720ae4047834901ee00ac06580d305861afc129417d8c961754327402f86920afc0108b01172a12d40ab4021960249d40108785008a05f456f802f170105f634793870bf612349598111057e0ad425c864b011e2ffc3f68776808b08cc088822518aa061c6058177036e05f40224187846604440c38176844b05dc5808b9b057e0892119c4bb18aa16ac0bb8b0117364f1415f8c0a844b061c60541f78ab207dc78483ad1e1907de1d383a11e2d07c608e811b1525076616082bb16e506760ec819c83c30784161846c83c30b2c15f831883b3076478983891e1907661c981d8824304847ad8f49071a3d420ecc39f1e0d055e0c28110811302242898156835f06bc002402181f6157c047802116020ad45c041b78572023a088c299022206244d341118222270415c808f053206044dc894100560afc4bd82c3131a1afc4a94111853203ee15c855f011d0116022818509762502022c045097603ec88986e1057e17e40db8adf0abe044458641b7830a0d344c640fb8dfe42a4a1e81851375023e07d808f178d03ee0c484ae811f12bc15f8b7516022f7425d8185133d02261b4815707160e5c7e94087861e1954189834301f6084c043914510de439412680890b5e049c0668597011e01a434d81d903c206dc4d289491396100408d80df1e6d06de07d808706860c4c32a914510de43942d7859704260c3c04480cd011e06dc0c481d9096e22244d441e19086270a0ecc4bb036e06241898655068645144378213049a021c07d830f0112033404781cf024612e455c82b717d106de1898655068645144378213049a021c07d830f0112033404781cf21ca16bc2cb80651b96102c25582b7056503361ed80cc83430be4181832e820f480c05490b4811b0c440aa8261067e38c4318881724220aa42a6808d0af601a40f18831020e0a1a090c55b073e0e4c7a341098a6621145f240278312009a07cd2271ef902fe0b580be8127024c1fc402781f205fc09081a10212009c30786250c5606dc1f1836725d61f720dbc1830582172a0d0c41f05820bca090c17f030604242c681210306042495081a08243073484e4109800a009c08482b302fe07749508625034d042600280f905820dfa074c2130e2502ce80085c12005009e0c180f9031200140bc8189000a009c05992a3097603a2059c189004e4a8c0c180b281d30b0415940b385820972013c33b0306009c1a8818905a60c3415381cd04820cec013835105a60a9c12581cd0a5a03e41a882d305520a9c186818902fe02cc92592430c9102ce08b80b32266438416083f903e2024c11287ef1efe3b247f080e101b60fbc39f40b38b420b0409040938b060dfa013c08d011e0d3c013408f867649c2013c189000a) (ReplayFast.packedGroup 6 0x11c2988176808f0a2401683bf01a100b614480571eee0ee4717802d00ce052c0a28ee91e4e05cc8e3402d9d760a248d18f7d1eea143402b8f77077238bc01681f91ef2011c35790d504be10a414181c883f30a2402b8f770772034671791a303f23df202bd1a306d2034c09091a306d2034c144808123460da4069843f1eea3de47be80571d76014c66580db1d25015e144843f23463df429880d11d264724665870b00b2451c7b5825300ae0fb47c042898512468c7be8e2f04923dd2144d1a31efa03847bc820f1ee90a160708f7885070f74749814b028a3ba48d48f2684d31c8c134416182c24962025c04b022908f62b68f2f1e7e08f475a427fa3f20f9a116c5cf045909f61c180d284f71204141827f14ae120413d827c85070624518427f8902062451884810abe09fa13ec185128909ee13e827b13fd09f6003827c84ff0ae4511427d8976295213cc6ff280109be16182f284db0c1418182b084d30e1c207425f870e0d9212ec38706c109661c3847c84ab0e1c1b84253870e0db2126c38706dd00861d28020849715740104249874e0082117c3a30041087e2028020843b0e84010420f873e00820f6c3ab0041077e1cc8020838b0e5c01041bf872a00820d6c3930041067e1c88020831b0e3c010417d871a00820bac38b004105c61c48020827b0ebc010413b875a0082097c3a9004100060f580008257001432b412181c210ca083c4fb063d032616c82e681832c0400240bb84da083a056c16b0c0d023616182bf057229ea044cb19190a308c4238c70806b00540df402f87be167a007c00f030a003c18582df05a21e6438f84870d1200d42618623005e02242a08d810b6e435c2bc817c8113003c243802f0e3e00d4087808d0111025636c8020805f00bc007408d82a6003a031c39d0041003e01a878d01ee003c10d8062801f0014007878d006a01be1bf8005057e102a007c08d004600d400782bf083d003e0468035048602340118005096e1eac27684bb015a003c037408d811a130c3c686230caa025440b847309061f441ed821f0255025601a878d024902363c6808d040e0cbc1088023081a0cb401a8385000a102c2c181bb0dda0454115408d806a023415f83f8811b00d404682910191023601a827d0046004401a80050276023404a88170b420d2c37f87010dd609bc2ed917a812b001401a8174811b00d412140638f1a00d40f0404b8de205c201ac095006a0934011804b000a018c05d80c080c7023403140bb897601ba031c0b100c50256126804b000a4b4c261878d0c4604f46da84b103da46f433484b7004612cc30a8494806b09343c6804b000a00d415780b10bd500d63c6824d004600d2037c227085a1eac11c404b849a1e34011818b049a012c244878d027a188c8a084c3011a025434082dd00de008c256840d0456046c1038023081a13dc24492d3016e05c436486ef0d4e1c34117832f080e029416490b5003a11d40ef87e2812b093402584890f1a008c311808d027a13dc07e83110c2e01bc256840d0456046c05b81710d921bbc353870d045e0cbc20380a508261efc2a58541268a4bc4230406f800a008c30b82b9095608b43d5842480c7008c1ea84b70572131a025c24d0046018c6da92d303da02ec311806f0bae012c01086470ace041c162404b80c636d4037824904961e3412685d70986188c2588021012a1fcc39691e50095025629a820d039e43ac232849d084603ac00b809509e101be031824d0986067c6da85af10624b4c0f686230f1a02ec1f9806f0c9a14d40d6882880df159c29a4063849a1e34011818b049a02ec03780230042130c3118655011a03f40538121025e0b6c33b806301c206340258647058906361fe831102aa001496985d700d60dec0c6844f038a007416483370956138411685cf0ca21aac1ac41c58c0210c20c6d2d307a24adc00e864719ba3ea419b82f080c70f9c24e806307ee12748e8845d0c8e4bc4069412f80de09340538311017600140aa92d30986188c34090c9025e0fac1f381c506ea47443a086430d7504be86480a700424b4c070812f0096191c6c08802825f152c96e87b1003904860538021059a0f4c1f380e101b23ac416e821d0d0216dc9038541009501be12680bb08320084002878d0c4610fc0118253031a023407e82550c8601bc06992f1024101be20c80210c1a00142eb806f1fe50486011812f02420a5c1ea84b7098d01be906880b0a9601ba12ac0fd0c9a01d414192f10a6a11842eb820484a7093405d841900421834002878d0c46191c0c6808d01fa1fac1298381245a04fa129c023000a1184978853524ee16742a486092091063614a85b0820f1c3c17440bb849a4b4c311818d254e095416d82d104a6041c05d85411b0200742bc91c48177063431192a7226609343c68649050602ec29a4253a82236b2083c25304aa0b4416d92a7031a44cc12692d30f1a188c12c8dad0a6a001408390cb0c5d096601080050c8a1504a088d81003a15e42b58cc307ca1842129c25505a20b6c0c68021049a0014311864f0c961504a0888310ad615cc083908d0c2109362618689090e13743118689090e093432781530e3e150418582d105b650442b5864b0506180c44387990abe061407087d924b21fe4101424d8c461a24243830b05b60b4438f824d0c9e)) (q (ReplayFast.packedGroup 6 0xe044b3802d000a000412b80a3001e1a5435040a3820603644b3802301460c440e59218814703640cb8967005a04f40514197814e001428e84e90b3215ac2ba83c107cd04f606c8967005a001475e800101260af412b4001a01a3eac8058fe10c8e19047fc900908820002081c005027a0fcc0f040d9804600140e7829f03160364081819724863bc41f9913d0279065e0cb81cf01b2040c14f802303ea095c17f82f305964034251863b24e5065e0e780d902060014011818b0a3a16742748599014e0f44262856a820703640e7802303160a7c0528821020606a41f981970406191c0ca84e709be19fa101cd812239065e0d4829f067e189406c81968353073c08180fc820f001433485570afe06a43098203003e041c2d38403096611c2101c023040e103428781bc8207073c011818b053e0cec1428271223e431206cc1cf0046062c14f856701b20c540528195046e040c1428268820703640e780230316029418a829f0ace065411b92770ac615a400281030d2a06a40838207081a06f41b985a7028a3a22083c0050d2a090c44f801e8207008c00786250c5a0aac3d180290832038a06cc29f0406073c01180d901fa003c31283f305560f7c94f40d9853e080c2b18569039e001419d81070436040c34a80d9051e076214fc1cf053b042c007829b804604dc10582998c8e0672142c00504e2027437a88752405073e0028183039e009c12e8285052a0a240d342958306068a142c183018a008c14285948527008c002829189760772142c00510d612ec11f41cf83060314142909d039e18ec1558117051b12ec12042758046107c1b3837305f50906011800504ea07720e7d09d000a142444184f50482073c2b885b91e46052c7444285850a0a26007868b04150a160c1828383460962140c4bb04b3008c00281dd04b209d60d383730a1509a688f939e84af001415985810b06095c84282fe83eb00b40f581f51c6d098e31d86410bc908b630f93a283571d9c388937e833300140f34105804608b2050c8230142038a020d0e5020a0d4a00fc01f0586098a00fc10b008209a40cc833b004606ac0e6801f032219ac97b81170945007e002801f042602a485a866a84d3008c0d587ab005508369ec937f053e461207ec0050225005e04c80a701620b9407e8077002d068e25d80c48217188429a802b0046042c07b82690efa1dfc36586a9041a068c01182750959083601182c705f20684182840d034a031414088730c2d082e011856d112d00ae0028123034e08fc0378023000a077415c82c3095600ac15986bf0a1501be002806e802f082c1068016821706f415c84a880870afc011841e807f1ffc0858043007e1622134d3630c65073e101820b00864a7a00bc1cf002d0956134825484f33ffc7ec80211ca504f634a811481a3034409e8627049241fa09ec13d00424102068c0d11cfd089e0f6819f00c639520ecc22703b109d6898840c84e304c42e9818a84db3f9c0be8fd8832b085c0ca9210847b08f430b425f84be018c1178fea84bf3f3c0978fd283cf11dc259840a815b45e405640f985721092073c1e709aa097a06ec0dd01cd023604680f884bf097c136905d02e241c2136c20f02fa412212fd03b203606b481441e784da097c0f381c5203509b6819907d02fa414a0ecc1d9205d077e7ec8fe702ea3ffa0e4c1c926cd06360c690251cae077c80a418d84da00840c6904484db398c0ba8e6c84cb175c71e411b9466046c5e74143833e018c72a8e11245a050c710425b9356179c49f42539eb608747a64053843e014a0c9c0a7032508e6a1e82f90471091e17b9400847342a413c4227844e05c40df8e60844f39ac10e90228413082473c8e5d045e3a02104c209206604f481d42098492008483e41e784be40ea0ddc2f705ea0ac20bfc23f0056069a099c50b27c610ea08ac59d0a924032062c131031604cc1138131085a045426680c504e2046c19a87170d160a7430c9182818b04540624133822a13340f3827104b604cc158832702fe10b49dc86c50375079e08a817f085a079c38b868b053a09741b941e782fe10b409982b1042204542668327000a13bc1368339053a44c436286c9059e1bbc11c80b70b5a091c34b4133861204540bf842d04a604cc032822706e64e9414e4133826604560028115004e089a08ac17f085a13e408a859b056106ee8978238822b05fc216832d09de0ccc1818211022a09c4183826103ce42a437591ab0dee1cdc14e84630c62082440b4115842213bc2c1842d065a06ec37681150471079e2c186e50ed616ec0f3865c84bf08bc0ba905c84bb008c1298005097609660ee811b0955094e266811b085907e69228866819f00140fc80cf09660dfa067c0cf03f1093615a84aa83f311ec15a83f083b339d40c6904e83930b448e6419b849640120bbc19b005905ce13a8f1a8243046c13d410184ca040207cc1d915160ad453e40d19d0a08bc73040679db608bc767405784161d84069405382ae0fea023c007101500b60238e2f005a05447bd4047808e3dd2026c04d04b1011e02b80e11ef2011c09080d501b63aec74983dd00a63ddc1dd8f7d01f217147bf800f0949014e02983ef04d2093202bc43f02410136395825c808f0a140168f7b00c63dd2016d1a31efa0a2401683bf1c5e3dd41d88f77009a) (ReplayFast.packedGroup 6 0x4c00d815b042a035c019802f0a7e060c0628281005e004418793a4805f004410a830f012e42d40ad802901fa38c429a402d81aa3ea2014c01100ca00dc00840178976048a008c029005a009c14480170022097406280050aaa05b4365877d097608fc93e81a6805b00440c3401780ba00460c1802d002208ac011840d0052001400b8695001e112408e80450d32055c01782cb007e04dc79a402f80221124017822a808b0044002819303cd00be014800104961a640ab8fde802f029c014809900220cbc0178001002e0b2c05d838505ca031c061819a802f00440148001002e049401fc0110456008c206802904361d640de821f0662426c05a820c805f0044002802f030615f4091402f800a00a40088023005e0774091823f004e097443581a7001e14a4105402f80520044011858306aa0cbc19e8027066a09741ac886b056a064441b83f8805b001400885ea805300b400880230052103410380fd001e112408e804b045500a60028029052a142a014c0230306031401f83390d16003c38b820b0fca00a40178ecb1e0a03d42ed403f830603140118005052200b40c180c5060212ec0028259034e0904199811d008a18ac21d402d80220cbc002829506ad0046011802d002200fc007804d012612ec03d80c50ada128c0434093804600140ee81d1026501ee1a4803f030e003c0268023005a004403d80878a3208442c18023262e1c1438084b30116070c13d8d69083d01ee2c1800f0dc2128c37f8701022e0474373876d0db608648a5822107c50136011802d002200141ab83550a3611ac43c8736805b00fc026802d0436123a016c03f009a008c016821b04dd00b601f80050692013400781870946047421d84b708b612cc05384e31ad2086c0da802c809b008c2a8804d0ada128c01180f8809b003c01fc00506921a5408a8349000a1a5401581a1003e042c089804d007e160c84a833c809b00048028023202216942e181fb1fea104c127824b045100fe00286952182432c8064001809a060c01f8005000205e201fc0c5097600fc002824c80bb0a4c062404d807e03dc000c03f000201340ff829d000201340fe8023007e0c1c0fc81ff00ba0a64a2d405d807e060c12e8001009a07f4011830703f219047a2403f809a000401f805d03fa098418382870c82142202ec05d007e0984000804d03fa190484c818680bb00fc1308001009a07f40ff8187062215a4143864504f100fe0268001039a00fc0ff807b1ca6074c011814502963d14782805d22ed01ee0268001007e074c0ff8023000a191c34a800f09ce45dc0ce405d801e03f201fc04d030603141998001039a151c2b3816b03fe008c002805d0c8e18ec345829503ba0dfc0d382410a160bf4022811703ae0d5c22582a905c600fa02ec05d009a00040e981cd03fe008c729849b0296003c8bb8f0480bb01349128001039a1f9422585b90ae218fc7b48149210501360008547009a01740138fc903c644ec0c1807b006a4bd42a3913b1f92016203dc5090c76216202ec04d0002151c264924f0e4e079419a80690306017438b86470c76118414d405d8002151c0f28069099200d497a80598c8e05ea026c1e10002151c026924f22761b6c07e404d8002001401b804d0c821a54007805909920a6a02cc261030e0c440d9404d806e00042a381871b120c4429a810104c20ceca0880be806f059c043810a8003013401b853501b2060c062800101aa02e4184803700b20d4419c828080b3000406c8183018a035405c80370d160a0201bc0d901b6000401b8309244a0ccc31d9211222a03941184037806e000406c80db10420354026802303160c543f88107032a08da01bc0d9004600da026c02301b2013401b800f026e00042de856301aa036c0c58285062a1efc11e404d81b208042b38001009a042c184818301d20a0a026c023032a19fc0c583090a0d00b6194846b02ee0f8a000c0d912ce008c000807b005a013401b80590306489401383330a120b4c04d82a7022e167c13a85710b7218dc5408f9c80b3008c06c8001009a00dc03d800500b206ac089405980460364000804d006e01ec02c81290c5603f443793d880b300b406c8023000a3bac02c82d1022a1c6c0c3405980460364000804d006e159c11680fd01aa0baa01bc625067e003c01b82aa809b00b4026810b001e082a026c02d01b2008c07080d503060724141800f274a3af42b68137060e3d5c75b8f5d07de1732016c02d0306036431d802d009a191c01180050d2a003c75e8137066e0374293404d8046001415581830d2a0cfc0078037854e099c09a402d8c7600042b180d90ace00b4908818706660a9c1168267003a03fc06a80db103100b606c86470c7603144b38641005a001419b84bb095500b6011805d21d60a2c21e80ce8003028c06c8967000a00b4000851d0b3a13a49ed83d90ad60f041dd80371f6240447fa8fe70a720fb402c8254806f03641e183bb018a0014320863b02063e8c7d08fa71f5a3ebc220803708560132000c0d912ce00b40008023000a04f412b81eb1a8e3ec4320863b1f5a09dc049830704c650bc7ca828b0ffe035497892811d860cdc082413d81b2259c01680a3018a00147d5810383d612ec15940a38306000629a8187020603640538197000218a40b185430ad5000606c8103032e))) (q (q (ReplayFast.packedGroup 6 0x5247104039801201d407480e3007204fc01dc5452872006c8d44039801201d4074922d01550086010803900760024021403b82ea008401c803b029e00241c08f0e807700e40108009029e032a01cc021001200ec01c80d70082116401192148083002401080410012008401c822f044900e60048381029200e47a481751ea100e601d80090262008c89b8eeb015a18ec052402180c6067c01c803b00420e040a48f470262008c89b8eeb0fce167a010c039007604bc03180210012035c030808303d2036c755808500a2481c81e4039825e018c068819f00c605240a78ee1245a3c1a010c0b5001201a401c8021008a018c097819f1f723ecc75e801b0046017c0a78ef280bf00ec89b81491e61011600480211f6a08bc0ba8fc31f763af400d8023029e3bd401d913702923cca010c0451f6a008471d404580c607b471c4039801200e42eb80e8807301bc09780630012017c228809501a2151c0ff84c9008a15ac90e92d7007213ac28f83eb022210f401180e51ded03460a78f0c812b002401d804501a101be004806f03ee0254068c5d701ad032e784822f1e2d0256228805f0012151c0ff80450ad6487400680390076147c24983eb0f8610f40d78b1d096e2c42037c00900ea03a40718761003604fc0a7815123523852034c009009a1eec0268069041e01bc2eb8fc480df0134034821d07020992034c04d0bae3eda026c00901b1012e7688ed702e23b62022c05f23d1010e0a78f08808305247a4403f801203741078fd0803702b432087bc801301bc0048011008a00fc00d9109289a1ef431b87d080370384026801100de025200ac10720190026026806f020a00fc0378381221248b400a80090022008c086801a807f00440658041007e010c026804a808701bc13980428097041c843404180d20104081403f80de01a401f80df00820404136403f807e01bc026826d0a96040201fc06f007e041c2df804b1fae08bc934403f80de403402580d1041200fc9344107a00a16fc80841058022077a081c101019701bc00880ca820301bc90680110085032e07080ca81fb023c51040fb9e9e05c47ae40f99f9e3f4c0d68fcc81ef388c710820f1c4d03ae7ed817d1f9d0396119879281bf037c026801301b1037e06f804d002601d4020920c81bf011c00986410c760e04a2687bd220e48b4004817b08be008c07540d781ca035a06cc0df01b103d6098856081d30634113818d01d239640b88e6481d306340df821d202d039e13b817281cb039c09780e481cf039c0cf80632031039e8138175208d039606b81c5045e405206fc0df033e018c7e640df9fb605d47e7403f845e00fa06ec25f1fed03667ee8fe902e23f4206bc0d7204a405c0d6903081af035c822817d20d1035e0b8820f20a1000633d800081a3039c00040cf912a0002063cf710001031632c8000818711a400040bf8b26000205dc153000102e63eb8000816f130400040b18a6e0002057c52b000102b60f98000814f157c00040a58c360002051c42f000102767e58000813746840004099897a000204bc48d0001024e24580008123121c0004087890a000203fc491000101ee25f800080ef1a14000406f882e0002034c41500010196208800080bb1a24000405389ba0002026c4db0001012e26a8000808f134c000404589a20002021c00109b60342020c04700fd00fe1398fd50b7e3f5a01bc4cf000100be8fb888a80570624000402984760002013c027005239cc1078e828053092410e9072804f40fc72f813b2059007e00f859880470614000401f8a3a148c326401b8446006c70e8e2a803705340a38ee680271364000401189ae0002005c00109ae18fc248827c800b1ce4000c01103060314008800b004e000400284bb049a0dfa005c0050016004c285400b8026008c00281dd001605fa009c2950023002c085802b0022008c0028013081a06f40c38155062a006c109833b2146174c24c818f03b61e8c048401b801603f2009c00b01fa0004021800b003e042c000801127420782005c0130022002c2cd800100dd004e008800b0b360004011801300861032009c0110016166c00780010036004c224819927c61b2435384b7080e08ac2d480b703c20d8c0294013857e004a00dc013057e0044005859b030e029418a833f000a081c0cc8041013a049a009c00f0022002c2cd8001070a08e41f1400b802216f407b80018026000429a801b00161b6c03483f28037004c01480fc8017004401780a500160b92000c0110002069466780db003500be0c38013805e00a40088001002614241308333244215bc31e86350c3e18a466180ad2416380416b80df01f5004e4048183002500be4048029022e060c0d182408037006c008830f000a08d42c485df0ff9006e005802900220c3c00080a9003642d40d282dd005e333c0c1835101fe03143fd9245097618d442c93a504b100be00880230152006c0058001199e01dc172818a8037006c011818b003600bc01b800b01620b3401f86db00d204aa01fc01b0a6900de0078029002202bc105402f805203f400dc0230036045c0c180c5005e04dc0078029050100be0148011061e1f84146401b8306004400d82e305ba085c38b91790d161454009401b8306004405482d7061e08c4019853f274a004e0148282801700a4008830f0016) (ReplayFast.packedGroup 6 0x1d201ac0370126008c0048035257600dc040861c807700dc04980230012006c029803b006a4aea022c023021e007401580450092320c3388007011201dc7824049806e0024043804901460afc5db4049809214ec15f8bb880930afc5d44045804600dc00489d913ba021c00380a30371007602280490086008c25d801d057e265200ec03701260c8c000857f0046002404c801d26821ef420d85dd0c6a452c22f876b022e167c02790a902d201f46fd4049804604c425d82bf12750116011804309760b0c02287e712b101161b18036808712ec01182c30066255a000c00300010106011909513a10006004908d006e150c06d804100ea203400480370a86036c03a8001004e026c95d816100d60162020c001001200dc2a180db004e008c08780410086011412292ba808b00dc1bc8807013d010e015808c8083002401b854301b64342000c009006e150c06d807501361904000403d823a128a010c041008600f40208037001239247f4807900fa053c77d81310046008489b404380123cdc0a48fe8808300f40048013003639d201ec14500e20024013803d00263d1201ec0370126021c00481310046004c1ef91370271006e0048003003601f4011813115ee00f401fcf05029e3ffa01eceeb015a44da01dc093018e10da019c003003602042b4800900e900b600180bb0035007604c8087019d00662e8893e801b00dc00c8003001a207200cc009006e003400c80370012036c00e83e6803f220408d401980060f12006c037003200b4006801f0aa61e5200fc0370032150c016800d00621e8c26283d10a8601940f480031ae21e54393862b003d00b6262801d87a211d200cc0370032036c01d80370032036c0328074803300dc1db85450702003403281e90aca007484685770ae600640368e0100aa1b0a00cc38103e900360f48037001a01942a28521003a0f4413f908c801b00cc01b806503d200ac02081310086001c01180a9005a02fc1768061007a00fc05e8f8d24d6125c1e980cd0f460dd406a80cf06ee153c0f48e01008a0aac42a8eeb05860064091800d0976096a022c05d068d010e1de8074805b00dc03280a907d602fc3d183750aa600b41284041806e0ee401dc08721c200ea01fc06500b500ee00981ee806f000c00d4027878e03a2012c9b50972305a00ac935097227ca008c3f50d261c82006ceb3029e3b72005c0b900070044048807f00165134323800d0262000c2b081d88007002c323800d012201fca2681d90006002c0988091026a036c07780ed07ce0f44012400d80fe002c00a80910c8e18fc32280030056025c0118131004e0f9c1f5849d07a2147406a8037099200ec0608e95003a16642b1854101420034061804923b2513402f814102ba3c8a01dc041007e023201bc2ab00e61442013c0db002b024403f800b289a191c0ec400b80fe0244005809700a201340698761028205140318023026249647028026801702442f0807f0095000e008803b0006008c00540038076011403f809100061d8401b8131004d002e0228015000601fc0488097055a153c0059259028a0504031402780863ea4013403b80fe024401d4045800601fc22a403ba89a000a01bc0030122178200ac07f0122000c03385e100220132001c07f0006004400a864700be00543238fd90262024401b8023002a191c31f8645000601fc04b803b08961994022808f096a271a022c9d90976320a01dc109011e04845f8403780fe025c08e811f006e04c407e827a806f047401b80150c7e004400182ab0262191c03f809704f6023c16181d903fe27ca01bc02302620054323863f0c8a000c015809700760474440844b0cca00dc51b403b805602444d780398972304201bc11d096609ea00ac07f0022012a001c07f0022004c0ec8091026204dc01b801300fe035407a81351dd6056407780ed000600541008038802b032425391bd025a0a2c10285f303aa007422392c70029000e011800300fe025c072803a8007008c01b8013002201fc02282010005011600980110089000e04880030c8a18fc0ff802501ce4f6415392c705a20594332897509762cc2033c09100fe5132031c52f1c22083c70c4027809a0aac01381f1052e27b202fc0fb1ead015e049809c80a7026404380528097004c025804480a31154028804b8026012c0b8820f20c1014622a8013008b02c40229074809b03dc129824902763d22025c0b1204606b48204039801200e407c8171041e3f7a022c17d209d010e00480568083008c087403f8012159c1f3849d07a60f4407f80f104d6070201dcef702e23be201cc00901d63faa010d1770166029200dc0390042006c004803b01aa0e04025403b8072006c004803b1da23b6410e8e0a80770084004921301d100e6010803b007e1514020828f007101060108381007f00ec00d800901d2035476a81751d9d00ee010801b0012018c0f6803b01d2484c704403b833e018c010801b01aa0e0476640218036002403a80210076018c09780d51da500ee010800900ea006c06a80668043002403a801b007e11ba00dc03b004200fc00d8381009900ee01080091fd1006e05a803b001201d407480e30082006c0b091068083002403a944d01d100ee0bd800900ea48b40744021816a0024010807501c600e403181ed0286002403a80e90076)) (q (ReplayFast.packedGroup 5 0x2c0008003058600cc4aa4003896e008c0048003018a002c007800113d6272c00689d48007002c00180230022001401e82b1000e00cc0b740058022002c01189e3000e00140dd80268023002c0008023058600cc25b89548017004c0008003002a0474005802b002e00444358c168023002c00a8013002e0004001811d0056008c012840100420da400183310b4a004200bc001005612e460640138016004a00ac00b001200540628016801b000c2d2927d214e10043bd800d0899005e005802b002d0056000802b0071004e0158131001e029c02e801f112d002e0058009018a12ec0198001058612e455c400b80060b0c019800b287a42a437f82468017000425c8ab4800b01ec004800a800704c4001800100460b0c0198014800700ac0988001145a008c25c893e800300140158003024612ec00040038006006c01180128003001401580230262000400e80190006008c0158131127e002405189b510d626aa00ec00100120312006c36907de0082000c00d000a00ac09180010afe008c0048003015e26d4014876b096644fc4d6898b0c060072014c02300560014098893f0662427c93689aa801b00140158123004604c449f80090bba000c05789b5003a26b42f1898b0066254400689ab25a60064435401d800600140158023006e10d41b1841d001a2542002c01d000a008c1618033005212cc4ae4029896a001200ec00508520072013c04113c900760118003002703040c0810f007d001600980050cb6001c00d813104f600f415f82c3006617da00dc001006e002404981b70062218c00d80db0cbe1b52002c013003a009c21f8005287a00f415f86c50d820b0c014802f016e127401b809306c60464544402f857e180c5744029806e024c0118009087a161c079808b015206ec0af82b0800b00dc0498001001200a42c380db00ea14740024029806e00040988523000a02044fb85f10019001601b8093000215fc0988009000a218c03a81b101c6022c0548a0521961c140178a0c804f00dc21f80010afe008c09884bb004e00a42ee914b0ee21aa488982b9058624e449e8759126900a601b8093000215fc01181310012161c04580db01520014431807505624f6c382802f1271009e01b8093097600042bf8023287a00f436282b10eda02a48a585dd0da9007602182c3004d004e01d801d005200d40098c8325a60034013c033158d004e00981c70c0600242c380db013e009c035819c8077060401ac029003a0304004803700a6320c3018056805300dc02280930076011c02480350f7a106c31a802908be0ddc0278420809300ec01b809300120a8421e80db0c82) (ReplayFast.packedGroup 0 0x2c00080230056000c4d4802d136a00344d540038046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29128 : (runProg 6 (evenMask 217) (s29128,get4 s29128 0) p29128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h46 h56 h64 h72 h76 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4265,(R (R Z7673 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z1031,Z5216,Z1031,Z1031⟩,⟨(R u56 Z2033 56),(R Z5709 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u124 Z2987 124),(R Z6706 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z186 72),Z4471,(R Z7826 u64 64),(R u72 Z186 72)⟩,⟨Z1352,Z5343,Z1352,Z1352⟩,⟨Z2270,Z5838,Z2270,Z2270⟩,⟨Z3263,Z6869,Z3263,Z3263⟩⟩,⟨⟨Z495,(R Z4631 u103 103),Z495,Z495⟩,⟨(R u29 Z1508 29),Z5464,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),Z6216,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z7234 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5108,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1814 u103 103),Z5598,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2748 56),(R (R Z6482 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨(R Z3942 u103 103),(R (R Z7508 u24 24) u88 88),(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4318,(R Z7739 u98 98),(R u65 Z31 65)⟩,⟨Z1095,Z5249,Z1095,Z1095⟩,⟨(R u109 Z2121 109),(R Z5731 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3030 124),(R Z6769 u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4515,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1403,Z5372,Z1403,Z1403⟩,⟨(R u109 Z2324 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R (R Z6973 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z525,Z4688,Z525,Z525⟩,⟨(R u29 Z1555 29),Z5497,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z6264,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3688,(R Z7277 u64 64),Z3688,Z3688⟩⟩,⟨⟨Z907,Z5129,Z907,Z907⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨Z2787,(R Z6556 u98 98),Z2787,Z2787⟩,⟨Z4146,(R (R (R Z7568 u24 24) u88 88) u98 98),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4363,(R (R Z7758 u64 64) u98 98),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),Z5275,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2197,(R Z5763 u103 103),Z2197,Z2197⟩,⟨(R u124 Z3089 124),Z6813,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4558 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5392 u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2412 109),Z6036,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R Z7094 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5063,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z6376,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3774,(R (R Z7340 u24 24) u88 88),Z3774,Z3774⟩⟩,⟨⟨Z941,Z5156,Z941,Z941⟩,⟨Z1863,Z5645,Z1863,Z1863⟩,⟨(R u56 Z2843 56),Z6596,(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z4172,Z7605,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4438 u103 103),(R Z7786 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z5306,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,Z5797,Z2239,Z2239⟩,⟨(R Z3205 u110 110),(R (R Z6847 u64 64) u98 98),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4595,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1492 93),Z5434,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3505,(R Z7178 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z708 80),Z5089,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1734,(R Z5560 u103 103),Z1734,Z1734⟩,⟨(R u124 Z2662 124),(R Z6446 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3855,Z7379,Z3855,Z3855⟩⟩,⟨⟨Z984,Z5178,Z984,Z984⟩,⟨Z1943,(R Z5672 u103 103),Z1943,Z1943⟩,⟨Z2963,(R Z6650 u64 64),Z2963,Z2963⟩,⟨Z4212,(R (R Z7655 u24 24) u88 88),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4274,(R (R Z7679 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),(R Z5227 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u56 Z2042 56),Z5715,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2991,(R Z6738 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z244,Z4479,(R Z7847 u64 64),Z244⟩,⟨(R Z1356 u92 92),Z5350,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u124 Z2276 124),Z5846,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3296 124),(R Z6880 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z505,Z4651,Z505,Z505⟩,⟨(R u93 Z1528 93),Z5468,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z6228,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R Z7249 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5114,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨Z2768,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2768,Z2768⟩,⟨Z4127,(R Z7524 u98 98),Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R Z7743 u98 98),(R u1 Z36 1)⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨(R u124 Z3034 124),Z6775,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4523 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1409 u92 92),Z5376,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z5994,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3339,(R Z6994 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z554,Z4703,Z554,Z554⟩,⟨(R u29 Z1565 29),Z5512,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2574 u98 98),Z6272,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3724,(R Z7310 u98 98),Z3724,Z3724⟩⟩,⟨⟨Z922,Z5139,Z922,Z922⟩,⟨Z1835,(R Z5625 u103 103),Z1835,Z1835⟩,⟨(R u56 Z2797 56),(R (R Z6566 u64 64) u98 98),(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z4151,(R (R Z7572 u24 24) u88 88),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4379,Z7771,(R u1 Z90 1)⟩,⟨Z1187,Z5283,Z1187,Z1187⟩,⟨(R (R Z2211 u41 41) u47 47),Z5769,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z6821 u24 24) u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4564,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1473 29),Z5402,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2433 u103 103),Z6050,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3464,(R (R Z7113 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5071,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R Z6412 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3800,(R Z7354 u98 98),Z3800,Z3800⟩⟩,⟨⟨Z960,Z5160,Z960,Z960⟩,⟨(R Z1867 u98 98),Z5654,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6604,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨Z4186,(R Z7626 u64 64),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4443,Z7797,(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5318,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,Z5805,Z2243,Z2243⟩,⟨(R Z3209 u110 110),Z6853,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z440 65),Z4602,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z5441,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z6148,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,(R (R Z7203 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5094 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1765,Z5571,Z1765,Z1765⟩,⟨(R u124 Z2674 124),(R (R Z6458 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3868,(R Z7394 u64 64),Z3868,Z3868⟩⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨(R (R Z1975 u98 98) u110 110),Z5678,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z2969 u60 60),Z6666,(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨(R Z4223 u103 103),(R (R Z7660 u24 24) u88 88),(R Z4223 u103 103),(R Z4223 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4290,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5236,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨Z3011,(R Z6754 u98 98),Z3011,Z3011⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨Z1360,Z5356,Z1360,Z1360⟩,⟨(R u124 Z2285 124),Z5862,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3303 124),Z6946,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4656,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1532 93),Z5474,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),Z6242,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3639,Z7258,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5119 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨Z2778,(R Z6538 u98 98),Z2778,Z2778⟩,⟨Z4132,Z7532,Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4339 u103 103),(R Z7748 u98 98),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),Z5261,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,Z5745,Z2156,Z2156⟩,⟨Z3044,Z6800,Z3044,Z3044⟩⟩,⟨⟨Z293,Z4534,Z293,Z293⟩,⟨(R u28 Z1414 28),(R Z5382 u103 103),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6004,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩,⟨⟨Z558,Z4731,Z558,Z558⟩,⟨(R u29 Z1569 29),Z5519,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),Z6286,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3760,(R Z7322 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z927,Z5143,Z927,Z927⟩,⟨Z1849,(R Z5631 u103 103),Z1849,Z1849⟩,⟨Z2831,Z6574,Z2831,Z2831⟩,⟨(R Z4159 u103 103),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4403,Z7776,(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R Z5291 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2220,Z5781,Z2220,Z2220⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R Z6826 u24 24) u88 88),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4571,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1484 93),Z5411,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),(R Z6064 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3489,(R Z7130 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5077,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5543 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2616 113),Z6424,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3829,Z7362,Z3829,Z3829⟩⟩,⟨⟨Z969,(R Z5166 u103 103),Z969,Z969⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),Z6616,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4195,(R (R (R Z7645 u24 24) u88 88) u98 98),Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z141,Z4451,Z7803,Z141⟩,⟨(R u28 Z1311 28),Z5325,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u12 Z2249 12),(R Z5817 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6858,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z455,Z4616,Z455,Z455⟩,⟨Z1500,Z5447,Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z6180,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,Z7213,Z3542,Z3542⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5100,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1788,Z5580,Z1788,Z1788⟩,⟨(R (R Z2705 u37 37) u61 61),(R (R Z6466 u24 24) u88 88),(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩,⟨Z3879,Z7496,Z3879,Z3879⟩⟩,⟨⟨(R u28 Z998 28),Z5198,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1987,Z5687,Z1987,Z1987⟩,⟨(R u124 Z2975 124),Z6680,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4234,(R (R Z7664 u24 24) u88 88),Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4306,(R Z7735 u98 98),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5725 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3023 u60 60),Z6758,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z277 72),Z4507,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1375,Z5363,Z1375,Z1375⟩,⟨(R u109 Z2320 109),Z5966,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z513 12),Z4672,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1536 93),Z5488,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),(R Z6256 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩,⟨⟨Z883,Z5125,Z883,Z883⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨(R Z2782 u120 120),(R Z6546 u98 98),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z4139,(R Z7551 u64 64),Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R (R Z7753 u64 64) u98 98),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z5267,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2185 u110 110),Z5754,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3081 124),(R Z6808 u98 98),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4547,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5388,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6020,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨(R Z562 u76 76),Z5059,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),Z5526,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3764,(R (R Z7336 u24 24) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z932,(R Z5149 u103 103),Z932,Z932⟩,⟨Z1853,Z5637,Z1853,Z1853⟩,⟨(R (R Z2837 u103 103) u120 120),Z6584,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z4164,(R Z7591 u98 98),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4428,Z7780,(R u1 Z104 1)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨Z2235,(R Z5791 u103 103),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6841 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4588,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1488 93),Z5426,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2480 80),Z6104,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5082,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5552,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2634 56),Z6436,(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3847,Z7370,Z3847,Z3847⟩⟩,⟨⟨Z979,Z5172,Z979,Z979⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R u113 Z2933 113),Z6636,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4206,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u98 98),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4464,(R Z7814 u64 64),(R u72 Z174 72)⟩,⟨(R u28 Z1323 28),Z5333,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u12 Z2257 12),(R Z5826 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3258,Z6864,Z3258,Z3258⟩⟩,⟨⟨(R u12 Z475 12),(R Z4624 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1504 29),Z5457,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7229 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5104,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1800,(R Z5590 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3883,(R (R Z7504 u24 24) u88 88),Z3883,Z3883⟩⟩,⟨⟨(R u28 Z1009 28),Z5209,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R Z2001 u37 37) u47 47),Z5693,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨(R u124 Z2983 124),Z6696,(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4251,(R (R Z7668 u24 24) u88 88),Z4251,Z4251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4266,(R (R Z7674 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5217,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2035,Z5710,Z2035,Z2035⟩,⟨(R u124 Z2988 124),(R Z6708 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4472,(R Z7829 u64 64),(R Z191 u76 76)⟩,⟨Z1353,Z5345,Z1353,Z1353⟩,⟨(R u124 Z2271 124),Z5841,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3291 124),Z6872,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z502,(R Z4632 u103 103),Z502,Z502⟩,⟨(R u29 Z1509 29),(R Z5465 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2520 113),Z6220,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3617,(R (R Z7235 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5109,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1815,Z5599,Z1815,Z1815⟩,⟨(R u56 Z2749 56),(R (R Z6484 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z4123,(R (R Z7509 u24 24) u88 88),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4322,(R (R Z7740 u64 64) u98 98),(R u65 Z32 65)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z5732,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3031 124),Z6771,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4516,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1406,Z5373,Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z6974 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z531,Z4691,Z531,Z531⟩,⟨(R u29 Z1556 29),Z5501,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6266,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3689,(R Z7289 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z908,Z5133,Z908,Z908⟩,⟨Z1832,Z5620,Z1832,Z1832⟩,⟨(R u56 Z2789 56),(R Z6560 u98 98),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z4147,(R (R Z7569 u24 24) u88 88),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4366,(R (R Z7762 u64 64) u98 98),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z5277 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2198,(R Z5766 u103 103),Z2198,Z2198⟩,⟨(R u124 Z3090 124),(R Z6817 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4559 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5396 u103 103),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2420 109),Z6038,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,(R (R Z7095 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z569 12),Z5064,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1594 93),(R Z5534 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3793,(R (R Z7341 u24 24) u88 88),Z3793,Z3793⟩⟩,⟨⟨Z953,(R Z5157 u103 103),Z953,Z953⟩,⟨Z1864,Z5646,Z1864,Z1864⟩,⟨(R u56 Z2846 56),(R Z6598 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z4182,Z7606,Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4439 u103 103),(R Z7790 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z5312,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,Z5800,Z2240,Z2240⟩,⟨Z3206,Z6848,Z3206,Z3206⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4596,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1493 93),(R Z5435 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3506,Z7180,Z3506,Z3506⟩⟩,⟨⟨Z714,Z5090,Z714,Z714⟩,⟨Z1735,(R Z5561 u103 103),Z1735,Z1735⟩,⟨(R u124 Z2663 124),(R Z6448 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3857,(R Z7382 u64 64),Z3857,Z3857⟩⟩,⟨⟨Z985,Z5181,Z985,Z985⟩,⟨Z1966,Z5673,Z1966,Z1966⟩,⟨Z2965,(R Z6652 u64 64),Z2965,Z2965⟩,⟨Z4215,(R (R Z7657 u24 24) u88 88),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4278,(R (R Z7680 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5230,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u56 Z2044 56),Z5716,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2992,Z6741,Z2992,Z2992⟩⟩,⟨⟨Z247,Z4486,(R Z7850 u64 64),Z247⟩,⟨(R Z1357 u92 92),Z5352,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2279,Z5852,Z2279,Z2279⟩,⟨(R u124 Z3297 124),(R Z6882 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4652,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1529 93),Z5471,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),(R Z6230 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R Z7250 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5116,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨Z2769,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2769,Z2769⟩,⟨Z4128,(R Z7525 u98 98),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4332,(R Z7745 u98 98),(R u1 Z38 1)⟩,⟨Z1128,Z5258,Z1128,Z1128⟩,⟨Z2150,Z5738,Z2150,Z2150⟩,⟨(R u124 Z3035 124),(R Z6778 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z290,Z4526,Z290,Z290⟩,⟨(R Z1410 u92 92),Z5377,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z5996,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3341,(R Z6995 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z555,Z4704,Z555,Z555⟩,⟨(R u29 Z1566 29),(R Z5513 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,Z6278,Z2575,Z2575⟩,⟨Z3726,Z7311,Z3726,Z3726⟩⟩,⟨⟨Z923,(R Z5140 u103 103),Z923,Z923⟩,⟨Z1836,(R Z5626 u103 103),Z1836,Z1836⟩,⟨Z2801,(R (R Z6568 u64 64) u98 98),Z2801,Z2801⟩,⟨Z4152,(R (R Z7573 u24 24) u88 88),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4390 u103 103),Z7773,(R u1 Z91 1)⟩,⟨Z1193,Z5284,Z1193,Z1193⟩,⟨(R (R Z2212 u41 41) u47 47),Z5773,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z6822 u24 24) u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z340,Z4567,Z340,Z340⟩,⟨(R u29 Z1474 29),Z5403,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R (R Z6054 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3465,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5072,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5540,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z6414,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3806,(R Z7355 u98 98),Z3806,Z3806⟩⟩,⟨⟨Z962,Z5163,Z962,Z962⟩,⟨(R Z1868 u98 98),(R Z5655 u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6606,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨Z4187,(R Z7631 u64 64),Z4187,Z4187⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4447,Z7798,(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),Z5320,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2244,Z5809,Z2244,Z2244⟩,⟨Z3211,(R Z6855 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z4603,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5442,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6170,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z7206,Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5095,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨(R Z2677 u120 120),(R (R Z6460 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3873,(R (R Z7489 u24 24) u88 88),Z3873,Z3873⟩⟩,⟨⟨(R u28 Z991 28),Z5192,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5679,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R Z2970 u60 60),Z6668,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4227,(R (R Z7661 u24 24) u88 88),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4292,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z5238,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u72 Z2069 72),Z5720,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3018,Z6755,Z3018,Z3018⟩⟩,⟨⟨(R Z270 u8 8),Z4495,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1368 28),Z5357,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2290 u76 76),Z5868,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3309 124),(R (R Z6947 u24 24) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z510,Z4667,Z510,Z510⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,Z7259,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5120,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R Z5609 u103 103),Z1824,Z1824⟩,⟨Z2779,(R Z6540 u98 98),Z2779,Z2779⟩,⟨Z4135,(R Z7538 u64 64),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R Z7749 u98 98),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),Z5262,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2178,Z5746,Z2178,Z2178⟩,⟨Z3051,Z6801,Z3051,Z3051⟩⟩,⟨⟨Z298,Z4535,Z298,Z298⟩,⟨(R u28 Z1415 28),Z5383,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6008,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩,⟨⟨(R Z559 u76 76),Z4732,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),Z5520,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6288,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3761,Z7324,Z3761,Z3761⟩⟩,⟨⟨Z929,Z5146,Z929,Z929⟩,⟨Z1850,Z5632,Z1850,Z1850⟩,⟨(R (R Z2834 u103 103) u120 120),Z6576,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨(R Z4160 u103 103),(R Z7588 u98 98),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4415,Z7777,(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z5293,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2223,Z5782,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4583,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1485 93),Z5417,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2471 80),Z6072,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3493,(R Z7131 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5078,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z6426,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3830,Z7363,Z3830,Z3830⟩⟩,⟨⟨Z970,(R Z5167 u103 103),Z970,Z970⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),(R Z6626 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4202,(R (R (R Z7646 u24 24) u88 88) u98 98),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4452,Z7806,(R u12 Z161 12)⟩,⟨Z1316,Z5326,Z1316,Z1316⟩,⟨(R u12 Z2251 12),(R Z5818 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6861,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z459,Z4619,Z459,Z459⟩,⟨(R u29 Z1501 29),Z5449,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,(R Z7217 u98 98),Z3543,Z3543⟩⟩,⟨⟨(R u80 Z755 80),Z5101,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3880,(R Z7500 u64 64),Z3880,Z3880⟩⟩,⟨⟨Z999,Z5199,Z999,Z999⟩,⟨Z1996,Z5688,Z1996,Z1996⟩,⟨(R u124 Z2976 124),Z6690,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4235,(R (R Z7665 u24 24) u88 88),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R Z7736 u98 98),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R Z5726 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3026 124),Z6760,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z282,Z4508,Z282,Z282⟩,⟨Z1380,Z5366,Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z5968,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z6957,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z518 12),Z4675,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1552,Z5489,Z1552,Z1552⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z7269,Z3649,Z3649⟩⟩,⟨⟨Z894,Z5126,Z894,Z894⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R Z2783 u120 120),(R Z6548 u98 98),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z4140,(R Z7560 u64 64),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4351,(R Z7754 u98 98),(R u65 Z63 65)⟩,⟨Z1148,(R Z5269 u103 103),Z1148,Z1148⟩,⟨(R (R Z2187 u98 98) u110 110),Z5759,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u124 Z3083 124),Z6810,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z322 u8 8),Z4548,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5389,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6024,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3385,(R (R Z7083 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z563 u76 76),Z5060,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3765,(R (R Z7337 u24 24) u88 88),Z3765,Z3765⟩⟩,⟨⟨Z933,Z5151,Z933,Z933⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨(R (R Z2838 u103 103) u120 120),Z6586,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z4167,Z7597,Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4430,(R Z7781 u64 64),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5301,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,(R Z5794 u103 103),Z2236,Z2236⟩,⟨Z3158,(R Z6842 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4591 u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1489 93),Z5429,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2481 80),Z6108,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5083,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5557,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2640 56),Z6440,(R u56 Z2640 56),(R u56 Z2640 56)⟩,⟨Z3848,Z7371,Z3848,Z3848⟩⟩,⟨⟨Z980,Z5173,Z980,Z980⟩,⟨Z1936,Z5667,Z1936,Z1936⟩,⟨Z2942,Z6640,Z2942,Z2942⟩,⟨Z4207,(R (R Z7652 u24 24) u88 88),Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4466,(R Z7816 u64 64),(R u72 Z179 72)⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨(R u12 Z2260 12),(R Z5827 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3259,Z6865,Z3259,Z3259⟩⟩,⟨⟨Z478,(R Z4627 u103 103),Z478,Z478⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z6196 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R Z7230 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z806 80),Z5105,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1811,Z5593,Z1811,Z1811⟩,⟨(R u113 Z2720 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3884,(R (R Z7505 u24 24) u88 88),Z3884,Z3884⟩⟩,⟨⟨Z1018,Z5210,Z1018,Z1018⟩,⟨(R Z2002 u47 47),Z5700,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u124 Z2984 124),(R Z6698 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4254,(R (R Z7669 u24 24) u88 88),Z4254,Z4254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4270,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u1 Z11 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5220,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u56 Z2036 56),Z5711,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2989,(R Z6710 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z195 1),Z4474,(R Z7831 u64 64),(R u1 Z195 1)⟩,⟨(R Z1354 u92 92),Z5346,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2273,Z5842,Z2273,Z2273⟩,⟨Z3293,(R Z6873 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z503,(R Z4643 u103 103),Z503,Z503⟩,⟨(R u29 Z1510 29),Z5466,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2521 113),Z6222,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5110,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1817 u103 103),(R Z5600 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2750 56),(R (R Z6486 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z4124,(R (R (R Z7511 u24 24) u64 64) u88 88),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4326,(R Z7741 u98 98),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z5253,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2128 109),Z5733,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3032 124),Z6772,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4519,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1407 u92 92),(R Z5374 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5990 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R (R Z6979 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z550,Z4692,Z550,Z550⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z6268,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,(R Z7291 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z920,Z5136,Z920,Z920⟩,⟨Z1833,Z5623,Z1833,Z1833⟩,⟨(R u56 Z2795 56),(R Z6562 u98 98),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z4148,(R (R Z7570 u24 24) u88 88),Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z88,Z4370,Z7769,Z88⟩,⟨(R Z1173 u24 24),Z5278,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2199,(R Z5767 u103 103),Z2199,Z2199⟩,⟨(R u124 Z3092 124),(R (R (R Z6819 u24 24) u88 88) u98 98),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4560 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5397,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2421 109),Z6040,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R (R Z7110 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5066,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1595 93),Z5535,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3794,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3794,Z3794⟩⟩,⟨⟨Z954,Z5158,Z954,Z954⟩,⟨(R Z1865 u98 98),Z5652,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u56 Z2852 56),(R Z6600 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z4183,Z7612,Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4440 u103 103),(R Z7793 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5314,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z5801,Z2241,Z2241⟩,⟨(R Z3207 u110 110),Z6849,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z406,Z4599,Z406,Z406⟩,⟨(R u93 Z1494 93),Z5436,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2502 49),(R Z6132 u98 98),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3527,Z7181,Z3527,Z3527⟩⟩,⟨⟨(R Z722 u110 110),Z5091,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨(R u124 Z2668 124),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3861,(R Z7391 u64 64),Z3861,Z3861⟩⟩,⟨⟨Z986,Z5182,Z986,Z986⟩,⟨(R (R Z1971 u98 98) u110 110),Z5674,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R Z2967 u60 60),Z6660,(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨Z4216,(R (R Z7658 u24 24) u88 88),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4282 u103 103),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5233,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u56 Z2047 56),(R Z5717 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2997,Z6748,Z2997,Z2997⟩⟩,⟨⟨Z255,Z4490,Z255,Z255⟩,⟨Z1358,Z5353,Z1358,Z1358⟩,⟨(R u124 Z2280 124),Z5855,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3300,Z6903,Z3300,Z3300⟩⟩,⟨⟨(R Z507 u76 76),Z4654,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1530 93),Z5472,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),(R Z6232 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R Z7251 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5117,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2770,(R Z6534 u98 98),Z2770,Z2770⟩,⟨Z4130,(R Z7529 u98 98),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4334,(R Z7746 u98 98),(R u1 Z39 1)⟩,⟨Z1139,Z5259,Z1139,Z1139⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨Z3038,Z6793,Z3038,Z3038⟩⟩,⟨⟨Z291,Z4527,Z291,Z291⟩,⟨(R Z1411 u92 92),Z5380,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6000,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨Z556,Z4707,Z556,Z556⟩,⟨(R u29 Z1567 29),Z5514,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6280,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3756,(R Z7319 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z924,Z5141,Z924,Z924⟩,⟨Z1837,(R Z5627 u103 103),Z1837,Z1837⟩,⟨Z2807,Z6570,Z2807,Z2807⟩,⟨Z4155,(R (R Z7575 u24 24) u88 88),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4392 u103 103),Z7774,(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),(R Z5285 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2215 u41 41) u47 47),Z5774,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z6823 u24 24) u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z343,Z4568,Z343,Z343⟩,⟨(R u29 Z1477 29),Z5407,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6056 u24 24) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3467,(R Z7128 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u12 Z580 12),Z5073,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u80 Z1642 80),Z5541,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3823,(R Z7356 u98 98),Z3823,Z3823⟩⟩,⟨⟨Z967,Z5164,Z967,Z967⟩,⟨Z1869,Z5656,Z1869,Z1869⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6608,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨Z4188,(R (R (R Z7643 u24 24) u88 88) u98 98),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,Z7800,(R u65 Z130 65)⟩,⟨Z1307,Z5321,Z1307,Z1307⟩,⟨(R u12 Z2246 12),Z5810,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6856,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4604,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z5443,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6172,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3538,Z7208,Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5096,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1786,Z5576,Z1786,Z1786⟩,⟨Z2681,(R (R Z6462 u24 24) u88 88),Z2681,Z2681⟩,⟨Z3874,(R Z7491 u98 98),Z3874,Z3874⟩⟩,⟨⟨Z993,Z5196,Z993,Z993⟩,⟨Z1983,(R Z5680 u103 103),Z1983,Z1983⟩,⟨(R Z2972 u60 60),(R Z6672 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,⟨Z4228,(R (R Z7662 u24 24) u88 88),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4294,(R Z7733 u98 98),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z5239 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2071 72),Z5723,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3020 u60 60),Z6756,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u72 Z275 72),Z4496,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u28 Z1369 28),Z5358,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2318 109),Z5960,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3314 u120 120),(R Z6949 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),Z4668,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1534 93),(R Z5481 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,Z7265,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5121,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨Z2780,(R Z6542 u98 98),Z2780,Z2780⟩,⟨Z4136,Z7546,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4343,(R Z7751 u98 98),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z5263,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2183 u98 98) u110 110),Z5752,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u124 Z3079 124),(R Z6805 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5384,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6012,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3373,(R (R Z7056 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z560 u76 76),Z5057,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),(R Z6290 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3762,(R (R Z7334 u24 24) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z930,Z5147,Z930,Z930⟩,⟨Z1851,Z5633,Z1851,Z1851⟩,⟨(R Z2835 u120 120),Z6578,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4162,(R Z7589 u98 98),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,Z7778,(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z5296,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6839 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4584,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1486 93),Z5418,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2478,Z6078,Z2478,Z2478⟩,⟨Z3495,Z7137,Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5079,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z6428,Z2626,Z2626⟩,⟨Z3842,Z7364,Z3842,Z3842⟩⟩,⟨⟨Z971,(R Z5170 u103 103),Z971,Z971⟩,⟨(R u109 Z1917 109),Z5662,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),(R Z6628 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4203,(R (R (R Z7647 u24 24) u88 88) u98 98),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4462,(R Z7807 u64 64),(R Z164 u8 8)⟩,⟨(R u28 Z1321 28),Z5329,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2253,(R Z5821 u103 103),Z2253,Z2253⟩,⟨Z3242,(R Z6862 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z471 12),Z4620,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1502 29),Z5452,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6184,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,Z7219,Z3585,Z3585⟩⟩,⟨⟨(R u80 Z757 80),Z5102,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1791,Z5588,Z1791,Z1791⟩,⟨(R u113 Z2713 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3881,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3881,Z3881⟩⟩,⟨⟨(R u28 Z1003 28),Z5203,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R (R Z1998 u37 37) u47 47),Z5691,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z2978,Z6692,Z2978,Z2978⟩,⟨Z4247,(R (R (R Z7666 u24 24) u64 64) u88 88),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4312,(R Z7737 u98 98),(R u65 Z29 65)⟩,⟨(R u93 Z1088 93),Z5246,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2115 109),(R Z5727 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3028 124),(R Z6763 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z283,Z4510,Z283,Z283⟩,⟨Z1400,Z5368,Z1400,Z1400⟩,⟨(R u109 Z2322 109),Z5976,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R Z6958 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z519 12),Z4676,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3680,(R Z7271 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z895,Z5127,Z895,Z895⟩,⟨Z1829,(R Z5617 u103 103),Z1829,Z1829⟩,⟨(R Z2784 u120 120),(R Z6552 u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z4142,(R Z7563 u64 64),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4352,(R Z7755 u98 98),(R u65 Z64 65)⟩,⟨Z1167,Z5270,Z1167,Z1167⟩,⟨(R (R Z2188 u98 98) u110 110),Z5760,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u124 Z3084 124),Z6811,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z323 u8 8),Z4551,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u28 Z1424 28),(R Z5390 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2409 109),(R Z6026 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,Z7088,Z3434,Z3434⟩⟩,⟨⟨Z564,Z5061,Z564,Z564⟩,⟨(R u93 Z1591 93),Z5531,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3767,(R (R Z7338 u24 24) u88 88),Z3767,Z3767⟩⟩,⟨⟨Z934,Z5152,Z934,Z934⟩,⟨Z1861,Z5641,Z1861,Z1861⟩,⟨(R Z2839 u103 103),Z6592,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4170,Z7598,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4432,Z7782,(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z5302,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2237,(R Z5795 u103 103),Z2237,Z2237⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6843 u98 98),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4592 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u110 110),Z6114,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩,⟨⟨Z671,Z5086,Z671,Z671⟩,⟨Z1723,Z5558,Z1723,Z1723⟩,⟨(R u56 Z2647 56),Z6442,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3850,(R Z7376 u64 64),Z3850,Z3850⟩⟩,⟨⟨Z981,Z5176,Z981,Z981⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2946,Z6644,Z2946,Z2946⟩,⟨Z4208,(R (R Z7653 u24 24) u88 88),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4467,Z7818,(R u72 Z180 72)⟩,⟨Z1342,Z5341,Z1342,Z1342⟩,⟨(R Z2263 u60 60),(R Z5830 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3260,Z6866,Z3260,Z3260⟩⟩,⟨⟨Z491,(R Z4628 u103 103),Z491,Z491⟩,⟨(R u29 Z1506 29),Z5462,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7231 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z807 80),Z5106,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1812 u103 103),Z5596,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2731,(R (R Z6478 u24 24) u88 88),Z2731,Z2731⟩,⟨Z3885,(R (R Z7506 u24 24) u88 88),Z3885,Z3885⟩⟩,⟨⟨Z1019,(R Z5214 u103 103),Z1019,Z1019⟩,⟨Z2030,Z5701,Z2030,Z2030⟩,⟨(R u124 Z2985 124),Z6702,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4258,(R (R Z7671 u24 24) u88 88),Z4258,Z4258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4272,(R (R Z7678 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5224,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u56 Z2038 56),Z5712,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2990,(R Z6712 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z221 65),Z4476,(R Z7836 u64 64),(R u65 Z221 65)⟩,⟨(R Z1355 u92 92),Z5347,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u124 Z2274 124),Z5845,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3294,(R Z6877 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z504,(R Z4644 u103 103),Z504,Z504⟩,⟨(R u93 Z1527 93),Z5467,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨Z3619,(R Z7248 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z819 80),Z5113,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨Z2754,(R (R Z6488 u24 24) u88 88),Z2754,Z2754⟩,⟨Z4126,(R Z7522 u98 98),Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z35,Z4327,(R Z7742 u98 98),Z35⟩,⟨(R Z1119 u24 24),Z5256,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨(R u124 Z3033 124),Z6773,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4520,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1408 u92 92),Z5375,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5992 u98 98),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3335,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z551,Z4702,Z551,Z551⟩,⟨(R u29 Z1564 29),Z5510,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),Z6270,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3722,(R (R Z7308 u24 24) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z921,Z5138,Z921,Z921⟩,⟨Z1834,Z5624,Z1834,Z1834⟩,⟨(R u56 Z2796 56),(R Z6564 u98 98),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z4150,(R (R Z7571 u24 24) u88 88),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4374,Z7770,(R u1 Z89 1)⟩,⟨Z1174,Z5279,Z1174,Z1174⟩,⟨Z2209,Z5768,Z2209,Z2209⟩,⟨(R u124 Z3095 124),(R (R Z6820 u24 24) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4563,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1470 29),Z5401,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2424 109),Z6046,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,(R (R Z7111 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u12 Z574 12),Z5068,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1604,Z5536,Z1604,Z1604⟩,⟨(R u113 Z2605 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3799,(R Z7353 u98 98),Z3799,Z3799⟩⟩,⟨⟨Z959,Z5159,Z959,Z959⟩,⟨(R Z1866 u98 98),Z5653,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6602,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z4184,(R Z7622 u64 64),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4442,(R Z7795 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5317,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z5802,Z2242,Z2242⟩,⟨(R Z3208 u110 110),Z6850,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z6140,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z7187 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z724,Z5093,Z724,Z724⟩,⟨Z1737,Z5570,Z1737,Z1737⟩,⟨(R u124 Z2669 124),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3866,Z7393,Z3866,Z3866⟩⟩,⟨⟨Z988,Z5185,Z988,Z988⟩,⟨(R (R Z1972 u98 98) u110 110),Z5675,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R Z2968 u60 60),Z6664,(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z4219,(R (R (R Z7659 u24 24) u64 64) u88 88),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4284 u103 103),(R (R Z7682 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1042,Z5234,Z1042,Z1042⟩,⟨(R Z2052 u8 8),Z5718,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2999,(R (R Z6752 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z264,Z4492,Z264,Z264⟩,⟨(R Z1359 u92 92),Z5354,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u124 Z2282 124),Z5856,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3302 124),Z6918,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4655,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5473 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3637,Z7257,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5118,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z5607,Z1822,Z1822⟩,⟨Z2777,(R Z6536 u98 98),Z2777,Z2777⟩,⟨Z4131,(R (R Z7530 u64 64) u98 98),Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4336,(R (R Z7747 u64 64) u98 98),(R u1 Z40 1)⟩,⟨Z1140,(R Z5260 u103 103),Z1140,Z1140⟩,⟨(R u46 Z2153 46),Z5742,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3042,(R (R Z6794 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨Z1412,Z5381,Z1412,Z1412⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6002,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3352,Z7017,Z3352,Z3352⟩⟩,⟨⟨Z557,Z4708,Z557,Z557⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6284,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3758,(R (R Z7320 u24 24) u88 88),Z3758,Z3758⟩⟩,⟨⟨Z926,Z5142,Z926,Z926⟩,⟨Z1838,(R Z5630 u103 103),Z1838,Z1838⟩,⟨Z2828,Z6572,Z2828,Z2828⟩,⟨Z4156,(R (R Z7576 u24 24) u88 88),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4402,(R Z7775 u64 64),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),(R Z5287 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z6824 u24 24) u88 88),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4570,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5410,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u80 Z2468 80),(R Z6062 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3488,(R Z7129 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5075,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u80 Z1648 80),Z5542,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2615 113),Z6420,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3826,(R (R Z7361 u64 64) u98 98),Z3826,Z3826⟩⟩,⟨⟨Z968,(R Z5165 u103 103),Z968,Z968⟩,⟨(R Z1870 u98 98),Z5657,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2893,Z6614,Z2893,Z2893⟩,⟨Z4190,(R (R (R Z7644 u24 24) u88 88) u98 98),Z4190,Z4190⟩⟩⟩,⟨⟨⟨Z139,Z4450,(R Z7802 u64 64),Z139⟩,⟨(R u28 Z1309 28),Z5322,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2247,Z5816,Z2247,Z2247⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6857,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4614,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),Z5445,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6178,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z7210,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5097,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1787,Z5579,Z1787,Z1787⟩,⟨(R u49 Z2682 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3875,Z7495,Z3875,Z3875⟩⟩,⟨⟨(R u28 Z997 28),Z5197,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1984,(R Z5682 u103 103),Z1984,Z1984⟩,⟨(R u124 Z2973 124),Z6676,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4232,(R (R Z7663 u24 24) u88 88),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4295,(R Z7734 u98 98),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z5240,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2074 72),Z5724,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3021 u60 60),Z6757,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u72 Z276 72),Z4506,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1370 28),Z5361,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2319 109),Z5964,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z6952,Z3317,Z3317⟩⟩,⟨⟨Z512,Z4671,Z512,Z512⟩,⟨(R u93 Z1535 93),(R Z5483 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,Z7266,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5122,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R Z2781 u120 120),(R Z6544 u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z4138,Z7550,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4347,(R Z7752 u98 98),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5266,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z5753 u103 103),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u124 Z3080 124),(R (R Z6806 u24 24) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z320,Z4546,Z320,Z320⟩,⟨(R u28 Z1418 28),Z5385,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6016,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3382,(R Z7067 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z561 u76 76),Z5058,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5524 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3763,(R (R Z7335 u24 24) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z931,Z5148,Z931,Z931⟩,⟨Z1852,Z5636,Z1852,Z1852⟩,⟨(R (R Z2836 u103 103) u120 120),Z6580,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z4163,(R Z7590 u98 98),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4426,Z7779,(R u1 Z103 1)⟩,⟨Z1200,Z5297,Z1200,Z1200⟩,⟨Z2225,(R Z5789 u103 103),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6840 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),Z4587,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1487 93),Z5424,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2479 80),Z6094,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3496,Z7138,Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5081,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩,⟨Z3843,(R Z7369 u64 64),Z3843,Z3843⟩⟩,⟨⟨Z972,(R Z5171 u103 103),Z972,Z972⟩,⟨(R Z1920 u103 103),(R Z5664 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2928 113),Z6632,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4204,(R (R (R Z7648 u24 24) u88 88) u98 98),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4463,(R Z7811 u64 64),(R u72 Z173 72)⟩,⟨(R u28 Z1322 28),Z5330,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u12 Z2255 12),(R Z5822 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3246,Z6863,Z3246,Z3246⟩⟩,⟨⟨(R u12 Z472 12),(R Z4623 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1503 29),Z5454,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R (R (R Z7228 u24 24) u88 88) u98 98),Z3589,Z3589⟩⟩,⟨⟨Z776,Z5103,Z776,Z776⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3882,(R (R Z7503 u24 24) u88 88),Z3882,Z3882⟩⟩,⟨⟨(R u28 Z1004 28),Z5206,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R (R Z1999 u37 37) u47 47),Z5692,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2979,Z6694,Z2979,Z2979⟩,⟨Z4248,(R (R Z7667 u24 24) u88 88),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4314,(R Z7738 u98 98),(R u65 Z30 65)⟩,⟨Z1091,Z5247,Z1091,Z1091⟩,⟨(R u109 Z2116 109),(R Z5730 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3029 124),(R (R Z6767 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4511,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1402,Z5371,Z1402,Z1402⟩,⟨(R u109 Z2323 109),Z5980,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R (R Z6972 u24 24) u88 88) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z522 12),Z4687,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),Z5494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z6262,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,Z7274,Z3684,Z3684⟩⟩,⟨⟨Z906,Z5128,Z906,Z906⟩,⟨Z1830,Z5618,Z1830,Z1830⟩,⟨(R Z2786 u120 120),(R Z6554 u98 98),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z4143,(R Z7565 u64 64),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4362,(R Z7757 u98 98),(R u65 Z66 65)⟩,⟨(R Z1170 u24 24),Z5272,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2189,(R Z5762 u103 103),Z2189,Z2189⟩,⟨(R u124 Z3086 124),Z6812,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z324 u8 8),Z4556,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5391 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2411 109),(R Z6028 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,Z7093,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z567 12),Z5062,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1592 93),Z5532,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R Z6364 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3773,(R (R Z7339 u24 24) u88 88),Z3773,Z3773⟩⟩,⟨⟨Z936,Z5155,Z936,Z936⟩,⟨Z1862,Z5642,Z1862,Z1862⟩,⟨(R u56 Z2841 56),Z6594,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z4171,(R Z7604 u64 64),Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4435,Z7785,(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),Z5305,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2238,Z5796,Z2238,Z2238⟩,⟨Z3195,(R Z6846 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4593,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1491 93),Z5433,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R (R Z7176 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5088,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1733,(R Z5559 u103 103),Z1733,Z1733⟩,⟨(R Z2652 u60 60),Z6444,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3854,Z7377,Z3854,Z3854⟩⟩,⟨⟨Z983,Z5177,Z983,Z983⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨Z2952,Z6648,Z2952,Z2952⟩,⟨Z4211,(R (R Z7654 u24 24) u88 88),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z183,Z4470,(R Z7822 u64 64),Z183⟩,⟨Z1350,Z5342,Z1350,Z1350⟩,⟨Z2269,(R Z5831 u103 103),Z2269,Z2269⟩,⟨Z3261,(R Z6868 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z492,(R Z4630 u103 103),Z492,Z492⟩,⟨(R u29 Z1507 29),Z5463,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),Z6206,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R Z7233 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5107 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1813 u103 103),Z5597,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,(R (R Z6480 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3886,(R (R Z7507 u24 24) u88 88),Z3886,Z3886⟩⟩,⟨⟨Z1025,Z5215,Z1025,Z1025⟩,⟨Z2031,Z5708,Z2031,Z2031⟩,⟨(R u124 Z2986 124),Z6704,(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4262,(R (R (R Z7672 u24 24) u64 64) u88 88),Z4262,Z4262⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29128 ok29128)
