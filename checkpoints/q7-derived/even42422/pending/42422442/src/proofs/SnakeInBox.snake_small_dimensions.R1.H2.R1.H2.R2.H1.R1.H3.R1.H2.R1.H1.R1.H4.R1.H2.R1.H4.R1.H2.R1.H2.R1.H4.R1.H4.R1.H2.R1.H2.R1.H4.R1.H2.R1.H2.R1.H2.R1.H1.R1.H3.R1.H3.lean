import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886237342) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 9150395800859894513704) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098999269653250196) (lf 15838961772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 9076545771971115532324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7305658333200028598407) (lf 136352529563768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617327796375) (lf 123157517549664) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1130533264412213352) (lf 794719) (lf 794719)) (node (lf 140754200477928) (lf 1153035864956862502) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 79724190736521) (lf 954858788178526224) (lf 79724190736521) (lf 79724190736521)) (node (lf 14430052551) (lf 1008923977160851542) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 1153011673955860492) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 140750776483896) (lf 3490077) (lf 3490077))) (node (node (lf 12953313425) (lf 100067639017524) (lf 12953313425) (lf 12953313425)) (node (lf 14027382927) (lf 1130493676355878932) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091627) (lf 135249863294996) (lf 139104396091627) (lf 139104396091627)) (lf 3195235))) (node (node (node (lf 1204363) (lf 138551552622716) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9298059825442386935848) (lf 59926403915789) (lf 59926403915789)) (node (lf 999917328870719638) (lf 138004547862584) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205941) (lf 1044925280483213348) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11342520453) (lf 963886881576763476) (lf 11342520453) (lf 11342520453)) (node (lf 1548443) (lf 963875885453852724) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 9002749773083725561864) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513899808129212) (lf 16375513144) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704687637) (lf 1080969473349779472) (lf 5704687637) (lf 5704687637)) (node (lf 57730333745223) (lf 9150548947436481200212) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 81373390077966) (lf 15503777959) (lf 15503777959)) (node (lf 3211577) (lf 1108019656671526968) (lf 3211577) (lf 3211577))) (node (node (lf 88255274414891845003001860) (lf 138550680207484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843385361) (lf 137998776074262) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 738672806019235862) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 810742501865848876) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 7379508371979579588652) (lf 131403384971407) (lf 131403384971407)) (node (lf 12691792317210438565960) (lf 1130538759554515012) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775538359) (lf 1044925280483475492) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11610988683) (lf 1117024662070427760) (lf 11610988683) (lf 11610988683)) (node (lf 17181450428) (lf 9298167918430513791028) (lf 17181450428) (lf 17181450428)) (node (lf 1892547) (lf 74772696727560) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 135253218738246) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 9298275985030361579536) (lf 12282159251) (lf 12282159251)) (node (lf 128106595147973) (lf 10402988040) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 9530179598) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293511) (lf 1153055658179723332) (lf 3293511) (lf 3293511))) (node (node (lf 1324114368224616482) (lf 1080980469405581396) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 16174948553) (lf 1130512369127571492) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 108861718052886) (lf 62129722695761) (lf 62129722695761)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 105565197197364) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 8265042159511796252716) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 138002668650576) (lf 1728667) (lf 1728667)) (node (lf 66528440295513) (lf 127554489745446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 96217938911371) (lf 6641584550441164013584) (lf 96217938911371) (lf 96217938911371)) (node (lf 14295834821) (lf 1117010367546851414) (lf 14295834821) (lf 14295834821)) (node (lf 7852564517) (lf 1071931485487562760) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 130857453863016) (lf 3326217) (lf 3326217))) (node (node (lf 1237129) (lf 954857689606422572) (lf 1237129) (lf 1237129)) (node (lf 14832771269) (lf 1130537656016338952) (lf 14832771269) (lf 14832771269)) (node (lf 9150634525732254580904) (lf 7231862348601457147924) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277145) (lf 1107999865461997648) (lf 3277145) (lf 3277145))) (node (node (lf 8486322024707295297670) (lf 7822194198753371848744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327403610181) (lf 1130533259983028262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837136) (lf 936831191771381782) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 954842291477438480)))) (node (node (node (node (lf 286727) (lf 109964250300488) (lf 286727) (lf 286727)) (node (lf 1044928033423917192) (lf 1008906383364194344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 65426915254295) (lf 16375832692) (lf 65426915254295) (lf 65426915254295)) (node (lf 112434528969722038816768052) (lf 108862657576996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 40134926016521) (lf 123158187999299) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617260679318) (lf 117660630499414) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827031) (lf 140754334613612) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 9003056034351061729318) (lf 2056427) (lf 2056427))) (node (node (lf 114908697043081) (lf 7822230214356251344912) (lf 114908697043081) (lf 114908697043081)) (node (lf 118210990497927) (lf 1080987068757049440) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 114358605185036) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 1107999865461932088) (lf 3260709) (lf 3260709))) (node (node (lf 1843393) (lf 963869286907691060) (lf 1843393) (lf 1843393)) (node (lf 16040845511) (lf 137998641856532) (lf 16040845511) (lf 16040845511)) (node (lf 139104127639725) (lf 1044916484390191124) (lf 139104127639725) (lf 139104127639725)) (lf 3228009))) (node (node (node (lf 1597587) (lf 810740302842593320) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 9150539916047970631720) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798001593970114710) (lf 17181925432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 7305793448880598712356) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13490266249) (lf 1117009266760155220) (lf 13490266249) (lf 13490266249)) (node (lf 2056371) (lf 1135012671294242868) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1153012773199069192) (lf 843877) (lf 843877)) (node (lf 141304224751841) (lf 114362363281476) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 117110136283283) (lf 7896107262643771342864) (lf 117110136283283) (lf 117110136283283)) (node (lf 57729796874309) (lf 9298239993616737894484) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 90169483231246) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 891820484265033796) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 123158188507232) (lf 125905692598437) (lf 125905692598437)) (node (lf 1513271052884049936) (lf 137998776336406) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194347) (lf 8560027923010472411158) (lf 16175194347) (lf 16175194347)) (lf 3309941))) (node (node (node (lf 10000375941) (lf 954870334929666092) (lf 10000375941) (lf 10000375941)) (node (lf 130853629149326) (lf 900819992575541292) (lf 130853629149326) (lf 130853629149326)) (node (lf 12691900407449987481672) (lf 1130517868967493702) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 135805995245751) (lf 140748494929956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 774698310208405636) (lf 774706006990356496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 614467) (lf 117660630564950) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 882780299661443080) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 129756331606096) (lf 3285391) (lf 3285391))) (node (node (lf 14429708439) (lf 100066833711144) (lf 14429708439) (lf 14429708439)) (node (lf 128106595147913) (lf 882790748243132424) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 135249460641806) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293515) (lf 1153035867104346182) (lf 3293515) (lf 3293515))) (node (node (lf 100617059377319) (lf 1080981568917209174) (lf 100617059377319) (lf 100617059377319)) (node (lf 132506252353737) (lf 140748495478820) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 129752439291926) (lf 132507192107241) (lf 132507192107241)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 1008913530995081268) (lf 4764917767) (lf 4764917767)) (node (lf 1387172460461588500) (lf 8855392013067104190508) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 794717) (lf 1130537660848177232) (lf 794717) (lf 794717)) (node (lf 66528306077753) (lf 17181229094) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671480967) (lf 7895963147455695224848) (lf 10671480967) (lf 10671480967)) (node (lf 117111478853765) (lf 1117024661198012528) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1153049057083326472) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 130857722298476) (lf 3457297) (lf 3457297))) (node (node (lf 1269907) (lf 1116987276192055340) (lf 1269907) (lf 1269907)) (node (lf 14832771213) (lf 10403020812) (lf 14832771213) (lf 14832771213)) (node (lf 7315742795) (lf 91269397528596) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 1153051260938453072) (lf 3391835) (lf 3391835))) (node (node (lf 57727112241189) (lf 9297933724652820332584) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726248130400632900) (lf 1269816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 1062931982679998486) (lf 7986913395) (lf 7986913395)) (lf 1080971122617221136)))) (node (node (node (node (lf 1138821) (lf 123156242350176) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 900825489865244712) (lf 11745468587) (lf 11745468587)) (node (lf 103367511432038939215151126) (lf 2097307) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 129753378816036) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9740205152082650513412) (lf 138551552901244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279119913) (lf 138551351427196) (lf 66524279119913) (lf 66524279119913)) (node (lf 12986944728738600517712) (lf 140754334695542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436585663037532) (lf 1153055656166457382) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1543675923) (lf 105565331259408) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 1135043458425127032) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 135247849783352) (lf 3260711) (lf 3260711))) (node (node (lf 1351843) (lf 1135006072748081204) (lf 1351843) (lf 1351843)) (node (lf 130856783577286) (lf 1130531059751780372) (lf 130856783577286) (lf 130856783577286)) (node (lf 132507057823917) (lf 9076734914359372414996) (lf 132507057823917) (lf 132507057823917)) (lf 3178861))) (node (node (node (lf 1409359877) (lf 900812295390167080) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 9298122875837170237480) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348809) (lf 1130517868833275972) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618382004) (lf 9002893903664964468772) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9597722763) (lf 1008923977362178134) (lf 9597722763) (lf 9597722763)) (node (lf 1126003272882405530) (lf 9150485879449511854132) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 106994141370981130044981282) (lf 114358336749576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224555201) (lf 134153572876356) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 117110136283269) (lf 9150539902853831098384) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729259970569) (lf 9150666047623862812768) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 738668410120208398) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973))) (node (node (lf 125906229502117) (lf 954873082769211464) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712273) (lf 1130538756467507222) (lf 1712273) (lf 1712273)) (node (lf 16175194287) (lf 1153011674626949142) (lf 16175194287) (lf 16175194287)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1116999921515298860) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 954868685662224428) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 1117028513516011702) (lf 1153051257985663012) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 148435143614470) (lf 105563720646672) (lf 148435143614470) (lf 148435143614470)) (node (lf 1728707) (lf 138551351492732) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 17181573200) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532435) (lf 1008898686111711272) (lf 118208171532435) (lf 118208171532435)) (node (lf 128107132035209) (lf 936833943771676680) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 6051207677487115059220) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293521) (lf 9003056051943247773766) (lf 3293521) (lf 3293521))) (node (node (lf 127005875314855) (lf 1117015863494377568) (lf 127005875314855) (lf 127005875314855)) (node (lf 16309199059) (lf 91269867438118) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363537) (lf 82469278122006) (lf 141303419363537) (lf 141303419363537)) (lf 107212988088336))) (node (node (node (lf 11208302727) (lf 12886392995) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460773) (lf 9150593961442522431532) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101305045) (lf 127553751547992) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164280) (lf 1044926379994841126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187857) (lf 864785696119160848) (lf 1187857) (lf 1187857)) (node (lf 8412670170696942895236) (lf 1080973874617516104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 81373255860236) (lf 15906676901) (lf 15906676901)) (node (lf 3162391) (lf 17181868148) (lf 3162391) (lf 3162391))) (node (node (lf 19059671060) (lf 12886327454) (lf 19059671060) (lf 19059671060)) (node (lf 15906414733) (lf 137998105247756) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 9002758786880050085908) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 1108013059601662040) (lf 3375457) (lf 3375457))) (node (node (lf 31338833158153) (lf 1116988376374771752) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112149942421) (lf 13288824902) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 9076843001849941131286) (lf 16577880275) (lf 16577880275)) (lf 1135014318145765392)))) (node (node (node (node (lf 1138823) (lf 136350046027843) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 7822320299542938452008) (lf 15772016811) (lf 15772016811)) (node (lf 135804653068487) (lf 114359611818040) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028069) (lf 17181212708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11342520455) (lf 1117002671837872200) (lf 11342520455) (lf 11342520455)) (node (lf 171531867463720) (lf 900819993112412212) (lf 171531867463720) (lf 171531867463720)) (node (lf 1585320401457315920) (lf 666607517547266056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224653533) (lf 720952) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013723795) (lf 900825488254631952) (lf 12013723795) (lf 12013723795)) (node (lf 40136939708425) (lf 9150548940839411433544) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1044912086343942156) (lf 16040911047) (lf 16040911047)) (node (lf 3457321) (lf 140753058463800) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 117659959279702) (lf 1351717) (lf 1351717)) (node (lf 130856783495310) (lf 1130493676490096662) (lf 130856783495310) (lf 130856783495310)) (node (lf 16980484325) (lf 140747421188116) (lf 16980484325) (lf 16980484325)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 1116985077504344104) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 9298275998224501112872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 1130531062973005892) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1117015863829921888) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 9150539922645040398388) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 130851011411976) (lf 1876163) (lf 1876163)) (node (lf 1157563659344281792) (lf 127556637229126) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1252047976952643590) (lf 8855446040869469945872) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 57730333745161) (lf 1130484879457419272) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205353373736) (lf 9529917454) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162439) (lf 1044942872669519940) (lf 3162439) (lf 3162439))) (node (node (lf 8412526037914533249156) (lf 1117002669354844232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16175079633) (lf 11007123492) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 8560036930209727168534) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 116561320198228) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 1116998272247857196) (lf 16308920467) (lf 16308920467)) (node (lf 1827027) (lf 1130538759688732742) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 107763280150566) (lf 2039929) (lf 2039929))) (node (node (lf 96216999387271) (lf 1008893187614048272) (lf 96216999387271) (lf 96216999387271)) (node (lf 11953868501719538221060) (lf 1117002670965456968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047258149) (lf 936823495189987336) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 16375513176) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145159) (lf 810742501530304556) (lf 118209782145159) (lf 118209782145159)) (node (lf 1044945627757707400) (lf 1044920334828765192) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835670185) (lf 9002686729286012026900) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539285) (lf 9076897071433748742214) (lf 3539285) (lf 3539285))) (node (node (lf 6715398561535624495238) (lf 1135043456143425656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309182611) (lf 936839992360697894) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314385) (lf 891795195497594902) (lf 141303419314385) (lf 141303419314385)) (lf 100066498052112))) (node (node (node (lf 13355835527) (lf 116561320263764) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675319574676) (lf 105565197287476) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980353237) (lf 138005084799064) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300009) (lf 891803991590617126) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 44531361882121) (lf 8264916043329066860560) (lf 44531361882121) (lf 44531361882121)) (node (lf 12027664485213765386246) (lf 1008922877649223764) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 738667308461096972) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 140750642249784) (lf 3375389) (lf 3375389))) (node (node (lf 999886538786652302) (lf 123156980547680) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 129757137731724) (lf 10403037198) (lf 129757137731724) (lf 129757137731724)) (node (lf 68727060930661) (lf 114359142055956) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490145) (lf 140753998102616) (lf 3490145) (lf 3490145))) (node (node (lf 10920724715757726105608) (lf 7379508369780556333096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1098999269653364932) (lf 1269848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 7231871364596804927524) (lf 2007157) (lf 2007157)) (lf 11678236707))))) (node (node (node (node (node (lf 155653) (lf 12886196291) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 9297969753449839362088) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1153012775078117412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1122313) (lf 109964250579016) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 136351657083000) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1130537662458789992) (lf 778327) (lf 778327)) (node (lf 140754200461544) (lf 1044926379995103270) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9731956877) (lf 1116988374764158992) (lf 9731956877) (lf 9731956877)) (node (lf 15503794375) (lf 1080981571198910550) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 91268860657676) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 114355115524152) (lf 3522845) (lf 3522845))) (node (node (lf 15101075615) (lf 105565197156404) (lf 15101075615) (lf 15101075615)) (node (lf 16040845521) (lf 1130494775867523092) (lf 16040845521) (lf 16040845521)) (node (lf 16175177963) (lf 17181081620) (lf 16175177963) (lf 16175177963)) (lf 3309923))) (node (node (node (lf 1335435) (lf 774711505823563816) (lf 1335435) (lf 1335435)) (node (lf 164929764360204) (lf 7896161319033439420456) (lf 164929764360204) (lf 164929764360204)) (node (lf 1108007568553951382) (lf 138005084799032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641074869) (lf 1098968476816965668) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13490004101) (lf 1008922877850550356) (lf 13490004101) (lf 13490004101)) (node (lf 2056381) (lf 1008911881727639604) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 1153011673687425032) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 16509747256) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10182981059645083369476) (lf 1116998270368808976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933166964745) (lf 8855446078252865290324) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 6051207674188580175886) (lf 1908841) (lf 1908841)) (node (lf 3227961) (lf 140753863868472) (lf 3227961) (lf 3227961))) (node (node (lf 88255274414894044026257412) (lf 109964048973896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62128917192721) (lf 1130511268676403222) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 7231862349700968775702) (lf 1957999) (lf 1957999)) (lf 3178869))) (node (node (node (lf 10000343173) (lf 105564660326444) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691900407449987498068) (lf 140750642962500) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775440087) (lf 1071946878650351652) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9731940485) (lf 1135039055815114819) (lf 9731940485) (lf 9731940485)) (node (lf 1597507) (lf 9298239976024551850036) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 140746615619592) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 17181491270) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 774711505488019496) (lf 14429642899) (lf 14429642899)) (node (lf 110514274869385) (lf 16845438984) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 127552879132686) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 936857580050448454) (lf 3342663) (lf 3342663))) (node (node (lf 10847144904496058220550) (lf 1117009266424610900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399313) (lf 137999715860516) (lf 14027399313) (lf 14027399313)) (node (lf 13577312605488510992464) (lf 114359276273686) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 900818892459933748) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 9298059827641410191404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021967398977690) (lf 1044949473161969744) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 66528440295481) (lf 129753513033766) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671480971) (lf 819747500822167568) (lf 10671480971) (lf 10671480971)) (node (lf 15369576645) (lf 1080987068085960800) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 1098953083654438920) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 134155988795496) (lf 3162383) (lf 3162383))) (node (node (lf 1220745) (lf 963864888861179948) (lf 1220745) (lf 1220745)) (node (lf 15906513093) (lf 1130538755527983112) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052579047833768) (lf 7305649324896429572116) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293529) (lf 140751447720016) (lf 3293529) (lf 3293529))) (node (node (lf 1384489) (lf 7895981175048344272936) (lf 1384489) (lf 1384489)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731804368) (lf 9076734915458884042774) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 954870333050617872)))) (node (node (node (node (lf 548871) (lf 116558836432963) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 1080963977402253352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 65427317907527) (lf 16846323828) (lf 65427317907527) (lf 65427317907527)) (node (lf 112434676557187076642734132) (lf 114360215797796) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9740061023700435124228) (lf 123158390112352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135252212596902) (lf 123158188638304) (lf 135252212596902) (lf 135252212596902)) (node (lf 14967038111) (lf 1130537662861443182) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 9076843010646034153510) (lf 2072701) (lf 2072701))) (node (node (lf 14026940553) (lf 8855247882485865283600) (lf 14026940553) (lf 14026940553)) (node (lf 15503909063) (lf 1135030264285593696) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 9395961868) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 140751447654456) (lf 3309861) (lf 3309861))) (node (node (lf 123158188507280) (lf 1008905283181477940) (lf 123158188507280) (lf 123158188507280)) (node (lf 14966907023) (lf 1130511268542185492) (lf 14966907023) (lf 14966907023)) (node (lf 15906726061) (lf 891794095985967124) (lf 15906726061) (lf 15906726061)) (lf 3260777))) (node (node (node (lf 7158066364012550996100) (lf 100066833752104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 9298113868637915480104) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348821) (lf 891820488761327684) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 882795692824231972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7379454313395251101828) (lf 1117009268907638868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400987) (lf 7822320306140008218676) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 9127264264) (lf 942181) (lf 942181)) (node (lf 141304224751809) (lf 13154058308) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12147925125) (lf 9150485859658302554128) (lf 12147925125) (lf 12147925125)) (node (lf 44535120437257) (lf 9298276022413756923988) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 738668407972724750) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 131954281529456) (lf 99517145063557) (lf 99517145063557)) (node (lf 1712329) (lf 1130531059885998102) (lf 1712329) (lf 1712329)) (node (lf 132507192090799) (lf 8707601875600417259542) (lf 132507192090799) (lf 132507192090799)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 963864889196724268) (lf 11074117765) (lf 11074117765)) (node (lf 130853629116558) (lf 954863188104085548) (lf 130853629116558) (lf 130853629116558)) (node (lf 778333) (lf 108862053744710) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 9003056033251550101540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171471) (lf 95668115996688) (lf 1171471) (lf 1171471)) (node (lf 680003) (lf 123158188703840) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 130855843250256) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 105564391850024) (lf 12282159239) (lf 12282159239)) (node (lf 128107132035269) (lf 1130511267736879112) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 140747018272782) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178833) (lf 1044943972181147718) (lf 3178833) (lf 3178833))) (node (node (lf 96218610196615) (lf 1117010365936238678) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 140754334023716) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 130851950936086) (lf 141303419363565) (lf 141303419363565)) (lf 116561319460899))) (node (node (node (lf 4765048839) (lf 1080962877555081268) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369941) (lf 1107999867945271376) (lf 8389369941) (lf 8389369941)) (node (lf 66528305946681) (lf 891803990382542886) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222791) (lf 8264898028930557345808) (lf 11745222791) (lf 11745222791)) (node (lf 15369674949) (lf 1135039059707527280) (lf 15369674949) (lf 15369674949)) (node (lf 15638241445) (lf 1153051256106614792) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 135255768875116) (lf 3522833) (lf 3522833))) (node (node (lf 1269899) (lf 1135001674701570092) (lf 1269899) (lf 1269899)) (node (lf 15906513037) (lf 16845471756) (lf 15906513037) (lf 15906513037)) (node (lf 7449960523) (lf 7305658332095684329492) (lf 7449960523) (lf 7449960523)) (node (lf 3490139) (lf 9076897076931306881104) (lf 3490139) (lf 3490139))) (node (node (lf 31338833174537) (lf 810743601713020968) (lf 31338833174537) (lf 31338833174537)) (node (lf 102762974726248130400632852) (lf 2056248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 1098960780235833366) (lf 16577896691) (lf 16577896691)) (lf 1116982327450206224)))) (node (node (node (node (lf 1204357) (lf 123155906297923) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 1008911880922333224) (lf 11611234443) (lf 11611234443)) (node (lf 135804116164807) (lf 2097403) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 130852890460196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9740205152083120300038) (lf 954873077803057219) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 171527639564328) (lf 1080980470479323220) (lf 171527639564328) (lf 171527639564328)) (node (lf 12986944728738600517712) (lf 76974940848136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719085) (lf 13153894456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 900819990696493072) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453701) (lf 7896161336625625464904) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 135249326424076) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 17180590136) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 12886392990) (lf 1368227) (lf 1368227)) (node (lf 122059750949006) (lf 1130533258775068692) (lf 122059750949006) (lf 122059750949006)) (node (lf 16980517101) (lf 1153035863748902932) (lf 16980517101) (lf 16980517101)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 900827139132686376) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 8855446054063609479208) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 66526963769431) (lf 107762542116932) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150688575524852891828) (lf 9076680879959936892964) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11476770955) (lf 1080981571400237142) (lf 11476770955) (lf 11476770955)) (node (lf 12953559221) (lf 9298059832039456702516) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9127526408) (lf 1892581) (lf 1892581)) (node (lf 141303956250849) (lf 17181474884) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 954862087049461892) (lf 9298113855443775946768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57730333810761) (lf 9298240000213807661152) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807456308923179341512744) (lf 8560027918612425900046) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 9002947964452679057476) (lf 3260741) (lf 3260741))) (node (node (lf 6641602578041397330052) (lf 963880282023968840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15101206729) (lf 140747891458070) (lf 15101206729) (lf 15101206729)) (node (lf 16040943791) (lf 747680005273993238) (lf 16040943791) (lf 16040943791)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 1135001675037114412) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 963875884916981804) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 1130533262130511942) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 1153052357497307172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 148435076464646) (lf 900806796556959760) (lf 148435076464646) (lf 148435076464646)) (node (lf 1613893) (lf 963880283634581576) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 15570108504) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 1116985077168799784) (lf 118209782145171) (lf 118209782145171)) (node (lf 1044949476249747652) (lf 1130517864806744072) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 6124994653782087483412) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342673) (lf 9076843028238220197958) (lf 3342673) (lf 3342673))) (node (node (lf 100617059360903) (lf 1135030262003892320) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916691) (lf 137999849816102) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 1044917583901818902) (lf 141303419347177) (lf 141303419347177)) (lf 756694357259911184))) (node (node (node (lf 13355786375) (lf 12886392899) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 9298167914032467279916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843421) (lf 138004279394392) (lf 1843421) (lf 1843421)) (node (lf 13872496543862660726840) (lf 1062940778772758566) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9346855575561) (lf 7379472327789397770256) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630279) (lf 1117002671636545608) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 6051207673089068548108) (lf 16443547845) (lf 16443547845)) (node (lf 3211543) (lf 17181884534) (lf 3211543) (lf 3211543))) (node (node (lf 19059671052) (lf 109962841014344) (lf 19059671052) (lf 19059671052)) (node (lf 129757137731780) (lf 1130537656284774412) (lf 129757137731780) (lf 129757137731780)) (node (lf 1126030764565946538) (lf 9932570644) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3408225) (lf 140753058463832) (lf 3408225) (lf 3408225))) (node (node (lf 57728185999397) (lf 1135002774884286504) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206597) (lf 16845946950) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 9076897045045469675542) (lf 16577880243) (lf 16577880243)) (lf 92369916772392)))) (node (node (node (node (lf 1204359) (lf 136352529367160) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 7896107275837910876200) (lf 15771984011) (lf 15771984011)) (node (lf 122609976533143) (lf 16845045816) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028053) (lf 882795691481956388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13490004103) (lf 1135017068199903304) (lf 13490004103) (lf 13490004103)) (node (lf 1405189058262892584) (lf 963870387895713844) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1585320401323098192) (lf 675614716802023432) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345131228) (lf 15570108472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161207443) (lf 954868683783176208) (lf 14161207443) (lf 14161207443)) (node (lf 48933703852103) (lf 9150666034429723279432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1098955282677694476) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 1099008059235991608) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 123157517418592) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712209) (lf 1130494776001740822) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 9003056024455457079316) (lf 139104127590573) (lf 139104127590573)) (lf 3342703))) (node (node (node (lf 2483200005) (lf 1134999476013858856) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763625100) (lf 105564794617900) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 66526426865737) (lf 1130533261996294212) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 8707755005684329529380) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957195) (lf 1117015865977405536) (lf 1140957195) (lf 1140957195)) (node (lf 16980091061) (lf 9298113875234985246772) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131)) (node (lf 1157563659344150720) (lf 129755660517446) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1252047976952643590) (lf 9150593946049359642640) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 99135754527527676485877828) (lf 1130493675550572552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 107761669537806) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211591) (lf 140750642413636) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113556504708) (lf 1135017067864358984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206673) (lf 16845668388) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 8707610882799672016918) (lf 62129856946281) (lf 62129856946281)) (lf 3441021))) (node (node (node (lf 1543577607) (lf 117660831826006) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1135012670757371948) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056415) (lf 140750777180230) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 108862791794726) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956871) (lf 1080950781652107280) (lf 9731956871) (lf 9731956871)) (node (lf 11953940559313576148996) (lf 1008922876978135124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 8560226073697495678984) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 16509747288) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551422750854) (lf 100067102146604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1044949476249747592) (lf 1130531058946473992) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052579048063176) (lf 6125057704176870785044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359063) (lf 1153055658313941062) (lf 3359063) (lf 3359063))) (node (node (lf 8486322024707362447522) (lf 6641602578033813061672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929188018558074372242) (lf 1130517866820010022) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 8560181045397803286550) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 105564056190992))) (node (node (node (lf 11208417415) (lf 117659959320662) (lf 11208417415) (lf 11208417415)) (node (lf 1098977826827436180) (lf 12886393006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2072797) (lf 138005219033176) (lf 2072797) (lf 2072797)) (node (lf 141303956283625) (lf 8560181054193896308774) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224988445433233416) (lf 9150359758868735950864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12027736542807803314182) (lf 1080980471687282772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 7231862344203410636812) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 108857557303352) (lf 3391773) (lf 3391773))) (node (node (lf 1302673) (lf 131953073569904) (lf 1302673) (lf 1302673)) (node (lf 129757137633420) (lf 16845488142) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727060930605) (lf 9932832788) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 9076897090125446414440) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786378440712) (lf 7822230227550390878248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 990909030104334484) (lf 2056280) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415221) (lf 7305658340891777351716) (lf 68727329415221) (lf 68727329415221)) (lf 13087654046))))) (node (node (node (node (node (lf 90119) (lf 13087801502) (lf 90119) (lf 90119)) (node (lf 92919873962120) (lf 105565331456040) (lf 92919873962120) (lf 92919873962120)) (node (lf 65426915254343) (lf 15973179502) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187077582389332) (lf 11006312484) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 22541129293831) (lf 116561320345684) (lf 22541129293831) (lf 22541129293831)) (node (lf 135801968418967) (lf 109964049104968) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101321431) (lf 140754334580840) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 140748629147686) (lf 2072827) (lf 2072827))) (node (node (lf 9731956873) (lf 1135002773273673744) (lf 9731956873) (lf 9731956873)) (node (lf 13490512007) (lf 1117010368217940054) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 9395699724) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 1044949469739221048) (lf 3178789) (lf 3178789))) (node (node (lf 1581201) (lf 900818892124389428) (lf 1581201) (lf 1581201)) (node (lf 14966988943) (lf 10403086356) (lf 14966988943) (lf 14966988943)) (node (lf 132507057873069) (lf 891794094777892884) (lf 132507057873069) (lf 132507057873069)) (lf 3178857))) (node (node (node (lf 1597579) (lf 878296496611885096) (lf 1597579) (lf 1597579)) (node (lf 1351139264859242508) (lf 8265096200508301541416) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1108003719927611542) (lf 138005219033144) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 1107975676205924388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11342585993) (lf 1080980466318344259) (lf 11342585993) (lf 11342585993)) (node (lf 1466539) (lf 1080969475765698612) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 91268592222216) (lf 17248821457) (lf 17248821457)) (node (lf 210014640652382) (lf 2097208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12147925139) (lf 1135012668878323728) (lf 12147925139) (lf 12147925139)) (node (lf 57729259986953) (lf 9150593983432754987092) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 82472901722126) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 140753998102584) (lf 3277113) (lf 3277113))) (node (node (lf 99517413531813) (lf 116561118740564) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513271053890756680) (lf 1130512368188047382) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584211051) (lf 7305649325995941199894) (lf 7584211051) (lf 7584211051)) (lf 3195253))) (node (node (node (lf 11074084997) (lf 900827139401121836) (lf 11074084997) (lf 11074084997)) (node (lf 96218677297294) (lf 8264952087519248678956) (lf 96218677297294) (lf 96218677297294)) (node (lf 12691900403601495457864) (lf 140754334285892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775440055) (lf 1098968476817227812) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11611021453) (lf 1135043456478969976) (lf 11611021453) (lf 11611021453)) (node (lf 565315) (lf 109964049170504) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 13959364688) (lf 3219847) (lf 3219847))) (node (node (lf 10671546503) (lf 95668787200040) (lf 10671546503) (lf 10671546503)) (node (lf 128107132035271) (lf 85221278416904) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 129751902421006) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457353) (lf 8560226107782356140102) (lf 3457353) (lf 3457353))) (node (node (lf 10847144904496058220550) (lf 1135023664934125652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16175079633) (lf 1130537657895387172) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 10067050518) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 954862087988478004) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 7896161321232462676012) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 1130531063778312272) (lf 6510321749) (lf 6510321749)) (node (lf 66528440164409) (lf 134151559610406) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11745222795) (lf 7379454313390888255504) (lf 11745222795) (lf 11745222795)) (node (lf 13490495621) (lf 1117015865104990304) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 1107960283043397640) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 135255500439656) (lf 3244303) (lf 3244303))) (node (node (lf 10067542152) (lf 1008900885134966828) (lf 10067542152) (lf 10067542152)) (node (lf 14027366541) (lf 140747891343368) (lf 14027366541) (lf 14027366541)) (node (lf 9150666052578913616040) (lf 738671708655091732) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342681) (lf 9003056057440805912656) (lf 3342681) (lf 3342681))) (node (node (lf 31338833174565) (lf 8264916056523206393896) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327403610133) (lf 1130538757541249062) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011597586640) (lf 1153035863883120662) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 963877532305375248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561320067156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580040) (lf 1116992774421282856) (lf 127554691580040) (lf 127554691580040)) (node (lf 65426780905495) (lf 16510050422) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 11006574628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9740205138888510980100) (lf 136352328081528) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135252212596886) (lf 131954281660528) (lf 135252212596886) (lf 135252212596886)) (node (lf 1826975) (lf 140753864188020) (lf 1826975) (lf 1826975)) (node (lf 208915598835804) (lf 1153049059096592422) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 936828446616682632) (lf 9150395787665754980368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 14430036103) (lf 1117024661869101168) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 127552744914956) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 127550328864824) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 1080962877219536948) (lf 303139) (lf 303139)) (node (lf 16040648847) (lf 1130512368053829652) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091621) (lf 8560181044298291658772) (lf 139104396091621) (lf 139104396091621)) (lf 3309929))) (node (node (node (lf 1089541) (lf 105564391890984) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 8855401018067335692328) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106603593) (lf 1130512371275055172) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513108) (lf 8560172045895129923620) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1138699) (lf 1135023665269669972) (lf 1138699) (lf 1138699)) (node (lf 2056363) (lf 7896107282434980642868) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 107761266884616) (lf 827427) (lf 827427)) (node (lf 141304224686305) (lf 127556503011396) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14295408773) (lf 7896161305839299887120) (lf 14295408773) (lf 14295408773)) (node (lf 57730333745221) (lf 9150666042126304673878) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 7231862345302922264590) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178821) (lf 1153030369411907652) (lf 3178821) (lf 3178821))) (node (node (lf 125906229469349) (lf 136352328040568) (lf 125906229469349) (lf 125906229469349)) (node (lf 1843409) (lf 1130533258909286422) (lf 1843409) (lf 1843409)) (node (lf 16175194343) (lf 9002749780780306956310) (lf 16175194343) (lf 16175194343)) (lf 3309943))) (node (node (node (lf 13221601413) (lf 1008900885470511148) (lf 13221601413) (lf 13221601413)) (node (lf 1071952929991475342) (lf 1008906383632629804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 778323) (lf 138001997561926) (lf 778323) (lf 778323)) (node (lf 1117028513516142806) (lf 9076843009546522525732) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1215980696489771014) (lf 810734804009386000) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1614019) (lf 131954281726064) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1153029265873731592) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 134154378182736) (lf 3350935) (lf 3350935))) (node (node (lf 14429642887) (lf 900812295054622760) (lf 14429642887) (lf 14429642887)) (node (lf 114912455598217) (lf 891797947497889800) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 140747018534926) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244369) (lf 1098987168514900038) (lf 3244369) (lf 3244369))) (node (node (lf 127005338443943) (lf 1135024764445753430) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839167571) (lf 11141341222) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 135249997512726) (lf 141303419363561) (lf 141303419363561)) (lf 117660831105059))) (node (node (node (lf 9597689991) (lf 1116991674574110772) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 9150548925446248644652) (lf 134702322573477) (lf 134702322573477)) (node (lf 761941) (lf 140751448268880) (lf 761941) (lf 761941)) (node (lf 66527500640313) (lf 936839987327336486) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745353871) (lf 9150341744470226436112) (lf 11745353871) (lf 11745353871)) (node (lf 14295801989) (lf 954873085050912840) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 1153055654153191432) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 17181802604) (lf 3195157) (lf 3195157))) (node (node (lf 19059081228) (lf 98967724736564) (lf 19059081228) (lf 19059081228)) (node (lf 15906611397) (lf 85221546852364) (lf 15906611397) (lf 15906611397)) (node (lf 16040960235) (lf 747678907909849108) (lf 16040960235) (lf 16040960235)) (node (lf 3539291) (lf 1153055658985029712) (lf 3539291) (lf 3539291))) (node (node (lf 57728185999399) (lf 900815594260594728) (lf 57728185999399) (lf 57728185999399)) (node (lf 102762974726246480931749908) (lf 13154607172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 140747555405846) (lf 16443662547) (lf 16443662547)) (lf 1134996725959720976)))) (node (node (node (node (lf 1335429) (lf 123158389833824) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 1080969474960392232) (lf 15772000427) (lf 15772000427)) (node (lf 118211661586583) (lf 138001863180344) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 134151425392676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9740205152083120300036) (lf 954873085252239432) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1405189058262892584) (lf 1080987067549089888) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1585320401457348696) (lf 78074452492296) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224719069) (lf 13288128568) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013707411) (lf 1116992772810670096) (lf 12013707411) (lf 12013707411)) (node (lf 48933166964805) (lf 8855392028460266979400) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 17181016076) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 1099005860212703288) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 109963377885256) (lf 1400995) (lf 1400995)) (node (lf 130855843971214) (lf 1130537656821645332) (lf 130855843971214) (lf 130855843971214)) (node (lf 139104396091565) (lf 1044916484390453268) (lf 139104396091565) (lf 139104396091565)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 954870334661230632) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 9150593959243499175976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882121) (lf 138001863344196) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298262528114529304756) (lf 1153029267752779812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11476787339) (lf 1117010368419266646) (lf 11476787339) (lf 11476787339)) (node (lf 12953559213) (lf 8265096207105371308084) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (node (lf 141303956250817) (lf 114362497499206) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1237015) (lf 9150548910053085855760) (lf 1237015) (lf 1237015)) (node (lf 48933703852041) (lf 9298276029010826690656) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751456828358694338600) (lf 9076536752677232869390) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 9076734940747651481668) (lf 3293509) (lf 3293509))) (node (node (lf 8412526040113757855906) (lf 1008916278297755720) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16174948553) (lf 747687708499165220) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 7674593214670058078230) (lf 16040911023) (lf 16040911023)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1135014320024813612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 1008911881190768684) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 1117028512710705334) (lf 1153055656032239652) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 96216999387275) (lf 954849992085504016) (lf 96216999387275) (lf 96216999387275)) (node (lf 46734143692805) (lf 1008916279908368456) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852597349) (lf 9002902895471056437256) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 15838576728) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488007) (lf 1134999475678314536) (lf 100615985488007) (lf 100615985488007)) (node (lf 936859236700815496) (lf 85221278679048) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803241) (lf 82473304375316) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391829) (lf 1153049061244076102) (lf 3391829) (lf 3391829))) (node (node (lf 127005875364007) (lf 1117024659587399792) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 1130511269750145062) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 140747555143702) (lf 132507057856721) (lf 132507057856721)) (lf 774708755769425936))) (node (node (node (lf 10134610055) (lf 109963377926216) (lf 10134610055) (lf 10134610055)) (node (lf 846776247694688404) (lf 9150666019036560490540) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980386013) (lf 138004547862616) (lf 16980386013) (lf 16980386013)) (node (lf 141303956300021) (lf 140748628885542) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 44531361898509) (lf 7822194185559232315408) (lf 44531361898509) (lf 44531361898509)) (node (lf 56630687899719) (lf 1135017070146060360) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 891820483057057848) (lf 3277079) (lf 3277079))) (node (node (lf 10671546511) (lf 116559910781012) (lf 10671546511) (lf 10671546511)) (node (lf 120960239304844) (lf 140747891376140) (lf 120960239304844) (lf 120960239304844)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 1108019656671527000) (lf 3440993) (lf 3440993))) (node (node (lf 57727112224777) (lf 819754099502645288) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330671253) (lf 13959913552) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 91270471270436) (lf 16309182643) (lf 16309182643)) (lf 107213659291688)))) (node (node (node (node (lf 1335431) (lf 138549405139068) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8855337967672552390696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116066455) (lf 127553751547960) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 891802890870915108) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731907717) (lf 1135017065582231619) (lf 9731907717) (lf 9731907717)) (node (lf 1548467) (lf 900825490670551092) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 1153003977105915912) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345131196) (lf 15838576696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7748434236364146507923) (lf 963875883037933584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729796874311) (lf 9298239987019668127816) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 9003056020057410568204) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 140753326932024) (lf 3424565) (lf 3424565))) (node (node (lf 24741763391493) (lf 131953610440816) (lf 24741763391493) (lf 24741763391493)) (node (lf 62128917192777) (lf 10403102742) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 6125057705276382412822) (lf 15906676909) (lf 15906676909)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 95669055676460) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 954858790057574444) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769417) (lf 1130534361507938372) (lf 66526963769417) (lf 66526963769417)) (node (lf 13798705064518622167126) (lf 9002902910864219226148) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 3020038157) (lf 1135030262339436640) (lf 3020038157) (lf 3020038157)) (node (lf 16980091053) (lf 9150548929844295155764) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 135249057988616) (lf 1925351) (lf 1925351)) (node (lf 1157563658807279808) (lf 130855172161606) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1252047976952643590) (lf 9298167898639304491024) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 99135754527527676485861384) (lf 747682759421771784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 108861181181966) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227975) (lf 1153049061109858372) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 963886879093735508) (lf 1368103) (lf 1368103)) (node (lf 16174948497) (lf 137999715598372) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 10066788374) (lf 62129856946257) (lf 62129856946257)) (lf 3473789))) (node (node (node (lf 2617319431) (lf 123158389964896) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 7822320301741961707564) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 140754334302278) (lf 1826971) (lf 1826971)) (node (lf 66528440393817) (lf 114360350015526) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10671497359) (lf 1116979578671136784) (lf 10671497359) (lf 10671497359)) (node (lf 97926681115941660810297348) (lf 1080980471016194132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1153035862943596552) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 2097240) (lf 3260681) (lf 3260681))) (node (node (lf 1237141) (lf 105564660285484) (lf 1237141) (lf 1237141)) (node (lf 1044949476249731208) (lf 1130533257969762312) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063144) (lf 90169885884436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178841) (lf 1044949469739286608) (lf 3178841) (lf 3178841))) (node (node (lf 8486285992611741450374) (lf 819749701456068648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 137999850078246) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 8707754997987748134934) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 900809545336029200))) (node (node (node (lf 13355901063) (lf 117660831891542) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 116560447782996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 17181139032) (lf 1826911) (lf 1826911)) (node (lf 140754200477940) (lf 1153030367398641702) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1225023080250851340) (lf 810743600102408208) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 98531217821732469624815622) (lf 1117009268706312276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 738667310608580620) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 1044943972181000248) (lf 3440925) (lf 3440925))) (node (node (lf 1581215) (lf 136351120081016) (lf 1581215) (lf 1581215)) (node (lf 14966988999) (lf 140747891392526) (lf 14966988999) (lf 14966988999)) (node (lf 13429734148749317144620) (lf 127553281785876) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3539297) (lf 1153055660864077932) (lf 3539297) (lf 3539297))) (node (node (lf 92919941079177) (lf 7896017203845363302440) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364884) (lf 15570526312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867093) (lf 747687704002871332) (lf 68727597867093) (lf 68727597867093)) (lf 98966986539060))))) (node (node (node (node (node (lf 155655) (lf 109961766568003) (lf 155655) (lf 155655)) (node (lf 127554691580068) (lf 900819992307105832) (lf 127554691580068) (lf 127554691580068)) (node (lf 48934106488855) (lf 16846274670) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676557187077582258228) (lf 107763145932836) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 40133315338247) (lf 123158188548192) (lf 40133315338247) (lf 40133315338247)) (node (lf 135801968320663) (lf 116561118871636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 1130537662727225452) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 8781695105466144456742) (lf 2056435) (lf 2056435))) (node (node (lf 9731940489) (lf 864790094165737488) (lf 9731940489) (lf 9731940489)) (node (lf 127008023060679) (lf 1135024766727454806) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 107761535320076) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 1098992666072973368) (lf 3195173) (lf 3195173))) (node (node (lf 1843345) (lf 954862087652933684) (lf 1843345) (lf 1843345)) (node (lf 16040730767) (lf 16845537300) (lf 16040730767) (lf 16040730767)) (node (lf 16980484331) (lf 81369766494228) (lf 16980484331) (lf 16980484331)) (lf 3211625))) (node (node (node (lf 1335443) (lf 95668787241000) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 8855392010868080934952) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553853078) (lf 17181139000) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 140748494667812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13490069641) (lf 1080980471888609364) (lf 13490069641) (lf 13490069641)) (node (lf 1466523) (lf 1116998272784728116) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 9002758780282980319240) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751857) (lf 108864805060676) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 14295408787) (lf 7822320286348798918672) (lf 14295408787) (lf 14295408787)) (node (lf 48933703852101) (lf 9298167936022699835476) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731139051561) (lf 6125057700878335901710) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309881) (lf 7674737355146901635140) (lf 3309881) (lf 3309881))) (node (node (lf 95119098552453) (lf 117660630368342) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513262256791027728) (lf 936833944711200790) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1648379043718709350) (lf 738672808166719510) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 3277173))) (node (node (node (lf 13221568645) (lf 954857689941966892) (lf 13221568645) (lf 13221568645)) (node (lf 130853629149350) (lf 105565331488812) (lf 130853629149350) (lf 130853629149350)) (node (lf 12691900407449987498056) (lf 936857584546742342) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775308983) (lf 1107975676206186532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11610988677) (lf 756691608480841744) (lf 11610988677) (lf 11610988677)) (node (lf 581699) (lf 116561118937172) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 127557308317776) (lf 3260675) (lf 3260675))) (node (node (lf 12282224791) (lf 810740302507049000) (lf 12282224791) (lf 12282224791)) (node (lf 114912455614601) (lf 137997836550152) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803301) (lf 130851414065166) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162443) (lf 9076734941847163109446) (lf 3162443) (lf 3162443))) (node (node (lf 1324114368157466630) (lf 1008923974879150166) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16174948497) (lf 1130538757407031332) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792527921232) (lf 127553416003606) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3408255))) (node (node (node (lf 2617434119) (lf 1008905283517022260) (lf 2617434119) (lf 2617434119)) (node (lf 1387172460663054372) (lf 8265096202707324796972) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 8389402717) (lf 1098992668690514000) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077785) (lf 135251071254566) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 96217938911367) (lf 7822176171160722800656) (lf 96217938911367) (lf 96217938911367)) (node (lf 125908377215173) (lf 1135030263614505056) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 140746615881736) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 17181769832) (lf 3408145) (lf 3408145))) (node (node (lf 1302683) (lf 1080958479173025836) (lf 1302683) (lf 1302683)) (node (lf 15906611409) (lf 140754333794312) (lf 15906611409) (lf 15906611409)) (node (lf 7449976939) (lf 8560027921910960783380) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 1153049061915164752) (lf 3359067) (lf 3359067))) (node (node (lf 22542605918217) (lf 9150359772062875484200) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 140748629696550) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1044917583902081046) (lf 1990771) (lf 1990771)) (lf 1008913528579162128)))) (node (node (node (node (lf 1106053) (lf 117658348077123) (lf 1106053) (lf 1106053)) (node (lf 127554691563656) (lf 1135007172930797608) (lf 127554691563656) (lf 127554691563656)) (node (lf 103367511432038939215151174) (lf 16846340214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641320661) (lf 127554355527716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 79791760605864921497911300) (lf 138551351337084) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135252212498582) (lf 136352328171640) (lf 135252212498582) (lf 135252212498582)) (node (lf 1843297) (lf 140754334679156) (lf 1843297) (lf 1843297)) (node (lf 208915598770268) (lf 1153051258119880742) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 1204243) (lf 9297969740255699828752) (lf 1204243) (lf 1204243)) (node (lf 8486466154191170060422) (lf 1135039060378615920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 130851279847436) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 134148203937848) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 1116991674238566452) (lf 319523) (lf 319523)) (node (lf 16040845455) (lf 137998642118676) (lf 16040845455) (lf 16040845455)) (node (lf 16175177957) (lf 9002902902068126203924) (lf 16175177957) (lf 16175177957)) (lf 3342697))) (node (node (node (lf 872488965) (lf 107215269986344) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 9150548923247225389096) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 936856485035114564) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513076) (lf 8781532974780047196196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1006739467) (lf 1135023667417153620) (lf 1006739467) (lf 1006739467)) (node (lf 2056347) (lf 8855337974269622157364) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 108860778528776) (lf 942183) (lf 942183)) (node (lf 141304224686273) (lf 129755526299716) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 14295670933) (lf 8855391997673941401616) (lf 14295670933) (lf 14295670933)) (node (lf 48933166948361) (lf 9298239994716249522262) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 7305649321597894688782) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195205) (lf 936856480538820676) (lf 3195205) (lf 3195205))) (node (node (lf 99517413499013) (lf 138551351296124) (lf 99517413499013) (lf 99517413499013)) (node (lf 1974481) (lf 1130537656955863062) (lf 1974481) (lf 1974481)) (node (lf 132507192058031) (lf 9076536757075279380502) (lf 132507192058031) (lf 132507192058031)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 1116987276527599660) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 900825490133680172) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154291384394) (lf 1044943975603830854) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1117028513516142774) (lf 1153049058962374692) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 148435143614474) (lf 100066162507792) (lf 148435143614474) (lf 148435143614474)) (node (lf 1630403) (lf 136352328237176) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 135253889826896) (lf 3416479) (lf 3416479))) (node (node (lf 14429905047) (lf 954855490583167016) (lf 14429905047) (lf 14429905047)) (node (lf 128106595131529) (lf 1130512367248523272) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 1153055654555844622) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260753) (lf 140750776631366) (lf 3260753) (lf 3260753))) (node (node (lf 100616656707719) (lf 1080987066475348064) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430150867) (lf 16845684774) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 17181098006) (lf 132507192074449) (lf 132507192074449)) (lf 89620802043920))) (node (node (node (lf 10134560903) (lf 1135006073083625524) (lf 10134560903) (lf 10134560903)) (node (lf 103915996881045) (lf 8855446056262632734764) (lf 103915996881045) (lf 103915996881045)) (node (lf 1024093) (lf 140754334384208) (lf 1024093) (lf 1024093)) (node (lf 13872496543863466164312) (lf 91265371144230) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6420178585566483398790) (lf 6641602564839673528336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15369543813) (lf 963880284305670216) (lf 15369543813) (lf 15369543813)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 135256305746036) (lf 3277077) (lf 3277077))) (node (node (lf 156136825323532) (lf 12215238814) (lf 156136825323532) (lf 156136825323532)) (node (lf 14832672909) (lf 85221547114508) (lf 14832672909) (lf 14832672909)) (node (lf 15906726059) (lf 8560036929110215540756) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 1099005860212703320) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 954858789789138984) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704470319301) (lf 16845930564) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 9003056025554968707094) (lf 16443662515) (lf 16443662515)) (lf 1134986279256612880)))) (node (node (node (node (lf 1597573) (lf 131954482856048) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 1116998271979421736) (lf 11745452171) (lf 11745452171)) (node (lf 135804116164759) (lf 138001997414456) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 135250937036836) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731907719) (lf 1117002669690388552) (lf 9731907719) (lf 9731907719)) (node (lf 1405189058262892584) (lf 105565331554356) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1585320401457348688) (lf 81372987424776) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719037) (lf 13959299128) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161191059) (lf 1135007171320184848) (lf 14161191059) (lf 14161191059)) (node (lf 57729259987013) (lf 8855401035659521736776) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 140746884055052) (lf 16577847527) (lf 16577847527)) (node (lf 3408169) (lf 1108013059601662008) (lf 3408169) (lf 3408169))) (node (node (lf 1466531) (lf 116560447651924) (lf 1466531) (lf 1466531)) (node (lf 130856783577230) (lf 1130538756333289492) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175177901) (lf 1098959680724205588) (lf 16175177901) (lf 16175177901)) (lf 3211631))) (node (node (node (lf 2483134469) (lf 1080956280485314600) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674252) (lf 9298167911833444024360) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287332425) (lf 1044942876092203076) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298276040562678857908) (lf 891802892078989348) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 765696608578928779) (lf 1080987068958376032) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 16980123837) (lf 8855392017465150701620) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 13288276038) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 152833659912198) (lf 9298122862643030704144) (lf 152833659912198) (lf 152833659912198)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 91268994875406) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342661) (lf 1153035866970128452) (lf 3342661) (lf 3342661))) (node (node (lf 8412490009117514285188) (lf 1080973872335814728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399313) (lf 1130494776941264932) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913796782) (lf 747680007421476886) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391869))) (node (node (node (lf 1105927) (lf 12886327363) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 1080969475228827692) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 1112522164304265398) (lf 11140530214) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956875) (lf 963857191340261392) (lf 9731956875) (lf 9731956875)) (node (lf 11953940565910847266882) (lf 1080973873946427464) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047258181) (lf 1153030365385375752) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 15972810840) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 95669055635500) (lf 118209782210711) (lf 118209782210711)) (node (lf 8560226109437932765320) (lf 137997836812296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 675621313871790100) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424597) (lf 1153051260267364422) (lf 3424597) (lf 3424597))) (node (node (lf 127005338427527) (lf 1135039058096914544) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430134419) (lf 1130512369261789222) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 7674737329858134196246) (lf 141303419347153) (lf 141303419347153)) (lf 810737552788455440))) (node (node (node (lf 11208351879) (lf 109964250497096) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319574692) (lf 9298239971626505338924) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810645) (lf 138004682096728) (lf 1810645) (lf 1810645)) (node (lf 136905775554793) (lf 1153029267886997542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361898505) (lf 7895981161854204739600) (lf 44531361898505) (lf 44531361898505)) (node (lf 12027736550504451858498) (lf 963886881375436884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845)) (node (lf 3326231) (lf 936856480001851448) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 117659422408790) (lf 14966579351) (lf 14966579351)) (node (lf 129756332327052) (lf 747682759824424974) (lf 129756332327052) (lf 129756332327052)) (node (lf 68727060930667) (lf 108861583835156) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 140753863868504) (lf 3473761) (lf 3473761))) (node (node (lf 57728185999369) (lf 864790095776350248) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470204565) (lf 16846028880) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 747687701855387684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107213927727148)))) (node (node (node (node (lf 1597575) (lf 138549069316163) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 9150485872852442087464) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951430) (lf 138004279394360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205973) (lf 90165859516452) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 92918464454789) (lf 1135017070347386952) (lf 92918464454789) (lf 92918464454789)) (node (lf 1548459) (lf 954868686199095348) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 90169080578056) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345000124) (lf 15972810808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220629) (lf 1008911879311720464) (lf 1220629) (lf 1220629)) (node (lf 44535120453641) (lf 8855401042256591503444) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 6051198666989325418510) (lf 16577781927) (lf 16577781927)) (node (lf 3178809) (lf 140753461166136) (lf 3178809) (lf 3178809))) (node (node (lf 88255274378863047984037892) (lf 136351656951928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750363153) (lf 16845553686) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980484269) (lf 90170020102166) (lf 16980484269) (lf 16980484269)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 107214062059564) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 864790096044785708) (lf 131403384971431) (lf 131403384971431)) (node (lf 103972048137830297584173128) (lf 1130537660042870852) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775538391) (lf 1153030367264423972) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9731940491) (lf 1135030264486920288) (lf 9731940491) (lf 9731940491)) (node (lf 17248559293) (lf 9150593965840568942644) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 17180983304) (lf 1990887) (lf 1990887)) (node (lf 1157561459784024256) (lf 134153707094086) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10671546515) (lf 9298239956233342550032) (lf 10671546515) (lf 10671546515)) (node (lf 114912455614661) (lf 1130494775062216712) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 114358739402766) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260743) (lf 1153051260133146692) (lf 3260743) (lf 3260743))) (node (node (lf 1324080283297005574) (lf 1008922875367522388) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15101206729) (lf 891802896575283236) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 107762206408726) (lf 62129856913489) (lf 62129856913489)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 100067639058484) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 7896107278036934131756) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 114359611883600) (lf 2056403) (lf 2056403)) (node (lf 66528440393785) (lf 11140792358) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745239183) (lf 1134993977180651536) (lf 11745239183) (lf 11745239183)) (node (lf 11953940565910645915652) (lf 1135023666544738388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 1044909887320686600) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 129757942218856) (lf 3293449) (lf 3293449))) (node (node (lf 10134659209) (lf 900814494077878316) (lf 10134659209) (lf 10134659209)) (node (lf 1486246156182241290) (lf 1130534357481406472) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 8855486620552901755048) (lf 738671706507608084) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211609) (lf 1098992666073038928) (lf 3211609) (lf 3211609))) (node (node (lf 8486322021408760414342) (lf 7379472340983537303592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158341) (lf 1044926383417786406) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919587536) (lf 9002902903167637831702) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 900827137522073616))) (node (node (node (lf 13356032135) (lf 131953610481776) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675319459988) (lf 117659959410774) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338135) (lf 17181925464) (lf 6510338135) (lf 6510338135)) (node (lf 136905708437736) (lf 9076734924254977064998) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1225023080250834952) (lf 105564794388496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12027736550504384708614) (lf 1135023667215827028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 9076536751577721241612) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 1098987168514752568) (lf 3473693) (lf 3473693))) (node (node (lf 1843359) (lf 138550143336572) (lf 1843359) (lf 1843359)) (node (lf 16040730823) (lf 1130485979774369812) (lf 16040730823) (lf 16040730823)) (node (lf 13429788191944845590572) (lf 134150351650836) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162467)) (node (node (lf 128104447402149) (lf 8855247895680004816936) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098995421161226388) (lf 16846225512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867061) (lf 9002758795676143108132) (lf 68727597867061) (lf 68727597867061)) (lf 12215107651))))))
set_option maxRecDepth 524288 in
private def p33607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c19685348387063c03381c30e1f0a5c38787b30e3d402e10880b501dd3fe6314869e9fcb052424581789faf11dc17083749f9b189430984ce9f8b18ec3524fbb88ca10dc2484d498d0a11e430d86a28d8b12541f281708d4311ec35046c3801a1b143614087883a021a69eced31d3619947724d3b9a763a643318eda9a7719b43308ea29a6f13ac0ff855e810b13640cf4009801203e402d80851b8534963498fc88e1b0a34211824f079e04ca042cd25001303e402f80091d6a002402e805f010a396a1f9c3ef07e6118a1c2c48f03150216004805f00b2021469e4087850e1c32042c05f00122fcc5f8808500ae03c40ba8d47070a0a0404382b0870b0e145f98bf100ae03c40ba8d4702b6046408d901a810f03c480c8d3b0315021669b865903260024042808700be015c0ae814f1aee3a5475b866d0cd63ae47618ebf0a2a176427381df0ab607fc1a58e091d4e097c7e64d47816a08f40774d3b894a3b0a69bc4030012021404380f100be05740a78d771d6e3f14753901f048608f41c280e520293486273855c8017002c000900a96f7095c158479588ee0de2392c6230cfd1bb616783450a260c3a364c24f0515002600480f900ba016469b83811cb9140e383872080132dec290819301f2021404380591a7e1bb47548795050e0a047678e9717ea2fdc167805702ba053c0a08d791d8a0c3c332838d07160d047658ec70a06002470584f700a6408c05a82b11a4234ec2dc85df0a6e08b43c581bb0d92097439282969a772fd45fb8ed1057e1af435c84a30cfe118c2f68fba9a430aec15e81ba8f2b2dec07c86ed1d52016469f852103260b3c04280870106015c7f381df048605746bc8e971d8a1e541a081ff061e382c201841d04be3b3c3328ad91f7e0f94768867b1d991e567628e971d962fd45fb82cf0f2a3b1a3b0c6c90ec21112376c0f916f614840c98085010e020c02b86ed1fce07741438ecf1d2e0b4c29082cf00ae05740a78d791d8a0c3c332835d1a423fe2376c0f900b22dec69f817517ea2fdc2908193010a021c0788083047a34ec14381c905023a5c76782b105a60b3c02b815d029e35e4762830f07c619941ae8d211c1613ac376825d036a0ad40c5848f1fad1bb600380010dda0a5a69dcb7b01f20214043815d1a913486271800b00020f8c12f82dd1fca0a5a5bdc521059e016402b838116f62de469090111a75348602c8087010a148416780571a420c3c0ae8d469a430c040ae8d20a04b1e643924d2580b6017c02c8d24a03b0b3480e5023859a0644029802aa0430f3c231501f8326015c0f0851f02ea03bc1c280110042056c20f83cf1d4e1304259901d87560bc2004c25f0011406e15884630942062c80cc2bf1d851bb609186ed0e41405675b8e9502ba35dc1668ebd17e62fc40c98057028600ac0298e0904be002475c84e90a2a0d8423183d5099e0d8c2b940098012000427d866d09b2405280bc47708c53efe00380011f7d1bb63da86ec8f2b19b427d820f00a60e2c072802b0236118c1b68ec909a616ec2b385350b4e1e143d987948f530acc0c546cb8d961ea280ac5350342404e3838786a0230cfc187837d082a0d84231500f8ede1cd27e2c3e31f893efe0918fbf088940263af87078f6a1c1a386c5eb0ca5045608a82b08d9b1b34386500782d602da7f0c0f10315352602e805f00b2015c0058007000234fc75a8e5d1af23a5c762838d032614841f18ecb03be352476381ff1c16138c12f8fe105b93526005800109ae13ec33690089a43021c02e805900ae0b3c1c08d371a723504690852107c60c3c201841d200e3522806c0f10766062a6a3c00b00020e041bf83451a7235046908d431a8e19b41f184d709f64022805c4d7201314d47de82dca00f19947e250058f16400e3cc8760a003098c55c4fff88e60eb41ba4ffd84da13d42f786349ff7069c0154ff787023fda7fcc1ff1c1534966e083811a493fde1bf82489feb147c0ef4ff3832607827f8c21104913fbe07682489fdb049c096802a9fd711dc1fd4fe99f9e125a7f3c1930a4207827f2c72f0f6a1c827f1c473077e0dd27f0c1231fbf1ccc377c7990ddd1e4e3d587929fbb17ac3164fdb9f8211027dfcfbf0dd93f6634286a09faf002c00084491f820b627eac7b50e5d3f4e29081de8eb71f143ad4fd18df61dca7e7cf7f0ee53f3600580090002138c16d81a11f971cd43b7870a9f9311ec1bd4fc7856a3e9a7e2c00b00020b647e1c4451f831cbc7dfc7b50ebd3ef639787b50f0d3eee1f783da9f7315b42d04fb78422091a7dac5110ab53ece108859d035208ca2b2c4b30c9d158e2b184b30ac93ec636a87be9f5f02e42ba8fa69f5b145c3274fab8f6e15ec367879d0b8d1e7e09882ed08011b4e369879e9f5306540cb82b09f4f084411b4fa58e1e1ecc3964fa38d0a0af42cf86a29f4311bc7cfc5ff0d191bee3dc86fa9f3b069415c82309f370b4423147dd8fbe1f740154f99879a10427cbc0c7035e08e27cac11f0bf20ff27c9c46f0af61a3a7c8c24f1f1f084415c82b09f1b11bc0b84f8b88de1a327c4c4f305e11dfe3d9870e8d831b043bf84b09f0f044c0154f85879e0ff27c1c1ab04153e062e2868f0f3a3dfe3dc87b68f871f143e14701857208ca36ac6d50e01126e05e817301fa126637d87b90dcd112e24d844b0931) (ReplayFast.packedGroup 6 0x113a3a3c769089d0d7e3a3835e8d8f1d241af400d8d8e0032841c69309da420a884c4c50b414276035909ca0df0b3c83750ad864642b282ec19120b934f63438d3c833f13740cf4f2180d63c827f2c1671fc91a8634286a0a02b07cc80a4d378a2a34da6a3c0771a8d04760b4811c8bef1a1c2fb421d832a08720eec19303b9076e0c981da837706440dd41b9832206e20dac191036906de0c881b683b3064c0ec45738d1215ca34fc6850d3d1a76342869c8d371a1434d430f859e0c3a12dc19704b50f6e16883da836706440d9417982ce05e2351c6850d453fd603d8ff4883b147420e4fe780fe3f9a7d1c47b1f45441e6fd8e290a024102842c2a505150bde27f82c7210a0bda87ac13f0055410619690f484771afc30d86bc838b14040c79041038908d611a829f0475441627983f3084d440e2d885dea0cf16ec297471180ce063c85d871120cd41ee196907aa2030b1426b832d217943fe2448396a1fb00f483d47158e521c52875c1ed21d543ee28b864ca1f315b41c850f78ada133a87ac03d20223ef483d509783da425a04ac1ed0cc60254820d0410a693fd60c982871fe91bde37b813aa1e712341c847558f721d5283dc2c509ae41ea86ec2c721b943c680c846302360f6a877c48d03153d9608b846287eb0fd47b242dd858a0b72876c18f038943ae0c78501038943a615d82b0a1cf03cc04741e180f6064c14381e0a14713b485150e589fe0bea871c4d50cce417a870c0310121437e072802aa1bb101c17e503989fe421a371d0390dc5436e8218090a16b106485a47998716118a20ec2cf00fa107418742f180ce1e620efc47707f902de16684e9008e0bc423b8193040207740ef80ab0abe02dc86d90dd0cfa0ff42e983d306f202fc01550dd8cf6183c26785ab0b06178286dc19308ee190426781070b060de286cc1eb0e1f1c3c04a50d78f661b8a3cdc5a70e2a1ca43cd50d58a9e133a869c11102470f8c01e8122a1a3121c25350c38bd61932858d0c32161431620390c4a19f17a431e50cd84c60f9c09150c5858e07ac28690c521393f4e0c98fd29227029448944018c8e0a3a1ffc3ff08a610023dac06b0f69432e08883e30276111437bc6f70e521d92864c647084902de16684e905e2049c05b50c7859a0bc2862d09105f9430e06686e50e7943061528244a17f1454100834f214d42f601e83e302220b7409d872d0de31ecc37847ad809204ca256c4ad0952071231ec7410f5a18f23dad09b212202560c780948e5f1cbc1f187b50ebe112285dc11102750b6e16282db0db142e626084c3005542468488740a16f0dbc23150b58826118a859c48908c542c628282faa15f1ed43979080a15b017c84d428385060ac2855c3410abd1e063da878109611eb63b787ac8e6b064c0ef46cb8d961cd2854c5130682429e27485608a17063c02e80958a160712049c09300020252852c2c5006a0b72851c5eb0d2618b2850c2190561410e821872ea13f00d4840509d831e14340e2509b858e142420282fca13301440b2478f8f1e1c5284bc66904c61c3c83550958a0219b483590412115424e7ea873aa1231dbc38947398e721cb216dc7b50e5e0b6a847c5171f5a423626285b6a117134c29a5085a10a14d2844c535210f0bec842d0290f09420e2d084c50c59420616284df07c20b72819c6e10e521d0c17d42f9858e0be2213c2cf068640ca212c42508b2109a83fc3cf084502de06f802b042e02fc05b507d8bd613cc267507b87c60b727c4c2cd1f1141e601a80908f1f1ca43c78530a0ef0b1c17e8139827241d637a873ea0e7142420682fca0e3417c02f878d01221b7e3b786dea0df1474039830ea02b063480a506d8c5a094c318506b831e419a834c18f03da071482085368dcb1eac37250678a02019c0e24799831e04440e2813b0e231c4437ac7990de909fe0d5813104f709fc14e827aa0cb1224180841e9fa701fc7e95063869613a42ad4d0f8322012c0d946379a1a34242df8d0e8c6318dc25b86308e371e8438d50618bfe180457f505f89fe14d282ec4f703753d961f884629e0f02c406441c384c2070a781c4cd005534767818f071a3a3d727afc4b3096a16da783cf031e0934763358f649a3713bc7dc4d199a3a346c3348d189a3b19b43358d1c8e731ecc39c82fa833f063401b8221033d3c0e7838f5f0cd23c0a783c66d0cce3c1a82dc5eb1f593b2e05880ee8cab1a1435d46518ca212fc32a4ec99d923b2c2dd8ec6a0b3064c0f0c51f03c1415e327864d050e108269ec3d10bed1e963da87a49a7734ec69e5055832a084c015503f80be40fa829c01d099d3c8628682fb858e0bea788cf210cd2199c7884f219e4219b47ba47098e121e9e3cc87a6a0a3093c158504f8cbe1974786504d8326146c267504b8efe1b5a824c4870725411e036900aa08b411448785fd121141162ff86011265410e3da86d8a0831dfc3c247518ede1d423a5d0290e9540fe16382fb207b023c81dc73920731ecc36b50378422091281acc2304be2e523abc7b10ead40ce02382f0a063133c34385f108c540be287855c8f6f06347e581a28d9f1edc36787af8ee61252368c6d10f5d40b616282daa0570b1c17b50298f661ce2813c45706e9407e0c6819ea0331a1c80c501b858a135c19482daa03317b4231501584be136401d81a0a023)) (q (ReplayFast.packedGroup 6 0x196486290c31c4537de3368e049b5f3ef42974095812a34a26d2c62307f134b633c8e18812b37d405b8311012a143479087430e2a369204ac0b71c1605840b18095038b0d24704409586220b1404a90e31be902566fa82c50622018c0e280951b5e383a0e2c063062238347048343038a34b47074da580c6071a04ad11d1c3e390404a8da49b5f431432c866d0cce3874711851d2185369671b83431c55368e7ea803d07c60b626d0c4e70a2219dc2ae4d61a0061cfa698d09b080a34c26afc4d30b8214ba698c73f2006111a67dc06721d51be63b386f88e5f1cbc3b441c5838a38b46d48cfb2196359a0e2cd3109ae0712698cda31c66358420487109a5b140469887850efe058c8758d2c9a6b34bc7094d338b7e384c70b8e151a5e3862698c5350a6e135426b85bf1c6238bc71a8d2f8bd619d487d4d2d9c42140470f8e1b1abe1da43968d2b8efe43b2693c47306e5025626b80951c8e14040e290ed0cb219a43bf8e450f0a17ac88590fb0b7e390a691c4d70cda071268fc129023933fe26a86690a6933ee72084091c9933e670684091c2d1ee624681788f43093c13b40b799f21ee405b804102c21e8467d8d231a6234bc203806902c6041c68f8cf51a4e143485d907505f933ee67c87b902c2058c89347a199f21ee405b804102c2382c3d0807119f6348c6998d311a5e13fc203806905fa1cfc81490030f0a33fc08380ab125234ac0f183a30cda14da67fc4470cda34aa67dc7a100e233e43dc80b70082058470581070156078c7048d9f1c1a0194203892905f21cfc8148e0f1c0a400c3c2866d0a6e0e8c22347a199f21ee405b816102c61e846918d1f1a5634cc6938d31224234ba3d0c7a11b4238746af8e1f1bee14343e2c40702221f123d0ccfb00c21e846fd8d5b1bfa33f62038cfd05f11e8603087a1223a07b471c8d671e42101c67ec73f0dea42ea3d0d0e31c7238dc6b1866d0f4238ec8834cfb9b4e36946a88da91b3a19b40f685011e4241048148da30f0a0dc48458daa99f301cc8349057016e010408382070155244e2e6855a8f731ee44894cf5840201c40554cf38a2219dc8614913a22e382a3dcc0b7020e0104705807320ae41c405547398326146c39a802b04aa0472162d07d1c0902de05b81611c161ee41628d2d1a4634c469a8d2f080e058c68f83e3162611dc1ba42c5858a43c405b907306e90b167058161016e1ee4162891300c233cc71b8e2b1c8233f401c901b09fe1ce2679c7b9122601840b191231c11244e6798da91b4a368c27f806500721ce480d42c59c1602dc3dc816100e641bc8348163051e36bc03082c51c5639047238dfd1c52387a162c06112260b1407a8cfb19f233fc7148cf4922744a472642c59226386c6af82c51c49244e4898df91ab63804162c2c509ae102485e491383da244c5034daf9b5236846d18daf1b3a135c03180949c53135c04a47b99c5201cc82b910d1c560ca472040b782c21ee405b8047059a34c48958d3309d243c488990c6a257348c69a8d2f00d2101c27f82fd0e7e1bd40b190bb1a3d34d6691807320de41a469a8409051e2b4a3dcc0470f7213a486390f1059a444e0b19112a2531024569511388ee0e5428783792226172429cc2010abd14de29c84a90a6d1ee60b187b9016e0584893ce09224b01946cf8e0d2247101c17c873f0dea42ec6ae512183da101c388511f89de0de288ece1f1c8207b46fe511b87ee3e223dcc07321fa011c18784b3072e121c2468459218e11dc834906f016e0584705816307fa081c05580f1030a1ee469d89b8a18b431471286611c411ee610383dd0cb21a0411d85b907521d3c8018d9f00c21ee42228409223625323dcce1f1c821ee46fe511ba0fa389288cc6630f7144562198e46a1e301cc82b40b7816e01cc04c804721e213a48638477072a143c2af85c906f142fe0b183fc816f011c87882cd222a064c28a90bf016e05ac0b4802aa22f382418d8e0ca22b43c482b804709d2431c1668163222711dc1ca90a30a1e0ff41bc85c90ada156c2db860f099e065412250f1a1e2382a5dfcbbf1782118a888c4e50b92157a887c0f519ed443619983271c5938ee1b88e3aa217135c29950fd8a320c3a878ce0d0666383a871cf212122427286cc6830bd61a02862c6650cda3932851c459072541c6103906920e142567bf8f92a0e341c471b831d1c8141f670781ed1be941de28d81dc9c5338a471b83131c5538a6193831b1c5141ce2288392a0e30ccc18d8e38a0d3148418750578a260c3a827c66d20811b1623486c49ff33e6c8784fc58a3e415a3e2c06920ed1ee628090688f670c9483840958a0202523d8c05d21b11eae03590c48f4307b484a479f8642438a256c06709591e0e166907c8ef70b1c83947798cb6413a042c18d01091dbe3428ff88edb120c7e2476b88ee1e7a0d1c18d034506860c681a085af0b1416b42d9858a0b6216fc2c505bd071e0c781c6837f063c0df42fd858e0bf20e0c18f03810bfe16382fe8ed30cb487e472b8cea428a381c72b0e051bae39586ea8e931dec3a447298ef61de2370c7290dc11b1e3b786c68ec71dbc3b147418ede1d023a2c7a10e891c663d087188dd31e84374471d8f621c723a3c7b90e8d1d9e3e287668e9b1eac3a6435f8f660d7a258c7830961113e3b6844e8ecf1d9c22747498ed6) (ReplayFast.packedGroup 6 0x3c407980ef16f148560238b41005a2fe417292150a2a144c2888bcd17e23034202903aa42b011c5a0805317720d8c5fc802d17ea03e419a80930db21c1c60885d3226a30248998be8a41b13942af91418ba6304241fc83f18022da490a8bed008e2d040298bb9005a0aac5fc920d06460cd419c8bf117ea2ff41c085131fee2de402c80f32282078c0f381dd179948360238b4100a62ee40169217241a067a90bc1f117d1485622b82d306f5484e1978bf8a4230c440495141833e4504385520d8e161b7c004514ba296311c19a8c4aa2970c7c1918c5e907f483441f512f82d6059c8a5483fa25e0a84155823702d2115c0b58c0116d22ee4110837b059a00ac0c98247107d452e1d880eea25f0a84155823702d2115c0b58c0116d248345dc822106f20dec166802b03262f3489781e32296067c5f8920f8e0a34ae286806b1a5544be0c98bcd098612ec41181e917fa173c897520d82d2115c0b5902306f5482e0b4816b036e064425c802aa297115c8a5520986860d04104483f82d205ac41f883d0055481e0e7820c8edf11e415d876e8ec310143b0909aa40b148403f9142a40707241065201825e05928ffc437087224aa8fec5830b1e133a8fdc2d1059e10828fcc48b0c8e055c21151f78d12118a8fac19503260912098c1310c460ffa8f9c3c105ca0d728f8c2e106e547be24084690e8d47b61e783faa3d7085c12451e9859a0dca2c0c58d0b02133a8f3c6150c4e133a8f2c4bf096618ca8f1c59306f547860e48289041a0a942e68246a3bf11a48e951dd88d2474c7e88494a3b711a48e9877d9fa2125a375c6eb0ef9476629e830706a5475e2448398a3ab0ebc1cb51d3817a05ca8e8ce931d320cbc65551cf86560ca467451cd9e6e333419b8f3ca33b02948ce40d9839603628e5c5230cfd472627a81baa38f073c10251c589120c341cc51c3891247060a18422a37f037c8dec5b1049146ee2c98372a373072414751b78c623bc28dac1c9210a091a208c63b082146ce28f81daa363119c7cf51af87ae04728d6c19b052214ac71051ab856e3f628d4c07703b1469e7e98394a34b1074834828aa2e7047c8b9508d897e42328d1c5f107b506d627881b4a34306d427a84f10d45467e0e5802aa33b15541074411879a10bc208519b8c3a1a7a8ccc0d7200d465e0e98288a32b16442c284cea3271f048b251918c061a328c7c5150ab546361278278a31713bc8635189825e0ff28c3c51b03b546161e9811ca307079c73040d981b209128c0c7030eb145fe27881b88b8f14ac2e3517d88de15d4347517b834a45dc8bcc693046545de0d28276a2eb0f3c21051738bf209e28b8c077005545be186814d084945b63df8729092145ae2cb80c5046d45a61528232a2cf0f3c1fc51658bfa3e2a8b1c3cd081d458627a81b4a2bf0724122515d89d606d281dc05d06461434048903b05f93f0e1f1803d1f860b728adc4eb22b301140db50f1869243c2855c4e92155455e89982610a05453e273914ea2ab00fc8998fcb2101454e03a8f86a2a3045c01550e98c6618b412790e88e7b01dc39e4009801202428a7c50f0b9a19ec2ae50db8b9e157a83dd0db2101410e01890e1208641ea39cc0770e714536280866d2021452e1bf8378a293012c0db513989ee44e28a3c1ff037145162f7825aa28713dc0299088a2831b7c045513f809e13d413981b8a27b00bc81f513b8ae2087225ac4c5096a18ca873c02f00b2439a004c009012544e602990c6a237014488d50bd83fe42f289bc1031e0d44ce1309132a26b139c33d855aa097141c01780f3209544ce27081a0a263138c816512d8a0a44b2897c34b0abd44b601780f9207d44ae0978278a253144c2af504b811e412c876512780f642f2892c52103b9448e282805f005e03e4890c2fb20760232849c2fb212640b288ec03d04be068288bc06721d9444e27a81b8a21b093c146510788a2108a880c2b91f4d43ee0978f84a1d7050c08e50dd89d606da869c3cf2165432e01f84e32196097c39b86cd0341432e1f182dca18b097c80a85038a060a6a489c50f122542f628a84eb21131cd40ee81b91f2206da83ec4f7037141d6023834d015541c627b81b69c9b033420387618ec21cfa0d9c0450365391e244841e9c8b01cc1a480aa9c87011c1a780aa9c7714040f790ec927701740f790e0926b24d449d842b1261357e2cb85de9a670dd467ec45107211cf6121851b1fe51ce612190768dcb0f642f9811c838b358481540cd80d2437205bc60d099d01966948065016e0c440b18161224a071204ac4950e8e1dca032cd3300ca382c17980b706220d4c04a910f1c1e38346fb84ff05f640a43c28d5f06e2384204ac0951c8234cc05b80650622058c0b08d6719fa36a204acd3305e602dc1a98e3b1a66025403280b7062213fc17d873d0dca011c16682f300e202a40b18161019a02b485187389c770bcc1ca4e338b7e384a718c24f04e938be28f81dc9c5b095c69e4d339c12383404a8521016e0d0c6998e0e9c0308642674d339c02058c05b83111c1605846994e2b88b20e5a699ce071c0a367c6ae84d700c21da488087331faa102467c86ef0f0e386486982631c2a34cc697852f09f6384a068c2b304ed033e0688005019d380633686671c0138a622e83929c4b13fc26b90889c3715c4059821c9c03))) (q (q (ReplayFast.packedGroup 6 0x141443d81e3168a2f445a08b69005e002402b8c4f2241076e0ed887b03c62d145e88b41001201ec5ef41db83b621ec5a0851517bd076e0f184e5168a2f44004800f0372007c43d8b4103220aac1538461051a16145ef807703b609242b684cf0c2217da5efcbcd03d62fa22c2c2a708c22d140f18bd10012003c86e84e5003e21ec0c8855d0b0a133c2fb913f02c92f460259224968b21ec5a0921717712cf65e88b59167a07b45a24bd197be30740f78bd097bf07dc0f58bdea44b13c411781b690f705840b1923f248211742309225069e0d24210887b17e22e74230845707f62fe40b5816900e2064c015840711422e141f18bec90f711742308421054e0a245ce8bf917e2101c04d816902d621ec43e802aa44b078c920924319ea02ac0398b9d08ba11849125243820e025c004523fa47e49060078041001148fe5fe81e3247e2f340f68be8a47f05a40b5819300e2487c0158009059e041c1b58353015548f62cb80c8a45b1174036922ca47719943b05239821248de02080aaa46b05a40b5819300fe00aa919c45702d603240268372a46307dc049408d862202320dfc77f037d482e027920aa45f11bc347512580fe4492916c073072548ae18f912ca45313942af47ab86461eaa913c4072075313e004845d08c22da46278b7901e62d04037807100e62e74912cbf117f2108420382a702ce0a244cc4c4f80da01e403b807516822fc45e68b9d17f20c8c3d58be8986f30dc6278317065a312a61bcc2b186e0c846194c4f989e0c546385223859e0e42910c14f0c8e0a3290fc16902d60b34023802aa43b16c41235219855605ac0b380ef071a091a90ac4a70582062a906c41d02c945060a78164a1ef11741cc503da07a0c8c18c8c32a07b30ac1978c4a9b47017c81e90ac8fcb1f9421587e2947b0e1c122483587c220d241fc45d072120c602f82fc813f15b48264009907e2da404f8bfd17f22fa43368831168200bc0fb833900121b6436f8fd50e0e1e3451e82cd059e2fb45f884ff202128f63368a3d17da135c840914d20223c0c6048bcd09f213ec60684ed0bd6064c87b8c04947b05a40b59023147a2ee401584d9032614d42808bcc9063027c5fe8bf917d219b45b4883f228248340c8819317722f34103803709b207cc28088310a6a1e1c3c28fd51b4640b45f8834317d9483604f8bfd17f22fa441f9141241a19b40b4816b00560b341678bed17e2135c0b18161170a2e742038fc2a41b011c022804317da2ee45c281f32195482616682cf06b145061968333223b2fb41b18bf4a1630bb41fd4f0389fa198429a4d2b89ae13645f68053177128f60298051177240545c247dd82d205ac2658f02813f05a422b816b013e28f401582cd06ea2da40b58169013e28f401582cd17da00e41678bf10a7220fc27282ab054217545fc83151a5608c45dc84e3205a1cdc37087dd168240345f447dd82d205ac1a88845017a042c3ee500d80be07c40484d2b859e2fc41668bed17f20c5401c90b106a22d0402f8d2b0cb2403433d8679181230341f087609a57017c2ae81e303fe2fa45e690b91a561b5a806c2cf17e20d445a0805f059a2fb45fc831500720a840b38b130582403404650b983d60242858c3150abe156c69b81e304062f345a0806b1626024251ecbf916d206445dc80370326027c29c883f147a078c858831121722fd48139209069e2fc45a0805f1b4603e436b808ea1730c440c88bb906960d145f68bf109c6368c396902ca163064c0c88bb905420aac11884c909ca05a422b82a7216217542d0855b06c642e434f86770c3618745f4828b02662e1412f885ea1732fb40c88bb90542115c1538461226a30241fc8be904ee0f841308864a163064c0c88bb905420aac11884c909ca115c15391410b42156c81390c70c36302434f867917d20a2c13b826110bd28f604f8539107e139422e8a3d168242c45f883490156157c2ea85c9020a0e5a858c09f0a7220fc27290b106220c6c2af85d517e942c651e8b4103222ee40c98bcd216207945f450b188ae20c41a7835106e9368e0c98bcd03222ee43bf8be903ca427251ecb6903222ee401b8193179a0a841558231013e14e441f81e700ba208c90680bd06221f4c04783c30dae409c81483411e422fc229cc16902d642e204fc83f16d2485404f81e30a7248745a08bed17f20cbc51e4b13865e1b6436b8fd52052427c8568c090cee303251ec5d509ca28f41d5855e947b0aac28785150a2630145e6824717e2017490c912f16f202bc8584539907e485404f81e317f22fb40218b8508ae11841f183fb204e139422e84610baa0d442af85130a222fc4606841f062a1014589409fa42a2fb40168bf9013e2d04022804317722e1427183e305be1cdc366911d17d1027e04f850f107e139400a80170ada133c5fc921517da00b45b4832f204e0dfc5f8800905b7017c19786d90dae3f54814909f213630242f58c0c813f48545f68bf9013e2d04197802d16d214e40278bb909c60b6c0044539a42a2fb45fc809f16820cbc0168b69170a00246d186d8813f2fe490a8bed107e13945b482ab0542115c2308045008608c45c283fb07c648742ea8351013e145429c409f8556091c4f78a3d013e02f4480521da04e485641f8b6900a6011c5dc8b41242e485290dc7130e820bfa90cc16b02ce) (ReplayFast.packedGroup 6 0x448a71dc05d1c751b1e16486c686bf0b241af50e7890e484a6d7c4871b5d419e15d9066a03f11cc80f4bed80e62fb2855c51721cd11ae2359190a13f144c8554f11865e427a787c4eb228d1dee034877a8cb73c4432d86630cc23c3a8b4c48d22d148661679234a0e3014c838515b8406456a834c07f20d14176029905ca2e711bc37d8f7f02e245cc7c55217857604bc3148278a42b07241445213875a0e5a8c4c4731a4545c623691d2a2d303b40bc51438902125289ec62307f9447e88f8374a2630944825512d839a16bc7db4b7188fe11a424a4b6f96e22dbc231511d82ae1ee26d7c4731b5d407623d8fa30b3e3f241bc823509e6014c80e862903713e662158f98a1ef114422c90938c464622835c1470511419e30e869ca0a70a9414e81a50465412e1238249016245c2821c2b922d209da819c46f02e540862cb8236a03f0eb41bc4daf875a129a6d1c1731a571c0c3e0868e9a470ee42534c6b80ee4162619cc33072d319e02883f52315312e2cf86a0988f0ebc1bc4c339d9601e41c84c2b88c60d841cb4c1986da118a602c4ed013d300601a84d709fe02443d986d90dae3f5481482dd085e20c25fac4d7213e199c6d74bed868e48e25efc4d320cd2f6628f8734974f43c424484e9084e11dc8104b8589d20d0403f90c720ae2de623b90d296ef14541008cf5078e157a5b6c1ed1a4524a6038851f228502160b4816b010921fe13281a090eb14841c8483f8f0e3f5489045398c361a7a0e1c03f16ed015e02b81c316810b6e16d8c4b188e0c9c61542db85b630cc18d8c2e85b70c541898c5e8387490c9208c0103860c4416d887f00110b6e04d81c39802117423081c30012313c039806f08420b6c5fe8bf1173a2fe429c8407125114e661b836317ea0c741998c4a85b7070c004807318020b6c0398b78838749046008371038614e4039806d107e30dc28790f6907f21d460041c3980249041b88ba7038620fc0558b6d059e48d41034b6d98022e9c61b8b84907f30041b5922c83874904600816b0192162c5b6836b17b2070c16d883e83873004920836b16da05ac064858b17b233d40b481c3005630045b68bdf17da30141d08bf4980b059c3e84bed82ce205a5efcc0110ff0dc443acba71709070e150845d08ae059c90a8c0102d603242ce8b6d0ab619645d3887b02d21174153846102ce19ec33c841f0516056c0e188750fb20e8443f4bd9a48233d4155845d00e6486412285b7072d2f360b08422974f05ac11780c8970b2ee45f6803f1799070e5ec8e0b18d630645d38c4718ce14240e144e3807e138c80f4b7988ba01b41cc4b6d82d648f25b4c07924312c4e00f905285b71394155856d0b92143c2af85b7011e0e1c0e58244811f117416d85b680af015c6008b79011e2da46028b6d162600225b6cc0117be2db45bc8bf1170a023c22e837117da2f340818392979b21ec600816b0192087c1178bb909c62f325b4cc0117be023c5fa8b6d16f22fc45c2805f10f605ac282912d207e0bec5b480f10e760dc40648fd517da08bc8988bb897bf00bc5ef8b68979b40b47e5901e9627143c608845d21ce0b6e0758392811f30045bc8bf1170a015c272887b0baa0d8c5f6836b17f200d45f8805f08ba11840048c4f011e368c36b8b1305b630343bf8511213a15745e681cf00f610843294b8586320c7c88e4b7998022de45fc8335065e44725bccb8500f22de41678b6d246a2f3402e808310f6059c6958c4f16d2412c602837f021a0c144694d2b970a0b3c5b69235055601e41228bcd00ba015c2898c0110f62f7c04886d70efe3fa4602856d176b17242db4b85859e2db491a8bcd00ba21ec600816902d600240158bdf06e206445f68bb92426024436c8b779faa44c25b6c00f001201345f69213001e00240248b8500962ee40268bed10f62fa48658bf88d9b031c2d0405798022db402b837120d5015e02b8bfc810b0644025802a80af015c5b68bf506d6300202bcb6d0d9a485c02b804d009221ec5f68b85010a2de402c904317f1021643d8c01071a301427d85bf221640cc3c34057a42e1b341678b6d10f6300491a808516ee44f40b4816b00ae0174015819117692dde5b69217010a1b341679235010621ec0cc82092126023c02c8b76810b30040b580f1019202147e58d2a96ef2ddc0475093a12630025bbc16902d6015c02e802b16ee040c3e9521796da2f7c60046cd8d9a2db28a5d08719fd1b3643d8c0117e2017c3668bdf227b023c849c6d920673f54695c36b06e22fd480d8bec810b21ec600821f045e02145dc46cd80be30045ef80f110f630040b58d2b06d603241b88bf5043e08bc5f6901b17721cdc36680849a5701345f68d2b09fe424a5efc03506e22fb25b6cbdf17e2002402b8c4f10f62ff419284ff227a13fc192903324622db2890c4d72059439e2b685cb0b6d41ae5fe833117d93fa628390ec97bf002403c807f00ae21ec6008bdf06fe0d8c6028bed179a2de45fe8b690662412a5efc00900f201fc03e887b179a2de45fe8b69173a2fd419b90e70dae1dfc8354b459fd21a3a43dcc01168a21ec5a04b4583b616165fe81f717d1076e43d81e308ba2d145e880091682076c2888bdf00fe01dc2c285c9245230761d583928b0b301443d81e3168a2f445a0800917be01fc5f88585062234dc2ea914a8b0b)) (q (ReplayFast.packedGroup 6 0x2f629a0c11f1f194b0e1818394a57b0f5431f861124f946568ca9296985319ec35b408f811e26a404792c3110e222c9ba81672682093c0e981d50392496491892bd142619540d88b4118514d060478acaa587023c9a289a8811f4d04961808ea50709ec2728163041d023e9419375097a07540e9817d0326023c8e38815257b49643438689099d023e04782b9190b1adc16044bd82fa266a047d37502fa4a0c0c9808f03a6075425e8689098e496225ec24f257a0ae425e828d02ba09e43088815099d12f640a8c84811f4dd415c82c10d6a05f494182111fa612f4124851b011e1cd2366c46108ba1082047c21126fa007c2d98b130d0e184493a8461189e023c93e8365075619e461b89b4897b4a0c9ba82b905821ad40be821124ce12f493385150982064c86f8251024a4abc22f811d02c24da44a844bd897a12cc15c86cca5070ae49ba82c1268a3edc941937aa6fb0ae40d8859d04654dee2d886b6a5070ae4160899b049e0a2c9419379849e0a229a2d37504224d129bbd00b0561368e2378da28d231f043485375a6c22a2a9b9c16104094dc694887b8992b325467780f91a7d4dbe2288398a6db2d042ae536b8bb22df62e6839496830ae45be45858b0a2d029b4cb4326cf2fac0fb8bfea6cb325464980f519614d8e3168276a587069415c92c3255a451a961c46f054a414c7ce857525854d860be8978a6bf2fac5e781eb16854a0e12782b90cea4a0a9aed00b1d9608da9adc301183942ae8558424a6b30c049a45323a64632a29a4c48907212df60d884e704ed2dd65ba8b7c990b093c9a44b7596ca03cc5ba4c29985232140f98bcaa6af147c03b81dca6ab144432751939f1a1c0c8c9535380da02ac00880eea6a32de40ad534f87b6118a24cd033093203ea9a6c4b70ab94d2e13582b09ceb39d465481f11c054d2695e9224a68f0104118534581da091292ccf91255e05ac92c8c4ea68701d48055341a66a274a366c1af04661b34118533f819646f299ec1d5048d4cee0388e2ea6730924122851b266f01c439a533582fa2c2a999cd0b196603cc6a053319dae3b4c2dd8ed4a65f1bec0b7532d862214d2995c3e11df12b565718ad50a522b927f7c2111fdd471e2c891c6a65306640fc5327a14610828d9d1b31fce0764992c07b08494c8e65181e919d148c612792bd1f221a1c918532188ee3e1298fc7090c113fbe2d88feea63b25948b889bea63716543539066a6331bec0b8531782ba45a298ac59f04654c4e1da835ca463093c7c8868924614c462449068a48b15d4922530f8c464a62986c623261704bc13d5309875e1782983c55306b54c1630e8fa2a60711ec34f53018c4206b413d52ff8b2e08d297ec6110cfd4bee1bd925122714be61818354a5ef1a8c8f392f5843215ca979c30107214bc61808354a5df1a547cd91e6a5db06ac13a52eb835609ea974c5990d454b9e08f812f02e205b423680bd14cd4b962cf9052a5c702e40b94adb949a45c456d52e1a1520dda96fc12b04e94b762c986a0a5b70d041ca52d982b6059296bc965246a273a96ad2c503154b4e91a8ae2a5a3058490152cf86020e52898c2a522614b2624685b125914b3689c92cb88a60dea2eec5550bb94b2607691d4a58f065c93b52c5829245a2961c0b91b454b067bf86fb08de40cc34780b90aea440295fc689042a0ac295ec2b90362188413b52bb891247528e5c639239543d60a290f4a56f123495b52b980da02aa95bd291072d4ad60b1827aa567491c4b2529181d24a42958ca55246a2c2286fc0eb21bd4abe0b482511f1d4ab613a92ab8bf2047c954c46f254a05c2073c38d070e0d4a070c0e701c14a9e0d7812b04f54a967d88f8aa5471c6c37f52a18782357a8f6c2e123d94a7e03d81dca53b062c94dc14722d14a6613d907107fd4a5e2b984cea52b05240c5529385720a941358230a523038c015528fa51e0a948b9528fa4aa08da946c24f22e52cc6598923514e14a2e152829f05563802944c2a5053e09da070c0e100554a1e0d680a9041d4a1625d84b9054a0a7c10b827904ee013c092802aa507057413c528186b60d8c1ac527fa4de0a9414f927aa4fb094c2fb527b84ee09e493cc04f036d49de128802aa4eb0ae47c78fa904a6133a939c5751a5711bc6959246a4e302e437d9032a4df091c9338248a4db115c9198378a4d701341ae4e019f523804158526980963c1a933c0770e69499612982b0a45b48b413e526385623ea410a84cea4c317c4267421d816a08728f8c47723e1497e1e883f8a4bb0eac1bb525b8bf248fa92cc0c70055495e7c5811f0bf20ffa92ac0b92065494e1d58fd68b8b168c2e2525187560de2927c2150ae549361e091f0a4970b8409783fea49306b4107524788de474a922c5ab0bb9490e12781470519490683881b7008a0d7291fc2e107fd48d67c9846f1f62474a918c4cf244a0754145522d854a08e2912c6410c8a133a909c5a90b5a133a8f1c1a5041d471e15c81b10b5f084411945ab8b5616bc2674c01862e30025fac33917e92dde1a88b76925307f449450b980ba42e2806c3232019449e0ff91268e5f0cb43974b6d865a2db2712c3171c493e6623f8f9897bf13ec5ef4b85a4322e1243fc4e110fd470e1eb91c2a32302648e3517788f6478a8a6c1ed2299451e15c917692770ce449d5123863e) (q (ReplayFast.packedGroup 6 0x2952111c60b0956181a07dcd05116e34e2047c08f01f603c452a80bd11164dd40c5865f05761a140b38fa91596093c45f8a2523ce088a598c2bb27521a8a56ac05104e9293613c804f04ed22fe12781d526f20a2c0ba8517049503ee078808f26ea197c15d80fb02fa0b04526869325d62b5445f86850aea015c7d48d0d054a094440a8b309a1b4dd432f82bb01f64f440be82c10d56293434992eb15aa1a142ba80571f5209e4158815d02c6049410b88150056437c0e580810496083428c83050ab522fe2ba8057117e4bb456d8f0724ca027c1224ad5835a4a0a526c65f26ea023c078847b149a065c1528ad5059a3f2456dc025002e032256ac2bb0d46189c30a93bd048e073497b4a4d8cbe0aec23d86a30c4e2c8c3429375011e03c45048a4d08f649448638fc8949b4bb4064816b056128260d592de81f703ec504865f0576023c12793a90d260b02504c08f02fa4e04078808f26ea197c34282bb01f6282412793d527a64f440be847b0d46189c6828c9327b22542504c24f229204ac0ae80c905120a340b58217050503ee9e693d3011e4f440be865f15b61a4c526808f0cbe0aec9d482a501e24dd49dd8d050b3203ec925856315aa343207dc0fb27b2282256dd3d3011e05f49c08ada949b02f45264adb8cbe0aec23d8b23011e4dd498e8d0526ca1b9c37d8adaa63b197c15d847b0d46189c591808f27a205f49ba931d14124d949eb93d983d607dc681934d1a194f5e047817d0cbe0aec64980fb054a4f529b2c0f126ca003c095804d22920a9489d80cb01fa0e6c1b94b23857618a423c86a281f7023c9ba931d01f603fc065839b16454f560b193c8a79b4f3432f40fb81f64c7637386fb26394f4e32f9303857618743559302a7a3197c9e7c6af279b0aec16053cb88ee0dea9e4d0a1008a09d29e3c5b123a94f16183835aa78713ac273827aa783456c13d53bf86024c9e2449326a34f469c1255285879e482e1708feaa3eb13b42d051e1842e401a8cfc1950326091a8cbd0df23c143760fa8caaa14309d49d581b69663437c1229007233d2c8e122913b00e23252584c4f10b41197e32f808f01e229545859375031648d49648b088cbf05f432f4a258d12428232fc9d321ba289432f824f23ea0acc0478b31232e17e42fe8279025e48d45915197a54a47d2512c65f049e47d49ba82b3011e28940f1938704f209dc93d815d02c613ac8cb936924164a1415850dd8cbe093c8fa937505660b0404786b5270e09e413b812b02ba058c8cb921505120a349d4927b24164374942828326d2300c2bd8a328cbf05f432f53bd8b6616d426752e785522de245fd3b9117d344e9dc8f0695cb0f3c23b82e107f1197e047865f25ad22fe1598f0725da092232fcae726ea47d497385b105664dd416086b5254a17e497581e3011e03c445f80cb1e0e17e405e846f1a56341424d857504460e6c12985df0a7e193c689865f15c94b9e159937523ea4e1c2d892471a561bfc2ba86e925cd4eee9dc9364a5cf02f49ba92e7054a091c124926f0196145407e839b0bbd47d604793a0a3d703b48b4913b00f60912512c2b3144a0b028f0c24b23d6074c0154a258d6a093c9ba82b3254a17e413c815d02c604bc8f08a24917f0acc8fa8249049647ac1528279023e04ac092812f277622fc8cf8a36a77728940e5802b1176464c4514a25944a17f451a52658d0e49929dcc049009609ea976c2a5042e032402492eca27744ec12453659e0e032400c821723d644ee122851b0e69342605a913a992b4d9464a80f301ee34229dbc6fb23a54ed62f585650c594ece1eb8462a76318e433753af84f24eac80c862ca75b06440cb8276a2934eac8a48274a75709d427a827882ef05dc7fc537f875e0e5c2d4937ea75309dc278927aa74f081c10780711fe54e961d785e4a74711ec2c986a2a74305f44b2539f88f61a8a975c12b25d5088e13b82790332047c111816ca73b0de49cdc3732733013478353978aa61a0a973c0bd011e09dc13c819904464b9a9cac2b305814e4e765800f1e0d4e4623b8372a71f18843089212a71b12348ea538b8a3a193a9c4c51f0c9d4e1e2fc92a5a54a491a951c5550bc9088e9518222a70b07cc73046918e061a4296bd2d713a54e0e05e8498a60f0ed49835381817a25929bfc3af072e16b426791fd26fb13cc1b9536d88be11541fd53158566496635a82c0a3071bfc38d8224967b2cf470791831969451e06580fc967b2cf40f781f51be9414e3c98788910f01b4038824490bb12347cd408fa0a6217404786851116221c8a3824f24b245ee0a59196a28f2174565426d854a09b4119505390ba2a2a45bc0f31955217604782b9116e069442e82112629217615c808f116e06941609053049e451c13a917b0c2a189c0ca821502ba4de40e8885d099d414e04788b70b3e069415c90530466410c13a82150c2a189c0b18205041e14545898ff2a2f332fc73481e71c312cf664f81e9194922de0be8951011e4d8410882b9058245e435786ab0d0a4abc25e824f1f22015c2ba8233032206c459e936d03a6496445d88b70a562ff259ed37d167945e615c81af22f24a9a59ecfb7205e2cf29bec0570aea115c0b582111f6e09141c3806d23d200aa9bdc51b0b6d4db628a936ca69b14542ae52dd8d5e4b729a2c511269a193a5ecc42500e2) (ReplayFast.packedGroup 6 0x11e468453e7833638629f2c6fb1efe40cc91780b927c9052e0a581d3051d3ee62728fb8844b08949f38ac0844b17fc11254179a8e0a0a6a7cd4d1a9619ac6a752b1a7d64ac4267541589e206eaa09c07b1fe5504682e81bb09e20dcaa07c5c11da104661428118a813008400d80eea4c33e6c9308462a5632c4c01280eea2c3096c1584f258b36186434e4d0f840e0814054855a984f098412f8d7e823304642f94a6f8356028410245f38be6096a535c4ed0c69295612f8e188b23050495844bd8c4644aa07ec0fd01e2062c25e929b151603f607e9361281d12ae185842482db06d4687905d279503f604780fd02da2a8a112c5fd156905b6047817d131503f62c89409011e05b4255940922c229bc07e82b70d0a05b4538852b011e08946138f1908f61a842cc855d0a221a7c8f28f2516f218ec5354591a812023c0b69411095729542558590a8235034a07516182da023c0cd80fd056e38648b081b50d3903f607e816ca81f05b4a0480fca81b0adc8de540b856e14e2a04c1e302d9501e0278230a80b4ffc31a5403861a0202a00c3d508c54ffe31f83d5083d40c628e9030a7fb12cc27893a69fc3069c7f053fb8b464dd29fcc2bd05614fde1c38378a7eb046c2315365a6ca3e329f9c4f30c654fc60d48206a7df155410653ed89e643a29f5c023003a03ba9f4c2b505814f9e3008b26a7cb15d411a4fe1818e08c2509c5f507ae096a0fdc2bd0b3e197c7d1416d82da2544509816d83f605b47f053e384ae0a2a9f0c451072d4dd60e48fb6a5c70f642fb416da6ea05b40fd80ed0422457c56548118d0e096415841fba6ea05b40be899b27c2023c15a82c103923edc108915f03f620544088fb30b3e3e8c23d8fa70b5e03ac1c793bd010a40620fdc6b713a6172c23781fb25c63e9a9f0c99b056a46f4108808f0392457c7db898b102220544e99381137e3ecc23b80eb01ca4ef47f6860f07a20ff29efc5a30d49312e15e86ab18954f76180835aa743186c7d1539d8df64bda9c0d2f71f6211aa11dc23b1f454d8615e8c4aa66b051c3dc52e7834e02841075053a0a615f2969c1910326081a968c6470d0114e623c8538a37b1aac1605177834e031c11a426984aa0a320b6c16d14aa4e840b6c26902da2b2a692c0a902c933c61668adb22ed1e7623d92e68dfb3c1c0ba8a808c3f081c8de820c84d305b4078818b25364dd20b6c79d0c3e4dd499a817d011e262c0be80bd011e03c44cd86ab25a2341413481c902da2742134c25f04c633dc688905d1a4905b60b68cf10dfa058c38e8d0b040a19ac0cc8268a5a30724968915f25a63c1a968c1c9054a085c90a80c902c24b4299fc5eb0c9d4cd630f82b705814ca68349072a5cf166430c869a816f11ec350869f0b0e166405b52d78a26133a969c0a125a3012c102524588f6164c623518388f6164c9ce4d098c361a6a540c04100920592530c511051d187e30f8d0913a5187e68489651a12298496880f125a6062c92387030f82023c54091830d6a4f7492387030f8202f440888150c3e11ac4df461f8aaa1a0434185f90bd6187c9228690a5a334244d48d09248e4b5c38187c1011e460c5308d090aaa1ad4160829d12f24ace96892149a134cd40be8d0925922a2a958c255242934260be92b08483090468451bd808a47228a3c5a30c721a92530c0f1142629840c54a1382fa284a530c0fd12a11e760be895081fb05f407e471b83a6091207ec0fd13a51c661088fa70466012c24cc4eb037103f607e849925ad171605c8fd689334d841088499057e03f425e808f0d6e273c4c5846f1f5e1e7438c887b0d1e1efc36a8f8d20664bdc08f80b9137e3e9c11884770b3a06e4176804526da0594158837505020e6c2e28fb68e333ebc373808f131608442ba865f1f4e08cc05c804b206606e438184eb09ee1f0423589bf08ee0fe433f845f08c20dcc141839b228e091238bc16306b916460cd8d151a1e386224cc0fd05820ad496b40fd81fa274a0fcc2a725cd03f69b080fd011e1c6c35a849903f202240fd92472066298407c83c11d2d07ee38187c1230507e625e936101fa1c6c24c86b51956058c0b08e991ae607e4152933e83f3023c14481bd25661bfc38187190f8207e40fd8f8b0cce099455f44998d6a0afc047849923061efc36a9033017203e47d385d71d2d126615f8faf0e2e08440478cab2652032c24c80b91f4e08c42c891bca65308447f882450b9606f49948232a37b01140dc518393163e844e8471ba6c203f47524225948a0a4453840fd811e03f435a898b0522274207ec2c1053e0ad49ee829101fa29c40cd918281fb4cfc04481f103ee03f4923903314c203e41e085531d8d03f604486ff0dd21c6c8de80cb270225944da80fd044a154c1cd85750bc94cfe99f938109314f76047898aa7b7191c0a78401224a10929ecc4eb04694f5e2ba8376a7a71c0c3e08fa0a7a3053c83fc48920fd4f362738634a307460c2ba93098b624c229ddcf8d1c4e4d961328f8aa63b187c34152f788da04840b844bd897a2b2a7d7c46f0df63dfc7d752ed8bfe4a9296fc5fd25493ebe8198faf0d1d460e05e9183248d41f6029907ca5071bec7bf8f8d04c63e2a686c4e70c5d22fe30f84ce916f02e4348c46f0d2240ca32fc2370466031c889460b85a20b341fc46078096012413a44ab817a))))) (q (q (q (ReplayFast.packedGroup 6 0x834a3bd47302b54ace12792b304ea45248388374a8eb123c02a945b25c2062c159812f27d65144a0485df0aea015c0b2942d01de009405a926523fa4d4485082b1041a21d622d8874a6a30aa41279350a8b701542e98477188e516c9c854738026094409490a0a5c3513402a4d1f87a6347a69ec2531a79460e1988f2ea1df059c8284b41a3061aea0dbc469093501560db86b5091e062c0db8055091a0ebc9118d5f0cf6174c821819121dd06de02a81b728e60ebc2cb8d5f0d5e0ae45a0943d25c208447db82330a2a519e0d28560a5c30ebc6af859728a24d74928807919f92d061d78d5f0572123407680e301d205d49118391168206942a5820528ce3f9a5a0cd5f0a26165c15c92e10ac24ee49638b40a8e7015415c81b7091e1aec2ca83af08f64e8ca3583790c4e01348635471857206bc953826d04e9344e6898f3906323d2aa37c1950465518e6898cc928730c5c6684d13864a0cc47944055875e01522c6ce99196607c4706405580aa1a9c35a81b71a26174c2ba8385091a488c1c8848f21de0644a2c858c9a27177ca1d85470cf609ec689812b287150ee89c926906ed509689c8376a4ff0b3c2909069257a133a93dd13906e947fe29d85470cf6174c93d8197054a4a5a02ac1b7091e49fc8ff86bb056605f48ff83af28c60154a1d94250bbe41b62ba805680ab06ac50492eb00aa13cc8365425a8960ebca1d85df041a462c6a38d3324ca0b3ca3a50eb87ae43aaa0fc481092a4c643b9527f891e06dc8ff86bb05660ebc0be946328de15d42e9858f28e2015c23480cb24fe507c4739473093549fe9b193691cc201dca128d4724ca0ac4316824f24fe3f4c2608d33286a44e413d5471891e06dc8ff86bb075e0acca31946f0aea174c0be9470a8eb14848fe547180ae51c44638ec528e70e7c5108d2b13bd51c69b48e611a8e0ac41278fd3224551be1d7837925c233f28ffc3af2305239e8ff88e6a8db053c9bc542583ba12fc03b81dd235212cc127862d24f5438e7308e5f284a438c75b5467849e4de414681ff1fba09daa31d3b91e0d518674b8cb103d6397297ec53f1fe5499e27384eb04ed49462e98373043b13a486341b7836e155c8f1821ca1df5104a2146999f9e1a3210ec1b70aae0ed41ad81b70aae087410781ad28960ed42ef857500ae0e2c18182cf06ba0db42c191fd20624bf210ec1b70aae0ed41ad81b70aae0ed42ef857500ae0b3c18186990566512c106858323fa499411e821c8d33123c1da81b70aae177c1c58301059e15d402b86bb05761a64349945f289609e4a20818a836f06dc98390eea45b014c91650ef876a49446af90ef24a20ed40db85d30a7a11a415c8cfd02fa0de41c893590172116c22e847d28c2499c7db935d285a047ca3189cb939610cc21c89bc9397270c21589caa8c712549978772a8c30ae47c8943126b943be1da81b7091e43bc1c8426d857209b29d7c07726b949461da81b706b64ebc78383b5036e33f42e99250a8bb09440ad53af836e0ed41ad848f036e005400b83b519fa174c29e8549275e4bd4267924104a61aec159945d00a2014c13a545d876a06dc1aa53afa1e65142920c015002e2da615d91e70d4509f6009945c836f0ed4247827d0d6a1a9c2a9835d0bbe13bc2ba9465254206dc2c6c2cf031603b4a21912528822cf43e9883b1a56208a13ec30106060e2c16783b504fa163415986af26c62da492085d306ba0db4a2f9462a4832da4357830100f20e2c16783b50bbe1524854924096d348645b45241856605f4920845506ee02c47838ecb258e3e3a920d36328be4ebc092943500564d7405a927b24ca18b22c6c3b5091e1aeca3685930bbd09f618182cf076a04ac13e82b30d5e16342ef946704ea014c1ae458d8ba6518213ec12b06020e2c1da848f0d760aeca3685df0aea16542c686990d26015ca2f924104f951b624786bb076a174c854946b88f60dcaa2fc25128bd51a6229927ca8cf005412991fca8cb154c8f95463a54247f480c93a8a8c34ee4970545f8552094c9a7545d80a638c40ad545b85da3c1aa2cc1910326082aa25c1912895508e76b8e5f1b8a508c6bd545795de10f45825455818600aa68fc2511a3d45662789158a1d709448754d3d8c2e34f2a29d07107f609cc1fc54518022003c077544f857209e2931c2b924c551360979442a5c34b842ef544b83260812a24cf431eba0c9466c405582560152a23c073008a02aaa22c0452571510e0ba8164a88304ac0929290a87f13cc316522d85720134028922ca87b06c42739042a877174c2a59439a18e0dda730d4391cae39840fb8ca4a87350e465a81ed195550e60f781eb1d355076a0e8b0508722bdaa1bc4cf233e4ac2a1ac1250256437aa19c14908414f060b193c0a2473adc76b8ec51a16448c659543180ea01dc9bc52779f5249dc1584927a3fe24c421e8926925b123c49a8433087224b29dcc607277241b427684e70bbd50be25f84b30c594d8e0c8819726c550b603a806d02c950ae4ec8439138950a60d28204a6c7133425d9362a84f3b5468582211c1950967698cb3064a3adaa10d42115fa10dc57954238a0e0bc2a10c43d08722bb2a0fc9df13c210ec4f348e991d210cc476541d886610ac57e541b8e52112a207c47f081d22fe00d800f0265183e30788bea83303141d887949a13) (ReplayFast.packedGroup 6 0x5ac932474f84fa0ae41d485cb25c216a42d685b105d2209c8f186b5022601541ad920906ba0c041828389224a398417091f305c6133c34382530fba0ac482a83d908c60dbc4e5893287530ba46af827c85d309f415c811300aa123c2e685d3072a4f8497082cf0a26062c35a82e9287a465487185610d0e2824a148b8506e50ba602a85cd252d09f61d7827c85cf11641cc427d8226123ca3a827d091e015408983a90b962c8c2d485ad0b62173409781650d760acc173802721d605340a78ff3041a11dc936837926a24522013c29320e6428c1fe83fb0c56185c69782cd1626413426786c9004e056a173c12f02ca0d6c904835d06020c1417382e90e9e516410692130c2e4ee23a7d4732142093c0ad43a9825e05941ca93e11c5601f41fe83fb0c4618a435d82b305c20ea487f841d00fa41a410686c928ed0ea61ca90ff20ad09f6089848f28ea09f2149c07d061d09f613e85ad0b6217442e592a702260154247818b05661abc9b1829324da0ea42448393059e0c343a78e1b24ca484c92481dd11cf39844a247539cc24bba3a7c3772272083c0ee8e611266325447343a98b96174493685ad0b62044c02a83a915b6386c9328019242649240ee8e612459006600c800f01910ea61bc932922c50a4e9b185b10ba2172c02a85b906220d6c904835d060249b4171921324ca386c496825d286e4ccc14983a91d890a4e3a78753204a1b841498093198109f61d7827ca773059413c807b049e51728b1ce61041a286c499d333118d09f649992a702260154247839522c6062c159827d06e243fc8348e61041a090213ed3e106ea43fc8c5800f00a209f40b252c38a42133a8b1d2a70bbd24ce953811300aa123c1da92c306b648241ae830105e6062c15986af0d6a4d8c2ef837123aa47f423e8253125a11a4999849512661dcc8b989410c7624da499c469266612543b887730eb645cc49b916312654c1e4e6842b13894ace4d3842b13494a9e0898055091e17642e685d327c24a9c0c582b30d5e1ad462393b924a14a9e2e680550bb24a5e1ca93e10ba60d041b9492d992a24b2871c197054a094c94b482782260e1237ec21b0ae5055615c92e1208609e40d892b282271bf441385d10b9a123402a90e30226055439292a70725055602a86fd0ba212341c986fd0b9a01542d885ad104e478c0aa8e6121c6044c15c85cb25c21744167938f208606c490992bd245b286c97741138572172c97085a90ba217342468167260e0d741829209271e48b433f90430362484c818825304f20dbc11b905502261ee2871c6fd091e209c2e585ad0b5212340b3817d05724b8432a86bb08f6438aa1bced3196607dc74c42418482286ea1b8a190856286aa1bc4370862288a8cac4cf042a4652a0fcd13276b3324a1c8cdea54f1074900527d89660c3a8c3c5931645209e02a88270b9612342eb839696830aec3514827875e49f4413855528960834924882f091a015488192a7072520be1da835b2412177c881938f0b5241345a08fe6904f0ebc93e86b500aa461c9da85df220616b40aa8e61104e20bc9c7848d0cfe0e4c20e87b8a65f4cbc3e353b5891a17341cb52ef9d8a3b4c6598d41066e03dc4725187a4fa01542a985df220616b40aa8e61104e154c1ae920920e24e3c13d815d0f7105568c381dd02aa1ee2959c25324254a9e7f3911d20d149f61d78055091e4acca2592a70b9a16c42d685a9041a49240be848d02ce1aec32a92ef21c6114c83982cf209a1ee40f0927ca1c70aec87152b382fa4aca3d8ce991966397c69d87b11db54ace95385a90b5a1734246848f0d7611ec24786bb057619540b38f9b0d46189c30a92ef209a065473090ef10554a9e2468055072d490615d85a90b5a11ec9d1946b26fa490486350e3a5de1a8a37ec055271909061258cb31d563b4c72f833103de27b202ac0550b9616c42d685a904820ae437e90e3283e410c0d892b104a644aa871d44d0dfb01542e585cd0ba216c42d685a904821bf435786b523c61ce415c838d02fa4d7403a943106b64a9c82193b5084a272c87152a7857206c489c92b106e60ddc22b822724c91bf637e80550b9a09048f187391cc2172c15c92e1091e062c07180e9105e4e3ca2092a725651bf624780550b9616b42d4838f04820ae497086550d76062c0b386fca5c30644a3746fda5de4e8a120c6fd00aa16a42d685b10ba2172c24782410d6a51340c542419646090424786bb056605f4936939105d64b82a0fc62b0c2e4ac2959d2c704f12d06320867e8dfb123c5a086b5031601541c685b10ba217342e5835b2876083c39c86fd288639841bb812b024a209c166929096830154120838f0b5216b41c685b10ba2172c5a082b3256611a49c9926d06f20ddc932845308aa4ac4a1b84f709e63eb413d811f283e107c4e552e1a4ca4ac2959c17d168301542e8848f168101561d7945300aa4acc15c92e10422471c12385971abe4e44119851505c2519a970d2b30b2e4acc02a92e105724d74097942ca8f3116c1c852b3875e4acaa3ac6b50315516e0c9927ea8a71ad49708384a86f093ca1880ef02d602d415852b3a5c20154247945b28ea062c159812f01d6177c2ba805702ca11dc2c78583256650dc1289350a86f09e413a8617286e116422d94530562351c1065437a4460e44a1b85210616)) (q (ReplayFast.packedGroup 6 0x23e633c867709d6139427480d1125e29a456b810b11f12b5e33c854d0a8e23cc49781892246278c2158b170c8e2b5a534c8eb21ee0f846768e5503e23c8a497c8f301a213a427285470a9a19dc33c8a69030a24ba87bd0f7199924be49783ff023e0624891846702e21bec3b9916322cf120424b516387364e4258fcb1f194607946614b1f9cea3334834831519ad24be58a892f0112339c58a8189224610c458f864715b9438e0c4912294d3061447980d10a9e151c275854d0cee19e495a90e3156e4fa44978a691496066c05e8d00a2a312148ba513188b2129a891c0fd1271438e274867714bb058c1ff4a4b803248da524c1f11c2123e6083837691e719e427288f31dd9068e01f81e503463a4438583e1201e0b7a479c6790a8e19dc268854d09d61394274854f01a2278c0c293e911e5068e0d181e504c23a4247bce3f1cfa079478048f582c633b2479c57b031223e423388f511e60e8c47b8a5f08fe10ac52e847706f602e43be817291ef191c52448f58af623e4218843711ea448c47b8a650c8e292a47bc47707fe04b41bd8019015523d647a90e311ed23e607e88f8a25711dc1fc51238af602246668ca3198633b43dbc03f07c209843db50f79c6a07c477c4e8f9c163cdc7b68a37007e0f843dbc7b705bd28de7058f6d04c23c2a519cf1d1ca207947474a31a0d2283e3238fd291d73c4c4758e4893c719e476e48eb83e2339a068c6791b5e0342281c32f1df1034633c86770a9a13ac2a384e509d2153c06884d10cb2283c2818a310af623ac4f1843713cb05f44a649e38cb228c42bd88eb27d2277c4f0843108ee459c4f148eb81fa279447580c50469140e79d8f7721ee3cec3018f131c9200fc28181a0941f19e433b854d09d6151c274854f01a2134432c8a1d146628dc79d9123144e0b547248f771e26180c5075123943a28cc51b8f3b07ba43de7248f771e2643ae01f91331f973f2c16f4a37886e10c451390e3145928c67be8f1d1ca23cfc130803f141f140c89947098e12088a068c54f0a9a19dc272867909d213ac87580d0850b3f4424940d1a19228dc5108a311c923ddc78989f304c225545078a0322d20a1406850eb8cf236ba518c431086e28c451590e388ee459a71fce3f062a38d2864c2b70d3941ce358869ea0b71ad49cb504b849e44aa806c253277a44c2792c61d168134262c98d089c370adc96e4da58d56502a684c6a71a11357e2c385729983166431286a2980311fc219849496fb017c6004b69806640325a2c2bd1e49282633a905a90ff00ec43f493381ca478241cc25925c520be2d992f4904f0aac02b8575054208da408d19f209506fe03081be8f63119c5a2475380fa4692352c169102104c6311860b026236948a883fe8a77344ca24811399920ca466f410384ee037688d8274804f009c1de81030b9a044c06b80db0b960374106820f0e7a3304811882683bb053c86440dd804e040c2e6811301ba16c439c88e68227040c2d485cd0b96009c1de848f021a06140ee9459041a492410781ab022620bc93f90732146424c86383728227173410785b123c6386c924820d28b216a42d685cb0d76195408981cf198214ec811946a8a770aec012816b16d2133c8f3828328d1044e2e58b230b623f9c08992408483031408641dd8206009c0bd85cd03ba39842d8894483bb09040138103077a04342d880b90b5a17342d1819303ba4a7c00f8165271e047c33f8639090211a499786a4875304bc98742418206173401383bd0b9616c42d685a9091e061435d82411cc22c8c15d946b27464904166835b0602479c6978d3b107109060c981dd224a007c8398b6882070ea401383bd0a7609042aa945927de46742ef81ab0ea6036c06b8103126633043d849338056408c1678d328f63037c7f38c6b06b633f4392810324f51d4e5be83948a770ef40628d5f0b2e0ddc11a8553283244e2120c3a9004e0ef412085d30aa614ec2a386790f62037406f80db03ba24cc3648752926714ec01385470aa6174c1de8489257a488c8ff829f05420a8c2b98b79099e0054863882782060dda3a9c55320ae209c67e875324a11ec69f08e2b021a0dcc84980c3218d090601383bd07521ad412080d701b6037c06e825d0206438c73090eb27b624cc6608a09059e1ec4a3287f300551ec67308a1b061e19143d850eb87521ad450250e3a6ae44948d4872527b64acc8914241804e0ef42ef83a9072a4f84715810d21fe2df484983711cc20d741204e5d835e09d2660c125028205925bec10d21fe0dc41ae906894130d6c50d9122926704bc3119201261a0ffc0a09022925b10c421b88a0904f004c09592d88ea743dc1c843a9891e0ea435d80270ea60ef42c9946b08f6311c06185df09d2040c96d90c68fbb04948754117822e05923a9c48f0752461c35d474f9962079c72e43a9830a009a174ccad1cb207ac749427da89615820aac45b072d044e1da8b7d06b5009e1d7802680ab1224210402785d209f408980550752172c3a7875320e60e4c1b98489004e04bc88d91392085009e2e5837306f201348f485a90b5a05940aa802726fa431a3a9c27d0572172c97085b123c6015416791251cc21d4c3ee812b025e049450d830d20aa00ac06082368fbb0b3c15c92e10b5216b40b2815528e201f4149826d21d64eac82a802b099e) (q (ReplayFast.packedGroup 6 0x3862479c709034619e433b819d03c623cc778865922ad23ce0d182031a591c263d3867911e5068e33c81a30e1201440238311241a32fc479cec306463b72475c8eb11e63d3c18f8f6291e70c8c19a8f4891d7339c66e831b19ad02be0578f491e5a0c9c7a74709862219e43848a310d951c260d188eb008a00b438446cb9dba1b2c7614709833a19dc33c86591de239a43848e1891d719e43dbc7a71d660cbc76e42859e5a0cbc7a741a38cf23b7418882850f4e0cd40d147a78cf232fa20cc41919ce0c6479d4419862a0c8c66642858cf20a1420c8edd0d970c5475940af815e3cec1898f62815f0bcc18d80ae883319e420c8ec3020e391220cc6791d8639140308285020a1444188855f077a43c420c91d50b920dda142c061062219dc8638477050a1b2c87881631f091c260f291568d9719e4761457f9d8630446098ba68a07079473442858cf23b74188831b0345088e23b81df1f0a116422f83d124c215cc15282890cad068e0d186791da1068e0308511075e157a0cec6791d4903467ea82d6815f3cdc18a8f4880c3018427484e509d619dc33c819d0e421c1c0578f1d1ca23cfc0688f7c815f153c05786790cee134427584e90f4201844f1819d0e421c1c1118eb3064e068a111ce3f1d660c5401f8f0122663d6a0d1ce19007e067c0d08d1517da28da0cec06109d619dc33c86591d4a38647788261052d034e30484af222d034601f9132815f13a433c80af1e7619e40578ce70cf202bc789806109d619dc01a86591c92455c7bb40af80c21e8414284e909ca13ac26886770cf2196405780d101a633b46518cc3007e0f8413087092265034e33c867709d613a43d08061199a03461978e351e823be432c80d0815f02bc675832f1e7d02be32c80af065e3be47a08e3501a300cc8ab40af8af6328c6768ccd07c2138c01f8fca80c31e842a784e909d61534288867900c202bc87b88eb065e0c5458f8ca30c8e079473a8cd700fe1cd2057c6791dba13a433c8eb301a20a14057857b00c21e842a784e909d6153426886770a2219e419383151d1e034c323933711ee068c701841d17da0dfc47c8d011b62019c72980390a0e0b7c7d281c681a70c5426890f10afe1edc7ad40af8f42153c27484e509d6144433c8f3f14660c5403887351eae191c87840618f4213a433c8f131df20cbc66187a10cf219dc78984e91df20c54193854f09d6153426885031e163c047138381083a2fb401f8d4b1baa345c16f8061015e1cb486b80d281a319e475288f30f42034427484e509d619dc33c8edd0d96067452d904315522b443238b07085a2bfc52e8c9f04c232ea0cec4eb09d21e8433c80d111e63b74365819d04462aa40cd8e0715a20c5432390f11c11067627484eb0cee327c47a819c8d9707c41978e06844713ac33b92b4833b1e842a784e909ca13ac2a684d10cee19e432c819d1daa3abc74e8a49062a079465b8ebb1cc6283c878419d833a066c11086cb0f4e088c75983271db9088e76682231d511b2e8e881f1195a32ec111c2df0d96088a3d3c92f05be245c3998ed90f4e088a497ce931a0e0794084804119ea396248bc31505be1ccc3d382231d7e2fb468848f99c6a39541f08e4891eb32b41f08cba91e719e43ce47a181a215342a3cac51346051c8b48a848a0723e478942d588562dc2142c0d10a8e153457886790cee13ac2a384e90a9e0a1416a92b51e7643dc2818a2d085a245a281c64714150b563d084eb0cee0a1413d86790a9a13a42a788f305aa278c18a832f07c2058c66a8ca1163e07943238fd3194d0b5647982d50f4219dc275828504f619e42a3854f11ea282c32c850322ae392247ac32f07c223d248bd30d144d23ce275854701a2245c14247a191e61e8248bd30d15f51e8633c867709d215342a38f130f422c5447cd32b1e4523ce142867709d609ec33c84e90a9e3c4c0958ef9064e0c541978f0b1e02330c1d88e448f4313ac98682858a8e0344552854d0a8e034457886790cee1534275854709d2034414287a107fe2b3432388f911e6058c87b48f987fe058c47548f387fe0cbc0b18b1e8f43151c2a780d1142915fe27484eb1c9238d471f832f21e2328a281c6470a0628b2142c6790cee151c068879d050a2bec3018acd0c8e2c0c281c42d1eed120e1d880aa850b03442a38b0e81a323cc2a3867709ca19e4864854d01a22c742748185127e15fc5758647165e120c2818b2907fe062408f9123073e11a414281708a070344479867709ca19e486485470a9a13ac0c28aeb0c8e2cbc2418b1d0afe24fc281846d073e124c3b986fb23be4bdc53b8ac3056a1e822bfc57f165e191c575457f8862140e0c48b3281a319e40688f1301a224bc33c867709a2153427584e509d2153c47988f9030a43240c4893d073a140c2bf40d1925e19e433b854d09ca23cc47c81852192034448b81891279245e21889370c8e245a068c92f0cf219dc27584e501a223cc0c290c91c9207c467392b51eee0984487492f831224ba3c9c17d132115fe78e8f1319863c2c77c8e27086e0c5401f8f0105be2fb41bf87311a2e3c7c3c982210ace15fa497c6790cee153427584e909ca4324479854701a223e404480fd272a32fc76e8ef11c323a940b1843704c20ffc55d48f9a19205f44dd48f3830a23e433c854711e624bc4f1843721c5) (ReplayFast.packedGroup 6 0x1b64389819116672fcc58fc6890d0e0b3c9614ad78db21c4c0ff86890d0e064427c87b715ae2c7c6288c81059e13c42674b1f89f21edc56b84fd0db21a24157845b08aa06445f98c0f18060b3c278903095af0e6c22a857506e51b660e086d9168529fe202902a8db31c4c0ff8bff0e26078c344868709fe0c9436c82cd09ee1edc826851f17d629fc56b866d0cc631ea56bd08b0a6e1ecc513cc0306c62fda3d9c5bf180d1b6658f8bef1816135c01a805f03c61a1c34284f5144e1ecc36c86591faa18b41ee8ad6965f1a1c28f82870cad2c7e19284ff00be078c58f914b18292c7e0f1832509fe017c5be9087163d2ca63438b1c963f13fc67f8c1a963b147c3264b158d0e4e2a587cb5315d70ccc5ab4ae1987e199c61a4ad789ae0cc48524ad386fe30f244ac4d309aa321c1b18c6882df1c0c0b7471383820834561845b0552117c0c884eb15061c4c2a1853f0a2215141458895083e2b5c56c8ad30c76324256bc68511f31adc0c486b8912b06442758a8317e60c8c18f8c7f0d0a1adc43bc4a518c11e9e47c8c5c8e2706442758a8315862fac3d381c10d121a1c3db84cf10ee30b401a88eb03c61a1c3898ae10cf23172389cbd718b2142c38986df217121de1548ad7063222541458c0f15d6156443b4aeb85520a2c22d845f083e21f244acad70632115422f8aeb0cf219dc2ac83f9112a31fc1f08c8e95d71a1c570c64d029e193a56bc1e30d0e2f542868ad718822b84326840311d64274848883095c319e46224ad797aa078c28587130e8242b461a4ac383822d0a541c6890d0e0b3c96b4a7f864a017c81c4a77859e40c2534c66d0cd231e252ec5130419292619c8bdc946f2f6c5ea836317c124be28c87b7125d28ce1908b56945b0dfc5af4a27866241e2507c32f18e514c626985bb0a61278e19c8c4c910331cc1928b568f4f0aa414481c108b6117c0c8820d09d61e9c44085430a1e144c21489e316c630945f28bb118b21eac63d49e385520a241568247150618ec53f48f9988a0c645b3488183220aa414481c1041a13ac3d386890d0e1edc47c84ce90fb21f431d888091f30b3c154828903c623ac47c855908b6117c167842913c62f5c5ee8be5080a21f24f1c2cf11d6116c22f842913c62ec45d487b51749278e167887d110218ec5b18c59188231ec01a922691f30aa4144887691d723ac5ab8c4d063230d2475c8eb16960c8c61648eb862a0cbc5a747a78d121a1c22d85110cae47ec26741c1838223ac3d388f90a3a1edc49b493d927a30d41948c60926f2fec1968bee91f323e45f9491798360c8460b47a782c223ac0e081fd0406078c49b845b08be10a43d382a905120c4447b88f9189a44e45eb8ba518b2245c20482f115c22e341fb867e926f07f40b088eb038201140f18191126e24fe5fb833317f524f61968333186124de188807308b6117c211830f09f20b3c15682a90702058c08e802b200e0d945fd832d18822e8c5ea8b8b08120bc2497c37f1861245e330866d184923e61908bfa91ef23dc18b8321186923de626832d185923d61b18c8691d7080c5ff41c1840607045ff483d82c22eaa0e0c83d03fa078c0e0485f8cc6198460d41c18efe2f3c28081c0907b07f410181e303221e145ff8bcf17d620f46078bfb0a0233fc6058689229a19b45f7853721161e0c601851706c6301c2df8bf6907b140433185370a6a422c26b8c0317de1edc1b18bfb17ee1ed42df8bf30a32301a3dbc6890d0e064416684f7099d0b5e1f082d68f4f13fc2808bd68f4b314c1b18c488f4331d41b18c608ebf135c26a8c3e8e3f0adc839470980e201140fe80aa8d97143c28d82088c13143c2e6855e8aff15ec3d844e1856a3eba20cc5630f4214442af42238d8a3e2a0d1ce4d080e12bc222819d8c121e943af4037833a19dc33c81a303c600dc11184190406080473b8e911d0a380c26f83e121d5106633c80370f6d0a1620c828519ad088e33c80371d6619e401b83110446107436542238cf2068c76e832f09c2088c1018cbe89c319e4256c6771de1088e32c8679033a068c76e83e103c634b413080d31b9d00de0d18679006e088c2568edd1da20c4418d857f083a13822bfc8eb040239f2270c4e104022f9c5d344e1866a32a484c8b84895b00dc0d181e30622067403086770cf212b447580470406431c2708a371eda0f7432c80d302c23792270c6791dba00dc33c84ad11d60c6c2bf44ad844600dc0d186770cf21c2427084ad18da31f45e4833504062d92256c6791dba19e401b84ad066a3b42256c223174e1e9a069c2970e3e034c3bf84ac8e133ddc7b68c8d066a2e9c67644e1833a19e401b82230622107441e81a303c6018432c826109c21c2486383dd052e034e390871f0f4a1dfc069483d9bca37b45d98335174e3272384c02d22ad088e01b82cd033a018433b85110cf20a8c343868918fe323c63784cf066a0c6c0c893ad16ce31745e590f104c2191c42f4037859a0184288867906ca00dc1c0870904460a8c34382ad0d120dfc267819103260d8c11c8bcb049a3224110883c844719e4608822291e70144023816484470c4401b88f3170a088a479c037174e0c4420e90988e130d9433c8d1484470df420e80610cee1444863836306c20fd47c286ed003a0dfc111403786ca19e468a87090346080c33c88f3006e)))) (q (q (ReplayFast.packedGroup 6 0x16ec2928c1703ee20fc88542d78072134c0038525038214d46168c4d182e19b45ef87871faa1da45c6913f05ae315a29ac1c10a6904c658f8b828073001c5f981ff17fe0dfc0e082ad007204c40e08bcf03de2d0c29ac3470216511a01ccbef0072135c16785250d120abc22d84550322301c60184fb09e214d481881a390be303a01cc52503821e1c7ea8c0317a22dac01c9120827b0ab4098cff72249001e00387a08247143ca3c40d1a09a51e2005cc8119e63baa003c52503822fec003813d09fe002c89f81230cb2034480890410f0a40a40668b7f02622e5c7fa8f21170504c627f8a7e81a3002c5fd81c1227e04f427f8525171603443e28ba281a3002c27a8bfb038244fc0c885250262001c5c5816105e60d645a5805f21c21b5c81485d5215a3102005c13d09fe001c5fd813105e614940e084550d0a117c1fc875f00162b8461f85350f0a1e2c8149025019a2e8c06883e51716057c1ac81a304ba0a5c60a40d1987e117c22a83f90a4a070415182a914320d640af8b8b0dde3052005c13d000e2fec5be84ff0a4a002c1f083e318462d845ca866d02be40445d7878520520332005c13d0ebe2fec22f845507f213fc003813105e614940e08a1906b2002c0af80d11846413c5ca40d18f3e03443c3400b89fe0bcc22d845f0842288c2038ba10cda002c712413d800e2fec09882f30a4a070422d845508be30e409e83f919060f8450c83590e26057c2108bab080e288a389cc1f19060a8c1548b910ddf09e413189fa827b04c461c800717f60bcc29281c1227e048c9b68b9107c628643898358824713d43d3400782624da40e0813d227e2fbc5c38525038204c45fd8045027a44fc27a87a72226097438987690e5a40a439986ef0246001c87247138cb230e45c883e302c22eac2038e4d09523f0a32ec4051f7e48ea09ecbfb0262149409e8c39190620f460f866b09be101c7e18163172104f6605813d0cba2fec29284ff0cce1c4c419c1ed17d51c4e5ea83e11c99197609e8161173607b45d0413d827a04c433f865d181d04f627f8bfb0a4a07047fa813d019a2e7a09ecbfb0a4a1cec39f8fd50dea1c4c0348bef2102000c09e471383823fd45cf413d880e04f22ead0290d121a1c41984cf0a3e3c845ea41a39442286430189f88263175427581a302621e9c32ec45f08aa0fe422d82f30c72107c5f78bfb0cba302a098c45b05e6117c31c841f09d60704344868708aa06442a084cf1626009400b849902622fbc5fd840511420f8c1f08b87227e302a0d1c5d50e2613ac29281c10d121a1c22a8191110215042678b13004a005c24c813117de097432c8083181e19dc0d18ff517f6302c9af883483472fec6058b9f09be0f840d1488197de117c22a84eb0f4e0fe40e086890d0e06446078511099e15742ec8bfb18160f84455866b1d49142e0f5850a8f4f07043438685227e4db431645d58e26070427585d50106149415687a71a6e091c9af89ec8f4f176460947139686042c0e08b4306a2511422d82f3038213ac2ea83988cbb0f8432e84051641175628790da8a4b1c4c29283110baa44e447547a1838211541ba8bd106e517562ea87a10382013c09784988bab1e8418881c1112a158c2ea87a706ca1c4c2928bf311022d4c18d8b5691030c7c1918c608f4f1e840e08311112a158c2ea8bd10e26149422a83730bb21e9a2eac1c108aa220483883750baa0dea44ac7130a4a070444a907d11d5225622a845f2279220615682a320411e863d087130a4a2d6c628832311011e8638985250f420c944f147a194662d3a389c71300da116c00f85250d121a1c0c887a1127e31442758895099d24fe389806f0a4a01c45eb806d0382116c154893f02f207b414489488f431c4c036845b00de05e403881c105521e84190893f05122f740f68948927f149448b47a18e2601b422d85250f422ffc44ac50f07311e86389801f0d121a1c0c887b7099e13ac61c831518e51c4e0e08045062202ac0858311038201140558525055a0a8c22a845f0a4e41c483e9139018a45ac84983790ac615d438987a118920c8463247a186660c6c6284713989a31cc18e87a08a4f149c3898c4d06263182389c327062a3122293cc2d18620c6c61a45258622149456181c1288e0ec449f86d88a4b1b6438983370672149444a852703ee07bc61a819109ee2c7c5e94895986a217c22d82cf0322115434482af09ee40c463d45278382064461a907109ee1edc10f8b1f09f214642938c770f6e13e444a8531144d22563c2877f1c75149e51b8be30ace16ec82985308a4b1c4c16783110d120abc22d8455032213442938525163e40c461a81c1055241f489c88950c460a2c5064ac38e262d2c0ff8b5b15d62d4c0e08a0fa0e20ab4151836306ca08da389c6d9065a2fea36ccbff03ff06442758a828383070438981ff0db22d9429087b715862b5c5078b5a95af0cc41968b5695872d2c61c833918691b6636c8bf316662b5c561871303fe078c0c88b1f09e213d45ff8ba518062d9c5fb4ba5806a2e165f58c0b0cd214dc5fd90af0f0d2d9e2dd8b6386fe301a5afc37f19152cce5f786d90e2606445994ad795861c4c0ff81e303222b5c5af8b650a422c7c3db84d117fe170429987871faa2d8c5f74b658db22fca5b1c03520352cce27b8b3296bf2d7c2788c0296bf) (ReplayFast.packedGroup 6 0x20d61678eb690671ecc762480d859a3aaa3fbc7e9198a0c6c66347e9864e0c5466747e386560c7c794471f865e1c7a3dbc7b71f191ece3d987e90fc6228a3f4c7b307360b343f487730df63dfc819922f017215d49e5888502fa20323f4c46f22cd1ed60c286bc8f670ec41cd87a70f6610dc22587731efe48bc2ba86fb206602e416683af06f611443da883309c21fdc92382d70fd11fde0be87f69067131c26082cf003e00940be80ef0b6e0e623dac7a7075e1ecc21b87b50d160b3435e8f3a8f674e043d947b5a7020e6c3da87970ee6112c3d9c3b110691e9e3d9847d0fc61e9c45193810e4a20d23d3c7a70f65205662f84a518f91f9e43b8c7e8fc70b341688feb2556182a3dec17d10291c9616782cd107911f63de87e30f6611bc3f3844b092e1e5c23e847f10660eac3924833859e0b44406943311411f9e3d982cd0ee61bec7bf9033245e02e42ba925c8f7b1ecc1d587bc8c1711dc3054559859e0b342ac87c581520d623dec7bd0fc61d7c3d982cf059a0b4479b8f270f8a3cbc1a986791e6a101483288b08f8b1f8c166846f09021f1424b47bd8fc61d7c23782cf059a1f9c42f87bd20661bec38187730f82112c24b922f08fa11fc2ba939110ea45944068869106521d6167881b116a21a61c9817523f51ef616787e3059a217c79b846f01721ef41bb8d330aea168c2e58f8111811ef605c87e310be1ecc1668f370d1612e416784cb1fae0ddc699862d0aea168c2e58f33245e17f43de88a70da63bdc33485c290bf0eac3d9475f90be1294250875e90bf0b3479b8c31185e1f923f3c7b3059e0b343f3883d876e20f23f3c8bb08de1a2c25c84cb059a1f9c41a808f27023e7c31788a30f7e0ffc36a93408f4f0efc3d347e38fc61eca41fc0a90ab91e9e23987a68fc70e6c16682cf0fc60d5405387a708e620d49c08725114520d63f3808f10d11f9624f84a31f351f8e1cd82cd09021f8c3e2c7c50ee51f8e1cd82cd059e0d4c1aa846f092a1f8c41a85530e4a20fc3f288b2907f10ac45387e58746029c3f248358fc611bc24a839b106a1c94419483585aa10e445a4833914210cc45547e387360b3441a87e310661bec7bf92571f191f8e1cd82cd059e0d4c26582d1107e1f8c1d188a70aa641949ac8055029e3eb241fc39b059a0b3c41ec0a706a920d641a86fb1efe088a41ac39b10671f1c1689065228e4d623e2c6fb1efe40cc91780b927ad1ede7d8922e8f6b1bec7bf8f8d07ce3e2a3d9c80902fa220a3d3c2cd23d20dd42ba87a18172368a3cbc3e107c64aa23afc2cd1886311424e8f9a8e4b0b34168847707f24e441ba85f90aea22da38fc2cf059a0cd41918f2685bf0f9c16f4713808249aa377cedb081a371236cc56d0ade09222d3c31109ca144401b855a811703cc04545258c52412a16bc57b08ce1a3a0e0c669140105563349156826311d438f41058a3a1e0a005c053000e486490240078016001c5fb40d18c86107a01cce4d1741001e0e08a0f000d002e00387b7001614741cd851728f1002e068800b0a46001c3db81c120fa149422d845f0e4a00e408281a3145e287c183841e820b001c00587b7020a0e6c43a812390662f3a082c00b000e1edc29285190a36048c5fd4039800e1edc0828039180d041628c8534807300e42d182d7073607040038343288e04140aa40398b4600e2068c2d70736001c27b82cd0d121a1c21380d1026114d65f98c0f080a2fea098c39b000e13dc16b842728f22fec00384f705ae109c3db851700161494091cbf317d62f3c0988c0e80170b5c003800b069e2ffa005c6d90246001c3db81c120fa41c4292913917e604bc1ee825d0546116c154845f04f2188c5ff85110ac6107c2cb800b18422e4c63a86650cb90b5e5a182d7000e1edc29a852117e514d616b85350db22fca29ac2d717e6001c3db84f7059a149434482af08b611540c890310a321ecc5f58bcf00ba446460742d785e60e6c3448007059a1a1c27b80d116860b5c09180070f6e13e40e0852518062f445b5802f0a6a4d9c81f45358a1e301c9af922a85af048c0e080f918062f445b5412382462d0c0e0800720e215d415682a3046e0e6c29a82d7000e1edc0e0907d00a60b3422d82a908be06441c985b500da040405880ef2046510487a811c8a6b070400390710aea0ab4151823700720b5e0e0800720e20d0c062944683ff1084328413183da1ed2091c57502620e6c00387b7024607fc28c85de8247001c1cd87b70246001c1cd84f7059a1a1c0c892130bbd04c6041839b000e1edc16b86d90b4e14d41ad81308b4f16f45ff850f180d14d6287803885af020c1cd80070f6e148c2e0813106060d6a098c52503824da450e4039873651e2003c00707361e82003c2d703fe2ffc0038131007230b44978c3c807304c43d0803905ae14d4516403980720b5e0038bf280730b3c09887a100721494344868703220b5c27c84cf09ea169a2eac6670cda308a2d3c52301064da401a8b6717090b5e291808326d200e4269852505ae3f543c38b670a650b5e16786890d0e06446038bfb0a323c4426784f5181504c63d0803909a6148c29285bb09f60b5c2ea8bef16862fac9b480350b4e14cc7ea878d0dbe2fec5fa87692172302c0e0819109ea44fc09845a789f616ec2b387970b4d175616b8039000e30b45a7803509f6)) (q (ReplayFast.packedGroup 6 0x171e26084b90cb215743fa88170a563b922acc17d070600147db87fa89c7386c3fb41f5a646079c0fa8e8c859b383c65a81f11d350016012871f08d206140be80050fa1087e9db8772800b05f400285270ab2205a002c005004a1c7c240880d0736125c3b986fb09c61ddc3698185043e05f42938adb059a474c42885c70aea3f22271d1d31049087ea06821e858b0b1427181e52709087e012880d0736061410f47a38d6a154c340421f8e3e120410f477d886647722acc6af0f450b6e7cf843322d9087e23482db0efa1f2a002c80d000a005c10f86ab0bb2130425c8558843f001440680170bb2130425c821f0ab30eac2ad421f8ab2208200bc2c1056e1fda002c4b9002e001416082b7056606ec419820e800b061456d82cd000a1f1410f87df108a3f2435580bd0d26226468c8d048f8b0b3c16687c4906702a4410c005043d205606f824a901b06141c182cd059e2b6c699480989024772367c6cf0d1d1f9e15687e68e9f1d3c70544e39cae07a474d43838706201427185d10f45201616d88910fef05f429347f1999a335c18b8ce88fcf001c11947e5a39e47323e6c2bb23350e0e3e6800505b60e0c1d5889e870711ec34287cd000a0e0c1d58f9b02ce20223e6c4c709821f343f385b68f9b1f940028809059e0b343e647e5898e13042db87e7100a06143f3800510120b3c16687e506a91f9e167848d01da0e4a3f2c16122d20b6c3f282b505821aac41047e5898e12e41668adb06ea0ddc23d85a08f9b0d5426084b9059e0b3441f83528f971fc48ef88548f471e8c9b08cf08f7b001444147a7800e422234ec2bd0b2a1a723d1c3c709c711ec271475fa5ee46041f5471f8f7a222a377c24f0c091b062ca85ae8c170acc8c646058c3a170e15d82788b4f10346f5456b891650ca24ecfd1089511f63b98f7f08d50f7e012888b000a11f423d8890804b061c24e83df0792005c166802508e60dcc91e837489c70b348dd41b9840606e2250c17f01dd127627183b3090e12742538475059e0e4c2b584a0893b138c1d982cf059a0d5424e84c10972169c354883e8b4f138c1d984a1090e0b3c1c9856b8982131c2db80ed0a4f0b6c41044e3893a001426084b90ab636bc354821e893b0b3c16683df085b0ecc1a943df800a0624441421f85b6227a085c6350d0502be3778eb6803f12142104005815e007c085842d000a0b3416881631fd5042e16782d10b4e015200fc2cd106a007c1ef410988ea1214253401f893a00140858201106a078c72f920f059a1274002810b1d56080c706801f1daa078c271819f043e342c0848ada8217149c769401f86d60ebc1b3857500ae0b442b58463003e0e0c76b401f800a042c1b382d10aea015c293856b08c6121c244848d003e3b4a2d3c1610009007e18884c10972156c00f940d0315007e24e8005002e0c4467a8203003e168c41a81e3098e12e401485a10b86169c118908502b6058c37794228b870ad40c5456b898e12e434282a3055a001c11885a08a4f20d41668526893b0b3c75b82cd093a3b4c293c3171d55127616683df062212e4260855f002e007c00283c701550f7e76283131d550a16a0d87be800b0a1400283df063220321efc2cf1d6e0a1616682cf000a0b0c24e8311098212e41ef855b050a00dc89a87b310650f7e16682cf000a0f7c16185d905090b0e689832306720cbc795400587be00142b585d90a4e0b0a2b5c2cd059e0a12293c2cf059a1f94205c3150642332a1efc71f0ebd0b0e16782cd2769001618884c1059e0b3400282c328c61f9c66f42c3859e0b3400284c106221e9c18a832d0fce334a002c49d000a100c41983df0586182c43c42c38972130418882cd059e518c66f855b006e12e42608311059a0b3ca318cdf0ab6157c668800519ca102c67185e907be19643d384df05ea1d7c1cd8527093a23ac30587cb114e228c16188af08ce12443b98f7f05ae216442481c926ea084451e42c385860b44345847b0c0a118c3d183830d82169467043df859a0b3c1428ce30f4e0f9c64c83110972130416682cf28c6337c2ad80050cf20b3c6688ce5081a057464d40058fee338c305881511421e9c1ef849d1162119445987cd0972130418882cd059e518c66f855b09be1d7c1cd8cd10586120401b8fbb19ca1dc43bb85090bd21d9c36980050ad615a42e140058f0212c439d86c7000a0bfa40ac7f7059a0b3ca318cdf09721304188855b059e0b4424488149067182c2164815806e107a3fbc2cf0f4e0c54657442d925a22c421688a28fcf44d414247b3859e0b4472347a7859a32b224ec2cd059e23ac3d3871f0f660c541918b4909391f9666287e3865a334a3d9c7a70e3e0b3416788eb0f662d3424e47b38f4e1c7c16682cf11d640f424e47a7859a0b3c47585270ebe1276168849c8ebf0b3c166875f199233441898cd88ebf0b3c16687e3059e0b3479783191e85149e16782cd207a2d52250c48724450b6e3d387b3015f1d7c16782cd094202bc16d839b094a205418a8c5a89431d7c16782cd0a4e0e6c25287e7062a3172057c2cf059a0b443f280af093b128424e84628ebf0b3c16682d10ebe0e6c05784a3093e149c16d84628f670b3416787b310661fdc3d3883d064e3a9a41ec2cf1d691fde3d382cd06360c54754471f8e3e0b3c16687f6906720343d388330626) (q (ReplayFast.packedGroup 6 0x2eec5f5803320d204f413e8523000e117c33681f3007e083c7e98a1f23f2253201fc27d03e600cc0c98b1f09a204f45f7803f033e0684385900f2059067e13e81f3027a00cc0c98b1f033e2fbc8659069182609740ff8163172907fe01f81f30cda100c268868503fe18c41ee82dd0e663f548018787087e14dc24785b90d6d07fe33a845f08b62f320cfc00705461154154845f0bf209848aa827707f22aac1f28163171504f613e8937182609f40198bfb06422fcc199813d16c62fda09ec193163e13bc60184fb06660ce45f581ff0bf21754003813d0da62cec0f985310f0e1c1c0cf8365166d04f65f581ff0bf2175409e8bf683ff064c0ff8c1b122e308c1968b1f09e630520ffc19317f60c84199832d041607fc14a84cb163e1e9447b44cb89e613b461d429598d223d461f420b865a0ccc190819304162c7c14a84f316be31a214acad31279082e00286890d0e23dc62b8c5509e641320ffcbfb0cda0c8400384fb03fe23dc62b8bc1223607cc5c68531202640520ffcbfb0cda0ccc10581ff03262c7c09e8c6909e624f209ec007055a41a429084fb0a4604f47fb81e3274e14c43c5902502c60a5434282a9094a488435b4295800e0aa4151827503c6132c92c829510361fea265c2a924421c6a105c19306720c941988c79189a132c61a41ff83262d5c5b08321065a2d3c2658b4a806709f42918007055a0a8c154812303fe082c2e386d30a4e14d4019872516762d5c5b0832d1696446c1b1836504ea2ce45ae8b3704721c12392c007055a0a8c22d84550552117c19c8331178631e461a911b06c60d9413a8b8f18ea08e45b7870584be08844ed453598360ce45a3452794922cfa019c00705520a8c2fc82770a46082c091803316762d5c13083210a6a2d3c20e828913e900ce00382a9054617e413b812306720c945e18c4d0066203489985270e0a10743bf8cfb1751171e13e8523000e07fc105812305460aa42e3827d0246148c00381ff04161c9450f8c13055219d41458a068f6b15ec60147258e4a09f22eaca690baa306a392cbeb0cda2fea2acc0411e0d07a62ac81e91779156600381f303da2eda0ffc161000e09f4291820702460aa41448a070ab2304c13e872503fe1acc15482890246058c5fd8bcf170e2e7c56584310e2107fe1548289000e148c103812303fe068c506472584fa156460986b502c205f40038523040e048c154828903fe068c4a941ff88b6117c0ff455984fa148c60980070246081c0b0882b0ab220822e3c2770fea27e22acc0470552058414480070a46081c091845b0d0a117c2ac88250b8e108403980ab030e1ed22e3c2a9008e0a24343845508be195c25987248ab3148c00382a30552068c2ac82770cfe1fd4500455988be116c21180470ab2148c34484550d0a0aa488d91f5023a20cc4ee87df06ca171a419c073061e02ac26183b105a20de2415c27d02c2001c2918207024624dc410482588b6117c33a81ff962a07fa410c2a90512281a40dc68708aa1a1422f862f0c6213cc1fd41e983e607a45e9480d9836098463c47bd98ae098460b4725a17e431a293c2a90516306c2938bdc8a6b001c59d8b4705522cfc145852783ca27d213ecbff0e4a1a143438c130a4e205c22a845f04fa14d427483f917f6302c3fa8b4317de0f841978aaa8a6b1a1c34487bd0cf20aa429a81930516064c9af882a8a6b001434386890f7a19e43428527102e116c22f8a83099e107c28a87f50a6a4d7c4fe47bd800a512c3de427d8d0a304c13e880d0a9623e2406c45f0d0a1a1c293881708aa09f427483f90ac617645fd8c0b17ee1fd45f78b4307c20cd4555427d800a001c344868704f9149e00280070d121a1c15182a904ee499c33d827d84fa2a0c26785150a4e08142b145278a7e149a13ec4c304f9201622f845b08460aa41468b9f100a2fea3fac00717d62eec1308c0a8e4b2ffc60980070d0e0a8c34282a902c2058c13a87f50082041c67a82890e4a20343fd88178cf63432406c45f08b6108c00382a9054609d45fd82a905122e7c402cc0f08122a6a3fac0070546304c34482ad08aa1a1422f82310fee1fd23fdc0070ff62ef45e2826317011fee81a826104ca2e223fbc4e50f891fd61bd837909d2011c86385d9094a30a41fe47df800e2eec5b5822118051f464dd89850f974e044d847c58ba616823dec54321a91ece0038bc704be2e5a392c679098d1c7e02f83231a611c6e25286548da72c3c19b833918c1171e5ff8bf7063a2fca2acc007055a0a8c11883710fcd149e2b185cd0bb251e2271c5110c99132e2798b1e898f1a1c9aa44c18966193225cc005046e08cc0588ffa87bf0014108824f1f224abc0b588270c0e00aca18871a87070a9414f827485a3001405f9454859f0014278809e805300140428008804b17ac9f14005804a1c9400287bc804b00144028685004a062c0b383df10b9005e31c8f98800b06140be8005002e1aac2934005903619640028383005218e416782d126ea1ecc43e42d18982138c25c86590aba34ea167c0290706131c26084b9059e132c0be92b10c76475c42d402982fa1fec2ac865909c6001415a802507060844168937527d2171c35b86850052303415840298052132c972825a8b8f196426084cb0c9d0b460be865909c6171c7fa84c1059e132c16880550c99) (ReplayFast.packedGroup 6 0x30346048b9d0a1217a431e4457842210fc38082b3030609ac15880850fd2221c0d2816708ae0d941ac8c370b0a25323f4c07900fe091222bc211087e1c04159818304d60ac4042845706e6221c0d8804906b604bc863443f8b3a10fa29dc2c30a761fa440ec40b19890b36166871703e6437238bcc9f0c4307dc702443f830615d402b8f8f05663ea402487a483070acc16082a90d0a1a1c1568007006609dc13a843f0fce08c427681830c5a0dc433d836b0e2d060e15982a9000e09d4156843f0462181c13b87e709da047c2fc82c100661a2434386850c460fdc094844510ba1adc0c184a508aa4aa440e4455837214642878352887f062415982a9000e09d413b8689055a1a1c22a8685058221a401c8249048a071421f84f30c420dcc2e886b690d30aa4159800704ee17e413a86890d0a0b0443486b7185247d431087df10ee001c3448687040e4b4c0e681b890ef047c342887702c64da243bd2a913d121a615982c10d6a21a243ac249233e0382434c2b30552001c13a811f04ee00cc343868502c604bc316926709da4a1c9b487df13ce27a48c989e090bf081c162882290bb001c15687e70462172c222485b89124d6a42ccd7b1aaa101c6bb48558432357a428c3b106f121262188845873e112a41fc4e71fb905461eb8151084520f62349142906b11ec660868502ce123480b83d1072e0e4c41a851907de1a8a41ac397072614649c8483386020152167c211048a3e9c1678230906311d4415c3b321a1209637d8f7f1f1a3e54346475f88da04843af4229845208b415848218146026c0154811a14641923a5c31d074a1d2c872400581620124002480da0e245641bb47fb84f641c49e547bd8a1e444228cc56d0a3206e23d9d01907e618d2045c059005e022a3bdc465092918f63bd840d0c79001600291528f4b00148064725800a498a38dc00523291c2e00292c68e0b0014a2046d3800a50d2367c00524ed183e002860e8bab001487a40b7800a02da2e3c005232d16ae00293bc8b0300149bf4535800a4ada298c0052425149e002937089b3001486f44d1800a4a42070c00501c1133e0029274899700147004483800a4a2a22dc005246111160028810810b0014042409f800a027a21fc00518090bde00285aa85bb00149124295800a3fb213ec0050b01082e00291fc83ff00148f341d9800a41520e2c0052099070e0028fcc83730014267402b800a00aa0d1c07306860c3c5bc8426827b01140dc410588ce120434c8494819b119c24086ce807f12043d74039809244da019c27d0d1200cc0c9803f0072068c2ea810503fd00e606681e317f600fc09e803304fa148c0e180390cfe28c40f1845b03b21ce41c9936900e207120ecc1e308b60e641c8807726ae037c83a9368807300140f181930a46001c34486870546116c34282a909e6446c58f904d099e09d427c863507ba00e403d839126d2071602384828073001c22d845508be00e40f98bbf1c9a2e6201cc039182d070e01f80070d0e0a8c34282a9038613cc88d82750c5d070e002803f027a001c15482a304ee2ac43fd80510066064c0e181c500f63e1a0e2c13d055207141468ad8838b04f422d80cd03c600cc343845f1f8a44948b489b88387001401f813d000e0aa4151827715621fec0288033032600840ae937113710376717828d03b1033601f80330326033458f84f3027a09f42ea800705520a8c13b852301ba19fc55887fb08be41a422d815d0845037613e803f0066064c0668b1f09e6175400382a9054609dc834813d083a037455886471fce45a44c240dd83262c7c27987f4819b00145fd803f027a00cc0c9827d0a46001c344868708b6115422f81ff03862efc27f820b01ba09740e2851f099e1e0c26887fb20be1e1481480cd10622e640af8b3a838b117c003845b08aa2efc10586870d0a107c58c867f09e618d41ee81c5088903760198bfb0386117c003845b08aa2efc105827d03fe00fc09e852305460aa414a8639083e2c6455680dd0cfd0a56002803317f6070c22f800708b611545df820b04fa07fc09e81930d121a1c5e3851f099e134417b420b800e100c2028407178e2cbc5cc41c3800a00cc01f813d0326001c344868705460aa40e184f32236133c13a820b13f2074454c420b800a09f426c803303fe04f43438689032600fc0e184f3099e446c28f8bfb04160a5420282f6852b305c12f8b8c84171ecc61241c3800a09f401981ff007e04f40c985230d121a1c0e184ef099e147c33f8a1f03a22b620e1c00705520a8c13b827d09b200cc0ff8bfb027a148c0e18c2118a6321c27f905f04c21e1c3c28ab10e0e40a433f81a1019a00045d682fd08062cba0e1c27d09b200cc0ff8bfb027a070c3de87fb09fe417c3c2878d20521b7c066820b02ba2e82105c26116d22ebc0af8b608387001c15482a304ee09f401981ff027a2ac40e187e71481070e09e86851566304c2bd8aaf0d6a2a7201fcbfb027a00cc13e8c13007e067c26c81ff0386305461681f309fe417c3c387850f1a1c1c81486df202a03345b48b8b1746057c5a541c383862faa0ffc68708b6117c32c8fc50345070e26c868708b6117c33681f322aa07fc14a8b7d18ae070c105429589b22d3c82f81c30f0d082e3c38f0318b219d47e241ff83e6432c0b18b86833f001c5dd403f800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c4384015832a0054011801d108603243ed80bd0fa507a60f48194845f06540c98e6503ca3a820cac7eb032606443ea820502c605840ca870b045e1f542228193032208140b182750152065443584bb099a18bc77888ad1dba1fb4367843d10d90656457886b088a065415e86550d751c2e96987d48cab22bc3ea8445032a0af4435870a832b22bc43587d5088a06540cb92e10aea015c7d488010caa1c2e38586bc915f1f54a2580a900661fca456c1911d4a29546c1482d911a17fc43047d58faa20b23f2c2bb0c6507d68e687e51ece0cc466e41ef83ea4c8c70181ef1c9d22ae24088a9874615fa453c1a90b5d228e1e7848906160342450d2a5137502de35582b7016d227e2f1856d0bc90cf629680890679226e1068045040d226614082b0912f09548d7489580fe218a448cb7920d1222e3208257051922161e890169107018498e40378cfa00dc3414881806a0cbc83d487d8456089c1414879846a41f41bb486f8c8e4f42434c477249908a6003822885bf00f416f440b8646102a433c00712512196003912690c7001c85e485f8b923ee20a8c48b02a1149615d85248fcf11ec660413d89d604f2151c2a30fcd214e2c5924e8b8f467c2e3471b8a621c6a426c2a728bd212e27293fc89070ab4241484787622de4714816b02d20c34168802b05da409a420c2570bed20ee1cf83a3143920de1e78832905312249e3482387a60fea408c0c525fd200634293f88ffb43f41c947f390ce0072360c2bd0d811fae43c84448fbf009c04747d987461f5e24091da8fa7064c0c88cf71a06079468247cf8602204213ac19703220ae413a47b588622dc2387c0b91ffd09ce15c82728e030f343af463d823e4c622d0cfcf1801140e21c877a8993355c6f582651b4d12b642d83da888b00741b5c8710326065c8358800845f3a9432c81930322373c7348e191b06019c12f803b0e1e455c2568ef283d3064c0c88e190a063a9207ac57b073a1ec200ec01d06d603d40f48189030a111401984bb099a1a1431784c9002a008c06487df017a16845b983c11fae08ba222c4bb099a1a1431781910fd61f5c5e28033191e066c35b87010fa507a61b584bb099a007434280f50c5e111460540f586d600741518685099212ec16086b50b4218f407a92d30fe607a441d463d899212ec34285a1099a205c3da86850fea18f460147b58fea21021b5c01d0546065c0c8836b0f6a0b0433d82768f6b00741518685032e064413a812f26c50dae00e82a30d0a03d4969883b04e7065c0c892ad04ed07a63da883681eb064c0c881e917fd00760ca8197003a0adc139401d86d603d42ba801d0fb2214c23782b310820a840c882bf0f9e21ac426938110d2211c3b9847706f22de41cd884b08fe125a3f9c1930322217a3ecc36b0fb200760ca801d032e0ac43e780088fb30afc1b580f50f9e34540c882211c311f3e00a8023020e03221b5c0f506d6512c0c981910f9e45e441147cfa896005401187d50f9e1f640c280c88f9f064c0c882210f9d1f660c981911a06324c0f38cf68fab05f43f9436b832a065c15f82738562061443e422f845e23144378601115908be13988650bfa21b207ac0571f5203d4117818502c2218c3ec422f856608bc1b58191032606143ea819b0f9f327c3e2ce0503d637d2348ce051956079c72b436b830a1f5a139c5ff0c0622a2117c273045e02940be87ce84e7064c0c88205045f06143e940f580ae3ea426484bb110216841d78881002a008c07880c90566064c0c880f5289608bc67b8d031a0a0794414883b04c21a42117d44b03260644139874f01f232ac64f81e5194903d626484bb0b420dac0788015003a02ac01180c9056612ec0c98195099a0afc0b1817d1fae18d482d80f5045e48749f540f5832203d21b5c4c90976168400a802301e20324159801d099a0644969836b0f8a1554317817d02c603bc11780f58ffa03d47058c271d2d03d688780f5184e3412117c015004603c40648cef1a9e08ba440c2bf1dd921f600a801d004603240044867832a065c15a92e120da0ac23f6c8b910ce17fc45e47eb8fd61fb42ff87d690f3167c15e92e090ef0ad42cb92e08fd3121c3f4486b831221aa434cf7f0df621a2435c17f100121a694193ba90c7064c0cb828890bb00cc80b484f890e348a3f4c6b31a451c2e2aa92d28803053c20047018aae4b4a367c89710c617fc44d463d90de15ec43544cf8d7e3f62222c84f108217fc429443f8cf215721b5c193032a4b4c2e4824684e702f4411422f817a213a0d7c0a1034e08120c1c62921f5027e0e486c8810b027c4138183255e084415982a70c0e1114160827304f209d40d2914f010a221c0c883df0b0a06ba0d8c45d08c2107a0d7c1671291027e0d781831f1e0acc7d48211013e1c040d8804b0f49027e0d78211056649940c18fa904e64abc117827b09da0304063837106d6162c3678445099e221c3f4809f0a1e1b2c1ab9037058a038429d894c835f060c7c88f8f04220acc7ce8231035e10fc38580e52275138627087728a13167c35b44579fa63eda21fc2b3042208c40c1910109e249947d485ab1fe201dc7db42738422060c15982732526209c158427383064abc10882b305820124222843f0e0206c40d2826b04e60ac404287e908ae18242e68311205e196433c815d17e2) (ReplayFast.packedGroup 6 0x2c1457b941d0509207e35992a290330b8c1b940158d0e2dea006c015001912c600a84b08d87005436148178b2e4c22407d01f23163ffa403d01f100e3ffa405c1670b2e0ae410891c72202499415180c704164abc43a4807a8a2462a401ce2b07a609d23ffc2d307d11fce3188ed8850b0a148b247e187361e0a3d0cfaf0ee51e064b188a9139108ee11d93608ec345947e785028e931654246868502ce3e8c23d9245075e51ac80c84f307e6031c13e84d1218e0c0c87946f9923a05f446b46c5a62a062a227c0b924a50b2e1d592f08593059c5bc4223879e1e020c0c3ab0f050256052810c802b06041118479002a200c3b0846905960b242408095089e1c0c362817d103210f40b88807023e47b2362c01510061b140be88188d8b200c3b0846905960b248f78773180205f44074223900605f40c080150ec2120423482cb05921d243df80951032207c21e86f91f16201c08f925a830300544018761090211a416582c9012a05f43ff401590d6200c3b0848108d20b2c164809502fa205c401818102fa005443582cb05921d842348481012a1e843f9401590061aac34085410029060616482cb0ec211a424087490f7e0604917885683031d84240846905960b243a487bf030217e47c588570aea200c35582b70d4106062ba880303021aac864418190d6200c3b0846905960b2424087490f7e113c38191ef0ee6060443686b520b600dc4498223113906064018761090211a416582c923de1dcc24b87490f7e113c38183a303023e2c362880b02f61f82436c2c905961d8423484810e921efc227870323de1dcc4528223118521ae4018761090211a416582c923de1dcc24b839b0e921efc22787031b4a05cc05c88570d1e15d43ca4857903e05f4401c80310e64a6c42b48618a921792227c76108d20b2c1648481089d204e95e90670c3a06e4321867c8f3b190c31f802a8ec31d844098888852b1a140b3879d075e491423d859308c60dcc1ea83d7009a09f414a46f985960b2437c48138ec2204a423c5f92319210e2cd86a2902705f440947d388ee1f4a41ac30107564d22416c0a10b2202640114821875647c2002c3cf10b6482c0028fd6902f202c21b88068fff1ffc4054805861a01523ffc43910311fd618181968fe7203c215880a8fdf4ffc1a982e304f9160606f85808b43119c2d08f9e8fdb405c1e982728fd70d3c7a547db80e649f42134181903e06043f747d58a5219ba37ccf8d08de1be23e9d0d3079e05ac0b487a5029a0c348ba47a5838642c401143c5878a11cc2c986ad248a51ac34d804d1f111e8632387fe8ebf18043af4783a3e215d43d08fd68f030c042b54761831205fc401419185c247c40c8859924be146238dc2b320a11c2e0d4854b041d1c1612793ab03fe44320bcc0e102f11b4e3698f3d06323d52369c331064a3cb22e1c24f0b851776108820b0bba197a32ec3ad209119562c3802a8c1f01e482b45e988ea1a8a112c225157e2c943018b348b4b011c1a784e916f2431a163d21523720724152863927be091a135c5971f8d079e7d186bc827b079c382867b0a22145432c813d1cce399472f8e5704d635a209ec1e70e0a19ec369851109f2196409e8d811d463b6c77783e503d6393465e81611b9904f638281e70cf6196409e806b1ae63a6475083e50ec104f60f387050cf61b4c27c865903ca07ac30782c70b4a383409e915b049e513a2d2c06b21361d0c38a81c6858f32ec6598c9704d70f94131865c83cf1c1433d86d30a22145427c86590e3601ac3d281e703d6183c147815f1976195465941e78f4a1c1438d818f058e19ec36985430a1e12cc27c878319563a7c5f48e991d42079c85685e91c0a1cec385927904d616943c084db04523a723c1c5110a2a1e0a3d2c71b0da6144475185110a2a07ac3c18cbc8e37144428a8e670e0a19ec36985410a22145425986591cae1c6c3c1c15f051e183a38dcca500be1c6c7328e5f24760f741f0913905d11c6e0f88dfd00be07c43b08dff07ba0f846fc8051218d1c2e02784988e0b144c28a86d30e161c14657470b8da619ec28885150a263a5472d81e51c12183c09e915b051e093c15c815f04f11c1674a81eb1cb51b4e2a185411422150c2a089e48d9f121c1d683908c1f15043078ac48cab1014867909a8c1f15040be89948bab0e8c8ed41a184ca4c7c0d045ab88a60de205bc5110cf2156a00ac015016d160600a8846800b00540024535802a20d2298c0151041146600a851888ab005422a43df802a0f7a25cc01509710b4600a82d08a4f00543d244d9802a2a0a268c0150e35133600a92608987005438244bb802a1b4a22dc0150c1d111600a8a7686d700542ea42f7802a16aa16ec0150b010a5600a853484fb00542984277802a149a13ac01509b109ce00a84d081c30054070422f802a116a105c01505ed07fe00a82dc83d3005490f41c3802a0a520dcc01504f9065e00a820a832b00540ff4193802a1e0a0c8c015038500ae00a81b880470054015401d802a15b428b838f24c1005600a818506d500560f48015032606540c882c503c6130c25d8197003a0ad443b855d0cf219ec13b87f326be1fd40b08804803b00543f5888f04e61fac44781e9032606540c882c5099a218440b801d111a20b4148822f1c4500760c9819503220b140f481970cf2)) (q (ReplayFast.packedGroup 6 0x7d401687490c620ebc24786bb11ea0b241cf8f6c83eb123c0fa818a85df0ebc24483010aa61fbc41a41f5805a05240fa830d05de191c7f78a7a85df165c0a491c3118a26f40638c4685932bb454e938115e907d61d7859709120e4c02a80e901c60f5c01180c722ee21e20f7c48900661f4a016c02d091e07bc111818a83df123c0c581a180660b22016c48f005a062c18081490ad610941ea83d7106a216c28b899904e505467bf88d6805b00b40a881a1124e4d843188f77208a24c448681e7a70225020d0c151091e1afa0a8c48f031605449b0802d258a240447e938112090546247818b0292123c0f34061818e0af42cf8fa308f63f2497d82ef047218cc1559018805b123c0c58937091200b421083d508c2117c229842500c20684459899902a2145c41a41a189120e6488e8fac82a34b1449b8489005a10841ea842500c22524201899909f2145c288851f150a4d240a883630da6010c02282c52842366474282f11bd9054606392cb008e50847a78ce7064a3dca016c48f03160c04186830b00c224dc4a492c5005a26f40a881a1096e1b942ad90c7150a3f941c0816303e90686186802d137a05442448301006624f41eb92c5061625240308937118206841c0864f150a09541cf811d1ec6058c0f78cdd06de0cbc75941ef86ee44e411a41a1a23a193a016d2c502ce0c04019830b00c224dc4a493610912031c4ca8413136212dc2f386490ab63f9c7f28381005a3064542839f1ec622dc79b402d805a18c41bb9139008e01440f78a85073e3d8c7b48d931c163db421e843709ba06824d8c30b13623f92030c937091e01840c5848908420f5c9ff88af04ee266622988c1018e3f9496593f713310186247818b091e252449b89b3060200cc18688af09124b144de8151127a191c31f9059139a0da41b78fe5071a214c0158061150a0e7c6f28f631d023c2c79b8f6700ce2db24e6c8af061a26f40a8863f11820c044e6837707023f924e6cf89218e018434149bd84e622724d9c8af132a18fc4d88fe5031526c646080c707020e341bb899990a60bbc0154995818e12244628423127e0f5417788c100560de41bf88529293123c49b81e70d7d24f60b493b283cf079c21288af0912079c21183d51182118446291c306020c34019893d113a09d41c088b31d960de249ec93d0315079e33a81e6927f2314211837b07aa230249ec0c70912059c35e859f1f463f248829098926f123c94a4843857a1864421492f919a23549c088de913b22740608022925b085411b49298bb2398248ec3b525e5245e42b89c291ef2a3c21c8a8691eb23d45538b110c062bf247ad061155217f454f48eb91a610dc46a48d7923624942358906918b114c88348c391aa10e446e48c18b3a162c015489d913a008a45ec211046122ee1ba8c6706f122e6127864b0e4922de1968f66916b001c9a548b384e60f5c3cc8054916315042a6802a915f0c2c3218424915b0f5421147f1a28a19fa375c44b0dd603fa369c6d30fe122965bc9253006522760ec900691270f542fb42e785ce0152447c14f2219202e0a6880a911b16547d3480184aa200243ac9a5087226b2439c3cf08ee424a42bc6030bfa263a405c14300451b1e358936105091b060be85da8d630a142ed86b110e61b0414285db0df21abc0be88750902476c4b146c1850a176c360817d010a084415b89990b3e3e8c0fd937522be1644697814b09711b0642b85da8d3b07249f145db8d8e176a306c1d5099514e615e85388037006c18745db8bb62c022eec6a7057a165434e8b450c1a177216ed01905b917be0c58fa30d8213d415e85931f4e012c10881671016444c400912d0bde082c444c8530055176e44482850df211ec2c98481111e294c8ed91dd07360e7c1b98aef111a154c17186a70d36176c306827c911f1d244d3488d960a507421e82e115dd22265808b030df20e8c14286f9090211a48ed849714a61dcc15e86fb26c2167c7d186bf1a92187457b92f71541003637a800c90ef166c2c4802a8f034f4c8194285850a27340be8b07050b0a140c4878090e312dc88444198cfa00dc20c868290d715d49654781850a1b1e0bf89a68bc320b4901428590d60a1443986c70df21e0443b839b073e222437c817d090216c443885e124e62232438c6f9111a4a9469585f90aea177c44788930ec221c2449cb19157a47c49c08b20911f4f04013488d94da297c3b0878314c9222643b839b0df20e7c35a85b12612178c2ba85531a56297a43bc6f908ce05f424084970ee61bec92389628f031b1c04287810736084415a859704d608cc06385b122063c3c7db4781856a120423387a1092d1b1e43986f910ee05f43c044b18d8e12c23c0c4810f0121de23382b502fa12047d78773092e21d61d189c8850b21ac43a887716021be458182851156294a142cb010df22c0c1d18b0508ce0a145508fa10f7e1ca48b34285850a119c15c812f0902125c3b98f7f1f16211c564487590d621d443bd2c9031521d6435818b16061be443a923514a521d60b38b010df22c0c1d184670d7a120424b87730df63dfc7c68f8b023e17e443a8aa108d62bdc91f803715dd21d61178ac890e705f44e34871937a1e0c4d94795875e49543ca486d8df64a3a382c2b902ce093c0a39335257e130c382486b9512215e0be8976850b) (q (ReplayFast.packedGroup 6 0x16bc12c802d056a00cc050809902c2058c44e816907ae122402a846306160d9c1b481a88b5f216c12c83af004a115c2448399070e423c28d93250bed08561528215051a1516324802a89d70f5427544d1841e08142a28ff289870a3c1468255039e227222bcfe70b5d09660168025056a115c357859722ee1344060880b04b2130c2dbc0990b6d130e247802d0b2e45dc26880c110161abc012870b02ca1f7c26186310266192441c42598b2e45dc060880b0d4a02640b1889d126246bc372825909851a968bb80c11016059435288bf034a478ca1490431fce20fc21244d1992a08d41bb80a92271095e372828904ae1342352c0c7113a24c41028007044e0452304c8d7083d054e0a9889683b33e8c35b41a9846a08dc0d281a9054a076445b811c8bef3fcc0a845af94ba054222bc02d004a0ad424784890a820c04185830d072e16bc22b814f014216de0b188971139115e8478457008222741eb91c088af423c0198c4f08ae212c0d18161127d16be0198c95018e227449e847b0d6d1506244839289d719244204457989e08d411b81a5034e06a40ec88b723810546106815104090e1e106820509d6244a104c2090d963fca174c9c31f3e2712012c02527d200b2167ccb31d3207ac72f42c99d323b4c0f68e5e8447088c76c42a38d0e230415141f58616143c9a440e5875623048f8408980ee01b41064025804a0224068c489060220d41d593ff0b660bdc45882e306a50226012802d056a0224068848906024ffc072806d26ba23040b088ae81cb009404480d1060200b435a82b5106a0eac1ad86790a8224b42db40d182fa00b2044c85b004b00b415a8033004a02241088085040607d416782c901ca0e1c244926f01a2118446b42cf8422191c0a791c302ca09d4024940681cb00b401280890d6a00cc15a820303ea0b24072817d091217dc9ff82cf04864d22167cfb70e9e398427582f685930e3422b40e5805a1ad4019802501120ad410181f510761aac234817d0902125c3b9808504220ad424480e51f6e49bc7e984b30c86228c28a87ee81cb03942448211071a16d42d993ff00562414164816522ea04543d642c99016012c9f289548407084444380ab008a4d1a0facff1010a08440fa837f091207743e9913b117e05340b241f5a06e32540fa864703ba053c8e1931102ca012438641f5a06e084489d8fd3059d02260128033005a1aac35a82c902fa4f6c9a991b3091225142fb820307021f4c7308679125a107c0fa922906c60ba42d78609011232ca304c13d136d16be4bf879712e9080e9ed91b31cc21d3c10184eb22524d22164c025005a1ad424482c90cf2080c8e18399238a144c44e855f2452031c9ec42c9805a1ad4012817d27b60b241cd803309121f4c4a291b3056a39841628083008a511c0558399029a22bc2db80b912e629f421b86ea859300b435a80250592080c87f42c9805a1ad401293db236600cc2d7883b059239822d7c02d0d6a00940be93db236600cc24487d305923b1473089ef086e25ca167c14d264d0b2624487d321fe0e4c7af908d00e6109c28c82c90155080e7af8608804b00b415a80250422080c7d982cf018e0304405827507ae1224352842305ee214c3ce42cf856a3ecc7e388bd0b16069c3ce91c304e9080e1088033056a3fc481b851b0396080c06380c1113a202c08a86a502ca230438485ae8407084445e82cf200e069c3528022804b00b401982b5004a1d24036817d2812411c9ae80ef1d9624147ce82310b1605ac10181fd0f3a100433f914505611d2601280a101322274016817d02c6050c1eb811d04aa25ba2fbc3a3073e26da012c02d00661aac012817d09121f4c2fb867b0cf224b449b897f12ea4e044b645f782fa5144a0482b523c6083c106813300ee351c0b280290fe20ac2012c02d0d6a0ad401286790bee031c060880b084a470c186889c8bef150c2a786790cf616dc42991c3005647141ea85f704ae22743a481ae804b00cc15a91e3041e083497381a9004a0304113880b02ca045444e8133039e01fc8ba842508ba22ca08ac1690229009610781a9041a478c01986ab0d6a0ad46278b79004a12247f388790732190c2db4937834a4a247ce49319fce416421247f1829e07843f8410ba1b2042a496cecb00ea0c34212490d91620d6a482c23709e208c2480d019279923f600a88c08b6f42342db88c1125923d617b8fb691af117c50982b091734d6401948798cfe13d43f740258912191c33f87ef0c6a0c340128879111522de1ea8a13257e00aa459c79d0be64afa43cc15303b222623f7d4050cfd1d267f386790a2a504c21246e58a964fc2369c339065a331a016c6d30059055e2408760805b123c016818b02ae29ea369c48f25a9060e23c81828bcf0ae47cb45a9927a09d22b5c45306e505660ac81531139071615582151172071484244c38912134413e830b03411136226850282af447426182b9049e055c8d78e5d04ed13e621e898e89bb269497b898287cf031c44e42f185da0b260638376844735ec1f38eaa83eb4b3411a415189d6156a016c48f031600b4111848f02a2062a0d0c3af072105460d0802c807f248c21e8918805b0e1401683af0b2e12240b3803f060220d42d485ad029215ac212845308be2064266403f805a1d2423481f505920544493803e8593) (ReplayFast.packedGroup 6 0x1c3614e8288824f095409391848e17093c933855d269a144436446e582f606144d446cd83362542267c2bb1e4a133a365c21706d51b1e34993a88d5f08948db46a5812e008a324c1250256008a307c3cd085e1d7a304c60f072d17de2528f0484db09b432f45f39e623d741978cda8b370af42cd88a68bbb16d429083810495175e10888008ba3507c161881c8b6f32d4756832f1da516be10b802282df05bc3ac45a9842e41422c2c0e108511596152829f04f10b9e31d8ace845f08bc15782e68a8b037c2d8839522060f7c125421f843e112a030c0df00c115069ac89b8867b0e8419e4509807a4332016d08d005909be13788b489bf0d0c3f544d18d4e204a261c687110912e633681a889330af44464493a636177222bc0250d8d11561a187da885308448af43fb8cee20fa1efd21911290b7e26f82de86d313cc3d943678ada11520aac1f302a90b9e15c83de84af11a424941a983e64312075c2bd0b2a1a8a068c2bb032a1a7a030c3b7259d00b67af8518804b00b415a82c1005a0b9c2478025056a08442cb823304d6031c35a85b1075e018413a8fb70bbe03ac0b48862804b00b4173808504220ad42478489004a1adc0d480610d0a11ec0fd80eb127a12e2012c489004a00b4173808502fa1aac068803304ad09663b98f7f04b10c26289841e860f196c7b742e7804a00b40be88ca84e736540f68d6c84b345f443642578fa624ba11ac64927c5085697b88cc83fb350407b8cb283b307b438841d3829a2012012c02d004a4fa20e8c2150849072e044855c838b152c01540778ada143c5da4025805a0ad403b8211010a00941358597018e08cc0e28fb71e1e0ebc88141c580ee16c4012c48f005a009403b8061010a084415a86b70d0a11ec0fd8fe1036312242d440619fe240dc28d82a3010a084424485b10fa61adc030847b03f624f40e5889c8353165c284415983a640da040c601138901de04083ab00ed0226183851108490206016807701020c0424482b5011201b40be8161072242ac9ae41198b9a122448e408180ee0c0404088350b9a0d6a040c0770102009424786b7060220d47d1914f06b50226180854080ef00b40408119011200cc012848902b21abc2b1901d08f602c4063893d04e6008c03b88e682b304640d4839b005a02040448025056a123c35b87df0bae05f49ae815900ee24a20d4c489010200cc0d4859f203a3e8c23d8373018e1f4c7c441a983520e7c247802d0102046404480250d6e1f7c24482b502fa51444f681b1059a39848bf93ae8363174c2e68499186608d20d4c48f005a020408c8089004a1adc3ef848902b2518489287390721069625b85648233020408c8161034a06a42eb85d105ce2fb4a2382348353069408c808102c212240198025091e158c3e981a90d6e3e8c80e923917da01c48e28805084a0b148468f5f08c2423c11390e88353020408c8489006606943e980250ac6058424786b71f46407491c8bed06ca27b48e28425186e42347af908f0c66071487441a5810204640b08025264e449403994470156010411a85970ac60b1441d8ec513e210f44f6411981020094016848f034a1abc3ef8119073617440ac8929224a475a0acc469090227c424b87731efe27ac8d889f2823306940198081192a04641cf89ed035212242c28e61059a44948d990a3029e21f42144119834a020474b811928c20564892936b1d8d04660d281190353173495d411981023a5c01281191d8d0696016848900660204012848f0d6e40747d1847b018e03043e9893d1016069444e9125236647148468f5f0c660714366871a834b031c060889d1016500a0acc1f7196104664f8866d1d8902260be9352810300b401282b5091e0204044806d02fa02a40b09409208e4d747658033189e3e7411881fd02320054147864b04ae21dc35b411991ae0692044c081005a00942478089023207bc2ab8151876a4f7208cc17d079e0ad408c814f27a2201435b86490c9621dc9ae411982fa51441e782b503de20cc832807510164d0c9ae8ecb09a205ac7ce811904510226040802d004a0ad4247817d091205442cb935d00f202242e681a082a35024a288151106a0c040ac814f04b20594a18813282b31224a04945106121cf48479343285206c4304415182a2053c0e8825882a3115c0d48151036244bc635815901110546019836700ee0544a1491e503b10d9ea0485f71d96402c25f8f9d22c10c260b28425026631aca1442598a124d7210ac3d50c9d074603b808914c205420d4c48908ae06a403b8387072106a622b85f70722146c1c341a58912108c40285f326ed05662888150810302040548033010206940508099113a05a45bc4043808e010c1fd406f80de01cc8ba4081834a00b401282b5091e02040d485970e1645dc0ac84c30c92192c10a802b046e214c06085cd02ca481c0e141a98d6e1a140d3c4890fa502062478025034a02041d7848f004a069404081a7079e3254060880b02ca20140e140818102313c4524081818e0304405816503860204184845681031094040851f267e07620d3c00f034e083c97e8204834b06a40d2814f014216da0d2c85b03520964012848f029e06942cb85d90ba21c2c8bb820d10a6130c0e88544834b00cc244814f02ca1adc23d859f127a45dc44e8133034a46420d4c5af0152)))) (q (q (ReplayFast.packedGroup 6 0x157425b862709ca193c4628b4082573f4c15681d7084a07449c4933f08a2094c5984125891e004403d83990d0a1ea410c815d025604bc09280ed004e194435884bb0b5e272ca1b80af060a158a03dc48f00221ea40c582c1091e00443d48399004e03b40ca816500f61f740c1814d04ae0b3c73093c3205e092c1c1846901961ebc24d88c2859f3f4c39a85150a360b341cd907106b20b0c493848123b6257a12bc02701da50dc9e1934d059d0656342824f22f64634718870b2756185473080290c1903b61cc848f00221ea4284402787321a1424780110f52009c076812f0432095a076c399004e0594008848101da06540c182578ac2095a1c1c39b0496091c13a82a50706159402586c70d2a0de228dcfd30e6a146c9a44561929e10e44a94195891e00443d4807a81db0594342848f0f52093c292918d1c62053c9d591490c2a41c438580ed0ea60d742b0819509960e04417908318fa2dd4474456183aa14743644509a5ba062a1ccc48f00221ea40bb802719090b7e2fc8698855b3f4c3f1873480f71d24850825100f503b6161835901d90866127917b0432192203dc74902b64284a16807b2181095e2408a0b11c627741d18256849b499c2b0421982d616a2013c011091e1ea40bb8027058105de2478011031504fe127910d22f60a240ea918d1c624eac2f580070052132a008c17b002103b650d88e523ba277a008d29b02ee05f40b3848f002203b48b493172592058435e813f2602093417b861121b209ec2b292eb10ca091209fd169028a04fc9649317258a12340768167075247ac2d782a5053e0ab410b82190706159430393ab204647d434f8ff906ee16d42ee936e819f0b7c7ef8508802305f400881e322d24b1498b81610bb6194423f824d019e4bac13d836b035a24cc17b80b91a7a507430e40cfa58a03b40bb817d0c2e033a126d169028a4b1424680ed072e0e641d5906920ae3e0c365824c819f176c23f848f0d76507430e8d4d19ce03cc067808a8c3b11a424a85278ee61bec0b94011802203b48b4813f028a47ac14f8852802305dc0be848f0d7603b48b492c5262e4b2409f81450db216bc89d8011054a0a7c1c1860720e24b2c3ca941d1db905de34282bb02ee093c0a3917b21de0a2410b81d50c9221420bbc1770c3a21b49759169262e0dac30293010a4e24ca436c1770c3a0aec0769169027e05144294177a59205f424786bf258a1dbc15d868502ed21ae6e78edd08123bca00bc135002d218e8b2899690c3085c06a80bf200d20767e98bd88fc7147c21245d181be216a205c3ab06b5095e40e82568587507c2e882c308161f8a371c31f1e951a7e30882710d3d07f60fe8ec4819f1b8c0674853a27616bc1528a4c8d3f3ff426545af8b5e44ea315cde1081a3d0a0bbc47b0d3e05dc8b446178c56185c17b417782ce05da428c167144a211e0ca827883a3074421046d98db247d216bc9c105ae2582420c52b276120fe7d582d68d4b0274352483b85a246620abc15711b912764eb88df093a25aa0abc15711a91d3e37d8f7f0e9d1f360588022855f122415787cc8f5f25a421c89608f4b0014157c2af034d1dae21e87ae84b30964082896c84b3096408287a5262a20ec0c2848108ce0acc3b584970ee64a344b7483ba60625fa41cc47f0fe1182e1ce916c84b304144be81050c1609643d2476188660a1212cc1850566119c12c848111961d844ba91dd254a10f42fc924b12e509664ab845704b23002305c1050f4a25fc41c883b12ee11fc234897d18021dc43b9875b0df625bc292817112ea047c208860b026a18548868b1d26f120ee0c288cb004a20244ab483992fa25fc219843912ee060c4ba47a5820a25c23cbc14f0c97192c147852108491dae46583a312f504160bd810502fa29e2082c17d11fe0414240879715221dac51d870514f51dae45491db23ba1dac546839f150e2a1421582ef15111e5e2408797260a2a34392c5d51475041647f8a8f0e4a2a442408761150e04bc3b58a3b0572115c2198105108e29ea3b5c167246a4a948ed8a8d0bf20e6c246876a8e4b2a3c47f8167091e1a143d28481150e10e48ee8a3b14f63e8c127924320d6189c30a851f0e4920767e891de8f6710cc3d94207840e226ca0a48158ee60b52409c46707461ec424b85750ee649c496541b7874606da408d033245e02e4435480187822182072c4c301c91feea2b843308622bca173c2e715911fc621591dc8ed709f43b583968fdf10ac2188aec8fd71fb49c641a1875e09f40d047df9efe1bec8198f8d0d1e02e408f85750ff51f6e15c928c8fa70f043c1449d874612748ef400596f200cc1d58005106d1dae24681670f061dac01987ec8f9b0ebc5bc827d11711ece2158ab88f5b03142cb942510211e9615d87a48253347c094811b03bd09f62d684c304fa065c175c2eb2721198e7bc8f130cc63dca1e1c3c30f05133e23d859f099d084e10990068f4b18a43b793a30d7d1e7623f91da8f2f1a9c23d87cc8f2b11dc3d2475990e20f6a134c14104d11d3e8be879482271b4c089411d853a04723a4c013001e056a369c7490da617ca3a4c32706660cd4665473d99b651241908cce8227044c66c46cd92ca1b344c540dd81ba0a222a2c517005507360e680df05ee092a1dec3bd0a891c6e062859f08f62142388c5b11029) (ReplayFast.packedGroup 6 0x24aa09fcdc31d8a101c75a412b9bc63d842038f468253059c24686850c3603643f687b90d0a12340b3861b01b21fb40a2815d06d648fc1ff8129053e401c1b287fd072d04a66a483630a69036609682ed07fd03562188b1a81a3116c341409fa5ee1bec3b98439089a1d7a044c089013e05f4543409f8112027c0be8a51090217549648afa813f02240bd817d123502260bd84650902027c97b93810df61dcc16a877b092e10dc06886c102fa052447f80890602109453d864711ed02261d1817d09165084578808915e9034696286c0813f027c9628104813f12040be80110bb6241c3f88a3e81131a9c14a403f921e242c7c988ee804f222c8dc828f051a1ce40ea829d10aa00ac30c92e8802f156c25f81cc8023097412c8017004e0ea4311801110e600fc0ca80d501b204a201fc011091e009c362848f0022005c01380890752055c01f4089875204bc2928183013e18140ca80d928b9009e00b8011004e03c40c2813f12ba11a404489af01a2269c2198c01025604d63a7877281a311dc4d78469025e0f3c2409285104a1dac4d14089830a03c409f848f0306269c21980d102ed009e09a8017002211a4013828508fe02240d581d723ba125446f88d10ee60acc8b9824f0359075e219843113b21f4c4dc41ada3ba233a0d5c47f035623742ea89d4835711fc2348433180212748ee8773212a236a044c135004e0a14234801112d625a44ae8c010566022209ac135002e060c008848f007e1adc9ca41298252056a06cc12f0c46159406c4195814a480206ac24f039216448bd8a6f0046035410b915e82ef061435f876e82af4c340d6812f0c46159413f82b3097a094c128807a826b0abc00b4125892e300453a83a311f5027e6d2818a804f005c314812f004e09fc90b930b0aca094c12881ad00f70bdc13a8248807f25744d788d1115626aa00bc011013e00fc00b93cf12b9005e008809f007e259c00b8011024a256a00bc4810022027c4b0803f05761a144b487af0a061dc43ba895b0eb61b4410c918d0bf201ec4b1801712ba0614013407b80f6223c4208942813f027c008803f279e26940688875085613444d340d1a79e12048ee88d10b260f1c4c982bb0d0a093c8bd8219231a38c49d586150052132c10581d5051614442ef409f813e00fc09280112606264a04fc011013e21d44e581851186009c03d84810baa267204fc01108d200fc0ab848123ba12543b8875b013e004409f8481049e0aec2478177030a1afc350847b0b0e03440ea828928da04d420889a682ef00444688027272a005c03d86b082af004424091dd119e06144c9413f935a061446e412585761a1410c86ee80c322c433f403f802200fc03088c9030a2572030c13f02ae0494030846909020f1c06684950aea1dcc37d8f7f02e605c47c580b9023e17e41bb827b20e206ac1de4157824a04fc01f8011091e062c98a8156827f018401f8011024a04fc0c2812b825626aa09fc8db025715ec0664125807e004446f8185135d018601f801100c2027e46a818513490186008803f087210ac21b8125030a04ac4d389a3014e4af403083b70602027c978412b939617444dc4125885610e446e86f9017a233a04fc35b09d20bda01fc0f1002200fc04f812512c210ac4b180bd12b50496078803f024a4c54008812b0fb2275a095c46923a61c0c3e080f1007e049498a809f002248d469582d70aea10ac21b882f050a26dc95e87dd032a0eac180890c824b03c40bb40bd8c8e223a04fc03f002205dc98a849d10124c54159801112ce0e8c22580898ee64a344ad403f8022009c01f89cb28561ebc91a91df0e061f0403d88631386275421b83af0b62150203dc1c928d900fe008848108d212543b986fb1efe00fc03d91dd12d101ee8ee916512d5005e127809f002e485201fc9c5248e2582013c027007e01ec0978b230c52456413d407b80f6009c01f8685057604ac00888ce80f701ec01f82bb004e020c00889cb0f5e1f7405e91df10ea1bfc96e86e9024a03fa03dc07b0fba009c01f8685057604ac0088469070a4b74044821f024b0e7c1d18195136d0226008895a80f700fc15d80270106004403d812525ba02244e480bd07461baa092c5db011311fc8ee407b80222574092895a807f009c03d812f011204fc0eb8285007e0acc0fc93c8807f4a1401f41d7827e0224008843311b901ee09f8089004e249c0eb848f00f60a1209fc24b027e04bc044802700220e141599473253217e412b8433087a0a140ca88a084af4a944ec424b827e0224013801112ba25a41598433087a51cc142819512bd075e3ee81958912028c1808275183904961598125004d04fe04480270106004443a942b0f5e0acc95293830bf2032c0b08163027e159499c40898112009c008824b025e11a446f88d105664f2415481d70ee62dc40ca424b802202240ab88de832b069c1424089804e02240978011032a0acc9e4824f13420224097824b270e4a62125c011004e0224097819505664f24127895a83af3dfc7c585f90fbd0656404895c8257093c10c93c881db477452d408980220224404896a8113009c0088089056603b4092c24f27a903b6404895a811326944ae92df135901ee2198934804f004424787a903160b04247801100f60e6434287a9043205740768027024a04ac73085630112)) (q (ReplayFast.packedGroup 6 0x36940d4843d089612043b887c301960adc085801120ba06dc16081c9058e05740b0814f07fe480c1c38cf3236906de022824b0096055c0d9c5d51195055e46d8143873e1f5a085c0450496012c0a1810b073a14b441f87d911bd012e02588d28287092c04a8013008a00446d282b708f2158c8d08157028606a421e91ad1012231a0d4c4810351050e27c81428353175446e4157930a25348d689b8821712044aa80f51299032e2ea88ce8027004c02289610026032c0228095002225649c08e1b12d5032e022801312ce0114009801112b2119412588c907464bdc061c6fb0ee6459a04fcabb11522ada009c09f0026092c04a804500222354234898723be1bec38187730f820ba40618e1b1381030e1d19166813f004c1258095008a004404f88d508d2261c4e280c323be4a9437d85f90ee6416c2408497073e092204fc0951c36027c009804501871f644e0409f8026092c02288d48027004c0ab80c30196027c23587bf0daa477a04fc1570026030c0658045013e2762065c0450022032c42b92a4819700444c840c382ae0044009824b008a030a009c0130196025482d81570d6a00442a9810b09ea17e432c8465049606cc34687bb0eae06dc232842b079a3c4c7b98e4903520faa0d9c0130196055c12581b3036f0bbc14241b3808a092c0ab883911bd055e04a8e1b0197055c0d9804500220854065809f13a9032e0ab8045002606cc1d18465036e087c065885b139508564c683a308ca263c21c821e82af055c0d9c24b002606cc23280450fb2474c37d877305aa272418081dd133906ce0228011042a1bec3b982d50df20c040ee88ce8027004c02281b3086e10e44dc41b3808a004411081b30fa1030e06188cc8443004c12580950366386c008804511a611944c2821f013e0e8c4ea41b388ca06cc1cf821e8367004c0abc24b008a0044466809f11b9004e0228013086e00443e88095008a092c0098e1b086e23ac025c7d9136d004e12580450026012c0ab92f727021bec3b98249108a237a0abc01102872024466404b9c36025201fc03f05a9004e0ab8012807f4e743b940139dba094c022824b007e06cc0f180950cb2004474c829b0e421c1c019848f057e012c00981631af638340d48ed3185221fc76c4013891e083c102854f185219e40098143218e0134a1341438446057446284252622108c0a480492595004e33c857510e21fdc02b856f0562004c0a18165022a04ca0a1c143029e096a009c0570026096c0a781dd03920594462931128a2012445d93330736243c24087b0809700440d9905d0096058c05091c90445012e04a80110496094c022803f03660afc019848f0442153c2a18c290cf234dc0dd84010026003c0258029048a514499988cc848b094444982a5048e09141c7838d27fd094612d84ca844306cc0f186591d320a6c008905d0e423f547558cb31da600d4198912083670044125825103663a642c68e0d149607940f98d0b1cbe3b4c110851524523b520d9c1b322ba50da01fc011050a11fc16a87731efe477401f4253812a1aac76e4251890223842ea89fe8497061404a42498f9626ea10cc47f134d07e60a7883683cf26440cd8954839b10c43bb87450ee21d6c20791cb067506b623e82d48357270c2d08986832b09f44018c32812b011404a838482f3260c4d29381135d0256022809501be25c20bbc25925ee2a1a0a0c5a112d1049e0a08126812b011424780950315030e04f81e6812b01144b8809502ee21841e393c70e2216c44148459072a05e4834402d9c5600b4851409582ee01144ae8095018625c20c8c44f02e5030e4308477135612041d88195073a268c05382e10786494c41092f906aa26bc061858702f20644401419588d2125c2bf8773135e1bec34281730b0202e44d392530862268a04ac177008a25740088983135611dc2348481092a1dcc37d817301720ec49298375134641741ce8e0b033602544a540d581aa2cb421e8b1681ab10cc06a4183930a10c44c44179a4160c140e14177808a26940bb84370856268c42d89a682ef00444d284dd0df612043b9877a82af4bdc37d87731079052609981691ec904a60a58269004503b69658fea81d311dc1fe83ff07a60bb40bc40898c7a1f1a022c04502f602240b380050d8101160228089025203a4076839b073e05f40ab81490b2621a452741578f06293a0a4c1670292298a076c17d08d211fc09484970ee61bec07480450022055c51f81730172296421992450b4203b20abc46908fe04a424b87731efe1bec3b880e9011211dc02285b91a1205cc05d8a5b245e1a3441284db07961d9c2b4857d06be1e42096c46708fe10c401b82df092103a60be8129008a11fc044812d07360e7c8ee843301d22bcc43487830b262c42074c39f073602240b38d0902ae4a943c185f9006603a20abc16715ea052624684c304fa0e443fa8868825b1e74094c17d025103a606c848d04fa1faa022c47f02fa011409480e9161a1df452b40e98e4a4a6c074412982f6244494d88fe808b05f423f84030112123c09486bd0292011456680e98baa291a022c0890806051c99a929b024e09dc07481051d4a04b476e886b1b9e05946c18645080e028c022825f061e38220a4c17d08fe05ec490817b011223c4492857b0afe03d46d1839b0b8a24620a2c4330862) (q (ReplayFast.packedGroup 6 0x4b694d81a8820b059c10882b51f8e0ac406380c104aa03840ac8022807f04140d6804508d200fc5b887730df605cc56380b9014e004a082c1ad008a100c06580ed856e004c1088c4b1f46167c8f2865f114e430c34e863281d705f44d040cb808a123c94e40a78b3e3f1a044c59501d608449ba865e808b032c02280a7091a059c0448012819706b4053817d014e041401f8a86808b04d40db80f102f2176c24780cb014e01140ab86bd020a12045488469151a16841d18a8f092e1ec43b985750df604b407640cb81e205dc0e580ca82ef11a424083a3092e1dcc37d81768397029c082803f152506de00288fe835b00140654157891e08ea044c3af0b2e055c41082f1271a00cc0444141800a004c22b803f123504d60be80a7800a05044bf8259014e004c22b81ad12ea04d400980a7119609642cb814112fe115c0d68975109220844b941a983521f6c4c941b388ae235416a81ad0ee6233415c928d119d06a64c181ad13490506053848f1c36062a053c0a712f502ee3c189b6814f032c23f80a711960e8c0d98469092e09644bf87f90ee605043d886fb1efe25f42bc857702e205cc7c5811f017617e42fd83ff03be48fc16983cb12e606a43a341b38026167c7d193a10bf225f42348c010c7610cc3ba86d110421f544b940a78196029c12c897f035a25d2053c0131f4617e412c80a712e906a60e682f50961064607080c306d5060657e801325ee115c37d881481db2a14234817102e60b8408f80b901d905e60128012828b11fc2338495092e1f840a2414188ce064208ec211056a3f1c41388fc8197115c00940c58a2a0a3a053c42b0e01027614e828c801f4e9c103884b0376003c7f94005830a001200bcafb08562c0a002c013002e032c0a080df0422123c00280c50e360ec435e810d0302029404b809d014e05840b18419113a3e2488983750462114c08e4141842246fa065c01302f61c6c00280cb02f10016009817b0e3626bc062882708d2494ca0c8005134605042ba89a7043226ac34784310c15005e00981a9002e029c1db80df048106a60c2817b12e1064623f82da802f061400b817b1345005e0c2801702f626b200bc481036e05ec0d98469087a072c1ce852909221dcc7bf8017032206a400940178366123c35f80131ee6158c2cd8016839705ec4d541b7830a06dc5478259087a11a424084950ee63dfc7d08a90836f06cc24786bf26c2004a0d9c141002506a64d792c1130506467d0817b135d05062cb94190281060606f822f04220ae40628181120a3e7408682f7014e184420c418181be084406283b11f3a469a0abc3af04f9050e152826c811312340444141878e1eb2092c58f1001042e0b485d68197097412c40c38182084a04ac04706863e241f7807303d2405a044c1670fd9012e170817102e6047c05c80c3247e13b407640378f060b841cd84970ee61bec7bf8088802702540258013008a00dc4b5818112bd02560098045006e1a140d38963008a025400984811c363694025824b08d200dc09287730df606444af404b80960c440198013008a00dc0d389628097012c02280370022042c0228095006e386c4b387b50eea1b443b986fb0862012c2348045006e00444ac896902e218ec29480cb0fa9042e4ac814112d5012e1888033049611a40228095002600dc0088da5034e0a1421887b50ee63dfc37d847712b225ac085882526ca012c70f410b92b24a0c4b540cb84c619ca061d23f24160f44317408990222092025d05d102100de01b804b002202242ab80a9041e417498940898096092c01b810b0112011423480c3019617fc7cf87bb0f7e1c7436a91df118e0a440cd82668197030c32c804b0496042c009804511be12048ee82af03ae0a12061c011002600dc0b6804b0496042c04a80450186032c46e84810fc2476a065c045012a004c025824b006e0224008816d01861ad482d85f91f161efc36a91df27ce231a061c9d90d6a032a044c013008a00443e98990806f00dc125804b012a004c022808911a6120470d82af0ec24772044c011008a092c04480370096042c23480c311be0e7c0ab410b812a386c02540c39f3e030c3df4037849601140a180950096042c1258013008a00446d286b50aaa1a0434190d9110617e430f851f0056227c1cd8157006e4a9446941578fae237a085c24b008a042c0a1c8dd028626e2085c011008a0254009824b0112012c6d286b502da032c01b93e7129900de04a80131b4a1ad401b80c30bf21efc7c540cb83ce3862061c01308d21ca4240849508620abc1424089930a050c466404b80260114125804b0112030c46d89d71a5615d441040c380260114044804b049612042ea88df0fc215fa044c04b0496025400980451b4a022446d89d508d2477c37d8773180226740fc89c8811302540098da50096092c02281a90196120423485d502161be406180892509042e2348c0101eb1dcc37d81908197011404a80130496012c008816d090236940d482b70baa2334463819b235a1f9c2ae851101961be4942815d0395032e31d9114818712040d980cb029e0b1a025c24b008a012c0ab839d021611a4061848123be03d446f410b812a0114009824b0096055c085839d1b4a06a421e844b0ee21f0c24080cb036e06cc0e49373058d06de02280950026092c0258157073a) (ReplayFast.packedGroup 6 0x19bc21a88210359050e7d185f91896060c2cf847b0d0a0ad40a781430c7219c4148812d22ee087c0d884288287167c7d18269051a0a3c15281430392073c7f0935d1139086627484ef0bc9024e04986db0e9a086211dc34f008e431a11cc66d0441001600286e4844b00141124231800a1d2a111c0050e3d03f600280fc84430014397421f800a25e210cc005074d085600289388427001448f420b800a11020fdc005088507e6002844683cf001422441d7800a2b2a0eac00515cd073600289be8397001457c41b7800a2c920d9c005164d06be00289c6835b00144da41ab800a266a0d4c0051315064600289a8830700144e84181800a273a0bcc00511b105de0028b0a82cf00145224159800a2ad20abc0051545052e0028abe828f00145604145800a29ca0a0c00512c904f60028a66826b0014538412d800a254208ec0051469044e00283a4820b001454a40f5800a2a2a076c00515c503ae00289d281d307442d6934881c32eac639840718a103562c88274819b014440740cb88ea1aa425340c38d0e1a2401540bb912244e2053c2e123e21a4c1fc40818102261c2fe8990810317fc040409f813e0c1c32d8f150cca3dea04fc5f90ef2196c7b8866b1e2d02462db80ff06720cc4755408f82261b4c04785f306563ce2047c337230502266558e9701f23412042c0f71a71012e74c8e9b1d260cb40254061800a1b32025c0051d323a6c7498d730ed20f8c7ed4045808a28ac2ff89fa808b17f43008a02807f245c4ec4037806e3a6c3358ed2806f19a43338e98804f00143574025890e118a00bc005011d004e1888090802302640e793ee800b01140098011002e3fbc01b801300220114042804b08ce08440028025002e009c0d6847f057200fc566404b802600440228211000a009400b8027010a244201bc013002201141088005004a005c0138085006e2b4201fc3a30f62125c2ba87730bce1bec81980b90472001c95780e101860dac8b44037802600440228085091e133a013c2b90e0a43bc0a3924316524de200bc013000a004402280850709004e0028027002e004c0d680371c360ad492c817d007e03340eb87b2807f005c4c84037804e01140098fef002e260a013c04b007e009c00b8013004a05f406680370305012e00b8aa5007e012c0d6847f0026119c0138017008a0e8c3d884970aea1dcc3bb86fb1efe1d147c690331f162a5c08f80b90bf2049c91f93cb153a0b4c1768431067a27dc2c289828097005c483403f807e005c3c98027007e011400982b5035a005c6d2817d0b3e3e9c05c804b0866263a025c4690a4e2dc201fc0171552004c0ab8027802e011424080610d16119c025803f12122adc54f809f0746009c521404b80c2012c066801280c3005c030803f153e05f44c34061802e01140098025009605f44c880ed1301012e00b84690902125454b87730df6011494d84dc807f10ac0d64017800a005a013c4e1092d005e0258027007e011400981ad08fe10ac2188469014e005c15a925902fa01847d78773092e0e6c1d180bb01110186234843108fe009498389d713760e8c07a8496802f00fc013804b002e004c022803f004e032c0d6843100c200dc7f789a280c3004c2cb8045035a1fbc2a98060802f004c01280a7002e032a044cadd2536270200bc469035a10c423f8045002e11dc01b8af10746125c3b98f7f104a268c346845910260fc456281470bf203a200bc469035a11fc0098045002e02241d18497025a1dca065c045135e4a6c56840a7835a10c400980a702fa237c46980370365029e4928141123200de23b8469035a11fc01b40618782440a025c04b004e00fc0228013035a009415a847f086610c42348061014e3ebc3b98145092e0e6c1d18783006603544dc8ad90b2e0412053c17d13b1018601f81ad085610cc0138b2b02fa06aa025c027091e1aec0228013102e00fc0d68433002600940308027014e2c340d6847f08d2009c01f83a30ff6125c7e8804a814f04d40d64061807e004c012941c804f001401382b7237a018401f81ad0866009c0be899e80c3009c0228013042200940858fa301da07ec3098625039206bc03d4027800a018401f802700264e84044c1ad08562b1a030c03f008a123c0098025283a17bc0ab4027800a00fc04480450026124c0d68431057a009c23c85391a92186c421858903fe38b433f806110ee04f45784027808a004c24981ad086210ac08584690902246c57d8aed08f64d847d183a30cea125c0a587730df626940b88147023e009c0b280a31139022601f81ad0866004c0228089030100fe002803f014e032c009811d019a03aa08ec1ad16e211a43b986fb02e2047c7bf8013008a123c5688f8b0bf2077c06c845907a6062c0c880e8819b011422b82b50f422dc2065c0cb008a004c0d68211056a11a45b887730df605cc05c8827120a0054066811c826b24942d0892281130af423c8088819b075447a40899f46055c3f3861304160222053c03f08d2011400981ad16e21dcc37d81730172029c022846902e602e424c8156807f011401f8469026a120424a87730df605cc97b80b915be004c06685751f8e2b1a09ac03f08d2120424a87730df64bdc09a8045002611a424084950ee60ad47d7817d138904d6009803f08d2120424a87730df606b497b804515fe))))) (q (q (q (ReplayFast.packedGroup 6 0x439c04980b526f613dc05a803f02f2121c0298473000e486405d833f094e024c010800b07be172c40f82dd088a027c48140b5807e05e424384f700a611cc00392190176008429081a3098a15b48fb80890285024e010803f000e014c90c80bb067e13dc04992190a42068c03f8371021a47840bc8023090e30641ec851921cd024e00384f700a6486429081a3016a037c2398487012605940a492190a42068c0b2848707e9024e003805307be486405d800b007e072404980df08e605fc03f80d681bf00fc12240b5800e13dc02992190a42068c00580bb007e0f7c01081c9012608fc19f807f04de059406f817b021a0c041b780b481bf486403f817908e605fc06bc301016b0e249fa815a81670f6417b4093867e177c05a821501d9021605a80848043008427b8053000e486401f8243012608f42b98521016600aa05acec90376099a059c27501be0f640128178812700840038053243213dc29081a306da1e6404482748043001c029921901760c0400384f700a60f7c90c800b017600fc05a80930a42068c03f87990042035c08b80228043001c029921909ee0f7c00580bb007e02cc049879900fe045401080e323460f6c2f6867f013e237208ac4a102f1024e19f831103c614840d1847306da0e3404940b5807e001c029921901760cfc188800b03c613dc29081a307be02d408d838d052200941b680938bbe03b47648093022902d602992191fce0a040f0803f000e02ec19f807f07be008c05880b51132089c82e82710cfe027c8cc89028453105420d8c18844f02c4114837908e6035c0bc40b3800e014c90c82e1017500fe0038053243202cc82e8017004a001c029921909ee14840d1803f0113046c08b403f800e13dc02992190a42068c05d833f007e325403f802301c6001c27b8053243214840d180bb067e00fc64a807f004602d42d580b320ba005c239848705c2002c18881e307be09bc0444115996232d42df8cb881130974044800702ca10548d183db02b63fe404f84c50b860a5c5848723204a16e43a6878b022614dc76340b3800e014c90c80bb09ee14840d1833f007e32541ef80b3016a04542d588c1045a17d415840b3a43214840d1833f192a01fc01180b3022b0cfc64a838d25420e2c0128c1901da06ec764863701f232d201fc0f100a64864290807f09ee001c01f80b100460dbc934879901670f641c68888807f001c0299219001613dc29081a3007e0f7c08a91e301e2486406480b304de059208ac0532432001c27b8521034600fc08a41bb9d9216fc2e08ee8822b01fc0dd889d0456089c08a8164810b177c87380ec807f002c0299219000e13dc29081a301760cfc04281fd0622078c1ef803f196232d43368371052a32da01fc00b00a6486400384f70a42068c05d833f010a07f418881e307be0a6c7638d3f0cda01640ae8d7921c21b7436f90030f1a00fc0fc853707ba0f9420183711d9a0dbc76483891ff10a6e00580532432001c27b8521034602ec19f808503fa0c440f183df01ee350c33683711a8a0a562e085370f121d3408940859d2e0214655429182361e62145c06b24350a26309925e811f023c1ae81ac84ff06b42b1808e84ef3a6c13b8e9684fb00b417b8e2a84ef16fc74f425b800a075a125c25b08ea075a122c00502f1065e2c781970186500210cc35b048a06b20cdc219218d05161ab853b035904d616181ac825b005c0d4812d04ba066c148825f04c201ec09a86ab25520512096c17d025905ce217846f0bfa45941e687bb0f7e1d5c36a83e902e60b4c38741ad8a8e06240be81ac81030eb408583790102439a124c67d12021a0210fc4532261040e89c8102842733ec0f6878e80f705f410f817d00f5075e00b8178835706ac0be81d683ab0f3c0d3881b03bd060623d83ab014d05e6109817d02f104263568108820b03b40ea8e1b03ad03b6076818125360412123c1cb0315055e00b8156848b091412482470496334212cc20f231e0812022c04504b228e2136c4b7098109ae7198e0e84cf3b7c2de8ee084b711d400242598d1601145148603140100962398024838b14fc0e24257894a4d220e5c17f039506de97b81b6839705f496280f482ef166432a415782ae072c9c0817684a705ec0be821284a303d494d81d68497092418e8cde8493091412383330636334a123c337066a1b8a122c73d28920ce41918f44848310142038df0846f44e456a8232846b061c0024233a3163e249cf4215830e080e46d817f0429073e776940f1dcd06c63568830826b04d40cd814a835f0adc9cf4143904212b2085c3ad08e64e6c80f4081803243f432e403f8cda079a014c081007d0026004802905560a8402b8575046648ca06ac16908ba11840b58023101601e421040918c821a7203dc185056a0b040d58179002e01ec07581a92702073415a8faf0dce042c0c0821101aa02442ba859d0b16015c00a82f7267a00aa048c179042208dc1198719104202e483e81ad04060e84048410b82f21ad470d826b030603ac05c8781002e06a206ac2b5085208447f080d480f706a47d1859f056a3f1c10880c10cbe01ec3e486d1028606ac29185e080f70ad47d9859f1f8e031c625818326c206bc35881ab04220724085823500f506be3b693fb0355050e0d58fa30bf2312c0c1859f028606bc307863b039a) (ReplayFast.packedGroup 6 0x2dc706817b1c120d241a1838d1c1e381c709826b0cda135c27d82ab0f12044e3a6811282f70a1c706415f816e38341a88347069a383c7048e071c0a08e46ae817b1c1a02dc1a88e0f1c0a19b41a68e07068e382427f82391aba057c6cf81f900d20b720bdce0d080e057c6cf40b79c1a05ec704822b1c160ebc706817b1c1208ec70782131c0e13a41158e0b008e2ddc6fa850d00d6071c706817b1c1208ec70782131c0e13a470c80b71c2e10141158e0b008e2ddc6fa850d051505ee16c8e0b075a0b64705837f00e638340cf8bb902f60c3c1c081cb05b6383c5d38e0725762de470c91351c2a0f840e642db85b2382c1bf8e131c1a0a0470383631c2216ec1d780ec82f70b64705837f1c263834289851d0a42383c70b8df5050205843308e071b3e0d8c70884d30b7605ec70242d99c1a067c5dc81150346381c5d38e0e81df383407782c39bee383a148ce0b04d6044a077ce0d048203bc1a48e09050f101c0b08d9e81df3834077811d850e385a077ce0d01de100c702866b052103be70682411c1e198470b80ef1c1a383c6fb8e0f193e3814107818903ee285a077ce0d1c1e37dc70680ef1b3e101c7048e0f023a0d0c703822102eb058c6ae40ef9c1e05d407782970586047664f8e0f1c0a083c0fb811c858702a47fa82c5023903be70780ef02eb383420e823b1c1103be707829702c2327c0058e090766382c03e8e0f1c0a061c10781f71fea23b407c80f719ee34a43898175071a3c1c0588fb701dd0a5e6fb8e0c80173834005823c852333cc70a400b9c1a0a5c00581e305b60bcc04182ef05220bf410c42918016078c14b82d905de002c0f1829705e60a4470a8da10312061c2ed8485058645d41fd429180be3834702866b05ad037e27f866705d1002e702800b1c2a0b7c70682f11b3e101c33581f90eba40a417d400b81be381c16f8e0d05e2367c20382ef052e017c1798083033e2ee427985eb00160fdc1a585110cee38140c383fb0c6605fc70587ab05220aec6fa9211267e505c07b8d2885bf38341788d9f080e0bbc16f82fd894a3862178c2f102ba0b7e02f8e0d1aba00c400986dd20060bf470a83e505bd0bf614b808305e6086402f82918dae40a417e8290860b07e417ec40319e50bc606f8e0706960ecc17842fb80be38340ae8d9f080e0a4217cc21f003d0bc670682ef080e367c14b80831c1e3814107866d03ee3fd408e8df505e21e3436f893b05eb05746ae42f19c1a1e7c70a86751c310bbe14b80df1c0e017c0418e0d1c0a0bbc1a58e0f05db19b417642ef9c320bcc706821909d219e4148873f200607e4105866b07ba0b5470a42ed89fe0ba60fc82dd9ac20a6a16bc1f90eba40a414842d58bd60b5a14bc2971c19037e70680df052f385c11182878cca381206fc2f301060b4c1ac8e0d01be196433b8e1505070f847888fc103cd037e179808305a60d642888355052e0f2401a805f1c1a067c5dc82d503c6154444080131c2a1b5c36e85eb2052400c015828720760a6c1058df50a0a0f7470983fb0c6615b42b884750576037c1418a08850f383420184070ca6367c1438d0e85ab0bcc04182d306b238346d08e1507c23c44399900305bd0a5e179808305a60d6401a805f1c1a0a5c39687330e6e40a480186e1215a004c0468e1703c6144416a82dd1a4238541f082df83ce19ac70242dd85e6020c16983591c1a40a48568e1703c60d5402f85cf1c26141414d82db880e367c16ccff50f890b562a9867901f90a5e179808305a60d647068f111c2a0a5c32c86770446385a14bc2f301060b4c1ac8e0d1e2238541aa829703c60abc16a42d784b618ca16ac4e71c1a15746d08e17080a42b439f900304160f7412d91e4852f38347888e15006a017c00986d7205242b470b8e19052e0a4428284031a690b461d88178859f14142868e130e7237d2163c37f1c250abe2ec8e18810b0abc04242c38792042215cd393100d07364d2818903990ad62758176856717ac2a241938a2e064a157c2af0b4e3dd2101c28504050ac60b581690a610a16142808911d90abe20384051be50ab67568eb904263b4a138ceab04763a9a0a5c12104e2052a155c3110a5d0a86188853284170c4410541f9862207e214fc31105b10a76188902c83cf0c440f3429b86220bf214bc31105f50a56188902a85230c4417c4289862214da089c311022506b619781ac850b14b40d64281865a06b2138c43b035909be1d081ac84cf0cac0d6424b865206b2121c3350359090621a81ac847f0c940d6423d864606b211dc321035908de18f81ac845b0c740d6422b863606b2113c3190359085618b81ac84270c540d641e1862606b20e4c339035906ee19b81ac83470ccc0d640898a5206b2010c089004105ee280821282b70aec11b41458186068a0a1c47905110406080855880c7018c7f4413189d208ea08dc24b1681014602890c707e2217208bc0c30999045619381ac81c744e40a240df9fb21f9434d40d78d62176c8d58284817703f40bc40b58c7e22b2049c0af080e10146e640898482379c2068f70810b3d647a68ddf084a10242ed81310509014e288843e807f370405784091d8100866ed8f4b08123d4a005c3bf0431001e0038053243202ec19f802109ee14840d1800b021a01fc1ef82d106e202140448389216d002e010803f02f2)) (q (ReplayFast.packedGroup 6 0x3ec2ba8a6b037e1edc0a34135829e00140198489026a089c0f781650322446c0eb807b0c620ebc841869506f601240a44135829e0014244805522ea0f5c0b281d7075e04cc06288f30269089e275830b03220afc1d786b702ee4e7a111d2ed030503162b1803503fe03142ad4191820a0642108c2430456045466240f5808a1ab407a8190841f0f9480041c58126174c37e81c4840b3bf40988ef483ff158c01a8fb4825704ac0ff8c6303922d420ffc24303462d62095c12b16a907de0238232837300147ec81b9017507ae0c3816304f61c24a3641e7829e450471881870e124de20d7c2f726b1059e0b3811505023b1a0b3cea903463ab20abceab1da6038c12583811d8904160be825081eb094c078817d02f203d42dc81050d16055a07ad29d01e905660ac917102cd043600b82250fe5024e0868035122500fe049803e833f4014155413788e60de201ac1370a96067c1d68034826f067c09b8ed0833f067c25281ae837f002c1308ed9197606b475841af89ca13a4693819f89ca139c2a5854f0d6e06bc35f417582ea3cbc663823d1e4d05d60ba81ad044e3d0a0bacccf04263362079c0f31d6d04de27284e90736152c09b8d2701d904de2a8826f048a0e6c27484e51a4d04ae62f81bb18e10496252808e823b047479d8f6304ce339a08ec11d1e6e090c666411d822a06b466e410f9b8e370c0d18dc4821b17342b1402f805e3aac7628267196503e6080806281ef09440c5408984820224769405d8432129402e80f7047a08fc7b940f799ae3d540e48f4e81e732cc1138eaa81df08f41098cac81c70ab4138821505023ada064cdcf080e3b0a05bc6b5076a154c82d87a30bc6227c09282b281670fcca1f408d825618ac20484051bad021e036821880fb09d401280b30d9d018e1b885d3011d017e02092b880bb339c674823b19ad016e106820f20d2038a02cc2170422032201ac0fd05a100c638a8764805f00bc1218115195900be65881ad1d51004e2b380630a0e1e6a005ce0d00ca327c001865900160724121823d035a383c7058e091c0e144c15790628017002c7028065193e01746fa805f1c12148402d8d9f00061964706866b0cca38540438e168017000c706811d00ca327c02c800b005e383c00180ef0cb2019464f8e0d033e2ee41a08e07006a22040098e150dba139c801820b07ba0fec16a8475216a33ca005c02f1c1e14440018065193e38340f18e050cd607ac70a8e191bea139c2f58da10ba600ac005882f224900be14b80028017019402c8c9e8007019464f8e050016383c0fb8e0d039200c46cf805b0006004c1d580311b3e002c7078e050dae1dfc67d8df500ca327c70681c90dba400c0fc84071c12083c8928fd303ee1b7c3c6828900fa382c04785c104d638441c685b309de0dc408681ff192a23b2001c065193e38140058e0f03ee38340e480311b3e016c001802f006a33dc703808b080e382419f8e0b06e238442e082890f0a1bc409b408b8dee07e203ec065193e38140058e0f03ee38340e480311b3e016c67c81f90eba1d9437886e10276000c009400b9c0a019464f80311b3e016c706800b1c2e33e41118e0900fa07e41a083450eba1d947038e0b0efe1bc437080350a1642ec09d808d1bea357408780f901ee01fc67b8d2900921f3203ece0d00ca327c0058e170446382412181ad1c16381c1b2838119ee34a4079836506c6407c168400b9c0a019464f8e0d0016078c0f58df500fa08f40d68e091c0e28c4854407d80ca327c702800b03d637d40f185111c1a067c5dc8d2d016e0d047e991251c0e00d41418e1509ce17ac24190e907ba071a005c065193e01640188d9f001601f40328c9f00b605d4706407d9c1a019464f8243047a06b47058e091c0e0d941c090a919ee34a4518808b1bea06fc36b400b80ca081403e8065193e00c46cf805b1c1a002c70481758682381c01a82830026385436e9003060902de7068065193e00c46cf805b1c12101c16b407d80ca327c706819f1772090c11e81ad1c1638247038361216a41a2018ce0d00ca327c0188e07035a00d40e382871c1900c60188e0f00ca327c706819f177202dc121823d1c1638241c0807d06fa0dfc3768415185502de0188e0f00ca327c1a0805980163822018c065193e188405b878d0062016205bc0b702ea019464f8e0d03920b84291819f17724cb414484d509a63854708928106c608a41b68e0b1ff20e24135417580ca148c28084fd1bea385c1078ff48063019464f803105e901663a886df016e019464f8e0d0392148c00980591a5205d402f8e0882eb0cfc1c68290816f019464f8e0d0392381c05b8175006a135c8088fbd053905d60328716816f148c032808f193e38340e4835909f60b1a032c0b700ca0d0c704834f1c1e13fc0bd8e0d1c0a19b40f3415f8b8208c2032ce0d00ca02dc0af83490585057e0328e09016e057c1a981751c1a14142868e131bea0804702866b1c2a453c70c428787c60bd20bace0905161cfc8018e0702f602dc706817507c6082a032ce0702f602dc70682871c1201940f3c28b03ce1cfa145c17b052a02da032c0b702be381c14383531c1214346fa820102c20b3c9df8064850f02dc1a48e0f1c1a058c6ae82391c09079e80181f8838f079c7e0829e81df1964077417b9c0a057c20180651c16) (q (ReplayFast.packedGroup 6 0xb408e816101fa190c28e80e8808b04740b08163021215d407e804709de02f406680f30ba6015c0a283712316109c2cb80a9084a20340cb872b0a3e09ec1628045010505160ab907f0a3a051208ec0fd023a05e40b98219025605f41e78033183105f68c588f3006608a20bcc11d01fa4f742e985c9068233f4066411d811e174c165811c82e703f42e9810482db05b411581151d4d05b675a82131d51056e0b38ed282b33adc76281e11d55012e0258f2f1e5208b479c404b80963d0c10a8f5c809707841258f4a800b012c002401f803e001209bc1370009055e8a8800482a70be40024085810a00120a5c2b9000901f603e8004829306c4002414782e60012040c0810009050610f800482130424002413da0920012012c0250009032e0658004826b17dc0024133909e0012096c3c50009049e3678004824b1974002410d8fd20012085cd270009041e8738004820b462400241039b5e001207fd01f000903f6242800481f7121c00240f788e20012079c6b3000903c60c4800481df05fc00240ed87760012075c3b9000903761d6800481a31aa400240cd894e0012062c4a3000902fe24f8004817b11cc00240b7800a0eb42398599103101ee4b88005090e11cc34585b9016e0c0441a882b0b661ae49ff82f711620b8c03d40b7805a264a044c1612789021e802932c80f70014180842c80c30ecc002405d89ca136202dcfff0009013e02e8004806b158c01a855a802f03cc00b80ef1d4d004600580110d21005e07980ef035a32ba008c1e503e23292007c489032d001612280bf02fa01ec04480bf02fa003c0308017009e001405f86b5001e018400b81b522ba4e92007c061002e001405f8087017a1ad42aa800f113e178c96880b7002216b418780d100b602840cd80e2817b02f40be80be801f1ad42aa85e30bca16c42d6800e817b01ec044c0610282005c11181a8810f0ebc002407b810e001470d80be80c301ec05f4005817e05f40668183019a03f435b80bf057e05f403d80bd04ba03b407881ab000a1e943f386b100c203741208089018a156c0b0851304b2417407940dd87562084170818124a61a4c0a1827d007248fa030c0bf00f602f412e816d009f01840054005819a03f435b80bf00f602f412e80f1000a1ac430781cc800b053c00283ab106a0c04212864b009e4e7ca3584b50325033605f80fd0d5601ec0be80ed028248d407540bf81e203da05ec017020a06a2043c10501d5012e0588fe2803f0f5c00f4049823200b2021c5490ba6173437e8116805b00141d68027829e009c5408005029e009c4798ffe804f00140a7804b043e009c8b7830d0c8e4d249938093010d009e0258027049e00b49108005043e06240a780c50d72012415d816303cd00b6013814f005a001402583d70046087c1ea845300861fa40e2804902c607ac0f38f89013a104c0714049849e001410f8043029e08640928413013a040a016c005004e1e5c127804b07ae008c10f804303120124244814f015602f40b2802d017e023c049824d04ae104c04e40bf819a02c49bc90e7278e41da016c6b902b609fa013c0050096087c0218049029e009c35486ad018a00b4055827f0466462c15e810b014a080c05dc1fd016b07240d18cb0814b32d476382431da500b6002804b004e010c1eb8023005a02c4407402d800a087c35686a9008612240a79327072e104c8dc828f013a00b49bd84b50bd1009e02584530086117c2448149000a087c1ea8049029e02940ee84010c8e1acc0b280ab19ea46e433f80950c6a3d7c01390fe814b012c1eb8023000a087c1ea80430092072c0a780a50126031410e90ff0b8e07149a9802e814b010c025845308be12240a483d7004600140e5814f101e0304a0880290c620594041c0651dc63b646bf84b91d41012e0a788050106012c0b5809782d2008a041cdaf0009012e00284a3006642ca021d3d1029e00141e7880508e245440938033216a05ac01181c300860592024c1870009009e0b38156800b053c0138005048e025c052804902c6041c0a986a512660372024c247054a095435280bf233100160c2807b000a009c04181cb0912053c201817903ae058c024865910de077420086472442222c4578709118a2f3404e82a705520194124925901da09bc05a867f06d229ac025837306f604b41bf80b903c64cc407f82990dce1c9c37d876302b24bdc0fd40b58b4a33d4100804124524b2a024c02702c605e40eb807b000a02d40868631044a35fc0a58048816b075c013816303a9001600281cb031611ec34281a7000a05e412d80270106053ca06807b056e386c0fb82c1018a03b413780e30616013c9cf837306f602e45f6804101fe187c90c86e7216a1bec69d81b702b1013e84182b4809304f495281b2804f12240a78049004e21bc96881dd0802191c8e180b5115e059418688c5013a108c33e81b908c2139c480945b03ae192410d883a804f07bc02481cb000a02ec0c581d71c36009a024c04f0092072c244814f01f60f3c40280050066059400483f5005d03ee002816502f2062c0eb82bf005e446c4798233044a043476682431975013e024814f10de191c8e18165000a075c09988f3005d01260e58489029e04d443781dd0c8e470c05a8381118a00140b2811f02f2062c0eb940d026623cc027804906f6) (ReplayFast.packedGroup 6 0x85c9f6827b00ce38e46b18e3d0cda083a033c0671b1a3d4412f808880cf19b425c81f31b1e098450040439cf635ac6fd866d202a40240fc400da0e2030409b400180f608d40418099008e019c201816302c201ec11a80830132055c098801300620004037800d00aa0f54212834d001e054c0348db700863a0a034c0691b7201ac25484af0a0a3a1c7d68a090cb23a240fc826307ca0672034c66d09fe07e43ae876320521e3414d80691b6a36ec2e084d3055501be6b68d531ade01a4176823a801b0004018801302c208d4041807b013201541ea845302ae04c400f816301e2100c01684010e1a0d34298800f02a602b40388e3127e601bc351800d0d7235bc6ad8d7103e603d2038d07101820de2006c70d1c624fcc00684ff097201ac6ce40018062058411a808300f6026402a83d508c2117c21281570262007c023816301de100c4338071103a4cec05590750046077410b800f015a4fb413d806f011619b427f81f90eba40a414d800100d202c425c8e0b1b5a36ac2e084d5012d02c66a881551ab1022e201800d1b36359c3358261131d00360068da91c9601a4088866b0115003612f800d1bde022633583e5157101be0378de71b2a3904006c06902220032037c06f1aca365c0f98261038101be27f806b1b4e37ac01d815480d701a4044403180f6058411a80830132055c0988163080600c40358d871ba23bec7868043822201a427f804280d7058411a808300f6026400f80310a6202b4009805508c2055c098842505a6058c201806b040a39c46c48dd310ce04440348e21001b42ec0c6803b001901ae0b08235010601ec04c801f006214c4009805507aa118422f842502ae058c0358e6b1b0a219c40e933b1c3a077410b93ed04f63bfc33383e504ca2ae2035c161046a020c03d809900620d34007801f0a62004c02a83d508c2117c212815700d620740ee933b042e100c17190e91b7a3a8403480de80d70d346d98e6d1ce601a40af4031802601ec0b08235010602640ab8131005a20747378e6b047639c2009c161046a020c03d809902ae04c403780310212004c115823b026a3c62009c10900621434035806f031e058411a808300f6026402a83d508a6055c098801f084a058c201834d0a620a6c00781530e76004c0748dd28027100c286806b05361cfc80181f9069a04c406f865900d60b8c09b80b1018241c40098f1b02be3472009c1bd1fba18cc34b8e31141209dc69c8e9d058a004c74f40e9815a04c46c481110d8600ec1bc80e91c410426018850d00d601bc0b08235010601ec04c81570262058c20180a105361cfc37a900303f219b408490bb1af9042604c81570262371a050c07b046a020c04c8087808e019a018c07b046a020c04c80470062019e95c812480630284037807b02c208d4041809902ae04c400f816308060d34298800f0062376c6ee866d0a0207b4269808703f100c6056834d031e015422981570262100c03380311b1a044485d86f30d8600ec1bc8e3901d3030483840318cda33ec01881f8814308d4041807b01323a5204bc3e50cce067c105406f846a020c03d809902c2058c04b806f1df502660238073068602aa037c04701fa100c04c80ab00de01cc0988f891bb2362c7a590971e9902661a184df1bb207646c5409780f6011c041816102c6100c179806b0a1a055c09880971ba2379c0f68099069a0a6c0078de10e8237a43c684d30b820a8204cc2f302ae00b489c8f89099209ec4fa409780f60584179815702621434035816308063a6417f81bd0e7e1d0c37a8715027643b4088827281130444021c1390535009e02181a3004d010e021822b022a3caa021c0431e61020e041807b81ba01ea041c0dd013202840b0800f0106015400f85ab004602c40924083815202f407e8033013207a45d380a101de03c40248095082619fc04f89ac80f7003c085404981fa05e404b90b28087084c7a24027809608ec1408f26802f010c9e18043004e1f743d2800f01fa005c03d8511098e4cfc0ff934503a2046c024407b802e03bc11a800f01fa107c1ea81730f9e01ec49680fe80f706bc0b94049815205340248354802f042402180270fba1e9407e807b0106144426381d102c205340248016810703f420f81410b9a4d2203dc1090fba003c07e853d03a2030c0b0814d06aa012420f846102820f5405985cd005615942b9404981fa105c1fd827b02f2408a021c02701fa0574212851103a1009e3d2800f01de009c0a7805502a610941e5845308c2010c0b1835505a60de402486b9023617e405c811f039a11b40b783ec80871e5c0a787dd01fa4f0c8a08d250a62010c2ae400f81fa003c03d808301120f3c572912b264200cc0a28c1902c604aa044c17d0b32167c34280bd001e03bc11a80e908c20f540bb827d0616049c00e82f700ee1094044814a82fb03f405e80cd00f6003c47c4179817a05ac231417383ea00d20a2c0fd006a07fc18440e9817a08d407e81d301d200cc0048462823b010402d40e983a602f403d823501fa0c0441a9065106643e40048517029e069408b408389da01ec00780fd017a040c34987a5285e3f7431683d5203241945e68035025501ee07780f101fa032c4d780f1001e03bc03d89aa808b03bc078823511a1003e07e81050aea015c062800f023a0584255804523b2)))) (q (q (ReplayFast.packedGroup 6 0x2e05a8cb303763b12002c0030a46102c0274003804e02a4002802d0736002c001802901de03c400489aa804f00b41cd800b046a03c400480010bb600bc0238035045609040d18eb920de41a40b08026806b00b41cd800b005e011c004823500023b4c1168eb720de41a40b08d3b004f0a3c013402f8736059c033400581de00bc08e8004805f03c40048a15005308d404c802d0736002c017802905622ff4023826f050900be062836d039d00a6005802d02c203c411a80010bb600fc0178ed31dba17042df80bf1daa00a476b402f801600b40b080f1046a00042ed803f019202fc01b85c10b7e00bc2038dcb00523722017cebb1d7a00a6277856d0a2e045a002c02d0736002c0148003000900a60058235015601cc0714005800200b41cd800b02c6001474c8e931d3635cc01484d70ed2199c69d8fd51d423a943c38d2f04ee0a8427d8e9e800b0014032801580d62f4402d400582c600b41cd809b002a02f490583ff10460f4422c856b004613b40028367072d00560b080f1002a00bc1478a04805f06640b18103005e01aa00ac199017a002c016839b06a60ac40008161046a058c7e980fb224a0334035805b00b20054017c72b184e09ec4a34015813a0a34134801505524d3a016c00b02c600d40168061005d00de75c84071b8d00d6017823501e20d341a18161000204fc2ed402f81ba03c411a80010bb6002c7628ec704763ad483781611d9e1024087400b846a03c401e800b005e010401a402f880643c40b080dd027d002e20190f106a2002c0b0813e801705841a7802f006e0d44054840321e200fc005854d04d9002e021803f0a2200242ae865907c602f4085837517a2002c01d81c680873a9c2038dbe808308d41cd80f100120d3c09884e9008e1e947da801b0bb6058401f4037846a0e6c078800917f22fec01b834f026213a45d380470f4a3ed42ed8161015d00de11a80f1006e00f600085da806f00d41a480a91d563a6400481611b8a00fc0888da1019e3b6201ac39b008600c600090f0805f058c6bd81631aea08d407881150692058c00085db02c22162001c1e3011e0d4c158809b0146058c01780351ae635f433681ed03e6000c0188d68805f03c411a80010bb6078c74c8ed3059207cc290802f02f500d60478163005a00d47498e9b00521da429581130e6100d6047809b06a6000405182b1006a3ab401e83e3038e196469d80370a3a430c771403583c608e40f681f31cb2381c018c521005f1e9c278806a805b3b147548ec71d2e08e46bc40299d263a6c1108d72804f24541378ae88037144c01a401981da036c09e40098036009c00480f1076a00640778149135e051c3c189a4804f03bc07889ac803300b40788013846a176a004c0eb003603c40098019005203ec016906903c6002405e8c47223e040c2ba85830b2e174c02b8033041a081c028844508aa025412e83dd004e0b9c04f81611db600bc7458f171ef6034c6f8402f83463dac7848de31cfe425c6c84029801202f462381270b96040a013c24f025e09e40b0870c802700640138235010e009c0098218804f08d4004802d20d242a404c812b248a03bc73082350132009c85485db0066254c120809f0cc6446c05f8165052612fc0594027883a09b403481648027004c853401980b6002601782350032009c09e806d0011009e11a802d003200c401380bd06e2035c077802f0082006c7c490c7227212dc259864d02c2058c042827b025a00a2018c02f0082006411a806f043a00c2037c02f003600b403c807102c601ba03cc019046a0dc40184071805e058400c8235005a03dc01f80d68013002407d81a080df01c4271402f805a006410c801b0206024c037401b81e6040a00cc02d017a0064086801a803302f411a801921fa020408180f9020d006e0778235005a02f42cb80c1018e03ec0998033003605a4011807300f204ac04983968037042c07d801b032a405a016c0fd00f600bc05e800100661e940168083009a030410e893d009e0c34011408381d6003c05e8c46805b00bc03d80eb0f4a000405e80ef001e00b411a926d188e44e407e803301d608d49cc804d216e006410e804f082a4f1c1cb893104122cf405280bb118d00be075807b000200ba03dc0fd00f60464082407b80020542023c0f100f602f4086804680f701cc000905703d21154837867f01f600cc1f94047808e03bc4d580ef046a09bc468404782c2000411a85db011a011c28b8126808f08d42ed8047011901c61e885eb03bd011e05e8235008e03ec0928127019601b400492b9006603bc23185f10cae01c44608d1a80e301b405e8379010203044168eca80df03ec304812680d702f406e8372803703fc012804d218e12dc259801b07b501a607d805080cf056c1258eaa80ab143c01a404b81f60332013c0270095010e0b68158806300cc00680ef003f010405e812506e601b476584e5001201f2006c175042205d40068cc903c23342009c50f024d00360ba823704ce3ca2000c23502c60584041807b0132055c2128055003e117c23083d5002600c400080a1069a14c4007800d008638dc73c84df1b16207499d803b03ba085c0aa93ed1e99010e041807b02c208d404c815701420d3400f8531001e00340008031002601541ea846108be04c421281630806010c40e933b03ba) (ReplayFast.packedGroup 4 0x50c1ff803904f9006607b80a6802f03c400b401581ba447a008c59f1041003e03093dc801b037407d8393017a4f7416582e51066391c2888075004e0122005c02b118220ba003c00b0149001600681e3000a002484f8029000e3982006c00703c6005416281e3002a01ac0028103000e144c2e9922906920042002c019024e049408180dd017a078c0068379223e016c00282190f7a143c17280c300fa01da002c103046a037405e81e3003200341bc800f0d62016c88f8127024a001c0368e4302c2007c00e80050041007e09180e0801b03740778235024e0494011800d00be0404073801f0a1e0a8a011c0dd01de08d40938125009a4e640118219257201b41718ecb0b6a0a8c03e4023846a04949cc804d01de002409380fb09d2143c029855f01860394012807d211a502449683da8033049408180dd017a078c0b5816910f615d41bc806b009a008c00c807500da002406a82190d6213a4029803e804f030c1718032800f078c01380bd000e00b484f810d215100b60f18007005a009c7e9912500fe037407d80bd00d60dd4272805d03b60094066806300a64d340078269019619ec01785c701b2031c3ac402f90be0e341f3402d8062009a003c1e3000e000c1664029846a0262003c027000e0052013c1250e72049a006c3550019)) (q (ReplayFast.packedGroup 3 0x260c00485a30eda1f1c37d8755001625747d1859f0bf21ffc0854009800603c415d8011017a049c0838015060625c442a84bb108d000e001801b0011003e00d80010602005c007401b8cb2001200cc46d02e246041f6400980120064093400581de0012004c009003500660048054802b03ec426400ba2e20112003c0090d7100160788009135603c400289ad01a2040a002c9ad135e011491a895d01ba001405c80c70182368c2ba899312e208bc09489830c8219149c081cd05d6002a002c045017a48d44ae8005002a252c4c9897101220bdc9ba40038006001a008c0090206037492980b710420b8400880190d26) (q (ReplayFast.packedGroup 1 0x1400380030f4a00040e68301001e0b2c006898305a60f2c30081210031001e06e801b000a03c405e80130006012c0038011039a183c23683cd085e) (ReplayFast.packedGroup 0 0x7780dd01e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33607 : (runProg 6 (evenMask 217) (s33607,get4 s33607 0) p33607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h63 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4210 u15 15) u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z5349,Z1025,Z1025⟩,⟨(R Z2188 u108 108),(R (R Z6474 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2962,Z7499,Z2962,Z2962⟩⟩,⟨⟨Z139,(R Z4504 u27 27),Z139,Z139⟩,⟨Z1400,(R (R Z5527 u23 23) u27 27),Z1400,Z1400⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6656,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7611 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z380,(R Z4819 u23 23),Z380,Z380⟩,⟨(R u103 Z1796 103),(R Z5738 u32 32),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),(R Z6958 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R (R Z7704 u64 64) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z5235 u15 15) u27 27),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u103 Z2010 103),Z6180,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2762,(R (R Z7236 u24 24) u88 88),Z2762,Z2762⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4248 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨(R Z2237 u108 108),(R Z6516 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2987,(R Z7516 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z181 76),Z4652,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1487 93),(R Z5602 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),Z6803,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3208,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z478 14),(R Z4855 u32 32),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1826,Z5840,Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3582,(R Z7730 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z907,(R (R Z5256 u15 15) u27 27),Z907,Z907⟩,⟨Z2049,(R Z6252 u92 92),Z2049,Z2049⟩,⟨Z2782,(R Z7309 u92 92),Z2782,Z2782⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z5433,Z1190,Z1190⟩,⟨(R Z2264 u12 12),Z6564,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3029,(R Z7546 u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u102 Z283 102),Z4712,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),Z5645,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2513 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R (R Z7658 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z541 76),Z4901,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1847,(R (R Z5982 u24 24) u88 88),Z1847,Z1847⟩,⟨Z2662,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2662,Z2662⟩,⟨Z3649,(R Z7767 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5294 u15 15),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u102 Z2068 102),Z6368,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2852,(R (R Z7334 u24 24) u88 88),Z2852,Z2852⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4426 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,Z5468,Z1322,Z1322⟩,⟨(R u109 Z2324 109),(R Z6604 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3060,(R (R Z7572 u24 24) u88 88),Z3060,Z3060⟩⟩,⟨⟨Z340,Z4786,Z340,Z340⟩,⟨(R u102 Z1749 102),(R Z5695 u27 27),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2531 49),(R Z6865 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R (R Z7674 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5215 u15 15),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u102 Z1961 102),Z6020,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2678,Z7205,Z2678,Z2678⟩,⟨Z3729,(R Z7801 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z988,Z5320,Z988,Z988⟩,⟨Z2150,Z6432,Z2150,Z2150⟩,⟨(R Z2890 u88 88),(R Z7370 u108 108),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4216 u15 15),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1038 u88 88),(R Z5358 u27 27),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2199,(R (R Z6482 u24 24) u88 88),Z2199,Z2199⟩,⟨Z2970,(R (R Z7503 u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨Z160,(R Z4535 u32 32),Z160,Z160⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z5536 u23 23) u32 32),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6688 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7620,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z392,Z4831,Z392,Z392⟩,⟨Z1800,(R Z5743 u32 32),Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z6974 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3493,(R Z7710 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5241 u15 15),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 Z2020 103),(R Z6192 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2769,(R Z7242 u92 92),Z2769,Z2769⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4262,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5400,Z1128,Z1128⟩,⟨Z2241,(R (R Z6532 u64 64) u92 92),Z2241,Z2241⟩,⟨Z2991,Z7522,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z187 76),Z4662,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1495 93),(R Z5606 u32 32),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R Z6817 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3302,(R (R Z7644 u24 24) u88 88),Z3302,Z3302⟩⟩,⟨⟨Z495,Z4862,Z495,Z495⟩,⟨Z1830,Z5848,Z1830,Z1830⟩,⟨Z2645,(R (R Z7083 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3613,(R Z7734 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z922,(R (R Z5263 u15 15) u32 32),Z922,Z922⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z6268 u108 108),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2816 103),Z7314,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5444 u27 27),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R Z2268 u12 12),Z6572,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3041,(R (R Z7551 u64 64) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z294 u78 78),(R Z4769 u15 15),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5657 u27 27) u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6841 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R (R Z7662 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5196 u15 15) u27 27),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,⟨Z2666,(R (R Z7116 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3668,(R Z7775 u64 64),Z3668,Z3668⟩⟩,⟨⟨Z967,(R Z5299 u15 15),Z967,Z967⟩,⟨Z2073,(R Z6398 u64 64),Z2073,Z2073⟩,⟨Z2867,(R (R Z7338 u24 24) u88 88),Z2867,Z2867⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4452,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1332 u25 25) u30 30),Z5490,(R (R Z1332 u25 25) u30 30),(R (R Z1332 u25 25) u30 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6620,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3067,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u103 Z344 103),Z4793,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1753,(R Z5702 u27 27),Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6873 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,(R (R Z7678 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5219 u15 15),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 Z1965 102),(R (R Z6054 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2687 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3735,(R Z7811 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z993,Z5325,Z993,Z993⟩,⟨Z2157,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R Z7378 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4234 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z5363 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2212,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2212,Z2212⟩,⟨Z2976,(R (R Z7507 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z165 u12 12),(R Z4548 u32 32),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1428,(R (R Z5540 u23 23) u32 32),Z1428,Z1428⟩,⟨(R Z2456 u64 64),(R Z6712 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3183 u30 30) u61 61),(R Z7631 u64 64),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4838 u27 27) u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1818,(R Z5750 u32 32),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,(R (R Z7716 u92 92) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5245 u15 15),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6212,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2773,Z7270,Z2773,Z2773⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z5406,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2247,Z6540,Z2247,Z2247⟩,⟨Z2995,Z7528,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z221 65),Z4676,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u93 Z1499 93) u95 95),Z5614,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u49 Z2505 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3306,(R (R Z7649 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z505,Z4886,Z505,Z505⟩,⟨Z1834,Z5863,Z1834,Z1834⟩,⟨Z2650,(R Z7088 u108 108),Z2650,Z2650⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩,⟨⟨Z927,(R Z5270 u15 15),Z927,Z927⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6288,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u103 Z2823 103),(R Z7319 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4360,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z5457 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u127 127),(R Z7560 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R (R Z325 u15 15) u23 23) u39 39),(R (R Z4773 u15 15) u32 32),(R (R (R Z325 u15 15) u23 23) u39 39),(R (R (R Z325 u15 15) u23 23) u39 39)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5661 u27 27) u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z6849 u108 108),Z2522,Z2522⟩,⟨Z3333,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z5203 u15 15),Z551,Z551⟩,⟨Z1863,Z5998,Z1863,Z1863⟩,⟨Z2670,Z7174,Z2670,Z2670⟩,⟨Z3694,Z7784,Z3694,Z3694⟩⟩,⟨⟨Z971,(R Z5304 u15 15),Z971,Z971⟩,⟨(R u109 Z2115 109),(R Z6406 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2874,(R (R Z7346 u92 92) u108 108),Z2874,Z2874⟩,(R Z3984 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4470 u27 27) u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1351,Z5500,Z1351,Z1351⟩,⟨(R u109 Z2356 109),(R Z6630 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3074 u64 64),(R Z7582 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z353,(R Z4802 u32 32),Z353,Z353⟩,⟨Z1762,(R Z5713 u32 32),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R (R Z6905 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3422,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R Z5224 u15 15) u23 23) u32 32),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u102 Z1969 102),(R Z6076 u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2720 113),Z7224,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3758,(R Z7821 u108 108),Z3758,Z3758⟩⟩,⟨⟨Z1003,(R Z5337 u23 23),Z1003,Z1003⟩,⟨Z2171,(R (R Z6458 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u113 Z2933 113),Z7386,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4243 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z5375,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2232,(R Z6502 u92 92),Z2232,Z2232⟩,⟨Z2983,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z175 76),Z4580,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1438 u12 12) u27 27) u32 32),(R Z5588 u27 27),(R (R (R Z1438 u12 12) u27 27) u32 32),(R (R (R Z1438 u12 12) u27 27) u32 32)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6757 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3198,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),(R Z4849 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z7016 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3512,(R (R Z7722 u64 64) u92 92),Z3512,Z3512⟩⟩,⟨⟨Z883,(R (R Z5252 u15 15) u27 27),Z883,Z883⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6240,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u102 Z2777 102),(R (R Z7277 u64 64) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4302,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z5415,Z1146,Z1146⟩,⟨Z2254,Z6548,Z2254,Z2254⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨Z247,Z4698,Z247,Z247⟩,⟨(R u93 Z1531 93),Z5635,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3312 u127 127),(R (R Z7654 u24 24) u88 88),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4894,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1838,Z5964,Z1838,Z1838⟩,⟨Z2654,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2654,Z2654⟩,⟨Z3642,(R Z7748 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z933,(R Z5274 u15 15),Z933,Z933⟩,⟨(R u103 Z2064 103),(R (R Z6354 u24 24) u88 88),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2840,Z7326,Z2840,Z2840⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4396 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),(R Z5461 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2318 109),Z6596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3052,(R (R Z7568 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z332,(R Z4779 u15 15),Z332,Z332⟩,⟨(R Z1734 u38 38),(R Z5669 u27 27),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2526 49),(R Z6856 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,(R (R (R Z7670 u24 24) u88 88) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z558,(R Z5209 u15 15),Z558,Z558⟩,⟨(R Z1868 u108 108),Z6006,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2674,Z7185,Z2674,Z2674⟩,⟨Z3715,Z7794,Z3715,Z3715⟩⟩,⟨⟨Z983,(R Z5310 u15 15),Z983,Z983⟩,⟨(R u109 Z2128 109),Z6418,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2883,(R Z7363 u108 108),Z2883,Z2883⟩,(R Z4002 u27 27)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4488 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1356 u92 92),(R (R Z5510 u23 23) u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2361 109),(R Z6644 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3083,(R Z7598 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z366,Z4808,Z366,Z366⟩,⟨(R Z1787 u39 39),(R Z5733 u32 32),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,(R Z6948 u92 92),Z2575,Z2575⟩,⟨Z3451,(R (R Z7696 u64 64) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z5230 u15 15) u23 23),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6122 u24 24) u88 88),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2745,(R (R Z7230 u24 24) u88 88),Z2745,Z2745⟩,⟨Z3762,(R (R Z7832 u64 64) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R Z1010 u24 24),Z5342,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z2183 u108 108),(R (R (R Z6466 u24 24) u88 88) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2946,Z7491,Z2946,Z2946⟩,(R (R Z4197 u15 15) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4211 u15 15) u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,Z5350,Z1031,Z1031⟩,⟨Z2189,(R (R Z6476 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2965,(R Z7500 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z141,(R Z4516 u32 32),Z141,Z141⟩,⟨Z1401,(R (R Z5529 u23 23) u27 27),Z1401,Z1401⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6664,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7612 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4823 u23 23),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u103 Z1797 103),(R Z5739 u32 32),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R (R Z7705 u92 92) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5236 u15 15) u32 32),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u103 Z2011 103),Z6184,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u102 Z2763 102),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5397,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨(R Z2238 u108 108),(R Z6524 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2988,(R Z7519 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z182 76),Z4656,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1488 93),(R Z5603 u32 32),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),(R Z6805 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3209,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z483 u12 12),(R Z4856 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1827,Z5843,Z1827,Z1827⟩,⟨Z2628,Z7054,Z2628,Z2628⟩,⟨Z3583,(R (R Z7731 u64 64) u92 92),Z3583,Z3583⟩⟩,⟨⟨Z908,(R (R Z5258 u15 15) u32 32),Z908,Z908⟩,⟨Z2050,Z6256,Z2050,Z2050⟩,⟨Z2787,Z7310,Z2787,Z2787⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4326 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5436,Z1193,Z1193⟩,⟨(R Z2265 u12 12),(R Z6566 u64 64),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3033,(R Z7548 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u102 Z286 102),Z4715,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1659,Z5648,Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z542 76),(R Z5193 u15 15),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1848,(R (R Z5984 u24 24) u88 88),Z1848,Z1848⟩,⟨Z2663,(R (R Z7112 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3651,(R Z7769 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z959 u23 23),(R Z5295 u15 15),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z2069 102),(R Z6376 u108 108),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2861 u64 64),(R (R Z7335 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4430,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,Z5471,Z1323,Z1323⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6606,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3061,(R (R Z7573 u24 24) u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u103 Z341 103),(R Z4787 u27 27),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u102 Z1750 102),(R Z5698 u27 27),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2532 49),(R Z6866 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R (R Z7675 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5216 u15 15),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u102 Z1962 102),Z6024,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2679,Z7206,Z2679,Z2679⟩,⟨Z3730,(R (R Z7802 u64 64) u108 108),Z3730,Z3730⟩⟩,⟨⟨Z989,Z5321,Z989,Z989⟩,⟨Z2151,Z6436,Z2151,Z2151⟩,⟨(R Z2891 u88 88),Z7375,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4227 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),(R Z5359 u27 27),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2206,(R (R Z6484 u24 24) u88 88),Z2206,Z2206⟩,⟨Z2972,(R (R Z7504 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R Z162 u12 12),(R Z4536 u32 32),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5537 u23 23) u32 32),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2421 109),Z6692,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z7621,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z397 80),Z4834,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u103 Z1808 103),(R Z5745 u32 32),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R (R Z7711 u64 64) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5242 u15 15),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u103 Z2021 103),Z6196,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2770 102),(R Z7258 u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u27 27),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z5401,Z1138,Z1138⟩,⟨Z2243,Z6534,Z2243,Z2243⟩,⟨Z2992,(R Z7524 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z190,Z4664,Z190,Z190⟩,⟨(R u93 Z1496 93),Z5610,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3303,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u76 Z499 76),Z4865,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1831,Z5850,Z1831,Z1831⟩,⟨Z2646,(R Z7084 u92 92),Z2646,Z2646⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩,⟨⟨Z923,(R (R Z5264 u15 15) u32 32),Z923,Z923⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6272,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2817,Z7315,Z2817,Z2817⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4346,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5447 u27 27),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u45 Z2297 45),(R Z6574 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z7554,Z3045,Z3045⟩⟩,⟨⟨Z300,(R (R Z4770 u15 15) u23 23),Z300,Z300⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5658 u27 27) u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6842,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R (R Z7663 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5197 u15 15) u32 32),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1856,Z5992,Z1856,Z1856⟩,⟨Z2667,(R (R Z7127 u64 64) u92 92),Z2667,Z2667⟩,⟨Z3689,(R Z7776 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z968,(R Z5300 u15 15),Z968,Z968⟩,⟨Z2083,(R Z6400 u64 64),Z2083,Z2083⟩,⟨Z2868,(R (R Z7339 u24 24) u88 88),Z2868,Z2868⟩,Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4454,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨(R u45 Z2335 45),Z6622,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3068,(R Z7579 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u103 Z345 103),Z4794,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u102 Z1755 102),(R Z5703 u27 27),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2552 113),(R Z6877 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R (R Z7680 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5220 u15 15),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1966 102),(R (R Z6056 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2693 49),Z7218,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3739,Z7815,Z3739,Z3739⟩⟩,⟨⟨Z997,(R Z5327 u23 23),Z997,Z997⟩,⟨Z2159,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2159,Z2159⟩,⟨(R u113 Z2921 113),(R Z7380 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4235 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R Z5368 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2229,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2229,Z2229⟩,⟨Z2978,(R (R Z7508 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z166 u12 12),Z4563,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1434 u12 12) u27 27) u32 32),(R Z5568 u23 23),(R (R (R Z1434 u12 12) u27 27) u32 32),(R (R (R Z1434 u12 12) u27 27) u32 32)⟩,⟨(R Z2457 u16 16),(R (R Z6719 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3195,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),(R Z4839 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1819,Z5768,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5247 u15 15) u27 27) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6216,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u102 Z2774 102),(R Z7271 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5408,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2248,(R Z6542 u108 108),Z2248,Z2248⟩,⟨Z2996,Z7529,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z226 65),Z4680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1527 93),Z5615,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3307,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3307,Z3307⟩⟩,⟨⟨(R Z510 u78 78),Z4887,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1835,Z5864,Z1835,Z1835⟩,⟨Z2651,Z7089,Z2651,Z2651⟩,⟨Z3637,Z7745,Z3637,Z3637⟩⟩,⟨⟨Z930,(R Z5271 u15 15),Z930,Z930⟩,⟨(R u103 Z2061 103),(R Z6290 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2829 103),(R Z7321 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R Z5458 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),Z6584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3049,(R Z7563 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z326 u15 15) u23 23) u39 39),(R Z4774 u15 15),(R (R (R Z326 u15 15) u23 23) u39 39),(R (R (R Z326 u15 15) u23 23) u39 39)⟩,⟨Z1712,(R Z5666 u27 27),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z554,(R Z5205 u15 15),Z554,Z554⟩,⟨(R Z1865 u108 108),Z6000,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2671,Z7175,Z2671,Z2671⟩,⟨Z3696,Z7785,Z3696,Z3696⟩⟩,⟨⟨Z979,(R Z5305 u15 15),Z979,Z979⟩,⟨(R u109 Z2116 109),(R Z6408 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R Z7347 u92 92),Z2877,Z2877⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4471 u27 27) u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,Z5501,Z1353,Z1353⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6632 u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3077 u64 64),(R Z7583 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z354,Z4803,Z354,Z354⟩,⟨Z1765,(R Z5714 u32 32),Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6918,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3424,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z5225 u15 15) u23 23),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6092,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R Z2731 u101 101),(R (R (R Z7227 u24 24) u88 88) u92 92),(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3759,(R (R Z7822 u64 64) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z1004,(R Z5338 u23 23),Z1004,Z1004⟩,⟨Z2179,(R (R Z6460 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u113 Z2934 113),Z7395,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4190 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4244 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),Z5376,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2233,(R (R Z6508 u92 92) u108 108),Z2233,Z2233⟩,⟨Z2984,(R Z7512 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z176 76),Z4582,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5592 u27 27),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6772 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3205,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z447 65),(R Z4852 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1823,Z5783,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z7019 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3531,(R Z7724 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z894,(R (R Z5253 u15 15) u27 27),Z894,Z894⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨Z2778,Z7280,Z2778,Z2778⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4306,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),(R (R Z5420 u23 23) u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2256,Z6552,Z2256,Z2256⟩,⟨(R u63 Z3005 63),Z7534,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u14 Z249 14),Z4700,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1533 93),Z5636,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3313 u127 127),(R (R Z7655 u24 24) u88 88),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4895,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨Z1839,Z5976,Z1839,Z1839⟩,⟨Z2659,(R (R Z7108 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3644,(R (R Z7753 u64 64) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z934,(R Z5275 u15 15),Z934,Z934⟩,⟨(R u103 Z2065 103),(R (R Z6356 u24 24) u88 88),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2841,Z7327,Z2841,Z2841⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4400 u23 23),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R Z5462 u32 32),Z1304,Z1304⟩,⟨(R u109 Z2320 109),(R Z6598 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R (R Z7569 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u103 Z333 103),(R Z4780 u15 15),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1735 u38 38),(R Z5688 u27 27),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2527 49),Z6857,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,(R (R (R Z7671 u24 24) u88 88) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z564,(R (R Z5210 u15 15) u27 27),Z564,Z564⟩,⟨(R Z1869 u108 108),Z6008,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2675,Z7202,Z2675,Z2675⟩,⟨Z3716,(R Z7795 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z984,Z5314,Z984,Z984⟩,⟨Z2133,Z6420,Z2133,Z2133⟩,⟨Z2887,Z7364,Z2887,Z2887⟩,(R Z4006 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4490 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1357 u92 92),(R (R (R Z5521 u23 23) u27 27) u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6648 u108 108),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3089,Z7599,Z3089,Z3089⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4810,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1788 u39 39),(R Z5734 u32 32),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6949,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R (R Z7698 u92 92) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5231 u15 15) u23 23),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6124 u24 24) u88 88),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2749,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2749,Z2749⟩,⟨Z3763,Z7840,Z3763,Z3763⟩⟩,⟨⟨(R Z1014 u24 24),Z5345,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2184 u108 108),(R (R (R Z6468 u24 24) u88 88) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2953,Z7492,Z2953,Z2953⟩,(R (R Z4200 u15 15) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4212 u15 15) u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5352 u27 27) u32 32),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2197,(R (R Z6478 u24 24) u88 88),Z2197,Z2197⟩,⟨Z2967,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2967,Z2967⟩⟩,⟨⟨Z147,(R Z4528 u32 32),Z147,Z147⟩,⟨Z1402,(R (R Z5532 u23 23) u32 32),Z1402,Z1402⟩,⟨(R u109 Z2409 109),(R Z6672 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7617 u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4824 u23 23),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u103 Z1798 103),(R Z5740 u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7706 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5237 u15 15),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u103 Z2012 103),(R (R Z6186 u24 24) u88 88),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2764,(R Z7239 u92 92),Z2764,Z2764⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4256,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5398,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R Z2239 u108 108),(R Z6528 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2989,(R Z7520 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z184 76),Z4659,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1493 93),(R Z5604 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2481 80),(R (R Z6806 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4857 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1828,Z5844,Z1828,Z1828⟩,⟨Z2642,(R (R Z7056 u24 24) u88 88),Z2642,Z2642⟩,⟨Z3585,(R (R Z7732 u64 64) u92 92),Z3585,Z3585⟩⟩,⟨⟨Z920,(R (R Z5261 u15 15) u32 32),Z920,Z920⟩,⟨(R (R Z2051 u38 38) u39 39),Z6260,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u63 Z2789 63),Z7311,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4332,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1195 u88 88) u95 95),Z5438,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R Z2266 u12 12),(R Z6568 u64 64),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3034,(R Z7549 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u102 Z289 102),Z4722,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5653 u27 27) u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R (R (R Z7660 u24 24) u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z5194 u15 15) u23 23),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1850,(R Z5986 u92 92),Z1850,Z1850⟩,⟨Z2664,(R (R Z7113 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3656,Z7770,Z3656,Z3656⟩⟩,⟨⟨(R Z960 u27 27),(R Z5296 u15 15),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z2070 102),Z6392,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7336 u24 24) u88 88) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4442,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z5488,Z1327,Z1327⟩,⟨(R u45 Z2330 45),Z6608,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3062,(R (R Z7575 u24 24) u88 88),Z3062,Z3062⟩⟩,⟨⟨(R u103 Z342 103),Z4789,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u102 Z1751 102),(R Z5699 u27 27),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2549 113),(R Z6867 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,(R (R Z7676 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5217 u15 15),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u102 Z1963 102),(R Z6026 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2680,(R Z7208 u108 108),Z2680,Z2680⟩,⟨Z3732,Z7805,Z3732,Z3732⟩⟩,⟨⟨Z991,Z5322,Z991,Z991⟩,⟨Z2152,Z6444,Z2152,Z2152⟩,⟨(R Z2892 u88 88),(R Z7376 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4228 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5360 u27 27),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2209,(R (R Z6486 u24 24) u88 88),Z2209,Z2209⟩,⟨Z2973,(R (R (R Z7505 u24 24) u88 88) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R Z163 u12 12),(R Z4542 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z5538 u23 23) u32 32),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6706 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z7622 u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),Z4835,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u103 Z1809 103),(R Z5747 u32 32),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,(R (R Z7712 u92 92) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5243 u15 15),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2022 103),Z6200,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2771,Z7259,Z2771,Z2771⟩,Z3799⟩⟩,⟨⟨⟨Z35,(R Z4270 u32 32),Z35,Z35⟩,⟨Z1139,Z5404,Z1139,Z1139⟩,⟨Z2244,Z6536,Z2244,Z2244⟩,⟨Z2993,Z7525,Z2993,Z2993⟩⟩,⟨⟨Z194,Z4666,Z194,Z194⟩,⟨(R u93 Z1497 93),Z5611,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3304,(R (R Z7646 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u76 Z500 76),Z4883,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1832,Z5857,Z1832,Z1832⟩,⟨Z2647,Z7085,Z2647,Z2647⟩,⟨Z3632,(R Z7740 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z924,(R (R Z5265 u15 15) u32 32),Z924,Z924⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6276,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2819 103),Z7317,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1200 u95 95),(R Z5449 u27 27),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 Z2302 45),(R Z6576 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u127 127),Z7555,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z4771 u15 15),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5659 u27 27) u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6847 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R (R Z7664 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z547 76),(R Z5198 u15 15),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1857,Z5994,Z1857,Z1857⟩,⟨Z2668,(R (R Z7157 u64 64) u108 108),Z2668,Z2668⟩,⟨Z3691,(R Z7779 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z969,(R Z5301 u15 15),Z969,Z969⟩,⟨(R u45 Z2084 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,(R (R Z7341 u24 24) u88 88),Z2871,Z2871⟩,Z3950⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1342,Z5496,Z1342,Z1342⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6626 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3072,(R Z7580 u92 92),Z3072,Z3072⟩⟩,⟨⟨(R u103 Z346 103),Z4796,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u102 Z1756 102),(R Z5710 u32 32),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2553 113),(R Z6882 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3413,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z5222 u15 15) u23 23),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u102 Z1967 102),(R Z6058 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2708 113),(R Z7220 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3741,(R Z7816 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z998,(R Z5330 u23 23),Z998,Z998⟩,⟨Z2161,(R (R Z6454 u24 24) u88 88),Z2161,Z2161⟩,⟨(R u113 Z2927 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4236 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z5369 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2230,(R Z6496 u92 92),Z2230,Z2230⟩,⟨Z2979,(R (R Z7509 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z167 u12 12),Z4564,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1435 u27 27) u32 32),(R Z5577 u23 23),(R (R Z1435 u27 27) u32 32),(R (R Z1435 u27 27) u32 32)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6736 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3196,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z440 65),(R Z4846 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1820,Z5770,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,(R Z7720 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5248 u15 15) u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6224,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2775,(R Z7272 u108 108),Z2775,Z2775⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4288,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),Z5409,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2250,(R Z6544 u108 108),Z2250,Z2250⟩,⟨Z2997,(R Z7530 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z232 65),Z4684,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1528 93),Z5633,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3308,(R (R Z7652 u24 24) u88 88),Z3308,Z3308⟩⟩,⟨⟨Z512,Z4891,Z512,Z512⟩,⟨Z1836,Z5866,Z1836,Z1836⟩,⟨Z2652,Z7093,Z2652,Z2652⟩,⟨Z3639,Z7746,Z3639,Z3639⟩⟩,⟨⟨Z931,(R Z5272 u15 15),Z931,Z931⟩,⟨(R u103 Z2062 103),Z6350,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2832 103),Z7324,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3868⟩⟩,⟨⟨⟨Z87,Z4364,Z87,Z87⟩,⟨(R u93 Z1292 93),(R Z5459 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u127 127),(R Z7565 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z329,(R Z4777 u15 15),Z329,Z329⟩,⟨Z1727,(R Z5667 u27 27),Z1727,Z1727⟩,⟨(R u49 Z2524 49),Z6853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R (R (R Z7668 u24 24) u88 88) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z555,(R Z5206 u15 15),Z555,Z555⟩,⟨(R Z1866 u108 108),(R Z6002 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2672,(R (R Z7176 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3708,(R Z7786 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z980,(R Z5307 u15 15),Z980,Z980⟩,⟨(R u109 Z2121 109),Z6412,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R (R Z7352 u64 64) u92 92),Z2878,Z2878⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4474 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1354 u92 92),Z5503,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2358 109),(R Z6636 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3079,(R (R Z7587 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z357,Z4806,Z357,Z357⟩,⟨Z1773,(R Z5715 u32 32),Z1773,Z1773⟩,⟨(R u113 Z2557 113),Z6946,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,(R Z7688 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5228 u15 15) u23 23),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z6098 u64 64),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2734,(R (R Z7228 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3760,(R Z7830 u108 108),Z3760,Z3760⟩⟩,⟨⟨Z1005,(R Z5340 u27 27),Z1005,Z1005⟩,⟨Z2180,(R (R Z6462 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u113 Z2939 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4192 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4246 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z5378,Z1091,Z1091⟩,⟨Z2235,(R Z6510 u92 92),Z2235,Z2235⟩,⟨Z2985,(R Z7513 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z178 76),Z4583,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1485 93),(R Z5598 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2470 80),(R Z6778 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3206,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z455,(R Z4853 u32 32),Z455,Z455⟩,⟨Z1824,Z5784,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z7024,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,(R (R Z7726 u64 64) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z895,(R (R Z5254 u15 15) u27 27),Z895,Z895⟩,⟨Z2047,(R (R Z6246 u24 24) u88 88),Z2047,Z2047⟩,⟨(R u102 Z2779 102),Z7307,(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4314 u23 23),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R Z5424 u23 23),Z1186,Z1186⟩,⟨Z2259,Z6556,Z2259,Z2259⟩,⟨(R Z3023 u27 27),Z7536,(R Z3023 u27 27),(R Z3023 u27 27)⟩⟩,⟨⟨(R u14 Z261 14),Z4702,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1535 93),Z5640,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3314 u127 127),(R (R Z7656 u24 24) u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4896,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,⟨Z1844,Z5978,Z1844,Z1844⟩,⟨Z2660,(R (R Z7109 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3645,(R Z7758 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z936,(R Z5292 u15 15),Z936,Z936⟩,⟨(R u103 Z2066 103),(R Z6360 u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2843,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2843,Z2843⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4404 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5466,Z1307,Z1307⟩,⟨(R u109 Z2321 109),(R Z6600 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3055,(R (R Z7570 u24 24) u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u103 Z335 103),(R Z4781 u15 15),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1736,(R Z5689 u27 27),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R Z6862 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5211 u15 15) u32 32),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1870 u108 108),Z6012,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2676,(R (R Z7203 u24 24) u88 88),Z2676,Z2676⟩,⟨Z3725,(R Z7797 u108 108),Z3725,Z3725⟩⟩,⟨⟨Z985,(R Z5315 u27 27),Z985,Z985⟩,⟨Z2136,(R Z6424 u108 108),Z2136,Z2136⟩,⟨(R Z2888 u88 88),Z7365,(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4492 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R (R Z5525 u23 23) u27 27),Z1358,Z1358⟩,⟨Z2382,(R (R Z6650 u64 64) u108 108),Z2382,Z2382⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7604 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4813 u23 23),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1789,(R Z5735 u32 32),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z6952 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R Z7699 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5232 u15 15) u23 23),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 Z2008 103),(R Z6166 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2757 u38 38),(R (R Z7232 u24 24) u88 88),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3764,(R Z7847 u64 64),Z3764,Z3764⟩⟩,⟨⟨Z1018,Z5346,Z1018,Z1018⟩,⟨(R Z2185 u108 108),(R (R Z6470 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2958,(R Z7494 u108 108),Z2958,Z2958⟩,(R Z4202 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4215 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5353 u27 27),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2198,(R (R Z6480 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2969,(R (R Z7502 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨Z148,(R Z4534 u32 32),Z148,Z148⟩,⟨Z1406,(R (R Z5535 u23 23) u32 32),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6680,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7619,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4827 u32 32),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1799,(R Z5741 u32 32),Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z6972 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z7709 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5240 u15 15),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z2013 103),(R (R Z6188 u24 24) u88 88),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u102 Z2768 102),(R (R Z7241 u92 92) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4258 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5399,Z1127,Z1127⟩,⟨(R Z2240 u108 108),(R (R Z6530 u64 64) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,(R (R Z7521 u64 64) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z185 76),Z4660,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1494 93),(R Z5605 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u108 108),Z6815,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3301,(R (R Z7643 u24 24) u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u76 Z489 76),Z4861,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1829,Z5845,Z1829,Z1829⟩,⟨Z2644,Z7082,Z2644,Z2644⟩,⟨Z3586,Z7733,Z3586,Z3586⟩⟩,⟨⟨Z921,(R (R Z5262 u15 15) u32 32),Z921,Z921⟩,⟨(R (R Z2052 u38 38) u39 39),Z6262,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R (R Z2810 u23 23) u39 39),(R Z7313 u108 108),(R (R Z2810 u23 23) u39 39),(R (R Z2810 u23 23) u39 39)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4342,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z5443 u27 27) u32 32),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R Z2267 u12 12),Z6570,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3035,(R Z7550 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u102 Z292 102),(R Z4768 u15 15),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5656 u27 27) u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6840,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,(R (R Z7661 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z544 76),(R Z5195 u15 15),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1851,(R Z5988 u92 92),Z1851,Z1851⟩,⟨Z2665,(R (R Z7114 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3661,Z7774,Z3661,Z3661⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5298 u15 15),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u102 Z2072 102),Z6396,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7337 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4450,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1329 u25 25) u30 30),Z5489,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u45 Z2332 45),Z6618,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3066,(R (R Z7576 u24 24) u88 88),Z3066,Z3066⟩⟩,⟨⟨Z343,Z4792,Z343,Z343⟩,⟨Z1752,(R Z5700 u27 27),Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5218 u15 15),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u102 Z1964 102),(R Z6028 u64 64),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2682 49),Z7209,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,(R Z7807 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z992,Z5324,Z992,Z992⟩,⟨Z2156,(R Z6446 u64 64),Z2156,Z2156⟩,⟨Z2893,(R Z7377 u108 108),Z2893,Z2893⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4231 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5361 u27 27),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2210,(R (R Z6488 u24 24) u88 88),Z2210,Z2210⟩,⟨Z2975,(R (R Z7506 u24 24) u88 88),Z2975,Z2975⟩⟩,⟨⟨Z164,(R Z4546 u32 32),Z164,Z164⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5539 u23 23) u32 32),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z7626 u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z406,Z4836,Z406,Z406⟩,⟨Z1815,(R Z5748 u32 32),Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R (R Z7715 u92 92) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5244 u15 15),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2023 103),(R Z6208 u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u102 Z2772 102),Z7262,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4272 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5405,Z1140,Z1140⟩,⟨Z2245,Z6538,Z2245,Z2245⟩,⟨Z2994,Z7527,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z195 1),Z4668,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1498 93),Z5613,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3305,(R (R Z7647 u24 24) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z501 76),Z4885,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1833,Z5858,Z1833,Z1833⟩,⟨Z2649,Z7086,Z2649,Z2649⟩,⟨Z3633,(R Z7741 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z926,(R (R Z5266 u15 15) u32 32),Z926,Z926⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6284,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2820,Z7318,Z2820,Z2820⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4358,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z5454 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6578,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z3047 u127 127),(R Z7556 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R (R Z324 u15 15) u23 23) u39 39),(R (R Z4772 u15 15) u27 27),(R (R (R Z324 u15 15) u23 23) u39 39),(R (R (R Z324 u15 15) u23 23) u39 39)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5660 u27 27) u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,(R (R Z7665 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z548 76),(R Z5201 u15 15),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨Z2669,(R Z7171 u64 64),Z2669,Z2669⟩,⟨Z3692,(R (R Z7781 u64 64) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z970,(R Z5303 u15 15),Z970,Z970⟩,⟨(R u109 Z2110 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2872,Z2872⟩,(R Z3982 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,Z5499,Z1350,Z1350⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6628 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3073 u64 64),(R (R Z7581 u92 92) u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z347,Z4800,Z347,Z347⟩,⟨(R u102 Z1757 102),(R Z5711 u32 32),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2554 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,(R (R Z7685 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z5223 u15 15) u23 23) u27 27),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u102 Z1968 102),(R Z6074 u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2714 113),Z7221,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3756,(R Z7820 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z999,(R Z5333 u23 23),Z999,Z999⟩,⟨Z2170,(R (R Z6456 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u113 Z2928 113),Z7385,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4240 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z5370 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2231,(R Z6500 u92 92),Z2231,Z2231⟩,⟨Z2982,(R (R Z7510 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z172 76),Z4578,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1437 u12 12) u27 27),(R (R Z5587 u27 27) u32 32),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6752 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3197,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z441 65),(R Z4847 u27 27),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1821,Z5775,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3509,(R Z7721 u92 92),Z3509,Z3509⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5251 u15 15) u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6228,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u102 Z2776 102),(R Z7275 u108 108),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4298,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),Z5410,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,⟨Z2998,(R Z7532 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z244 u101 101),Z4696,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1530 93),Z5634,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3311 u127 127),(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R (R (R Z533 u12 12) u15 15) u27 27),Z4892,(R (R (R Z533 u12 12) u15 15) u27 27),(R (R (R Z533 u12 12) u15 15) u27 27)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨Z2653,(R (R Z7095 u24 24) u88 88),Z2653,Z2653⟩,⟨Z3641,(R Z7747 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z932,(R Z5273 u15 15),Z932,Z932⟩,⟨(R u103 Z2063 103),Z6352,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2835 u127 127),(R Z7325 u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R (R Z4379 u23 23) u32 32),Z88,Z88⟩,⟨(R u93 Z1293 93),(R Z5460 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3051 u127 127),(R (R (R Z7567 u24 24) u88 88) u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4778 u15 15),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1733 u38 38),(R Z5668 u27 27),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6855 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R (R (R Z7669 u24 24) u88 88) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z557,(R (R Z5208 u15 15) u23 23),Z557,Z557⟩,⟨Z1867,(R Z6004 u108 108),Z1867,Z1867⟩,⟨Z2673,(R Z7181 u108 108),Z2673,Z2673⟩,⟨Z3710,(R Z7790 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z981,(R Z5308 u15 15),Z981,Z981⟩,⟨(R u109 Z2122 109),Z6416,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,Z7362,Z2880,Z2880⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4476 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1355 u92 92),Z5504,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6640 u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3080,(R Z7596 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z360,Z4807,Z360,Z360⟩,⟨(R Z1786 u39 39),(R Z5732 u32 32),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3430,(R Z7689 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5229 u15 15) u23 23),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6118,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2736,(R (R Z7229 u24 24) u88 88),Z2736,Z2736⟩,⟨Z3761,(R (R Z7831 u64 64) u108 108),Z3761,Z3761⟩⟩,⟨⟨Z1009,(R Z5341 u32 32),Z1009,Z1009⟩,⟨Z2182,(R (R Z6464 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2942,(R Z7490 u92 92),Z2942,Z2942⟩,(R Z4196 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4247 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5379,Z1095,Z1095⟩,⟨(R Z2236 u108 108),(R Z6512 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2986,(R (R Z7515 u92 92) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z179,Z4584,Z179,Z179⟩,⟨(R u93 Z1486 93),(R Z5601 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),(R (R Z6794 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3207,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3207,Z3207⟩⟩,⟨⟨Z459,(R Z4854 u32 32),Z459,Z459⟩,⟨Z1825,Z5839,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7039,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3581,(R (R Z7729 u64 64) u92 92),Z3581,Z3581⟩⟩,⟨⟨Z906,(R (R Z5255 u15 15) u27 27),Z906,Z906⟩,⟨Z2048,(R (R Z6248 u24 24) u88 88),Z2048,Z2048⟩,⟨(R u102 Z2780 102),(R (R Z7308 u24 24) u88 88),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4316 u23 23),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,(R Z5432 u32 32),Z1187,Z1187⟩,⟨Z2263,Z6560,Z2263,Z2263⟩,⟨Z3028,(R Z7538 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u102 Z277 102),Z4704,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u80 Z1648 80),Z5644,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2512 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u127 127),(R (R Z7657 u24 24) u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z539 76),Z4899,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1845,Z5980,Z1845,Z1845⟩,⟨Z2661,(R (R Z7110 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3647,(R Z7762 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5293 u15 15),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z2067 102),Z6366,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2846,(R (R Z7333 u24 24) u88 88),Z2846,Z2846⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4422 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,Z5467,Z1321,Z1321⟩,⟨(R u109 Z2323 109),(R Z6602 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3056,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u103 Z336 103),(R Z4782 u15 15),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1737 u38 38),(R Z5691 u27 27),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2530 49),(R Z6863 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R (R Z7673 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z593 76),(R Z5212 u15 15),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6016,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2677,(R Z7204 u92 92),Z2677,Z2677⟩,⟨Z3726,(R Z7800 u108 108),Z3726,Z3726⟩⟩,⟨⟨Z986,Z5317,Z986,Z986⟩,⟨Z2144,Z6426,Z2144,Z2144⟩,⟨(R Z2889 u88 88),Z7367,(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4498 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1359 u92 92),(R (R Z5526 u23 23) u27 27),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2383 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7610,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4815 u23 23) u32 32),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1791 u39 39),(R Z5736 u32 32),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6957,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z7702 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5233 u15 15) u23 23),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 Z2009 103),Z6172,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2759 u38 38),(R (R Z7235 u24 24) u88 88),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3765⟩,⟨⟨Z1019,Z5348,Z1019,Z1019⟩,⟨(R Z2186 u108 108),(R (R Z6472 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2959,Z7498,Z2959,Z2959⟩,(R (R Z4207 u15 15) u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33607 ok33607)
