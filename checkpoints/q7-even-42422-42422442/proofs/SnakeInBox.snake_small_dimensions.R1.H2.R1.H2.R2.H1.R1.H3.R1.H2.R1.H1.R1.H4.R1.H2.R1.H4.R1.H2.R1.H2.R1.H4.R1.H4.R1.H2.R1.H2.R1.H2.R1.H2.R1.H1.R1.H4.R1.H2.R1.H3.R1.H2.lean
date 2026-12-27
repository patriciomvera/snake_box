import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s29367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 57349) (lf 57349)) (node (lf 15637815461) (lf 131956428636256) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115941660810297348) (lf 1071947981182058534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639757) (lf 7231916401692590342182) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205143286557491204) (lf 17046683715) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 8265042160611307880494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663175) (lf 140750777180230) (lf 1663175) (lf 1663175)) (node (lf 9224480056519836713138) (lf 9003083065844430651448) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 1008906383028650038) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1130511267736879112) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1153018270757289992) (lf 1827027) (lf 1827027)) (lf 9445872513900345131228)) (node (node (lf 103914386137229) (lf 117659287601196) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 738675560972320788) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 9003074035555431710734) (lf 7047258149) (lf 7047258149)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 1062946279485440048) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1153052357631524902) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783085) (lf 9298167918430513791028) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173961) (lf 1108015258960576620) (lf 15101173961) (lf 15101173961)) (node (lf 1135041812513980596) (lf 9003083072441500418116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 1080973874818842696) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 698139315498287116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1153030365385375752) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 794649) (lf 100067638165556) (lf 794649) (lf 794649)) (node (lf 4362592311) (lf 747682760361295894) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 1153055654958497812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 10939990040) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 918820091528314908) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 1130533261190987832) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762366017710) (lf 1153029268558086192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552966797) (lf 94568939421740) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 7896125307828606435400) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 9002641686692668473352) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365750) (lf 9076861061328427384936) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1677910037) (lf 1144046257687216240) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719513) (lf 1071941932861472780) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 6789194529629104635916) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 11611185285) (lf 131953610063926) (lf 11611185285) (lf 11611185285)) (node (lf 1144019871287656622) (lf 747687708499165220) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16577847527) (lf 1153056754604359702) (lf 16577847527) (lf 16577847527)) (lf 3473729))) (node (node (node (lf 4764917767) (lf 13691543628) (lf 4764917767) (lf 4764917767)) (node (lf 26941189349415) (lf 8265042159511796252716) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 1098986071620747332) (lf 1679437) (lf 1679437)) (node (lf 141303419347177) (lf 1153055656837546032) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 1080959579020197934) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 9372081028500401651824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839069209) (lf 6789140484234552836104) (lf 5839069209) (lf 5839069209)) (lf 1024123)) (node (node (lf 84122774184073) (lf 105563585773596) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 882790748645785614) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1153003977508569102) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 100617059360903) (lf 139651399532616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 1130537657895387172) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1080992019110461640) (lf 1153022670682914852) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 139654083887216) (lf 12416589961) (lf 12416589961)) (node (lf 918844288368394372) (lf 1130538757541249062) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104396091597) (lf 1153018272770555942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1188989885655097348) (lf 783715955561054232) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8781505959233624260750) (lf 7896026217641687826484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958087) (lf 1071984265065775208) (lf 1958087) (lf 1958087)) (node (lf 68727329415253) (lf 1153056756886061112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516339626117) (lf 900827140743299136) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1130531058946473992) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 7305793433487435923464) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 990895282651873428) (lf 139649520484396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 828747553519894548) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 1153056754067488782) (lf 7852564517) (lf 7852564517)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 1008889885857841176) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 1130537658700693552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503521126143666995246) (lf 8560118009296671146032) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 8265006136212335362102) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 1130537662861443182) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 8707908146763358076998) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834823) (lf 112155823800387) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 747682759690207244) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1153051256106614792) (lf 15101305037) (lf 15101305037)) (lf 141304358904033)) (node (node (lf 319523) (lf 12080283700) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 1130504671606538262) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 7305658333195195957270) (lf 7047274567) (lf 7047274567)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 7527055302971760164908) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 1130537659237564472) (lf 13490512009) (lf 13490512009)) (node (lf 62129856913457) (lf 9002902917461288992816) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828892453707914) (lf 1080971124496269356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638579237) (lf 1135017065582329928) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068487) (lf 7231763262812585050120) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 1153052362329145452) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759301641) (lf 95667712540696) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 1107970729880502284) (lf 12416622745) (lf 12416622745)) (node (lf 2089183) (lf 7305739392490930634764) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 99517413499013) (lf 12885590080) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 1130504672546062372) (lf 4362543153) (lf 4362543153)) (node (lf 16577781927) (lf 6789194542823244169252) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 688195) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 9371864818334892130348) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 140750642962500) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177905) (lf 8781532985775163473976) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161436819) (lf 819754099167117364) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 698136016694919176) (lf 134702591025301) (lf 134702591025301)) (node (lf 696393) (lf 1153011673687425032) (lf 696393) (lf 696393)) (lf 2089211)) (node (node (lf 828746454143238280) (lf 117658213859356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 1044920335231418382) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 7231871352502177021966) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 11879637157) (lf 131955086458956) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 140754334023716) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1153029267752779812) (lf 16040960235) (lf 16040960235)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 6420241640352802766872) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 828759096714264624) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 1153029267886997542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778629) (lf 878307490654584856) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446959) (lf 900818887158333492) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040648847) (lf 1108013062084804712) (lf 16040648847) (lf 16040648847)) (node (lf 7852433461) (lf 9076689904751377694788) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 107215269298240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 1130534357481406472) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 9002893888271801679880) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718)) (node (node (lf 778255) (lf 109962840309806) (lf 778255) (lf 778255)) (node (lf 16980123837) (lf 891797948303196180) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 1153011674492731412) (lf 15638241477) (lf 15638241477)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 140754334122032) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 9076626843361478115376) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997285959254020) (lf 783720904101576748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174817457) (lf 8265042165009354391606) (lf 16174817457) (lf 16174817457)) (node (lf 5704818709) (lf 140754334629998) (lf 5704818709) (lf 5704818709)) (node (lf 69826975031351) (lf 9003074066341757288518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963853893275631750) (lf 1144026463994478659) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543159) (lf 1130504670935449612) (lf 4362543159) (lf 4362543159)) (node (lf 14832738461) (lf 1153056753664835592) (lf 14832738461) (lf 14832738461)) (lf 141304224686273)) (node (node (lf 1466531) (lf 138550545711156) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 1130512368188047382) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 9076680872263355498518) (lf 7449927719) (lf 7449927719)) (lf 3359035))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 810742496564248620) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 891820488761327684) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107241) (lf 8781713125362212110384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239499) (lf 810743601377476654) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286629) (lf 9298167929425630068808) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 1152999579059339272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974953) (lf 9076897093423981297774) (lf 974953) (lf 974953))) (node (node (lf 204821) (lf 10201235480) (lf 204821) (lf 204821)) (node (lf 516139) (lf 698140415144149006) (lf 516139) (lf 516139)) (node (lf 140752589668572) (lf 8707754992490189996044) (lf 140752589668572) (lf 140752589668572)) (lf 3547567)) (node (node (lf 10846928735012479320070) (lf 138551351017536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744817) (lf 1130512369127571492) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584161865) (lf 8707655926492527198244) (lf 7584161865) (lf 7584161865)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 7084369475098456277038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 1062958374113345606) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952497) (lf 8560181064089500958776) (lf 17248952497) (lf 17248952497))) (node (node (lf 46731190509587) (lf 1080962877555081268) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 1130493675550572552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 598041) (lf 8781397851398063046664) (lf 598041) (lf 598041)) (lf 14020088513050675347548)) (node (node (lf 101165338640520) (lf 139648446742556) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056363) (lf 1130534357884059662) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 1153018271159943182) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 12416589991) (lf 15033172052) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 882796796832153638) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 9076689887159191650340) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230536) (lf 6715398552731947221016) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 891809493645049904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855504637150434525356) (lf 8781713119864653971494) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 900803497552822404) (lf 1080953530968047640) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369155862660497452) (lf 9371846808334429126708) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1974477) (lf 1130534364192292972) (lf 1974477) (lf 1974477)) (node (lf 138554908754148) (lf 8781713136357328388164) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3691192343) (lf 963880277192015939) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 1130538755527983112) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 8707754990291166740488) (lf 6510321741) (lf 6510321741)) (lf 141304358887615)) (node (node (lf 237593) (lf 123156980039726) (lf 237593) (lf 237593)) (node (lf 12684992669) (lf 1062934734143586324) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 8707691946493453205524) (lf 15906676901) (lf 15906676901)) (lf 3457327))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 900805693018800156) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1130512370469748792) (lf 7047028805) (lf 7047028805)) (node (lf 16175194287) (lf 8707746005082144538672) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093899) (lf 819749701120606252) (lf 112710479093899) (lf 112710479093899)) (node (lf 3557187603) (lf 9371909859828724056118) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 140753998405750) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 9076897071433748742214) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 139648916504660) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543129) (lf 1044920335097200652) (lf 4362543129) (lf 4362543129)) (node (lf 8523604055) (lf 6789140486433576091660) (lf 8523604055) (lf 8523604055)) (lf 1157564759124345024)) (node (node (lf 10773348927599370608674) (lf 112162400469046) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114341567) (lf 1130534358420930582) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 9076843001849941131286) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 7527091331768779194412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 1062957274601717828) (lf 1679563) (lf 1679563)) (node (lf 141303419363561) (lf 9003083061446384140336) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95667109314694) (lf 918829992434565166) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987297813) (lf 1008918473160163404) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 6124994647185017716744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852597305)) (node (node (lf 3825410057) (lf 94568469331996) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 747682759824424974) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 12282355879) (lf 117661166649416) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695665) (lf 1130533259848810532) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257865) (lf 1153018272636338212) (lf 15638257865) (lf 15638257865)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 16107724912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 9371765740242601426990) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480269) (lf 1098987171132375110) (lf 15906480269) (lf 15906480269)) (node (lf 16443662515) (lf 9076843020541638803512) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 900819991971561526) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1130500272620437512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 8707655911099364409352) (lf 1827037) (lf 1827037)) (lf 114852565098911132447113276)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 1130538755930636302) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1153029266276384782) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 15637880999) (lf 123159664394326) (lf 15637880999) (lf 15637880999)) (node (lf 46734412161093) (lf 1044926383417786406) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722466349) (lf 1153051257985663012) (lf 62129722466349) (lf 62129722466349)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 12416491657) (lf 138553498501216) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115943859833552900) (lf 1130534359494672422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127639725) (lf 7305703377987562766374) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1188989884648439812) (lf 734172511369134104) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781442908838841073806) (lf 9298059828740921819182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1958091) (lf 140754334302278) (lf 1958091) (lf 1958091)) (node (lf 2007157) (lf 1153052358839484472) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 1080963977066709046) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 891797947497889800) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 7231952413996934955016) (lf 1827019) (lf 1827019)) (lf 9445872513900345000124)) (node (node (lf 121506572181645) (lf 123156845821996) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 747682760227078164) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 9076861011850404134926) (lf 7315693637) (lf 7315693637)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 7379562404179991855128) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 1071953478740197424) (lf 118210990497927) (lf 118210990497927)) (node (lf 69826572574823) (lf 9076897053841562697766) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476770955) (lf 878296495806578716) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849709) (lf 9298239976024551850036) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079629) (lf 1130538762238869612) (lf 16175079629) (lf 16175079629)) (node (lf 138554908639412) (lf 1153052359644790852) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 84023517546404981246148614) (lf 1135017068199903304) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 698140415009931276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1153049057083326472) (lf 8389369933) (lf 8389369933)) (lf 141304359002353)) (node (node (lf 794689) (lf 105565196386356) (lf 794689) (lf 794689)) (node (lf 4362592303) (lf 1130494776001740822) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 6493992586751244533782) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 963856087936303132) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 1071957876786708536) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 8560181059691454447664) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 1008900885470511148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308953267) (lf 8855355999663247949896) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 6051171642093026263048) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280234678) (lf 9076897090125446414440) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1677910025) (lf 1144046255204073539) (lf 1677910025) (lf 1677910025)) (node (lf 12416639129) (lf 1130534357749841932) (lf 12416639129) (lf 12416639129)) (node (lf 17114603743) (lf 7305703363693911605260) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 15369347237) (lf 138550679928886) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1130494776941264932) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 6494001601647080685604) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 13690830915) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060971) (lf 8855337969871575646252) (lf 61026184060971) (lf 61026184060971)) (node (lf 42336231399437) (lf 1130537660042870852) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177961) (lf 1153056756349190192) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 1080971124630487086) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 107762542403652) (lf 99517816152213) (lf 99517816152213)) (node (lf 712729) (lf 7231862342004387381256) (lf 712729) (lf 712729)) (lf 1040507)) (node (node (lf 101715094462613) (lf 109961632350236) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1130511268139532302) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 6493992582353198022670) (lf 1876131) (lf 1876131)) (lf 3162383)) (node (node (lf 127005875364007) (lf 13690896460) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 1107975678689460260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227)) (lf 3211609)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 15637881009) (lf 139654889193596) (lf 15637881009) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 140748629696550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091565) (lf 1153022670817132582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268778631) (lf 810737553325326360) (lf 10268778631) (lf 10268778631)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 1630351) (lf 1130534363923857512) (lf 1630351) (lf 1630351)) (node (lf 8389566549) (lf 8560181070686570725444) (lf 8389566549) (lf 8389566549))) (node (node (lf 6641530511650192507012) (lf 918839888039215168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 1062934733338279944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403)) (lf 14093884496544902529086)) (node (node (lf 990895282651873420) (lf 98967723868206) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 1130504671472320532) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 6493992585651732906004) (lf 6778560549) (lf 6778560549)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 6420241642551826022428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 1107982275759226928) (lf 1646665) (lf 1646665)) (node (lf 13503584177088541573166) (lf 8707691961886615994416) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1155085) (lf 864776894858919964) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 7527172402059630149686) (lf 12953460909) (lf 12953460909)) (node (lf 1089988771729391762) (lf 1108016360619688046) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8523800631) (lf 9003056051943247773766) (lf 8523800631) (lf 8523800631))) (node (node (lf 118207768879239) (lf 1080976071694614604) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 1130494775330652172) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 9003083039456151584776) (lf 16980386013) (lf 16980386013)) (lf 141304358904001)) (node (node (lf 1351843) (lf 117659824472116) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 882790749182656534) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 9002803823975835500566) (lf 7047274535) (lf 7047274535)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 8855220876281263800364) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 1130538758749208632) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722695729) (lf 9076689893756261417008) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7527046286980775231620) (lf 1135001675037114412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864371) (lf 8265105225299742343240) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609976533143) (lf 7305550239107557474312) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913385) (lf 9076897092324469669996) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677910025) (lf 100065759117336) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 140747891376140) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 8707691942095406694412) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 882795697320525860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 7231916400593078714404) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 1597524) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 9372026947921477763116) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124496039062568972) (lf 140754334285892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248952553) (lf 9002893914660080746552) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 698139315229851656) (lf 103915996881045) (lf 103915996881045)) (node (lf 696345) (lf 6494001586253917896712) (lf 696345) (lf 696345)) (lf 2056435)) (node (node (lf 84122707067016) (lf 123155772080156) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466523) (lf 1130531059349127182) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1153012773601722382) (lf 1892515) (lf 1892515)) (lf 3277079)) (node (node (lf 12416508069) (lf 138552156323916) (lf 12416508069) (lf 12416508069)) (node (lf 614467) (lf 792724804284579878) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 8560181053094384680996) (lf 15906726091) (lf 15906726091)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230564) (lf 7379472332187444281368) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736550504451858498) (lf 1130504673351368752) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104127393965) (lf 8560181054193896308774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110511187370117) (lf 900809545872900120) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446957) (lf 8265042163909842763828) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978770662473870) (lf 1130538761970434152) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329169461) (lf 1153030369411907652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 1008911880586788928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 1098963530357309448) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 9076680864566774104072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953199)) (node (node (lf 4228046863) (lf 112161863598126) (lf 4228046863) (lf 4228046863)) (node (lf 12685058221) (lf 1130512368053829652) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 9002803822876323872788) (lf 15638241445) (lf 15638241445)) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 7379508363183486566428) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 882806692436803640) (lf 7047028807) (lf 7047028807)) (node (lf 132507192058031) (lf 1153022671488221232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797112474035109892) (lf 878297596391964716) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1080969475564880044) (lf 8855337975369133785142) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7852433429) (lf 1130538762775740532) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421719) (lf 9076861042636729712710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386017198226) (lf 123158389325908) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655833) (lf 882790748511567884) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 8707529812508821061644) (lf 16980353181) (lf 16980353181)) (lf 141304224555201)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 1040447) (lf 1044920335768289302) (lf 1040447) (lf 1040447)) (node (lf 7986798663) (lf 8560181045397803286550) (lf 7986798663) (lf 7986798663)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 8855247897879028072492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012041) (lf 1130512371275055172) (lf 15638012041) (lf 15638012041)) (node (lf 141303419363565) (lf 9003074054247129382960) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1215997189164187654) (lf 819750800632234030) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339638464533) (lf 9371954905720602493000) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 5534689829625983565832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986815033) (lf 1153055660998295662) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 1130485979371716622) (lf 417835) (lf 417835)) (node (lf 843877) (lf 9076689873965052117004) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 10847144912193109418018) (lf 139650862661696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115557171377) (lf 1044925283906158628) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282160193960349040712) (lf 8781442902787499622436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 7379517380278345973806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 1130533262130511942) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 9002902921859335503928) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 1135006073083625524) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 747682759421771784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792315561036808216) (lf 1153012773199069192) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 14020088513050675347516)) (node (node (lf 101165338624136) (lf 95669054717996) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056347) (lf 1098963530759962638) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 1153022669206519822) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 11879637129) (lf 16107044948) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 1130511269750145062) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1153030367264423972) (lf 1941613) (lf 1941613)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 1044936280432214152) (lf 7084333434206809341976) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736550504384708614) (lf 1130512369932877872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368015970476) (lf 9003074048749571244070) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 1134996726496591896) (lf 1138699) (lf 1138699)) (node (lf 1369155863667154990) (lf 8855355988668131672116) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1843401) (lf 1099008061853302892) (lf 1843401) (lf 1843401)) (node (lf 1135041812513980596) (lf 9003074065242245660740) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838675991) (lf 963880284506996808) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 140747891343368) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 8781541966586139164680) (lf 8389402717) (lf 8389402717)) (lf 9445881521099734106334)) (node (node (lf 532509) (lf 131953073193006) (lf 532509) (lf 532509)) (node (lf 16980091053) (lf 1071941933398343700) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 8560181044298291658772) (lf 16443547845) (lf 16443547845)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 8265042150715703230492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899512329) (lf 1044936279022436408) (lf 4899512329) (lf 4899512329)) (node (lf 16040943791) (lf 8781532981377116962864) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 878307491996762156) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 9371846814931498893376) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 140754334695542) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 1153055658313941062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 139646433132611) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 1130531059214909452) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 7305649320498383061004) (lf 778327) (lf 778327)) (lf 1157564759124213952)) (node (node (lf 10773348923200854310916) (lf 12214501430) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 1130537656955863062) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 9076861016248450646038) (lf 16577798375) (lf 16577798375)) (lf 3375425))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1130533261996294212) (lf 13758980235) (lf 13758980235)) (node (lf 16175194345) (lf 9076870037741356564528) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 918841538044854318) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9372026965513663807564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 712789) (lf 7231799291609604079624) (lf 712789) (lf 712789)) (lf 958521)) (node (node (lf 204809) (lf 95667980976156) (lf 204809) (lf 204809)) (node (lf 1548459) (lf 1130494775464869902) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 1153052355886694412) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 11745419399) (lf 123158724870216) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 1071946881670430756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175145189) (lf 8707691955289546227748) (lf 16175145189) (lf 16175145189)) (lf 3375437))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 7379562416274619760686) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 1130537660177088582) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 9003074058645175894072) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 900827140072210486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 828747552714588168) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 8781442887394336833544) (lf 1810643) (lf 1810643)) (lf 141304224719085)) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 140747891392526) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 8560181040999756775438) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 15637733513) (lf 131955757547606) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943860034904130) (lf 1130531060959739942) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792233005) (lf 1153052357497307172) (lf 68726792233005) (lf 68726792233005)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 15637880997) (lf 139653010145376) (lf 15637880997) (lf 15637880997)) (node (lf 125907571875973) (lf 1098969578946330662) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307900154029) (lf 9002803832771928522790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9740205143286557491204) (lf 878287699444989976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651726) (lf 9371846805035894243374) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663119) (lf 1062977065811017832) (lf 1663119) (lf 1663119)) (node (lf 7852679253) (lf 9076897063737167347768) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339658901) (lf 1144014371850010678) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 1130512367248523272) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 9002839845076273135624) (lf 2056415) (lf 2056415)) (lf 9445872513899808129212)) (node (node (lf 846763051944411276) (lf 131952938975276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 1130494775867523092) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1153051256509267982) (lf 7315693605) (lf 7315693605)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 7527172385566955733016) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 1130534360165761072) (lf 15503909063) (lf 15503909063)) (node (lf 69826572574767) (lf 1153055656166457382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 13624254603) (lf 13624254603)) (node (lf 12953460911) (lf 9372080995515052818484) (lf 12953460911) (lf 12953460911)) (node (lf 131956429390024) (lf 140754334613612) (lf 131956429390024) (lf 131956429390024)) (node (lf 2023543) (lf 1153055658179723332) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 1144024267454660680) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 738675560435449868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 9003074032256896827400) (lf 6241755165) (lf 6241755165)) (lf 141304359002337)) (node (node (lf 1297089473536032792) (lf 109963242962996) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 532543) (lf 792718756635082774) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 7305649325995941199894) (lf 7449944167) (lf 7449944167)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 6641611587432091074604) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1130534360702631992) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946281) (lf 8707755012281399296048) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918820095354028164) (lf 1008913530458210348) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 1008916274136907848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 6124958618387998687240) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 9003083094431732973676) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825410071) (lf 85772107743256) (lf 3825410071) (lf 3825410071)) (node (lf 12953526453) (lf 1098963530625744908) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 9002803818478277361676) (lf 1827031) (lf 1827031)) (lf 3195139)) (node (node (lf 12148056197) (lf 109964048269376) (lf 12148056197) (lf 12148056197)) (node (lf 4362592313) (lf 792723704772952100) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 7231871364596804927524) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 918828887621337132) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1107993270875504708) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 7305793459875714990136) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 129752774959212) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510256201) (lf 7305649318299359805448) (lf 6510256201) (lf 6510256201)) (lf 1007723)) (node (node (lf 101715094462601) (lf 112160655638556) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 891797947900542990) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 7231862345302922264590) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 127005338427527) (lf 117661435084876) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620096901296) (lf 1130538757407031332) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449976939) (lf 8707745998485074772004) (lf 7449976939) (lf 7449976939)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 15637815433) (lf 6346382606463792283672) (lf 15637815433) (lf 15637815433)) (node (lf 1026930679425286276) (lf 140754334040102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057627309) (lf 7305793449980110340134) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110511187370119) (lf 819744752580083736) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622125) (lf 8265006135112823734324) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958031) (lf 1099005862830047336) (lf 1958031) (lf 1958031)) (node (lf 8389566517) (lf 8707755023276515573828) (lf 8389566517) (lf 8389566517))) (node (node (lf 702645114753925252) (lf 918839882200670272) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 1130533257969762312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 8707745983091911983112) (lf 1728667) (lf 1728667)) (lf 14093884496544902398014)) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 882790749048438804) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 8707601874500905631764) (lf 15906709733) (lf 15906709733)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 1130538758212337712) (lf 4899528773) (lf 4899528773)) (node (lf 13503584177088541540398) (lf 8781478938181588418608) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 42334217674763) (lf 918820090991370268) (lf 42334217674763) (lf 42334217674763)) (node (lf 16174686381) (lf 900819986669961270) (lf 16174686381) (lf 16174686381)) (node (lf 5704933445) (lf 1130538762373087342) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 9076843028238220197958) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 1135019267223158860) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 792718755963994124) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 1153052355618258952) (lf 15101304989) (lf 15101304989)) (lf 141304358772929)) (node (node (lf 1368227) (lf 123157382692916) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1130511268676403222) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1153018271696814102) (lf 7986864231) (lf 7986864231)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 7379508371979579588652) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 140749837656120) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171696) (lf 1153030368069730352) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 918828892453707908) (lf 1135014320024813612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 29140480991253) (lf 8855401035659521736776) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 8707502788712033533960) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 1153055660864077932) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 105563317338136) (lf 3825410071) (lf 3825410071)) (node (lf 1007677) (lf 140754333827084) (lf 1007677) (lf 1007677)) (node (lf 17248821471) (lf 9002893890470824935436) (lf 17248821471) (lf 17248821471)) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 1130511269615927332) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266164902) (lf 7305703376888051138596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 9372080991117006307372) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601103884) (lf 1044943975603830854) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 141303419314353) (lf 9076680890955053170744) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 98966985932852) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 698140414741495816) (lf 134702859460757) (lf 134702859460757)) (node (lf 794697) (lf 7231871349203642138632) (lf 794697) (lf 794697)) (lf 2056427)) (node (node (lf 101165338640532) (lf 131951865233436) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 1062934733740933134) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 7231916388498450808846) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 11208532105) (lf 139651667968076) (lf 11208532105) (lf 11208532105)) (node (lf 680003) (lf 1130500274633703462) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 8707755005684329529380) (lf 15906726059) (lf 15906726059)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1044931881714614408) (lf 7527046284777389129752) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027664485213765386246) (lf 882802294390292528) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9298240007368016167116) (lf 9076689888258703278118) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490004101) (lf 900827138058944536) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381430828) (lf 8855337974269622157364) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1679561) (lf 140754334580840) (lf 1679561) (lf 1679561)) (node (lf 139104664576181) (lf 8707908145663846449220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733705035423876) (lf 1008913531800387648) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669463) (lf 1130537656016338952) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1153029265873731592) (lf 1810525) (lf 1810525)) (lf 141304358953151)) (node (node (lf 6375530511) (lf 11677630510) (lf 6375530511) (lf 6375530511)) (node (lf 12685058205) (lf 1044920335634071572) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1153018271562596372) (lf 16443613413) (lf 16443613413)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 7379517370382741323804) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528713) (lf 1130511270958104632) (lf 4899528713) (lf 4899528713)) (node (lf 17114734831) (lf 7305793455477668479024) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797121270128132100) (lf 810742501865848876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 9371846809433940754486) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 140753864188020) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 1153051260267364422) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026202252887867526) (lf 138549404860500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 891797947766325260) (lf 4362543157) (lf 4362543157)) (node (lf 8523620447) (lf 9002677717688710758412) (lf 8523620447) (lf 8523620447)) (lf 141303419248833)) (node (node (lf 55528894341157) (lf 105565330604086) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 1130531059885998102) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 9002902903167637831702) (lf 7986798631) (lf 7986798631)) (lf 3506491))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 9297969755648862617644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 1044942876092203076) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194349) (lf 9076861030542101807152) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 9298239987019668127816) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 6789068426640514777096) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974905) (lf 1153056760509939822) (lf 974905) (lf 974905))) (node (node (lf 1677893641) (lf 123155503644696) (lf 1677893641) (lf 1677893641)) (node (lf 11585104751533025017898) (lf 738675560569667598) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 876645) (lf 8781713105571002810380) (lf 876645) (lf 876645)) (lf 3211529)) (node (node (lf 10847144907794593103878) (lf 112163608428616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728441) (lf 1130531060825522212) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404873) (lf 9002803831672416895012) (lf 132506789404873) (lf 132506789404873)) (lf 3227975))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 7896026214343152943150) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 1071965573368102982) (lf 15906480325) (lf 15906480325)) (node (lf 16577896691) (lf 1153030368606601272) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 1144013272338382900) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 1130494775062216712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 7231916385199915925512) (lf 761931) (lf 761931)) (lf 14020088513050675216444)) (node (node (lf 1286299) (lf 98967589650476) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 1130537656418992142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 8707745986390446866446) (lf 1990819) (lf 1990819)) (lf 3211553)) (node (node (lf 15637815463) (lf 16912449620) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 891803996086911014) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 9003074047650059616292) (lf 68727060930637) (lf 68727060930637)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 6715425574329711493144) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 1044931880975925296) (lf 14430052551) (lf 14430052551)) (node (lf 9298226494919463764140) (lf 9076861025044543668262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 1144003925751349272) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667154988) (lf 9298077846437966217268) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1974473) (lf 1130537662727225452) (lf 1974473) (lf 1974473)) (node (lf 138554908754100) (lf 9076861041537218084932) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 47832447000599) (lf 1008916278633300040) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 140754333794312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 9002902895471056437256) (lf 6510321693) (lf 6510321693)) (lf 9445881521099733975230)) (node (node (lf 794653) (lf 138550143057966) (lf 794653) (lf 794653)) (node (lf 16980091037) (lf 1098963531162615828) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 9003074038853966594068) (lf 16443547813) (lf 16443547813)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 9298059818845317169180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 1130531062167699512) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 9002893910262034235440) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 918828892922937388) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 963875879145603136) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 6493884492663606050824) (lf 5839052823) (lf 5839052823)) (node (lf 135805189939383) (lf 8781713156148537688168) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1677910037) (lf 1144037461594194016) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 1062934733606715404) (lf 101717107974297) (lf 101717107974297)) (node (lf 1040479) (lf 9002749775282748817420) (lf 1040479) (lf 1040479)) (lf 1157564758318907584)) (node (node (lf 10773348927598900822020) (lf 117659958689846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 1130538756467507222) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 1153052356557783062) (lf 15638257863) (lf 15638257863)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 13423108168) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 900814489111822380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 1071964473856475204) (lf 1925323) (lf 1925323)) (node (lf 17248952559) (lf 1153052358302613552) (lf 17248952559) (lf 17248952559))) (node (node (lf 1543675923) (lf 95668451049518) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9372081008709192351820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794711) (lf 7305586267904576503816) (lf 794711) (lf 794711)) (lf 860217)) (node (node (lf 466969) (lf 98966515908636) (lf 466969) (lf 466969)) (node (lf 1548443) (lf 792718756098211854) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1153055654421626892) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 12282290311) (lf 131954818023496) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545776) (lf 1130534359360454692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241481) (lf 9002839860469435924516) (lf 15638241481) (lf 15638241481)) (lf 3457357))) (node (node (node (lf 40133852209159) (lf 16912449603) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384938639) (lf 900815588623450158) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1107994370387132486) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 9076861034940148318264) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 100066497560630) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 1130504670667014152) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 9002803816279254106120) (lf 2056413) (lf 2056413)) (lf 141304224719037)) (node (node (lf 1946329101) (lf 112161729380396) (lf 1946329101) (lf 1946329101)) (node (lf 8389140541) (lf 140754333843470) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1153030365788028942) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 12416589989) (lf 138552827412566) (lf 12416589989) (lf 12416589989)) (node (lf 97926090784102505085681668) (lf 1062940781927301158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110016382146554406048989228) (lf 1153055656032239652) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 15637717129) (lf 138554572243056) (lf 15637717129) (lf 15637717129)) (node (lf 1026932878649893058) (lf 1130537658029604902) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507057823917) (lf 9076590809066900946982) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1188989885655097350) (lf 774708756306296856) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8781505959783715618958) (lf 7379517383576880857140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827015) (lf 1130533264412213352) (lf 1827015) (lf 1827015)) (node (lf 7852679221) (lf 1153055657374416952) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190661) (lf 1144021519950659638) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258023) (lf 1044920334828765192) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 1153022668803866632) (lf 1826971) (lf 1826971)) (lf 9335178535360133824700)) (node (node (lf 990878240020267148) (lf 138550008840236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 792718756500865044) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1153052356020912142) (lf 7852564549) (lf 7852564549)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 9298059816646293913624) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 1098975076504469552) (lf 14430036103) (lf 14430036103)) (node (lf 69826438291503) (lf 7231952435987167510576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 7379562420672666271798) (lf 16174686383) (lf 16174686383)) (node (lf 16309215443) (lf 1099009161364930670) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 1153056757691367492) (lf 7986896951) (lf 7986896951))) (node (node (lf 118207768879251) (lf 1144024269602144328) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 1130493675819008012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 9076861008551869251592) (lf 8389369885) (lf 8389369885)) (lf 141304359002305)) (node (node (lf 303139) (lf 112162266251316) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1130500273559961622) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 9076536757075279380502) (lf 7986815079) (lf 7986815079)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 7084333445201925619756) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012103) (lf 1098979474550980664) (lf 15638012103) (lf 15638012103)) (node (lf 62129856946225) (lf 8781541988576371720240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 1080958479508570156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 1080973869248577608) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 6493893499862860808200) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050110474928310) (lf 9076870070726705397868) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 204823) (lf 94568200896536) (lf 204823) (lf 204823)) (node (lf 106115288703129) (lf 1130537656284774412) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587351) (lf 1153018271025725452) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 15369412773) (lf 112163071557696) (lf 15369412773) (lf 15369412773)) (node (lf 4362575921) (lf 828752501791981604) (lf 4362575921) (lf 4362575921)) (node (lf 16577781959) (lf 1153012775078117412) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 1335380) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 9298077842039919706156) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 1130538759554515012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419347121) (lf 8560172056890246201400) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 1144009973803499566) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 698134917183275016) (lf 134702591025317) (lf 134702591025317)) (node (lf 794709) (lf 8781388844198808289288) (lf 794709) (lf 794709)) (lf 2072827)) (node (node (lf 101715094446217) (lf 10469670940) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 1130512367651176462) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1153011674090078222) (lf 1990887) (lf 1990887)) (lf 3522835)) (node (node (lf 8486322024707295297670) (lf 123158993305676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 140748495478820) (lf 565315) (lf 565315)) (node (lf 109412288176133265261412394) (lf 8781532974780047196196) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 7379400274593406222360) (lf 15637880969) (lf 15637880969)) (node (lf 1026932878448541828) (lf 828759098861748272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127590605) (lf 8707745999584586399782) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004103) (lf 864780748853870616) (lf 13490004103) (lf 13490004103)) (node (lf 62125695688749) (lf 7527172400960118521908) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681671) (lf 1130537662458789992) (lf 16040681671) (lf 16040681671)) (node (lf 7852564533) (lf 9002902928456405270596) (lf 7852564533) (lf 7852564533))) (node (node (lf 810733705035423890) (lf 105564055699520) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957927) (lf 1071941932593037320) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 8781532959386884407304) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102)) (node (node (lf 188431) (lf 105564793733166) (lf 188431) (lf 188431)) (node (lf 12953559197) (lf 1130511268542185492) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 140749300785200) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 9002839867066505691184) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 7896107283534492270646) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433477) (lf 140753461534830) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260727) (lf 1153049061244076102) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 819738705199775878) (lf 1135019264605519939) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655861) (lf 828747552983023628) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 1153055654153191432) (lf 16980353229) (lf 16980353229)) (lf 141304224686305)) (node (node (lf 1400995) (lf 131953475846196) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 891797948437413910) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 7305793441184017317910) (lf 7449927751) (lf 7449927751)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 11678277678) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 7527082324569524437036) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 140754334187576) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792527921200) (lf 9076843016143592292400) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 8855446071655795523656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 8781289765007005958152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913337) (lf 1153056760375722092) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677893641) (lf 109961363914776) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 698139315632504846) (lf 516147) (lf 516147)) (node (lf 17248821469) (lf 8560181039900245147660) (lf 17248821469) (lf 17248821469)) (lf 3514795)) (node (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 891802896575283236) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908841) (lf 8560081973902582349860) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 810743596075876398) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980237) (lf 1130531063107223622) (lf 13758980237) (lf 13758980237)) (node (lf 16175145137) (lf 1153029269094957112) (lf 16175145137) (lf 16175145137))) (node (node (lf 15944596496403) (lf 1008905283517022260) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 738675560167014408) (lf 134702322458773) (lf 134702322458773)) (node (lf 794649) (lf 7305658325498614562824) (lf 794649) (lf 794649)) (lf 2072701)) (node (node (lf 828746454143238280) (lf 138548935098396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1071941932995690510) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 9076590795872761413646) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 15637733541) (lf 14362001492) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 1130504672680280102) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 9002902910864219226148) (lf 16040943787) (lf 16040943787)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1044936279761125512) (lf 8264916047727113371672) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736542807803314182) (lf 1130511270421233712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9298240007368016167084) (lf 1153030367398641702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490135177) (lf 1008895936929988632) (lf 13490135177) (lf 13490135177)) (node (lf 11216124835161333678124) (lf 9298059832039456702516) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1843405) (lf 1071986464089030764) (lf 1843405) (lf 1843405)) (node (lf 139104664461493) (lf 1153049061109858372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1107970729612066824) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 8560181037701221892104) (lf 6510321749) (lf 6510321749)) (lf 141304358887647)) (node (node (lf 1288081174635397134) (lf 117659421818926) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 16980091061) (lf 1130531059751780372) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 7305739396888977145876) (lf 15906676933) (lf 15906676933)) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 7379562406379015110684) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 891813891691561016) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735727) (lf 8560172052492199690288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049483) (lf 810742495423397932) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 8855401025763917086774) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 140754334679156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805995245751) (lf 1153052359779008582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386017198214) (lf 138546787287107) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825639449) (lf 1130512367516958732) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 6493992581253686394892) (lf 794719) (lf 794719)) (lf 1157564759124345056)) (node (node (lf 10773132750418740527108) (lf 109963377180726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 1062934734277804054) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 1153030366324899862) (lf 6912794663) (lf 6912794663)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 1130531062973005892) (lf 7181279307) (lf 7181279307)) (node (lf 132507192107185) (lf 1153051258790969392) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 9372081006510169096264) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 7231790284410349322248) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958569) (lf 1153056760912593012) (lf 958569) (lf 958569))) (node (node (lf 3825410069) (lf 131951596797976) (lf 3825410069) (lf 3825410069)) (node (lf 1564861) (lf 1130493675953225742) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 9076861010750892507148) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 10847144912192639614982) (lf 13422461000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197728433) (lf 1062939682415673380) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175145191) (lf 9076590807967389319204) (lf 16175145191) (lf 16175145191)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 8855256906177794457646) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758931085) (lf 1130534361642156102) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 9003056044246666379320) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 792718755695558664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844770111562) (lf 7305703361494888349704) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 14020088513050138345532)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1107970730014720014) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 8781532962685419290638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 12416508041) (lf 17046683732) (lf 12416508041) (lf 12416508041)) (node (lf 1613893) (lf 1130512369261789222) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 9076861023945032040484) (lf 68727060930605) (lf 68727060930605)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 7181017131) (lf 7379508360984463310872) (lf 7181017131) (lf 7181017131)) (node (lf 13490512007) (lf 1130531061630828592) (lf 13490512007) (lf 13490512007)) (node (lf 9298240007367613317292) (lf 1153051258119880742) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885804043) (lf 1144021517937393688) (lf 2885804043) (lf 2885804043)) (node (lf 11879702701) (lf 1008905279020630068) (lf 11879702701) (lf 11879702701)) (node (lf 1974497) (lf 1108015261108060268) (lf 1974497) (lf 1974497)) (node (lf 134706416615604) (lf 1153051260133146692) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3691175943) (lf 1080973872671359048) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 698136016963354636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 9076689871766028861448) (lf 6241820749) (lf 6241820749)) (lf 9445881521099197104318)) (node (node (lf 532505) (lf 139649654702126) (lf 532505) (lf 532505)) (node (lf 1564735) (lf 738675561106538518) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 9076861015148939018260) (lf 15369543845) (lf 15369543845)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 9371846795140289593372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 1062950677531951160) (lf 7047028745) (lf 7047028745)) (node (lf 17114718383) (lf 9076680886557006659632) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 918841537910636588) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 9372081002112122585152) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 6789032397843495747592) (lf 7986667543) (lf 7986667543)) (node (lf 1144050111280365782) (lf 9003074085033454960744) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 13745439023113) (lf 1135039058432458864) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 1130533258238197772) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 8560036924712169029644) (lf 15101321431) (lf 15101321431)) (lf 1157563658807279808)) (node (node (lf 12148121765) (lf 123157516910646) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 140754333909014) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 9076897045045469675542) (lf 15638257831) (lf 15638257831)) (lf 3440961))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 7896107278036934131756) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 1130534361507938372) (lf 1663115) (lf 1663115)) (node (lf 16175194289) (lf 9076897059339120836656) (lf 16175194289) (lf 16175194289))) (node (node (lf 10109185075051545919507) (lf 1008901984982138926) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93091568025196665124454420) (lf 1135030259721961556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 712777) (lf 6493992579054663139336) (lf 712777) (lf 712777)) (lf 1693418338862825528)) (node (node (lf 3825410057) (lf 100066027552796) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 1130504671069667342) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1153056753933271052) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 15503515783) (lf 138551887888456) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151800) (lf 1098968479434702884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145161) (lf 9076626836764408348708) (lf 16175145161) (lf 16175145161)) (lf 3490125))) (node (node (node (lf 1188963496369373188) (lf 17046986878) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7010555477762724118670) (lf 7896107279136445759534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1130538759688732742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 1153051259327840312) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 963877534855512118) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 882790748243132424) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 9076590792574226530312) (lf 1810587) (lf 1810587)) (lf 141304224653501)) (node (node (lf 10478164998020038557708) (lf 11543412780) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 698140415546802196) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 8707908115977032499214) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 11879620745) (lf 139652339056726) (lf 11879620745) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 1130533259983028262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057873069) (lf 6789194543922755797030) (lf 132507057873069) (lf 132507057873069)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p29367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16340238443202711f420550038b22400a808c4c30a25403e2d78416a01b016420b500b80b216ca804c15b010d1fce41187f30ab1401e174869ea00b06a402b8fa38b6a3e8a044c5e90c31021e04380010111400e22185e09fcb0f9c01784009e173f9437d82211e16187a800c5b71f4d3f8e7f186149f0f19d437d86988f933e1c3e441818302044a7ffc02f1fc13ff60d485b703ad3e3e0d4814906023e3c0434ffb84ca07527fcc3e9035216dc0eb84191fef0bf425c86c49feb1f5c7f581d49fe71d6c7f8c7b90fb23e6a066c043019916ce1f485b3097610627f7cf330fa53dee7bd878c9fdb0ba40884feb8fda1e2a7f4c56d0c813f9e13381d49fcb1bec30b8fe38ada1a627f0c3e70b0e12bc2004f7b8f721f6420b44d787e211147bd44d589aa140426b4fdf8cea166c2bb4fdd89621002778c3ef1de1001602a8123000a0212406c30910193f6e2d984c108311d6604283258fda1d62191c32306c20c927ecc03b1f6d3d9e0d38f66901b06a44064fd78f0e1d9640c87649fab003c005812e9fa706a40ea8f8d010920362d5805f03ad1dae091878905f720343b542f785f60d6417b4f3b8a8a107426746a3877e3cea34ec44d0b22178209bc37d06f20dec52a4133826e005c099461f8d46157c34e461b8c3e157430d4fd1905a1e5640b87949f9f167c0e64fcd8bd219027e5c0a101853f2633a869a9f8f19d42cd869a9f8b0fbc2cf81cd0202009405c840e9f870eec18e4fc18aea00927dfc55b0aba19023ffc7b90ffd3ef63a187f88377069c018823903753eee33a8fb09f7303840884fb78142031a7dac6e90dce1cea363c6750d3d1b0e36185670d8d079e0d685c903cd11b61db846c9f6720fc3dbc3550f8a1eda3d7c81f0f5d3ec62e087130d813ebe36086bf063613427d6c31509a1062e0ba818a8e331c647d5c3b70c813ea605080c49ec305e40ba80c49c533d847144223835e088c0124fa780b23e0a7d2cee50696042a7d1c30303ad3e861db83da9f3f01640168f828fa31d4c3a1c7430fa2105a7cec0190aed3e6e2db841787d2105a203c3ef080d3e6636b86dd1d093e5e1f4806308313e5615d83749f270d741b782529f2306b42e285769f1f075c7c6c7c30ea53e2e7c589b10d1626a27c5c68d0d2227d27c4c0830ef31de47c3c8230ea91e7e40c879e9f0b174c0ea87c30ff11e6e410879a9f070fa420b8f8181063dfe3e888210ea53df6110827e9ef701042064f79939e066c4b6467b8aee1bac33d85129eef012c206481d87460f2a3a5c74b10393dd628d86f087ff0f9c1ff441387d2104a7b9c8210fa128de0d381ba941f28dc0cf8a0e8de71b843794f7180ce0262378c6e10de13dbe7b78aed027a2baa7b7c14f02862dfa7b6c6e107061bca7b5c5b90bc119de37586769ed31d843bd46778cee144a7b3c2d30b0200d40de40cd81c20432064c0c9001a03327b2c6e90a8e1aec38e4f63870e17ec37b47058dd20ee42a1872d0e3a17041c8852b0e0a17a408a44f58a863d8a236c22105420a12235c46b09ea11b27b1c6e90e5a3c5e1dc871e87cb14bc38241158dce1c0c38286750b2a15da087c10f001e04521f1c3e506ae0f8a3a3c04b08111d1600487470e8911be052846f018d393e1508f169c5338a436a8e4e9ec31b743688e309ebf0efc3904f5d8b22101a7adc581037509de19082bb0225029e053827701b13d662e38675062a1b127abc2c306e93d5615d831e9ea7012c08847218dd21c827a8c3ef035601340124809904220227a7c481090f121c262851296e32dc45b785129e9b167c026840a8f9b1fb43e64f4b90461de27a4c6750d891e06070804905de04423a4c7490f0102a60bc80a89e8f07040124f45891612241424f43835a079a3b6c52d0ed93d062b6869a9e7b0d2c79e4f3f86960e3479ec2ab07b53cc60ba8f309e771ba42a4863f0e3d3ce60d685cb03cd1f2e3e5876190321d82797c1751e5d1da64068768900b20644024f378cea1a6279ac6e70e093cce41187c88f2320a43c84f2782ea3c9a798c5311e5f0e3c0c54f2d8f9a1fb43bf4f2b8a5e11fa3f1c7c910461f8a76fc5311dbd3c9e2998f269e531f2441187fa9e4f0e740c54f1d8d1a0e0c37a4f15854a3c52326cf1d0c9920ce41988350f453c9611082809e4716ec2f04f218ab61b0278fc5c10d813c7641988351021205678085f7105a19343a6c74d10293c061c28f009e373b9c4124f19906e209c7864f17871a0f6a786c3811e193c561a583da9dc70d1c7714f1386d20a22788c1af03620dd2787c22104b13bfe77f89dc9de71b847794f0d8dc2149c34686f49def0e8477b4efb9df60f2a785c1bf0726094a784c7bd0f4b20a43d24f0787e60fd42894f0590be21740124f038bee08f2780c5270bee1bda77fc29312f53bf637083350d1a0f2c3798efb904e1ef277cc395020a062277bc2b706193bd61a181709de7149c37a4ef18b361032777c7770f8720843c147518ea21f0a3f8c7430fe21562776c08b025205c23ccc8170f313bae1df83b70e711e5e41a87969dd3038401248279052209a3b8c8350ee120f641e87738fde1dca773c83510653b961a28ee387160f6a770c39304a93b7e0ba80c10edb0e640c5474f8e9e1db276ec56d0aba0e7429981890e0e041434f418982ea062276dc09702e53b662f8836f0a25) (ReplayFast.packedGroup 6 0x3b2a865c58b146e3cb4200414d812e10ac6dd90b91caa432c70e814d1cfa080c1078df71d8200c411987ed0eee423c4a5c4491d650536194814d06020c8c4a550cb815642e472a81f703da39f46fb8257029a08cc4a350c9841e39f2863c949129a0a344a350c5831e36ea861c38d07b60d8c12c50c19f661c2a85fc041081142f60fa8ec0a1773d2c0de4a21822e104426a84bd1c3a39f4191814d0602288285cc20d041242de8548ec0a16b10b485650b38dba3b02858c105072a14c40c450af88ee1022856c48b1d6542ae2488ec6a1531b7473e5065807241940de42cd8eaa1d4c7a587c3037a28dc0ea81d706fe0b3410e83a90e82429e3d6830ca14b16dc0318267202d0ff601b83fca14709f42e28f429b4f12f46d3505180c24142850c34107b517b61ba8247848e17b411547d580ba403c13487d4a13f0aec178509d9e660ffa84dc2690c51426614a80d3045a026c06350798aca1852115c0a30455369683c8da4a12f1b746e450958dae37523e5c583013a00cc11b80b50f960ffa1fec4b107f91c062958700a127165c207502380be408a846d08d1ba542460a68305097e2882847cf731f3520062f48800a11b19d482c508b8b0e1002844c1d71fd610627d7cef70f0e15547d750878afe3bda08dc94f02362762842c0410b22102a841c2651fad42061c781889b4f12ec6d34121936e04844ec5071896241c283fc6590bc141f64e0812113f541ee7f78418a0f312f425f8df0a0ef01ac7bb50758b2240aa22dc45b015141ce5e78bd10a2541c6834857f006e1fec7998400a09f016c827506d8b560752834c57f0ba5410e7f58ffca06301747e950179f8a3e6a7fcc59708153fd61dd831e9fbf1cd41f141878a5a061a7edc09d04de3f5e0698fd703a93f4e7cd85b704ca3f163ec878d03a93ebe40586289f0b172c2144f778b7a10a27b1c0631ff13c2e2ca8f0a9eb70fbc7bb4f1d8b923eba781c0571fa53c060d58fc4902b1b8440a4ef78b563e1276ec57b20853b662d78ff48ed7018c3b548358dda3b62414c6ed1db9208e1c38f0290430fbc836481f80a6413a2fec6470bf9205e02b8ffa90030fbc7ef47f780c6405a3fac3e91fb51fbe03190308fdb069c7ad47eb8dc23d8a382c70509e91be637086f88373069c0dc41b7834e06da0dec1a703790fee1f383fa87fb0f9c1fe440387ce100a3f4c32b1ded07460d481d088330fa420c41d5835207520e9c1a903a51c2e371870a8e231b8c388470d8dc61c323f3c6e11e011f7e3708f1c8deb1b8437a441b87d2106a37bc6e10ded1c3e371870e8f8b10e483440df8f8a037a3b7c7c50edd1d9e3f787668f731fbc3ef475b8f721d6a3ebc7ed0fad1f7640b87dc8f4f207c3d345e79052179a3a0c8290e811ece41a87b28f5720d43d5475f90461d7a004c8210011179e40085e68ab31fdc2ac47e58fea156227bc7eb09ed1ed63f384f68f671f9427b47678fd213da1aac7b506a91d063d9835481bf1d9c06f40098e820022837c56d0c2d403e02e900e9ffb018c7fe500b886a402a7e7c1ab1f9d06ee2c281ba9f37018c7cd43e58dce0f923a3c3ef0e8d393e1db8e4e9e2f1ba478b4f5d87de3d72053c06f014d1db60ba876c81d705dc07546818dd61a02115c1af04551c6e374871a8e3b1ba438e471f8dd21c7a0c2c1750309061e0ba8186831b05d40c641cd83560732204c3ef0811103e1f7840e8be31bb42f847038dce1c0a380c6e70e0110a61f88428858b06c416244ab87ea12aa383c6e70e0d3bce1c48ef288170fbc2054f5f8a923d7a81fc5c7207d3d961de8f649e7301dc79c4f4d87de3d32836c47708153d662668f589fdb03847f6425d88be144a12bc25706b6097226bc59b09ad419e27b835520ce1fa27eec4391fb941ae04e80d2a0d300dc7ee50138b2e404a833c7ef0f69419616381108f1b1ee43c6506385fa12e409a430f861e0dd282cc5c120b13e160d482670c923e127bdc5a91ef541862d48fbca0bf15142694fdd87ce15fc7ee505187d241427a4c5c906263d2282ec0e50a251bf637e861ea0b706a413781d488030f9c20041d78352075a811c1a90b56408a7fac1a9201e09bc7fa50598e261afa7c3c5951f0d415e0018082a0ab00ac0aa8084a0a703540125051897a10627f3c1a91fcd413e2d58ffaa09b15fc2d286490ba5412e33a90078b36401a824c5e9208f1bec30a47ff8eb61ffc2e950458ffe1d6a7afc63f1ebd410e32585d2a0831f2404250119f1a01fa264c4c9202140fe1f88075099a10a2401c82310052066069876390421d8a405c819101517f611b858308ca17f281ec78305311dae18484c10ed63ff23cdc1a90f3540ee314880f8f1a1ee4407440d87de011c206503987920a6a3d8c8350f620d52801c5bd200540de0d48265010e3e340e8503587721cac1f04ffb83523fea819c58d0bd2194430c441587d21052818c3011ff93fc60318ff11ff9407e031901e9fe33fc43c6502f871a094a816c5bb1e9140ae1f7840ca053105c3eac0d30eca1f52813c54501ca13423cdc1d505361e0e3cd8782a04b0d6c13f50238602075a810c509099d404e1f780472025407e2d98feb1f453fce7f980849f4706a47d145fd8bca17f280ec4b90d85406e1f88591008e110c20650198ad215ac012501787d20c247ed8ffd1fd73fac3eb501587e2)) (q (ReplayFast.packedGroup 6 0x3e7c81c80571c3a43640f88e550c92174c86fc7fd21bb0c9404350d98136027c2aa821b0136349c81c80531b06028402b8e1d00a209d406c50399f3e027c76085551bee160481c8ec70b4a026c69380850eaa1d4c1928f4b0f861ff43f681bd0ba608b432186491caa3b3c84d8e1d21a707c485450cd88c20ffa84dcec7013e3b042d2906d03ae097c19782b307b239f27cfc09b02b6349a2aad0390136349c7cf8d8300a6020c7cf8d831d8e027c76085a50ea60c9486688090ffa395432485d30aaa426a856c1eb1cf93e7e7cf90aca19b026c6938053013e3b0476387530f8607a470e90c984de41b281ccf9f1d66026c693802d005e37dc74e859f203711042064f9f9d8e027c76085a50136349c7d380271f3d3f9e09f80849f3f026c693802d005e37dc74e859f08ee103a7c1c591089a103204fc09b1a4e027c75984351d8e027c7598f831caa3e7c8528e1c9f3f3b1c04f8eb30b5e026c69381ef1f3e37da650c04b1de120860178fa6813f122c04f481983de37da3aec1f91cf918b62308f5c8aaf110c81540fb8b623f9a04fcf831caa3b1c04d8d271b06027c73e80fb0f8618ac0fc8e1c81f7027c73e85570136349c7c18e5500a61d4c3ae808300fe03ec6ab809d0c5a433c6cf462d81f6355c215809b1a4e18b421d8e9c8c5b155c2c8804b040a102c6fb8461046602d207dc42b219e367c02180fb013610ec69345578136349c01682051bed027e04d8d271f06395476390cd1aae027c0138003005a00bc6fb8e9d0b26057c2ab8753010e10ac41045578136349c13480531031027e8668d570136349c7c18e551d8e09a40298fdb0eaa1d4c7a587c31ee620243158e1d0b7e18b47598447013e155c32181ef1bee0b443118eca8c5b4324807462b8b62205a311c2d521b90b462c785e0813f3e0c72a8ec7194209a404d8d27219a014c7ed87550ea61d5c3cf876301a6027c81c87c31e96355c29e83b30c461c347fd88371c3a07bc6fb901b1d3a162c0de82d105921d022abc62b0aae18b2866c09b1a4e3e0c72a8ec704d2014c014809d219a3f6e04d8d2702be01fa7c1cec721b2434c6ab81f51c3a16c47c190df1fb6360a86fd0ad013610d46934f839d8e07d470e809b1a4e434c6ab802921b243446c1848b1d663b1c2d8809b1f06349a868c5b10052434286ec5890379436e15d8320a1b3026c693805703ea387286ac4b12195434e1058e7d21a63b1c0fa8e1d0b62026c6938057040237dc01690d503aa09bc6c1848b1d6643247f950d7a11e1d4a86ac09b1a4e00b480850c98136349c8648431008e3a72869c09b02b2349a868c26f01063e340ea50cf8136055469350cd90321d4a040c0290101432604d8d27085610c407d408180a6403c7bf8080a1730ed477250b7a18a360a794c3ff1e52174a85ac05b099542ae1e4829ca1331224759507f806208cc51b50638efa3b3a7f6c03705a606f24a5c4b908351da602f830103ad132e04e9082891f13e426940eb824e03aa14dcf4b0ff6174a06dc19b0529026e85c8e5501363acc3b48df701b6009c020803d00763a746cf8d57085a12c411990ca81b7036c04d8eb30ed20a6c760848f085610b483a8e9c891f036c04d8eb30ed20a6c7608df7091e162c2c48e9d1d961144778448f85363b046fb894b0996123c74e80e10072367c51087cf0e9206f416990c892970a6c7608df721723954163894b02c205946cf82f7006a163c0de87770efe1f0c3e68ecf14423a7422881fb0efa38747638dbb80c616dc7f34a21896210024a5c067013207ec2288e1d1d3a00e40de908f0eed123e0338a210f0a1f4c2658e9d0072252c3e78749037a123c0fd8e1d00c616dc7fe90630831123e0b08165091d132e22884cb134928860338f331e96252c74e8451099602640de8161006a367a4a5c039080212c46cf81610221132e03384510132083c0b0848f9cfa0b4c6cf429b9bee0a6c24790a8853742e472a8027008200f401d8e9d1b3e355c25882330535123e0b284330b52019c85c8e55013207dc70e80630dae3b2c247844f1d39123e24784b11fda367a247c0390b020a6c20087c71e661f0c3fd81d5051e174a04dd0b91caa026c020803f007a00ec74e8df71b3e355c12b84b1046625fa14dc4392195026e04d848b1b05026e06d844900ce02640b28e7d216642e472a80670132059473e83c902c2367c6518c9f03f616f47bb82071c3a13142658df700b60994169803505363fec2a985b1037a3b1c3bb877b091e1d8c3cf851301a6026c04e8d5681370a5411680d30136426429880c285371e143c38f4b0f3e06f414d85790c86178206dcdbb01b6063c6c140fb9d3a164441040db9b76036c07d8e1d03ee07ec85b40fb812e10ac4a5805f039e1da46fb90b91caa28841078ec10b023bdc2468ec681b736ec07d8d5701b639f41078ec109163acc26a8433029b12f44ec40db80ca00ec04c813b014236ec85c8e550dba1b6c7608ecb1d9e07ec2c78e1d00be0c040a6878905f6036c091c66b0bc1036e2b4856b0b7a009475980db097a048a3bec5b920fd05360e88ffd04ce42ac75940fb9b7643146c1814d01f61da61018207216d03ee03280ab217239546fb8257006208cc4bd90b51d3a010404c813b219a39f410781671d82367c3f6817d09d203743be876901f543360208ef10db6) (ReplayFast.packedGroup 6 0x14b476f89d5219e15426e0c6ab1b81433e399870f13be20dc29185f5104e1bc4862c68b13ad42f60cf894e941f0e341cc8a0f0336066451150b78f3209c2859c6770d3d42be80387dea15b20dc41387dea1530da412a509d87b642661b18254a1170ee439683e0a113148434586f4a0ef1a2c77950658d563b52831cf1b0de941063a58838a00f3c6c7ed4ff9876e0f827eec52d21013f6e1d68f7f8d561c32778c2b70f613ba61bf851f015e03e40bf4ecf9e361c323dcc7b9105d3b2e0258ff89d8f15b430a4ec18766065c38681171d671a941904e9d83b209fa73ec5fb1ab136a62968f2e99bb0ed41a083de861f0eec187828899b336a466e806300c2336266ecda919de017c66e4da980aa015c02c8da89cab015c21a85b7010a3dfc20c4e1d8b1641fa225c44b20ed37de2c785911d35367e029807e9b07054c7f68d578ef2021a0c1c043022605d40c185129a4f01b477447e18b6e075225bc7b30fc212da651cf8920fd027e07182c48137026c246809e903300b47c490d28ebb42743aa4717805e057c2f7d0411fc1155e01590550f923f7223dc4b5211509ee25c82fd211109e616381bc830315b434f409b8136349c13c8e9d005e11ec6c1805301061d4c7b981811c3a027c244827a88f7027c04d8d2704f23a74218909884db160401685ab00a61d543a98f4b0f861fb40de881f20da075c15b837f04d609b4238c7b10f1e08f213cc5571aae09e47c18ec084f3026c693843f21d6060470e809b1a4e360c3a987c308e23b0440f82791caa17bc85444718aae3e0c6ab4279864a1ff43a987c30aae355c13c804b0302387404d8d271b06014c04f8c9f0b5610fc83685d304be1b7436b86431cfa3b2c767859b200e103c2b3856d08f611c432087170ced155e13c804b0aae3b043ae8ef10dae3b2a3aec1811c3a026c69385571d8216ac21580290882328a2abc09b1a4e00a40c08e1d0aae3acc2db865f886a3e9a2abc2790b22012c2ab445b805610ec51042798cbe39546cf845b0136349c13c8e7d02a600ac6c1805300fe1d7440c8df699473e9c7594819840242ca3aec7551e96026c693802b013e0b4c7b381bd1d82162c2dc869d1d3919e616981b68cbf367c04d8d2704f239f40a981811c3a00ac6c18053013e01fc3a987c31ff616dc84c445b813e197c32d8e5508b63b0213ccd9f04f23b040c08e1d0b56026c69390af21de43b22f7c58103fa37da22dc1811c3a026c693802b1b06014c827878b064a055403f4279a19e09e218bc65b0d3909e604d8d270056360c029807f0302387404d8d27040a37dc04f85b90056360c02987550ea63ccc3e1820b1caa3fec13c85530b6e3b2c759858f062e0c66215865b0bc10c5e04d8d270056027c5108e9d0886418a13dcf9b1d65060685e8ec103021d7213cc58905b201fc3bc81bc8303360c862809b1a4e056403990bd1d82026c6938ec71caa09e46fb802d1b06014c7ed87551e96188c765858f030242b404f85c5035a0c6416382d31b3e03842f0827b1aae41fc2c5844d1d3909ee22d80431d3a162c8324279a17a07bc7604181a16e04ec85e8ec1215a026c6938d831d8e395404f85c500a6328c64f807303f239f418b8f4303de097c13d82791bee00b403f87550eae3d2c3cf86231d960c6416382d31b3e03841e482950466355c0c083750cf20b1222dc04307de009420780b902250c6604d8d27005a014c03f87551e96188c765858f0ea63dcc0de85530b163a742f0809b1a4e014c18c4317a17a3b0409d90ad1b06027c2e283171032026c6938053005a01fc3aa87531e963dcc0de85530af2162c74e85e10633110c21590e2862f0c5c18c809b1a4e3b1c72a90bd1d8207e473e813b215a360c04f85c500a6328c64f845b06ea09e40f78df7005a0b5403f8ecb0eaa1d4c1688f4b1ee610ac2f785530b16105c74e84431d6517be04d8d27005a027c2f78a3720fe08b41158d5688b70d6c1638125217a3b040fc8e7d00e6026c6938d831d8e39540d6805321ea3a741f7859103de37dc1698d9f00960604012845b081d43d616381250136349c0fc8e7d027600bc03f87551e9607bc6fb82d30b16367c83f8d570303010c0c050eda1da3aca85ec09f217a4262878c047081142f604d8d2721e23a7487a802d005237dc6ab8477217943d62d4809b1a4e43ce21b8fa6a1e316a404d8d27086e2082877c02b1f4d43b6244809ea1a7160483f50bd8b3e013420750ad813e1974767509b8b5210dc01690398b0243827cfc0291f4d3b1e86990bc8aab00bc04241f18ada157434f409f9d8e027c76085551aae40e48568df721d239547cf909b1c3a43b40f88e7c9f3f40e404d8d270ffa0c947cf50e98b021694324829b20fd426e04d8d271d8e015c81c85551aae027c76090ad1bee160401485a50ba6190c76790e90eaa1d4c7a587c30fda06f4116909aa1db027c85950e58052014c04150ada1da1d4c3e18ec7013e3b0404d8d27215a387402b80fb21c942b604f8ec10dba42b2876d03921d7026c6938f9f9f3e021a874d0390136349c2aa8d5721cf00a404150e59caa1b740fe8e7ca1c7105c75950e18ffe020a86cc59f009a40aa857c09b087e349a81cc09b1a4e027c21f8ec08aab027c760809b1a4e1554215843d1d3a011c85745559d8e027c76085a50136349c2aa8df70b02))) (q (q (ReplayFast.packedGroup 6 0x186c3698e7aa2a7253c071897b2216453c1a0853d0766258c3f388251dce44fc38686250d4a1aa44c889d9025a45460ec8322a29f277c8a6c3910e663372885c9b7229a189429e83b301c6253c4bd86ab22161c328a6c0e3129e45344bd913f221720dc4138991076e442c4b1838f1e29442e1db87e713be0e44399910aa29b038c4bd914f051e14f41d989d90a821ac438888370f22209c8a6821d051e1ccc4ef88230fce02ac6d48962a29f0a3c29e83b30a7e453439989df0bee19328a6c5510a5a14ac4b1881513bd44f6296913ca2970e2c1a383de847b0a3c10e85f9015e08f28a4c625227d451e0968320a27f0ecc29e870ea2670ee439383de946728cc0ce8a92a25b38ac37d8e2e8153117c054512b870e0e1451e4ee9820a061251fca3f033a2b4a3b7c3851dd21a4c3b788310df106060c08618929f038c899912b129e06844ed912d227d45163998f34a25b14b41c7897b0bee44b439989dea27f44ac0719133129e06844ed8da9071e14b40c4913f092e25ec02180ab13aa3edc06380a3228a277c39990faa28b14f41d983870a461bdc412882d1dce1e543878fdb0fd618844db8991076a0a941424fe98ace3fa28a1c5230ded11c610e8470a2831b8c35582b71f661c3289fc9db0a5a278489ec72d2277150c2a85139906e209c8448a38a26f0e2c1ef483d907a065a899d133226b127c4ee513393b606844a75131876a4102897c7b10f1e08ea896c5f30bee3cd44ef512b929e06644b1512985623f7a893c6250e15449615b83ad0d1a0cbc35582db0dbe0c2c0d985cf039e084a891c35b06ae0d640ec82810e260c7a890c731223f0ac41f15117876e442e15283e09eff14d47bf50ef8822124a3f5c21d051e08f237cc5fb0a461be23c9c39d1e69181e29187ea86a31a441a7c37b0c0e1ef41e58351069e08f416e87a70f25181e3c887a50c0d0d4e1a9822f05b5181e11e835305b917fe30385ff0aed14e629c90eea19f0e9c38650a1876a4282820c33f07b53bb615b832f221d3b3e29a8fda8adb0abc81a40e38ada038c4e2453b8a760ecc3548ecf20ed21761cd90408fd306fc17847ab8b7e17823d1c6250e1d038e071819b12c51d9e2cb902a8d5b1d9c41740e381c60e6488a852d217a217442f8189219e445c07689d706f21a4477689b7056e0cac88582dd022e04ac3d189d90f561ab43f44eed81c6445485e83990a5a217442f91171dda42f237acefb0de944560d189da81c744540d180e313b52a9e15b8693221d038e88a90bd222a066c0718aa7056e433c1a48a32a23b14f47ed50cf873214b40c4810513492a9e1a480e3222a066c1d5832912c626941cc852d03120de44eb80ed0d220b7488e87a313be3b9c8678725154e278288ec963134a0e6476f852d031227544eb80ed0a3e443a3dcc7b908cd446e2969116a233150c3928550a22f1db40c48043016e03f401251158ada2712887c383221d43b60058017022605aa820c52b21d92a9e29e8f7e94471aac38690410dbd038e2b680e3222a2a9c5115115a17a0d0c4db511386fa17d477e51118c720a02876c72f21d943be354870c954f0d0c5534f3d8dc2146c1c187b1104a1f7a2b6d0ef0ada3cf2887c2dd0f4e20ac37a510d82560d2c885c08b02e13cf61c689e107723cf2882c3b9071a1c9c56183e0a207276c0ce896295873c9c299824d1e6915b62b68ac30c86276c0ce89631dbe129287cc1bf15aa1bec12a4ad5837e0bca564c38d05423fe2561d0ef158643e456a4ac3a20615b48778ac906820d1c29e89b713be275c56189a4a2071cc44ee4ac98e121cdc8818ad109ce2b22881c2af220614f488251098a7a3f6c41b8827221228ec7868a92a213067428d87df1465441e558819d146944161c682af07b60ed488288251dce3f6c4db5105a20a2b148758a92a20b146c3ef89a4a2070e341ed83b5136e277c29e8fdb106e209c4eb838d07b60d8c34585210de217cc880c1bf04a943e615789dca19f14ac87d456da1de15b4803c34b200d431629f8550a00f0aac1f14ad586960f8a2b6c56d21de0d2c39a89dd1c9e14f41d98ad50e1e18944c84ad58e66277c41b882712c64314779456da1de15b41a58e4e958f01bc012456da1de0d2c2b64ac3a00e43aa53fc6250c9915b61c690ef21fa14b40c481050e661cd476f853d076615b4310870f106e209c53f8ac715862a5456a851f0fbd15b687782ab21fa36a405b856d01b20194036817094ff27544c88625219d15b60ba85410a5a0e341ed83671e0e0d8c39a8189020a36a405b80fd02063b7c2b6910104aa06ac01281c30116440c10c85e10b7643fc39a853d0766277487c8a7d09b629fa881c07302e144061c6852d03121ccc39a8da9016e03f40818edf04a218542b1858d004a022c10d50ff884e04ac26a456d8ada15c422e80250306124c21384aa9d8f157c76350fd8a5a43ee2a08550a1f3189486789d4a1ef1a2c3468a90a1eb098418550ef81c6253a876c60b1e693dd67ed868b106e209c7ba50eb8a421f7a871c6ab0619038e0cf89c50556038a507c5f50c9b193438740e38332258c0d089db0eda02dc09d8a0f0a5a0624021819f138a15040ba908b13c2127c4ee90e30c4218944c8846d04420edc06b83e11e0a026439980e101c604041ba861f1f162c540a18bbaa1c7422c4f0853d0766) (ReplayFast.packedGroup 6 0x14440bb836509fe05e46108b2d18462f1445f823908fe0fbc01281ad05022fac459826f01b22d72464c35d06de0964288817709fe05e44648c21165a21945e28239117e11fc1f7884b004922fe5e2823902ee05e445f8465182a0fbc01281ad0ac6102c227844d042921965968c210a2205dc27f817903563d44012847f182a119443248c986ba0dbc12c851102ee0d9427f817911922334246827f159a06ac7a8802508fe0fc45678b29163e2ccc59a805b1fa610bc2188b39040e2b9a567c23715a222ca566c36506ba0dbc12c88c9091a09fc466851102ee13fc0bc8acf046e2b34459802507de11fc568c8bf08ca2fc41328b60959f2ca458f8b2504ca08d44594acd86ba0dbc12c88cd046e212a3a1c42b0e8522fe0bb8179117a22fc01248cd86ba0dbc12c817702f223340128b3d03562f5c119884a95972b2c2448c70959716dc0318aca919b0d741b7825911922ff459e83ef07e2316463880330b6e018c4668bd70466162c51b87770f862b2e7fd848d16d923365fe83f118e216dc1f78c5900662334642820716162b162188fa6919b2ff41f88c7100c616dc1f78c59085e23343eb8416919b018c2db81790f16413c0ea8b6d04be0362464c17702f206b401283ef07e2232459e8c5918e200cc4668bd703da07bc5858c85158310f4559c5a91f4d2336119884c919313fc28883ef08fe0fc455882350b0a22fc5598b33166a00e44648b390c9616a4217829b0fd9232627f851107de11fc11a88bf15662ccc01c83f1166a16142e2835d0cb623242fa88cd0e0e07e41688b2f03f610ac51b8ae70efe01640af8758956708d42c283f107de17141ae84ff006211946288ab318aa196c46485f5119a1c1c16881fb08562bfc02c8ca2956708d41f7864b119219746344ab187e20fbc558823710992ac60bb817516662cd4592858303d607b40f78b2f15ce2ce4017843d00b2192c2d485d30ffa0c94042813b02a604345904aad96822cf42bd835d06de0964596817706ca05e4594828104ce22cc11a8b2503563d440128b3307e22cd4031842f1ded22ce0bb8179116622c40124aab846a2c9254cc17902ee3d4459985a5035a2a5c01283f1166a10bc0f6900d15cd2a5e0bc81771ea22ccc013803f00922b9c590843d0ba61ff41928a9702a607ac5974a97810a367c02c8b1f152b122c59a4a93835e06b413f4a8f9e4e010c51e4a3f85de28fa34bc22705091a5634a86970aed2a1e2b3855b0d3d25862cd8ca1205602f40c645038a12140c269494f833a2582044c6550111038e4a780e321791ab637086ac950b0e74381494f929e271241ec3b31079038e4a780e3222a27123c9c5330f2528f62998a3c95070cd41a74351866a0d42540c5951e82185a51fc59d039928ce2998a3e93c30d0c0ee8210850f1514213849285070a1c1b1828293bf0e5477440e3929e038c4e249dd893e1ce24ecc7290c6e2a02384c6a5063d038e4a780e314651ab635686f6826f1aec8a340e3826e0e94531852d01c626944bd89e1066a0de424b849f1dfe277477e89df073a3c9c51e87250e0602ac0768683069d04de4eb84db01c60e9429e8a8313ae0de409b870d106e20fc41390890e1126de09581708e132a0c1bc83350ea20f2c29689d90a7e15444ef872f1dfd04de071894f026e2a0c4eb8691066a1a94355897b13b21c244db852d0a7e154424b812d02e20c8c24f8eff0e7227740f9912c9507298c4d24a81877e1c7a09bc349026d298e2968ef8947f041451e4137929e038c51f813694c3297c56685f9158128fe24f89c5147e28cc2f983a50a560e7451e8707092e03b43418a631dfe2982531ca4d152a17e45474a6186520de41e587bd0f4a0b7415b897b14c217e41a18ab294c30d0c55549dd93ba17e44ea4a3f938a14ac1948a331dfe26944bd8f27147a02ac4eb80ed06a128f61ce8188826f253c071849f138a0e9409b91351dfe26944bd89df0bee3bf237cc68d0bf61be477e882510561ec43d383529467258c0cd89c4929f038c4a7910b146528ee1dc872d229528d6295914494670d2c5198a63225229842738a5c94670d2c5408a8313ba0ac489083e30e5628d41c7838b146528d61a590a107b60e7c51d8a85146a44ac51f9107033a14f43558ad10e1a20dc4139089158928ee5498a99152e2a1c29b83870a363f6c87b9062946b2a1451d912b147a28fc51a853722723f6a542c105031214c44f089db13ae277c4ea89b70a6e17ec7ba4a8195022a0e541873513b92a0e1a583e305622772540ca8115620d2c54189dd05622a141cf83da950b3c541a582b1224240d48508ad7150a2ab455a4a8395022ac44ee8f1506960ac489090a115052ab610e82b71e792a0e1d9853706fe2ab47bf9141106e20e410e87a50f5e1d2c8928a82955b139c5564ab1871e440a540c2c706962b3c158912107c62b443958ad3076614f4540835906ae0e3c51d91091e1a441c4128ee70e1a1a943548321025a2b2a540c37f1e2a42845408ab1043a4502885d10b229d454e1c78f15876e3c528a7c9db09ce275a885c94f01c625ec885872d09ea44f4310911913be258c1a583e3102b0a2c40a51198a564462885c9e101c6253c4bd83b30a7a442c1a0914d229e454c1c7852d03124284082828b0c3e0e1c2fb90f70de620944168ee70e9a1c3432184970c9e)) (q (ReplayFast.packedGroup 6 0x96463c81b306ba0dac21d8c5100960be45c882d909662942003c58520fe1dec3b085b9046e009c2c7862d016a001c18c8ca28c5b009c3ae844d0c591d7e2dc83168ebb11942c785850b72196c2f0842b088e328c02c8c508d8f034411b8865004e0d741b782590a2205dc27f81790ebe1f2c7a880490b260714102847f11c61d742328c3317e22e340a9805700fe1d4c3e18fa30d8e31923aec5b906ba13fc5278a491e6a1964168842b14ae2e0c5c68b8900ae160c19b875d00fd295e0ba8a57145d29260ba8a2f149e292452bc0f914c92926527836506d62e2434d832f0cea0c7c52c48e389fe144423f835d02ea1c1c4718a4f145e299c532869301f22e72471c465186631845c6865b05ae294c2fa8a548f9708dc013835d06de096427f8bc100ae238c3838bdf0f9616e428884ff0cb6292434e847e9493299c3458a6491c7163c3e585b90cb61a742f08bcb0856160c1ff87c901051f2e2dc8465062e2f2a3afc7cb01a216e411b8865004e07bc2468b55013a196c47187550ebe02d4232869d1795238e01388b68f9707bc0fc8bc68f4311943e545fd968a0be425a82d914a1034606888650f420d741b7825904be009c47186470bfa2b9c020803f16662aac5928583053228dc401cf4b0f3917f6323823705321e744018f4b0bfa06ec50aca15009a01045774a1595fe00fc5e548e38a2213fc5a08b0f046e010423f8c5d100f11944be47a186de0d940688281050a097c43280270f422aac4038585146e1dec3cf82990c8e2d042458c7500b210d465147a186de0d940688281050a21941ae82590a2205dc27f81791ea211fc024817902ee3d4412f802711c628543238a4914ae08dc14c879d0f42200c19285fd00fe2e3409d813f02a62eac6198a9586223f5252bcb3308622a52524c64702f205dc7a880830ea61d5c7b9879f053208dc5998583153207bc59c4a159682317411b8465038a07640f58a4f14b20cbc62148e382f205dc7a88059152a2854323823705321e7440185fd09163142403c0270a22141c27f850d15562c945ed864705321e743d08803064a17f45e5804b1702189c556807e8c4f05dc09d8153027e2f1c5cf8311025d0346432835d06de09644038aab01a2191c524862715de295c4718bc094af201c524862715de0d741b7825910ca03443238aab004e295c7a18ab103f22f1c56887570f3e42aa569c15f010d2b4601385110a0e13fc286815f1b3e01fc5aa8aad80b22ab2558c02715de086c5e98311173e0154558808300fe10f409f8bcb00962e02558c5a50af6191c288850709fe14343ab83250f3e1ff454b85d316aa10dc556c48b20e5295e2d185cb0b7e2f3c5e980590af610dc8704805a08a020a313c62706ba0dbc12c8865100e0344555864703761dec402879f152e17f40bc8aad15562194025817901b20d741b7825902ea2d3c41ac17d12b1189e524835d06de0964432880701a22aac27f85070a22143441a8027164a2b9c2c28a370eee1f0c3138b290ce7015c07d46278bca191c5928585004e28dc7a587fb0efe0c943bb81a70022004c1ae836b15622ce42df81f91e862cbc3138b3307ce295c3f886730aee163c2ed8b4505e60b545294a578b5e2cd42458b1f116f057c6cf4627965e2c940d3801100260d741b5804b0b222c84178857705a619cc45b8a450fe216b43138b490d6a295a558c5a5087e174a524c35d06de0964432880701a22aac5248b250b0a191c0138a370ef61e7c4668a97163d292627f851110ca010423f835d06de096440380d10c8e2aac0bc8a4903761dec402879f0bfa2a5c556c0d916c12a5e1348298949301040bc8bcb08ca292413480d916a903465558bdb0b0a2d0401381bb0ef61dfc3b083250f9a0344020804b161e2e6c288850709fe14340a78d9f00fe2dc402c8a15891631d245fc175117d03465a080270a2205d427f847f18ba11945248a2f07fe100c0688b0f007a02445cd80f514290346288850709fe143421880b518ea0344464c48b16e1201e432835d06de0964288817702ea13fc0bc8f51009211fc4038c5d16822e6c2328237117f05f4517480789fe14440bc81771ea211fc432835d06de09643238049007e05e40bb8f51004e071445f8237100e2bfc5c688c917e2238e13385b100ae0a643c181d4919305e40bb8f5103d607bc6198c5502a6169421f90df1db9201e11b817508ca160c2fe8a49145e293c40382670f9a0ffc20180f917062bac0f7843d172922fe32385e5007e05e40bb8f5116662b9c2c188bf165207bc59c85a5152d22fe13385b100ae228e81d81d490cb0d741b7825902ee0d940bc88c9117e06ac0d98f5110ca00941f888a315a208dc5588b4116662cd45948aad0502191c1338b3911c6081c2ef8ae70862235a568c3f109fe144423f836f02ea0d9459e8c9718b231c4568828117fa099c46d80af114d2b462d7803303da07bc5858c85086201640418649208a41a2451c35d06de096445f817902ee06ac0128561039a05d41b288a31dca066c45d48bf91920d741b7825902ee0d940bc88bf15a20a040d6802515562132568caab1166233428881770a0e05e456781ad004a0fc42494aab95a22aac59e4ad1846608dc5eb4acf959e09a41328c00959f144428384ff0a1a2d64566c26716e123360bc80d8917f23241ae836f04b2) (ReplayFast.packedGroup 6 0x207c02b81d504be12443208b7b0e262dda45fc059083122460bb817500920432442c489160521961778112906b00bc7ff83ff08c21f2c41a8489194d20d62ca88071956412465c48078b2a19d47c38caf18161ffe2f48f908f9731f46408f8718f11e860ba8885033622423cec3ef07e211523a4c767182900260048c1d000e1b4461586d70e911d7623a84068e93309c7c38c2e8cf305dc0bc85731f81060623a840a80132cb40bc81770302002401283ef182a00cc1f88c190ade15cc23f80070b1a0dbc1ae8663085a19e41298bc50c32162c23083ff0f8e1f3c3e18f730eb61d2457b900b0d8e30ac60781f91ec62faa3a4c45301c51b1e02c84b28cf30fc460c83ef182a10b401985730bc2114c57b8059040a07bc6078beb0966407c3a98c2b0f863dcc7b144b382be0212004cb2d03562f14018835d06de094c2b8818108fe001c2c680090bbe1864230842b03562f142268447182a30642c584b30f8e0ffa2c1c6630bc100262c68008896706b45f580630b6e05dc3e18f7320a210645d284b902720bf47fe447f82ee05e480c41b78aca18720c0c1b7182a009c003858d06de0d740c086510bd211fc57b803f007a094c5e28b870c32162c258846108061f3c3a4820f1fda303a23fc1810b72001c2c68011002617a42bb81b7182a10ec2448c192012110e02c843b0eaa1d4c7998f731ffe16cc6138675185506060db8c1508862bdc21d8027000e16341b7835d0cc611fc0248253178a162c80487551e663d2c7ff83ff037a309c23082c7030111fe0db8c1508862bdc21d8c23004e2e1c0278155010e1d54799845b0aa607bc5f58f03158a09bc60c848b16b9110e0db8c15007a2e1c25881fb18460dbc1b28beb050223345ae826f132906de0db8006801300242f041b780962e1c0208af7004e05540db85bf0b7a16ec5f58c19185612ec72a41b78cc61a72004c661185d001e432800718422cb40048c1500962e1c0208af7009a2f140138155036e10d460c848b16ba014c0dd83fd8ef201fa0dbc04115ee012c5c38155009a2f146ab81ba8013001c5968c2110ca160c0048239178a00fc0248af7170e10ec0aa80ef88b603463e7807d8eb6021a004c4ff0a220fdc23f8007165a3084232886506ba0dbc12c8009009201f40e28a4e80fb295c5c3400989fe14441fb847f000e2cb4610846510ca009c1ae836f04b2002457b8bc508ca160c0dd877f0f9a10ec1ff400982ea28bc01e817d170d001e432835d06de09640038b3d00122c2c01f8aab007a2e640ba88348013001c1ae836f04b221940048c59167a009c03e8bd7009203bc64281b7158203420dbc00706ba0dbc12c8865001231640138b3d00fa2f5c02480ef190a10f45cc8b6d00a6155a077cc590876316403e8bd7173206dc3aa87531e663dcc1fe8c711f3603ba1fecb9918b205d41fe84b1088e29740578a3881df07bc5fe407d9c3a1dfc192807d18e20164218808280fb03bc70e877f064a1ddc3b1807d21ca10162458b6c80fb01f4244848b192e2db414dc09d04d2034a077ce1d01631dfc19280871b3e10c40774009967a009c026804100962aac5eb8b0b1732002405881b6827f015409f807e836f05540438d9f086a03be5b680d1891631c2058cb3d0eaa1d4c7a587c31ee628dc86986790aa616246428c3f193602c463881f917fa015c7fd80fb16da124464b40b180b210d40aa900b0832284c64f8343097240b2004c041161601345eb804b1732009c20280090eaa1d4c7a58f73146e06dc8698589058e321464d844318e2402c34f8675193d00262158155010d001e432835d06de096406880070536025427f8041007a144423f80ef046e002423288bf096612245c84009808200f40138a15171a069c11b848918a206ec1f487770ef61d842468b61013a0174058897f01e2002214dc35d06de096443280d1000e03bc2448b030536119450a8aff0b0a06ec7a587fb0ebe2c1c32585a90866174a14dc00701a221941ae836f04b203bc14d8489160608dc01384b3142a06ec3bd87610bfa123457445fd813a02d2259c51109fe0fdc216847f14b50a6e43280d1000e0d741b7825901de144427f829b07ee119423f84b2853710ac50a8aff0b0a11342208b071606192c2d4829b037512ce43280d1000e0d741b7825901de08dc4be40ef804e2b9c020803f007a2ccc5558b2501de2ce425985b908a6196c16844b396422c94599835d06d617f2077c5830c961fb47a587fb09122cd421785a90ba5001e068800701de122459a40ef800e0344432848d163e10d4013862d1672016404187550ea63d2c3e180ef03de2ca42db8ffa81df2c942c28aab146e2c92003c0d110ca009c1ae836f04b2001c25980ef0c5a12345b4462d80b2192c2bd84370b524382077c05907d208dc013809d0c5a1b1c62a804d00962f4c5ca81a703761ddc3bd877f00121d8419280b101de01fa363c4310f4118b6325857b086e16a43ff90e48967009c244823718da192c25987550f0a1e7414c825f0c5a012c5c8848d16ca413c6cf8bf5027e054c2e28f43175e0c4461b462d8a2213fc23f880718a112ce2bd851102ee141c27f850d02f23ccc7a581bb20e63d44628831988ca10f41ff40078d8e161483f877f064a034443280270912001c65190e500b212345b24007800e10d41ae823706de)))) (q (q (q (ReplayFast.packedGroup 6 0xa145b48269009e3d441298bd30cbf08cc4b9404f80121f2c0408b070bc604e42458b3916d20274644826900a62e541f8802902ee05e432f8bf9035a009402781eb01a630ec3b281530eae367a32fc09d00a616c484145e38f96020463687cb01022c1c09c8c890b5e2ce4014865e81031eac1b7813906ba020412988e30bc5263e5948c0117ea28545ac48e3835605dc0bc83f11e8d1eae1ae836f0102094c09c8365119a07bc1404689805200bc59940818272001c04084950cc616341b783650d121eac1404891879231323e4c35d06ca0f6a344c139000e020424a86630b1a23342f185bd0bc1178e2888507092502d605a85e312f20a3c4e745e3851a0a444c240b592e602d44cd4081800e198c2c681390a220dbc28383650c32159404085e103f2111c25ac281119a124a05ac293131d020600386630d1205e40bb858d0c3215bc2b88025004e159425a80b502720dbc1b285e303de0a042f0842b088e233404087c90eaa1d4c7998f7311c63ffc44848e398f2329c8078b728f93020c5698059186d020604387551e6602045998fff168902063e48fff18ba31440408b608f9331e4653808116e5178e003866306ba1a240bc81770b1a18642b78571004a009c25a80b5001205d41b5804f05e6178c087813b0856238c5e58bdf010e1f247ff48e3888e238c56987551e96188c6308e1d16891a260bc8177000e198c2c686190ade15c401280270c3612d405a813900120dbc1b286fb0bc610ac2238689119a0a040f781f911c62a645158ad295332f6c5e78a458b5e3e9a515cb4b0eaa3d2c70e8c6891c72cbc61b8c33178e01642c58ca28d13178c22385070272144424945e3800e198c2c3c58d0c3215942f044b58cc6163423a86190aca1a7205ac139161e2b9c004836f06ca02d457982810b62233485a8ae881b7016c84140b5801204e4003858d0cc62b9c06d861b0c2e178c0bc81770ae215bc01284b515fe02d40038f0b163502d62308033119a07bc5748aef013a08cc2c5907f1ed202d225acaff161e0dbc1b284b50b0e2ba4142826911c5161e230848b160616bc0fc81ef15f62c4c2c3803307ce0d741b58aef05e6069c11982d520fe29543bb877f0fe21f34344840291c72c4c1ae836b03de07e45778afb05e608cc16a8a44896b2bfc5898587161e0dbc1ae836506d62bcc1408267119a2ba402d84b50092081457582f505ae2bea25acaf315de41fc77780fa81b72bfc587836f06ca036c0f78281040a07bc579826716361bec57d81ab15fe2c4c4718049038a2bac16bc4b505ae29ba471c17702f2214401240db81b607e458d8afb0df61b6c58940db95de08cc587836f02ea0d94579828104ce3874515877b0f3e036a40cceef03a904e600386550272238c40c4a67886a10ec6284a57805a00a459248e38b1a02242dc84950bc12066003813910321f2c0048b39160e315401488e317a638742c5877f064a295c65190e500b22a6252bc43114ad238e32a859911c616645338088953331b42488b68947f012451f4a67892a038a09cc0070f960dbc1ae8253027219542cc88e302f205dc7a8848914cb11540714a57891231b2403c0591f02402a3d0c79f052904e6403800706ba0dbc1298a570912143428384cf0b7205e40bb8599035619542f4817506ca0dac2f0820503de07040df831f092a009409c861514ba1c74393811302de056c3d04a5d86de0d9452cc641091a09fa52bc5b90012001c2f4865506ba0dbc129817902ee06ac1b2820503de0704012848d04fe21e432088510e260a441ee885a900f1f2c003865506ba0dbc129859911c62b9c5838489100e07bc5794807960616dc1028afb203e2c5c4038b1a91c705e40bb8f51085612244718f6b160d238e21588e308623dac63648e388563dac62a47cb800e0dbc0bb835d02f21f2c52b88e31ea2094c40c48e38912296421e843711c52966581842f15fd295e3e5842b0012001c52b8a59087a10dc52e875d1665297652d8a5d0eba317252ec48b0eba19245e58b610466434c4018a9694b71d746284a5994ae1f2c2158009000e2b9c5878aef0c9208cc869877b0f3e2a5c574848b160610bc57f875d8b2e1d7252bc7cb00120dbc0bb836502f23d4421f8ae7161e2bfc324842f1606122c574828504d2266c0bc817703560fc401281750932256c4c981c1015e25ca40cc597103129266288bcb1473016484d4a2f80c63bda50ac09d0fa9201e32985e90b821c4c246864115d2097c04e805d20511f2e004800706de05dc1ae81790f96201c5738aff0b2e3d441298aef21d22c3c2f486d716262c6c37d86530c2d238e2448c50912304ec0aa88911719206623a8088900f0024003817702f21b7436b86d111c63d4450a8807168a311c5ef881921d2015c0298ca7180a2dcc18990a2942b2d245f1881921d201640298cab18fa12445bb480782f205dc7a883ef1f0e2d2c5f3881921d2015c40348e398c231a47c38c648f97001c36b86d10f962c4c58d8f87162d20d602b80828f9700240039009005e1b4436b857f0eaa0c9479987fd0802413426d8a1511c616a42d587cb07e220d43298cb9100e32d241ac57f0f960fc441a48e3864a1ff48268a150ea63dcc83488bf0c86238c3e54a15995632bc7c38ca691c7170c2f483f1064a1ff482687530f861d54799857f106a) (ReplayFast.packedGroup 6 0x3fb41168b990086030a23fcb3d000e2244638848b09122db464b809d10322c2c02981f508fe2ff2448c0e31032212621a8b0a908710c4071481986de0d740ba8179040e083400482550076030a3c1c17702f206b403b80248cf3162c01c8f89146d181640c8a3688ff09bc2d88fd685f315ec2e941c182ea07040ba89088537149c1c486f68533307421b8c188383066c0d1896a812b200c14c404f80122bdc0278ae900de02540288b0b15ce08dc2468af315ee2c3c09ec6470381025604a8009009e2ba40388b0300de2bcc2db806d15da2bdc028836f06ca163414d864305f22c3c1408267027a16ec2f0842b01f63fac82842f98bd202542dc829b0c861634004804f15d201b4576806f15e601c4581801900360dbc1ae84ff08fe081412986170bc210ac3fb8b1705f2045223fc06d15da01bc579807116062bec1808a1f1fe10be638980d70c810a6e04a8009009e2ba40388b0300de2bcc0368aed15ce2bdc283836506d6143417c823315de081457d831d06020a6c32884d1097a2ada14dcaf315ee0dbc1b28b0f0502099c14d8a7685f30254004804f15d201b4576806f15e601c45818af700a2141c28681c1161e194426884bd13f50706133903d01f50256004804f15d201bc5798af715ce0254133848d161d0256574806f15ee2c1c04a8218827b2bb45798b030a0e0d941b5850d162e0c9c26c84c1061229d204acae900de2bcc0288071160616dc0ea87870f3e070458587851e96434c577859900da2bb40058175012a08b40e6834905ca2bac0be813d12890256574806f15e601440388b030b6e07543c3879f00da05d414a83c30f0606fc0cd819f21da2512027c009009e2c0c03a8094838308dc3258298809f002404a8073009e2bca04ac18f15d9013e0048af70b6e2b9c04e8051210500260278009012e02540bb817502f207040128845033221020e0c04f0012025c0ba884303322122004c007009e0dbc1ae836505f2002412981c3038218140d5820308fe19e42bb83db09690026003804f02ee05e400481ab0b3200fc0e6802506ca3b9425ac1751092066c42d400985f2013c45388bb11ae038c0048233112212d40274891809e00241b78365119a12342458281158a07ec44844b581c614441b7850706ca13fc2868439085a2f4c83981fb1e8a275425a48d782ee05d40bc884b12b2213401281990122251a45dc009000e013c0c081751582125c4ac819d1305229e07188a7000e013c0c0836f06ca235c1428281091622ea46bc007009e06041b78365091a122413f88bb83f622ea453c007009e00241ae8365119a2c7c25a826904ca2d04594865503ee0f6c05a44b582ee05d40bc885112b6213c0cc80250122252217cc007009e00241b7835d02ea12d401f803d0122094c17c8089114e233446b8b41163e09a44a4819912b5235e0ba88db0466235c4a348db82ea2f6c5aa8b8104d205f44ad48a781c6001c1ae836f009e12d401f825305f202240c0800906ca0a14140848b03f607dc45d83db0f062b041198ac5112310bc5e9478382ea25e40cd895885f3001c3c186550cca0dac1ae804f096a00fc01e859505f20dbc129809100120d9424f83e11122122c7a288a7164a2c845a28b41163e0b64134898a914f229c46d489186ba0d940ba83e10a220dbc2838493119a0a040fb88911213253c4e648db82ea236686388d78332256245dcb33167210bc59a4783800e16542c6835d06de013c25a803f04a6060400484ff0c36129438187330f0522ce21c80e28f070dbc1b280b51e8a038c265c7830872132a3c1cc5108663152265c42d18d912d60bb8179096a15842b18024896b001c027836f02ee0d740bc88d9004a15bc25a8663040e2a6225aca2b02f205dc46c80250ade001c027800906ba0d9425a80890c32199426581f703da0f743c188a784662f9a3c1c8911175132e1b7817506ca0a044668acf114e22cc05788da896b28ac0bc817711b200941f88007009e0604004851106de0d742838365045a094c0f6820311ae1e0c6288bf10b52018c25a818117e212342658b6091af0fc45fc8c6d0b6e018c46b848d09962da246bc3f10a220dbc283836509691e0e1f8836f06ca242414088cd159e235c2178bf516ca31d482786490f062a5a484c3f106de0d9432a848d04fe24242178bf516ca16ac85a490986ba0d9449088d705220f6c4844a2b82f205dc46c80250ade0fc4003804f03020dbc1ae8b33166a2b5c129820714552b5e0c08b330c32198c515ca2b16712366003800906de0d740ba8365035606b42b882530c3202243328281119a2b3c45988a511b202bc5a541818b2e0104227818095a300f40894ac195822cca562c5110a0e13fc2868b35046641ca4eacbc104ca2d524bdc9d512c602bc4bd4ac184662f2a558c36f06ca05e406c849105012ab60ba8aab914206644434a9984a61862515c42f01c5287e21587ca91c72c6c37d8b128f9716343288f6a8f5707bc5fa476582be2e222f1c15305a6287a14dc661163504e60418f8d01f5020602b901101f5013e3e580090272020459c8c89160e178c02787ab17f2015c07d87870eca0a6a3d5c3f1191205dc0bc81ad004a012c0248c5517a638743bb876305370a6c2458b688537014c14d404f8bc61f2c0408009167204e4644836f02ee0d741b281790916)) (q (ReplayFast.packedGroup 6 0x3c6215843d01e23142058c00900a20ae421b85a9095a01cc7cf85a9086e2c7c3e880b0895b10dc0048051095a00a45968b1f1fa62ca2256c5a921e5118e2bf83fe857300240288c1d16722da4014843501061d4c3e182b9176601cc5fc845b8b6e205a15cc007183a2da459c8009086a285464485e900a200a404187531ee6077c2cc81430032006c03d835d09fe045c3fa8079192217147c882b904be0b3408a8655080b17a43208615092a1ad43598120859b17a438986530c810ae621a80510052020c3a9876320d5077e0a1800900a2001c52b829901061d547a581df18da306456287ed179d077e52b800702860a64559800900f608540ef807300a2295c00381430532020c3a98f730eaa3d2c00c8c1d17a62ce45b48bb31c3a328c50a87f518aa16246448c911002323214cc435085631b421e8a5a84f32d548078bda84eb0a6460c8c1d184616947d34143801201ec03b8143042906562208766832716c407d81d504de2d720a1c00900e201dc03a8051000e12240c18143184630545f58b5d183a2cb421e90d08287050c0c98b6f16d22d648438b60832702c43a983250f861ff40c8881f0c5632220c8cbf9180241345f84183888203c20a1c007085603c421f810d88763152058c08721ca02c2078c4751e99037e4c78bea81670f6439c40b182862c8a056c597080d0126096816c806311e47b0400780620124585844918e2114c64285a9085605dc00387c71ee641443688bb7193e1b740338c3f062a05940974007806201245858453190a02c462c800717ae162c01c842b02ee05d45108b99007a04340b380b2809302c462c800717ae162c01c8031085602b43aa8f330ea63dcc7a5804918e201ec22a8fff2016326c64f858f0cea09e434f40ad809231c402c80b118b2001c5eb803904ea00c2024c0b118b2001c5eb8039006210ac02480ad02b60212056c04901e22e640038bd70062111c64280b118b2162c01c81a707ce10ac57283730a2205dc283850d0eaa3ccc7a5840107fe06f43f6851f095a0b1c1bf8183167a08c423180ad0e8a0ae42458b6d0326037c0c884f68327064c0ca906681e300c42238c850162316421585570093014c202400781623164018842b01e200fc0248b0b1732001c6388447190a05560aa80d10f8909d62158082800f03c40058045000e00c401f84110162080422a40f181623164018842b01e232142298447161631c40178059040a30fc0f7815f010a435c5fe40f181e22c2c10180b281e302c462c81ab006210ac0bb817502f200bc13a8c7107e2009402880750aae2edc5cc814b010a1d547998fff01e109d62d480b118b200c42158820816302c40858b3c816300c42278b0b04ea2e640aa80b117ae05e40bb8f51005211046388059089a32142d4842b010a1d4c3e18f73117e414425c8bb700da01cc5b68bfd209e3ff461082fd03fa05cc099427581622f5c0268031089a32140bb81750dae03c64328c9a816300c42278b0b005202c45cc804b0062113c5858029089a321407886d7193503c60588b9900621134642817702ea044c17480b38dba30fa058c031089e2c2c2268c850b02110463880590b5210ac57290550ea61b5c36e86d11ee6326c61f8c9f117e414425c82cd1e922ff2018c031001602c462c80e301662db4038806518e22c2c21b9075190902ce0718031031e2edc0338075109231c2058c0e3016210ec58540b1806201940338b6d031e2eda018c35d02ea0dac0588c8508b62cf4003803118b202cc071843d161600f401f820917322f5c61f82f102fa0b4c4ae40b38062316422d8007016232140bc80b30916036463882750b5210bc5fe8063112102ce0188c59016232140bb817901c610bc63883f1091202cc0124031816232140bb817907de00c401280f10166122463884331e0902ce5b681ad17fa0dbc1b280b281e3116c0038031016232140bc817707de00940d68bfd0b56122c638806308662242059cc97051209bc427403188b62cf40bc81771ea22f5c018804100962c2c5cc881908c203c4638848b16da0274029814f02fa01fc05987610ead03c60588c8508b62cf401881a7000e05d41f485a9086e01644488b6d013a43944b189d70eaa03c43a2489182f2036412f8275082e3f145fe481980822c2c1b7845b06ba05e40bb8f5104b62cf40588c8502ea10fc4bd460592ba25d405789a688b702c4642810b18b2116c01d8b0b087a038a22dc0b1190a116c6388489192e16941f8810b18b215fc0bb817502f2030c3c18025091608b45fe81ab16da2f5c02d826f0072181223fceef146d116e0588c8508b6038a085c0470215116e21b842f1616316401d810b88ee3d82058c0b110322c2a058c47f1f063164017810b1732229c5eb858b08b62ff40fc8c3f02a602c47f6445b88fe22440858b99114e2f5c610805708b61f1c3e180fb1596325a22dcf8318b2162c22d48a79f063164017817702f206ac02281ef040a00945fe8c3f07e2015c0a988ba821722447c18c59005e0dbc0bb835d02ea05e402188a704aa06ac0f781bf004a2ff408583f100ae04ec45dcc7108623fca453c17502f2030a448cf8318b200bc100820b17ae30fc2c588910efe1f3445382ab08b62e640218f61092e0702453cf8318b2162c0ba81790186010c22d8b989123162c0ba8179146e) (ReplayFast.packedGroup 6 0x28da038c007027e01c460c80f100b202740ba817902aa30540398479019608b4128829880e700bc60c80590a0e14340048083100e1d4c2218c2b0f863dcc2dd8f6317d6077403984d10d890556226876681e310ac218874880e304fc00380710876065460a407182aa01c45ae83f1027e1e0c5f5805701e22cb48688489184503c60aa8075174a052c1f8813f0f0601c45f58057013a16f400380f1202a021460a87550ea63ccc3e18fe10326309c6118651083e0b420aac3f1027e1e0c5f58057013a16f40038009202a3054202858d0856160a09fc00b0012011c0aa8c150876055409f80d3183104fe0058009008605545c38045178a011c60a8027000e027402c81c1181e07e45f5813f0b7202fc12f8142827f2fac611813f1db22d720e0c10d02a61d643bf415581a602740aa81df06ba0d94071849b038207e41ed41df801600240238a6682ab077c0698007013a05540058009008e2fc45fa8431004e09b65228c0083bf034c0058009008e027400381cf00ae299c0aa813f159e077c3a987c301f607542db8c7483bf009c04141558cc6002c00485e90b72297431f80be828716dc80b413f86de0d9414088cc817f0044009858d06ba13fc2f486510aee190415c8615017e185a069c09d0b7a034c003410d8b163fb2077c5bd01a7163433180cd888e178204ec0cd087e033404e80070856404c08640cd819a034c5fc80ef18da04fc2db8142827f03340698bf900ae027409f8c55005e01ec003815501062f4c3aa859904a20734799821905ca0b9c5ca847b191906460d58045004903be04e80d3019a2fe460e8057027e315401780830ea61f0c07d84891911034e066809d027e315406983f10f06010c0228b9517a6162c6c18191187601545d98a95027603ba0c8c0cd013a04fc62a80d307e21e0c0228bd30b1600bc0ba80830cf21d541168f3307fe118406440d3800e05d40bc8c6d0322034c5e9419180b204fc62a815500862e542c58059005e020c3aa8f331441055609f8c550b1600bc0ba8179010619e43aa822d1e664334065413f800e04862cb804703bd033604e807b000e03341f8813f004e00bc016802b0f0609f4090413f819a122404e80cd02aa0fc40c88783008e010c0228c1518ba192409f4191813a03340aa826d000e09f45f88ab100ae0644041427d8b2e406a0c8cc15159e0642136c00708f202ac0ba81790016014403b8071019609440ca8bcb01062b8c5f8826d16c10556066809d000e05d40bc83f702aa09f4005805100e211e424480cb045a09440418679178a27540c8427d819a12240aa857f07ee03341f8809d00f609f45f58057080a011410a4405800e11e40bb817502f2009406581ab045a0a6633c8bc484fb2ac4567827d00a6020c0c8c753064a1f0c3fe906d032109f65ac829900ae3bda0aac09d019a0fc43c18045008615fc13e8155170e41342448b9a8533144428384ff0a1a232213ec00b0ff61ff47998f4b064a1004041808700aa04ec13e8b7f152a1d9213ec27d0c4d04fe5e58b8d0b0231742d285d30ff61ff47a583251ece021c09f8c3302762a545d5427d81ee06f2090cbcb171a166412881cd05ca0862066c09d019a0484013802f005a001c0ba817908f2032c128909317950486090813883bf11f42074121800e17a40ef84790241077e022800b0a22141c27f850d045a077c7a587ed156641ca0efc1df04eb1d5404141df82f2016402b805317ea2d9413e80d882430114021804702421d54041808700b2015c02a813b18a22e445e78bf5175e15fc6c18a95186d04860038f4b02422e345248bcb0c8616040de861905b2165463041219e963ccc003857f08022acc5c88bcf08f606f463c82c701ee1654043869f0c320c9433a86430ffa31f42d3906881e305d40bc8120819b02740bb817501e206b413a8299156631d42d2864903be41343fe83250106021c028805502762ebc0978311186e054c0668b9083bf001c0bb817918a20fbc023802503be014481c4299835a001c0bb817502f2009c001802f005a101432481df0faa0a64037802507de2924058c2510161077e28881750a0e13fc286817920e6077c628440582ea05e462e81df17b50a660ba817916c2077c5aa4275813a001c0ba817904ea0486013829881e30274003817502f203c42d581211832050c7d38299805e00b460a8bc503bf11f412880ca824303c42d5809d024231d409c8143804e3e9a09cc031000d04862d5805704ce19247d780fa81e30274003817502f22fac5fa8c010c9228e45e080d384a20114058c47901950276003800900a2050c04e806f00da034c14c80f101622ca45fa8ba1005216a404187531ee64142058c009013a01bc069800702860a64078806d00a216ac0908689005200ac5968b35164602c45a08b21145e3e3c2be8b2f20962d12090c5ab0012014404187530f8641b409082671f4e3062090c5ab1f4e31d2078c00900a2307459c8bf9191200a409c40d3891a0272058cb3916462ca45a484370fed02760a1800900a2006c00381df0b3202c46368c1916ca2cd404e80f121ca1d4c3e18763209e2fd40398baf01a6097c1348c750bd217147c881dd0caa17a4283850d1fd20b34202861509b2125409042cd8bd2006400d835d09fe0ae615c82cd02290ae6283836506d6143434086fb0e39))) (q (q (ReplayFast.packedGroup 6 0x116622c849520563caa0e2c1c50f45296e23c861a94af089c0544a49835e06b41404a1f8eb2287a522cfd10de528e62a38720946b38ac6e482391a8128ae2cc86168c7718ec31e85769447159430b4a21819202a250fc2830d2e0784012445f88be1b1a46dc8db0699285633a8f210d3127863128c9893ab0bc42ce82f4931f07a4179497b870e422210dc213043601a47a149618a5e1824383426d87621e5c136476387721d8a4a4c3b90e56452a490c73107bd09ce31282729213174432748e38b8e1b023b1c72b0ec5236e1748a3c91af088414f8254919314cc793824d0e0d22fe84c83dc8fa30ea43e848bb842619841f145f18bfe17c42bb426b85fe09aa453c03b013122462dd86c0910b003406c486585c60dd2135c3a9060609ac860413580ce04d2424ce891d0620862e08fe90d81072e1dc83de832b072c0ca481f8b72190240cc2ab1dc9205e10d821300d2079a403c11906191f862a283bd0d761f82400c2bd01c20bc23fac6bb0e411f8631a87208fab1a9416647d18d56449a3e5cf0702291eae2f986fb047606cc17947638c6a1d8a3d1c10705e10f9630483e48f3b04ac21184d48f070fe423547678dda08941ba426d84da09c23b2c1bf04251d8e2a4871e8eb3035c829475783660bc20e4c1c91f511d2634c82f282131a6417a41018202042401247458b3a1a62340c36906b60bca15fc2bf0d0117c622e85f08dcb0af401246c78312062c02180c68d6b062c0c480431f6d1a260df82148cf3157c2ad86c48ca33bbc0de40c18732030412c46318bea450a317c62f0c6215da315c105072a0632313c22104a9184e1d68a2282ab10bc0aa40ef8b6e03ba17cc5ab05f112ce02b84b28c0310d436345e7886a201a1a9c37f06a5171602b90368b4f012c78042998b360a622c1c3b10f4502262c48088826f0ef409b4557811627822a9c39b158514c61c98ad48a23015c864450780b63fea27bc6e50bcd0b3629e82cc895b018c3f0447b8b1a37da228c3912265110e21d8ffe806f00dc23d441f86fa3bf2202cefb1ed90fde3688f98827f166c09f436f87e21e0a1aec39114690d362998a84860f114484242e580ee3e12026c04d1f9d0b663738175073a1c1c30786010a26129c2bb42d783162a3c06342cd87661c3215cc1d91f850a66203853112c109f61cc911a84f31cfc351426d9dce1c2c18387b084a30eec74e41df86d20d6488041c185020a140508ac6832b0e4c85482f283270df484441918c260f920aac02f0afe16a40aa80850eaa1d4c7998f730802136c45f41558b5200bc2bf84eb09c641ec200414d869a1ed20a1c05720d904fe025840e827300e42c584008217019c0708161026903be8288feb0ed1037e0bb8179032102fe2ca8fe2816306640d0896a81130b640de4071858e187a028c4750c29013e24482888063037c028807106de0d940188285110a01440388089160e037c1b28031152602c40278411086602fc0238a64817f05dc0bc80250f3a038a044c00701be0dbc1b28031050a19542f4827f00a201c402784790b1a07bc7c18489206618545778aff160608b401c842d219612bc471403181be0144038804f000e03bc04486630b7e07bc08580bf0061042e0fc804f15d22bdc2888507161e09a42498afb1f062bfc2df835d06d60fc43c1844700860b4457582f105ae2c4a044c0ef00a201c406f8af7009e001c5838089161e19242d2810b16060fc43c1827d00862bfc575811b887241c2085c5110a0e43ba044c05100e22c1c07780b1009e001c23c850706ca17a42e286550c823d0c36b8b130b2a022430a82510df6086c189871c81df014403880df15d22bdc0038af300b603bc581810b160e10cc7e9410b80a201c400380df15d22bcc02d80ef16062bdc0278f8315fe10b47e940ef95e6013c57b827d09122bfc587810b01de2c1a085c57f08723bda058c07100a2013c058800681bf0144038804f000e05d423c80310916042c0648027008601145818aff045a2bac577842d21a9034e1a5821080e3034c003807100620022038c08f000e141c28680df001201ac03384d100e2046c60c8ba5027e053208dc0df00120d94034836f00ca09fc09c807100d6141c286806709a2001c09f81430116046a0a1cba104ca2d4209fc181099504e603585070a1a019c2688991132e022c270894880e3037c00480070f9601ac03840df81a604e2039c58b00e5034e005803b00110336031814280e700e403940cb80c63b62058c00b0061027601c858b146d01c6288850700ca124a037c60d01890146003813f00a2034c04e815514cd0146003809d0b1a198c02885bd01990146003809d027e02c406580710272002402880830ea61f0c06f806f17ea03ec2468c7481bf141c06584ff0a221434003809d027e05546288139166a01c4058800900a2020c3aa8f4b1c3a41cc3a987c301be31d40c987aa81bf037c3e540cb800e027409f80cb016300b4017817502f2055434480b11795032e09f80070062032a078c01b1f39032e003809d01c6032c24680df801200642c685b9003617a42bb865106de0d9406f827f0c821254166861481bf07bc7c984952065032e02c80830ea63dcc3e18071013a032c06f8fa70aa616bc5a08ca303de09e2065c00900de032a06fc41101be2b3c3f040cba00209b2039c3ff1e5a) (ReplayFast.packedGroup 6 0x40fa000c7c7000207b40ff8203006611145e387fb1e661f0c098806317ce104c50d8267091a31da50dca1906be0d9c1ed83c902ba286a209c37106ce0a042e083fb18a61f147f08b9318f605843c0413183da07fc0198f7306e20d9c5fb805d16b604c4246828082632fdc5f5805d16b6019c58d841302612fae04b80e2943729ec04b8a1a97cf413c0318b66882712e42094a7d8da631fa50ccc3900c62fba3e3c20317a51bc634185f30de1111636e8c128067080c0ff82070dce00cc60f8c130db230a42ce86d31e6e30b2019c7f90f8e080c0ff81ed040e2f1c61e8bfb006631bc80f820703da07fc10187f9178e1f1c0198c6f088a03345fd4445840e324c0198c6f03da2fec37586e904ce322c7f882fd1e3d0fee37686eb03560fbc2cf85768067081c0f68bfb040607fc37683710a1e0dcc282836709fa06ac1f8844518ae2864649867b0af216740e18c8f095e3f841fd803308c22cec7ec844904fe2dac1328a7c9433081c0f681ff04060fc461e86ed0dd60d9c1b681ab0d4a0c7c50c857717bf16743678c8e94e709942488b6a94332fec181837106ce170c1408c8b04ce29cc210809714ea286425f8157176a042c5cb444587e22fec61e86ed06e2143c37583730a0a0d9c27e836d0356167c222867b0aee324c18f85c306060a04645826714e52f1e376850f06e6141427e81ab178e0fc45ef859f0cf62f4a5efc6ed06e20d9c3748bdf17de30d42d5904d20d2311432185c31e8a19025efc3f10dda143c37583730a0a13f40d58bdf0cf615dc2e18be70da6319a5f3d04d0da632b25efc5990b3a2f7c2d58be38db2301a5efcedd0db232725e3cbc70dba30e45f7848d20622d7a5edc5a90b562fda5ebc6d318112f4e36e8bcf8da2312a5e3cbc717971b7461c4bc7978e1b746224bc7a14a1b745f74bc598de315c2188b088afb15fc2be8c62971b16dc2838eef0139200e1c88b8c852f200c14b4bb7846a28da5d9cbb3140e17ec4f44bb38bf217dc4f54185871e0612171c2e3013d018603084c108350dae5d98bb71a41000e00180da86cb0dac1b2831c978339342168e40976f10ec7494bb3885a10d468a4baf80ca02625d5c5b71f2d2e9673a842d1cdd2e8674f842d1d692e7e01c8622973b16bc3f84b9b9ee6106a5ccce17085a384245fc38d117d2e561c58b6107bd2e466f9842d1bd110161bc82930bee10125c6c7330e052e26296818c970f0e4439983e097070aac1c690a097030a4c1e54b7f87221cc41f24b7b86560f2a29cc3b30a712326371821d1f66160a300c39b1191055602c8154811300b43004035806a022252bc0d514ad1be61c386f885b314cc16c4b778a7a3b020e0ca4903811ab61be86ac875b0eb48a04393872643e20cac58f03292dc60bc8b70911f068c4474b7386ae0c82075c0ff01d52dc6051837496df0f041ba4b6d8a8a1342280c2b121710bd628082f496d301d421445f18b9615da112c577044a17c25b2c3970e0d2d861b0835705e52d568108492803b007400780c684b306ac5aa41c9872609540e4825896bb14cc3834b5987163e82058c54b016104060808188928b099c4a24b55835e09525a8c5f3006103ae25480ea8a33146428b89e2880f3d3420387470b360bda5a7c5331e4e028416b4b4b8b1e164c17949458b621e6a058c0b1033a25125a4c3970d2a1c1a28ec51d0a2e259a108c1ab04212d1620580110aed2d06427828d10952cf62b185710c3903ae15e80ea836f156c0db4211835a084259cc59b0d31253e0d1894e8dcb0e540ba8f110dca0dd23b2c3490ec92cd627384ed13ad2cce2b3855b0d311d260d581b10aea158c3a4488f8342223a4eac4e712fd25360d081a312990bd6284849282130bd433a89d5021115ce2b985610d3d1e3e3c787ea956708741384a178332285a3c7cab30f1d2cbe4b5819912a92cb640382b70e821eb2594c5831e3618c2592cf1b0ded2c8e15b8740825304a40f083228f9705d429987ca95ff0ee457f4aa98ba2038a550c59d0d352a7e54f8aa915412a7e3468a9e9643022c095816883970e3c0e54b1795ae2c5c2bb488580ca221404c4b1f8176040c0c24b1b803a005c06c4b1781e2008406c4b138a92122478b4b0f8426084404b85e096170b541698d92960f19f41624b038d2603b48874aff868a44da54cc12b00ca05c2118c37f04620b541648a9895d317dc5744afb84de382257bc37905b92bce2fb841e849b09341594aef86fa1bda576c7a3114d19ee2e3867a95d70d2c8904741843a0dfc3a04ae98d1a1bca060c60d0181201e15b832d100d2b9e2ad859904352b962ce821a94cf151453342cf8f221d04167823a83230e6c0c84ae387360dd256fc59b0d3d2b5e00f801901b12b561d48ef095531a4456f4a9f8d162a7a546c67f09520b12545caa915162a32554c335065e2aa216dc2b705b52b3e14f81d907763c92565c01d001e031207bc6930a4203dc8874ac7835606b41094ac585820c823fac5ab03ad1a3e35d8f5e8d0f0ef43fa45598d0e1a3c2ac4ac381f21a4416e4ac18b7a15da545c33115152ace7738582956319d454386c086d309441b482b8950338bc5408e2a95331edc41886f2952f164c12b4a958a4e2a4e856911c950b163c34d4a77803e00440624a67892610742524a658bd6124a52ec1191b591e8e00a800b018d)) (q (ReplayFast.packedGroup 6 0x422364c43d086e30d461c85c707f5092e000800515fa2fbc02b8ba900c2080461e880d0f160c9412586c9085610f486c8c348d931b2c6248a3f171600ac7f3457b8dd61b9c3658aa11891092e0308201000a30f45f78ba9101a1e14799800115fa092c1248c4116620c1461a85ef0af62fbc5d4880d0f861fe435285ab0fee174c24483198c8a3112182c0290af60c62002c0610402001418286c917f62ed402b900502921e2c192879b18ae00bc03f47c789162daa3cdc2010dd61b9c2cf87898d9e1a6464746c98da6001201fc6ed0dce00fa182c20100021b4c584403f849628aa002c06104020db41b3831d00021bac3748005007e238c58c403f87e21bb428783730a0a13f40d5803f17f62e8c60480550292171c33d83fb0b3a2fcc60383050aa900fe02b803f0b8e324c5de902302921e2c192855518ce021c2f7c42b21b1155621e8554807f015c1f886ed0dd61ba40d583fb0aee167401f879b0d921bac28286e90a161b04269403f807e2ed462b8c8f029200bc2f743058eaa3ccc221403f887e00de21d8c56800b0184100836d06ce0c74000803f07f600145e2803705f710dc21e8c52806f00041828b04800b336437586e9000a1b0458c400585f6001401b42fb8dd61ba43608bbc800b0c040a480050fde408c63740058dd61ba43c4878b05f60c940028085097200bc3648c66806f1bac3748036807f000466c806104020db41b3831d0dd2168c01f8bfb15ea2e8c5fb8c09086e1f1c3a98f73203a10623e3c149086e021a01fc00100c2080401f85c119262c645de8c7f086e408c0a490dd0f1500fe0008cd900c208041b68367063a173401f8301176a156c37586e70db21a645dd403f8b46080400081d70f121e2c17d83250fae00fc25c87c718de2ec45828149000a286e215843d21b2314a3e3c001083210ac18284370e8b43645e2430588560004584842f21b22c02030c36d06ce0c7400085050a16086401987c70b46175c2dc85bd09b2018448d8cba80c333641b3836d063a1d14030837106ce0a043748c1b17ee31dc1818267129d01861b8836705021ba40308ba318060c14260894f1572189455b40618dd23e8c181878b0fae01845dc894f04ce2e9a4a7ca750d5229e23a2c37106ce0a041b6831d18262fbc5d48c39188a0c24260874491ff31ac2188b1c8f8f06ac1b68367063a000410c859300661bb437583fb0aee0864282850b07e213641b68367063a253c3e38a1b11fe2c6463f843118cd23fe37488ff06060c245d44a1b95ea2fdc2188bf2929f0fc41b68367063a10ac2ef87f712363034282850b07e213643748cbb060623fe48386a911fd246e1af83670dce1ba43fdc3db0e711fde5f78ba918721fdc62547c78a0a142c1f884d906da0d9c18e86e911f6246c49386b1189630241808bbc8407080c580843518a5080e216843b160900ce37586e91121000637583670dd20db40f6820300020c7401988e306da0d9c18e85050dd2142c26886c280671f1c019479b8db232ca3a2c26714e911164a789cd033625aa098cc4f0da632ea000c131000210ac101903f17a600ca098c203000204c40194413886610e4629413188662f2a01fc6e90d8500ce000820303fe07b410386e9187a2fec60f803318de018c2db803f05fa0c0c64984130b82322c07d878b0fae252c361403f987a1bac37386e9007e04c478f8c930d9e1d146474131983e2fec1b883670502322c1338130807f2fec63785b700c60d9c1b6831f082617046458c1f187a0d7c1b383db079200fa209c3fb085a315a01fc6e70dd2099c3cd86430e723252019c1ff040e307c0f68bfb040600fc0198bfb187a2ed4180836d06ce0c741b8841309220a04098441397f630f45da830106da0d9c18e8371088900fe10381ed17f6080c61e8001085607fc1b8836706da40fc649831f060600fc209844584fe04c660f8c3d06be0d9c0984413807e081c0f68bfb040630f4000842b207e324c181836d06ce0c7c0ff8c1f06e20d7c248828102630f6c1e48a70807f07fc1038c1f03da2fec019c267007d00061038001006604c463740338002081c01981ed211e2fea098c001040e00cc3e18203187a07b45fd81ff183e04c45da86eb0dd2122c5b5826500b6141c0e88fa30b460bf450d8c928263017c3f7830101f631bc0e8803f94e6322a000c0331ee61f0c10181ff03da0d9c1b6844500020c7401f85ab209e04c402f876901f62d7c6229051092230e2098c6eb0a0a1ba42858ba916a604c45de848b1762134403186c901f617045dc41318606407c0e98bb104ce12445dc403f83da00040198f73174600fc5ed905117ed00fe00081ed1746080c5f7836d06ce0c74282850b007e171c60484d3097e0c148488097155d00fe1f886ed0dd606ac2bb859d17c500de3608c08800307b40ff8203088a2f1c3fd8f330002168c2d5803717b500060ff8203006611143e18001007e413c20981309437133436444139ee61f0c07d81d705fa1b7437586e9188a170436484b9099a106461c413180661f0c07d820302622d7c6228491211e30e2098c0330f8603ec7b98fa316f232b42488f9b18fd00fe00081ed00663dcc01f841717ed00fe0f6820317de04c45eb403783da0fc401f86ed0dd606ac1fd857717e616740e38c07006e2e140b08fb880031f1c00081318892) (ReplayFast.packedGroup 6 0xfe02c87531ee600fc2d98c92807f016401f84b908290146002805107f6172403e86d90da61444659407d800a01441fd85c903d6199c6254051886e16a402c800503d607a403e8c3501b6014483440db805e201203ec15501b6318c03e813b02a605245c78781175901f621b85a900b2105c03e87d881b700140f580db0db230d206dc00503d610dc2d4805903d23ef406d403f8dd61ba401f40db8b5241a436c80518c8615ea01fc5c90d7d0016000803f00a22bd40028bf301b605545fb40db87e21bb428783730a0a13f40d586d1181219ec2ce8142800b0144002803f022e2fdc28283ef0356167c27e86ed0a1e0dcc33d8c0901b61b2c603411780a200fc0008af5022e00a40158b2b170a11dc09f81438dae301a08bc051000a00fc0fe8bed00022bd41fd82050dd61b9c3168bff08ea1b5c0db8c070d122a82065c6eb0dd2238a028c00100a200fc06586d71629032e06d800480a300fc02880cb086e015c7bd40cb80a21f0c3fc878b064a1e14799803f000a07f406580db0afa015c08b802f087a10042758554822f1b5c63140cb8dd61b9c065814321b2045c2208c1a8287060c36b8c7a822f43642158441022e31ca028c03f087e001437586e7019600140fe803f00a209240a187fd064a06a402b800503fa00fc02882490ff203ec8278c5f16c612448478c52835300bc41a41438afa015c07d904f0b56075c17e81170ba60b9c36582f9005e0f9c0a1829104c2015c07d85ab03ae06a441a8755064a3ccc231824b1fc90be637586e918ce3c7c62f42e7995212345ba424b8dce1ba4348868b0d0a1f9422b84f7106e1f4455f83451549092606d86d71851036e37586e70195014601f800503fa014436b8c290b3e1bac37382e70d41014602b80fb007e413c1fd80510ff21ff419290e701b6170c124848d16cd092601f805720c2014206dc59f1686406c8478c7680a3015c07d83fb0b3e00fc002820503fa000437686eb0dce045c02885c1193211d430e86d70d122a846544051822e015c07d904f07f6167c37686e70492170c06d809b0caa0142124c3fb0b9a060c64c41178c960be206dc6cb07f61bac37385cd091a2dd4065c2e7154100fe0658005040a00045848bfb03fa307c02b803f18de12242458c8b16d616c407d878b01b60c9482b403fa14a40c401f8c8a819700141028001161217bc01b403f891a2daa002c1170d9200fc00286ed0dd61ba40d580cb04920fc42bb859d191e092c26686be84971b3c6494249822e1b2406583fb17f600fc0008c6f178a09ec6498bdf0495032e3fb86c9022e2fec02b8001043200fc00286e90b4615a42ad824b0b8e17046378c8b06621b0c17e81d70f160c940658b3b0052020e0008083020310ac3a240cb991631bc0008045049207340808b6b019610ac2068bc482030924022835f09fa06ac03680a102023f2a198c4b902be10d472a80cb004e00bc014802b16d6315c59d8b9700da09242d38fca84971b2408b803f19261bac3738788822f00fc000850506ce0db428581ab0402164c3cd81170bae16ec2ec831f0496133c1af83670dd2246c1ee8331156a2abc218c6a919750cc6374833115761aac65d424b8356164c3cd90d9123623fc64141178356164c3cd82010fee00fc00286ed0dd60fec2bb824b18a600bc08b842b0bc219ac641411797ee306c08b86eb0dd210c435286bf0d8204b417e815f0b8a227c166853d107910c65fb8c7f066740143c583250965092e1b3836d129600bc21887fb063e092c1b68367063e1ba419988950bbe249c35588fa912b246c60643338606241c354894e849730b460485b70666177c12590a519590cce2f088fb06663c0c65d82670cb232b23fdc94b08621bac1af83670dce1ba435f86c1097204b417e894f02be22542ef87fb1819253e8218baa929731ac406c66b12351fde364803f000206ac58482010b261e6c582880d07f61fda406caf50b6e018c57c837106ce1ba41b685bb0b720c7c58c828116223e8c18182670f16253c3eb894a8fef1e6c5828af50fee2c64101827b8b6e018c37586e90d7e09ec36047f7960a2bd41818ff1085617843358b1c8f371bb437583f115811b2636e803e8a23167c37583198dce1a62030c6d9162900fe0008afd17de018461a83fb063230e42de85c3043230f4622851107f616f461e803f0ffa0c9421f90088ccf1b9c3658b33189100fe1fd85bd187a17bc01f431980c230d41fd8319187a08042eb857b9236313a18cc061186a0fec0008afd17de015c2e7843704320c64830803f85f2310401f8667189d0c66321803f1882191462285c1179d01860308c39063230f4000815515f90c660008afd00c230e42188bef0402304c18c85b90af50c666098bef063215ee8528c448633092c32c8c4e84971bb4374864104be0332030c6ed0dd606ac1f88061187a164c560406197de00140008afd00c2312c2da83f10b9e10f410c824b0b86311418c90690a23190c322803f18810c663fc87c30a22122c5af424b8dda1bac0d58577038e15ea030c6eb0dd213342e386be800b00041b3836d063a0184100800515fa2fbc61e8ba900ae16ac1258c4b0d921e6c61a83190ffa0c940a5855486331bac37490690c8600fc78f831918811e6e1008c3d0dd61b9c36b8c490f3606fc550479b809a0d7c373836d147e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c66b88afb1cb917be1db82a11e4917662e68d6e8baf3b4471182671cbd1736703826f1cb517163938f168b870cec86d45a7876223222b9c16509a915b61c790a0896b12d407144ed86e213b22b4c57f00723ca22b0cb25227d118e155846289ef423c3bb859889db000412a44cb855a07dc72744b581a22f12235c00106e20d7c1508254802721ac00984e710e5118e1c783da88630df431843f58c121e4a1f9c38f20810f96355809a85af14cc1ce879307ca182c16b417f846605fa1f8c60b0c4d0fbe1ce818c86d718c42fa882d0fba11aa17dc6a91e320b3214ec37d0de90a5e1c18efb21d5077e0ef853084af1afc21841ff8c822782009c49b0025073678d81928247126c07140138026038a053c53f09a1004e1f9825706d610ac2b48561002608342ec83f48027004c21683ef08660fcc62b83f10996118c2eb40219c8a373411c8d4280370e3484e401386d6004c21585610ad207ec10385e10cb6198c33586430036083409183f107de2e445e08ba11d6e2e6411a859904ce0a5a00dc013085615a42b083f107de17843358e928027048c1f783f109960084629801309da24542318e92802700841f883ef002610ac00d836b01323a2c1a586dd0b8900861b5842b0036004c04c83f10872029c6f5843902460dac2b0801303da07fc14e81cd10b60fc47218e1307163c541f8801b004203646bd826510a10a761f884391c86384c12b829d1af6099442882ad876e3df214ec01b0042036424683b71e49095e091885a814f048c42d83f108720dac25a8e71055a384c00981f31c8600e42c583ef099600840538257045a08d417d80c684af004c0f980390b160fc421c8c6f004202743bf87cd07c6118c12b88c5018e1394230840284af15a400d8e4f17063d0a053c3f106d610ac0f98e4303660fbc26581231a9e08cc83f877b0ec21e7c426829d04ae0e34321825309ee029c23085fd1af512d621c836b07e2059c6cd84b102460d2c48842ad839e00e42c581b3065212d43bf87cd09d2100c109846107e210e463783ef099610ac00980210ae63aa42328d4f018e0ab42b64573885619a427b44b58072162c1f884390c4606f475582c70ae50fd67ef85e0824712d421981230b9a0fc41f785a70996315c1fa45a78856169c2e644b587de048c1f885cd18a2314c1fac46307e713b427489328247048c21c842d0b9a0f0c1b5842b07e20fbc10684cb18de19c423184a507e60fd439e873f0a9214bc2894123878612d409180130856006c1b58099087210b42e683f10b861714637816708c6366c25884ed1265048e2e6842d087210ac2b4856107e20f240918e428bb3083c1b545cd86d6173410785d787de175a2e6c36b07e20fbc2e683c9178208342ebc5d7085a10cc74b45d787e20fbc74984391d5d17361f883ef1749172e29685508b8b0fbc2e2842d0866399a2e2c3f107de39c421c8e648b8710ac2d3c5690ac2048a2ccc235013915be11a8b8c89ef15bc2b086150dce13da2b6c4a508c6166227bc4a508c613da288c38d0ad90dae1f783f10a2215f421585690ac217841f783f10a2215f4335836a8afb10d421f843b1d15144628885a70cd615f22d3c3ef07e20daa2d1c5470a2515f61f883ef0afa167e21684331a1514462b0856908560fc42cf842d0a21167e1f783f1085615a42b08d090866178468545998026008487d852d018915f6684857b8872345a288c4390bc2345a27bc56f0ac243ec295861488c70fcc1fa854d0a9e144a22bceef0c4510be29387b9053510362ad85650c311006181826703a50dce02a837287f716042e94373805a05240424331870e17dc28d86f68627165437d8fc885f711e475442f98b0a2eda173c6d51d5909861f183db07221cda125c52b1005092625e8bbe840b313c0fec6dd192907be282850b099e2bd458c8b05060612ec55741eb98ee12ec65641e9983612ec61641b780ae04f20d4c6e70dd202ce33880b283071b2c63d41558b7609ea0a9c6eb0dd2172418986c082873274366809a81b71bb437386630c29034617d8b05085e2c02058c6e70dd21cda030c0b1165d014633283e0807f25344aa819f139900163658b148003000400281ef00a200fc2e583fb00c210e421d8b0880c32c0421f8c56807f014401f800503de00045828a1b18dd014601f800503d607bc0688c3918de01440e3814280a3054c030800503de00fc0688c6f03d2306c0f58c3900a2055463b80db2099055637686eb1f2221e432e8c8282a700fc068800503d2306c0f78c6f0dda1bac37386430c9619246398c770b3218543ff849510bd050e37586e70db22a8463d40d1800a07bc0f580510356020c2ce8061022e00bc61e8c8f02be03447f041178dba1b5c6244061822e00fc00281eb03de06ac6298c3518ae020c2ce8060822f00fc00281eb03de06ac2cf83fb0106172461c8a7d18dd04065138a250bf6284a06dc7fd064a2b4a041c6ed0dd60fc42f840618db2318a028c03f000a07ac0f780010dda1bac0d58b0915fa2c141f885cb00a215da01fc03f000200140f78b0903d62bf437586e700c21b6434c8b1480c300140f78001007e2c240f58afd00a31674030403f882200140f7800100a2040400281ef00a207ac61e803f07f6172403ec6d5192500fe00281ef00a201642088c57005e00fc00281ef0105) (ReplayFast.packedGroup 6 0xa040a58131069607aa098c06b051600041b8835f09fa1b9c37488a704a6062c0fe82050e72199409888d8840b1cd44b6819912ad07f61b8828b06be000412986e70dd21cdc0fe8665026107f63168a17146107a60358343114d052e324864b193210e40c08c5e81a301a40d4828b01c6034400286d108661bac28286e90a162c1463f814b1e3e3eb482c414b82962fdc14583710a0a0d9c374850b050231dc13381e90d8613c4508816509a107a619f8343148e067c508414b80022f443738235046631cc59b866514b503460a58412800b06a4145815303ee060c0688b19000a038a068c1a90516060c0fb815301a2038a0c1c15306e214141b3850b05ca3d1479c831109a5034621b80d118fe07a40c1400581a207a400241a980d206a407181eb0dce10cc21c86d10dae306c60b8c2d1852032c19d8fc683d71b9c37489dd1f6906a60d4806883d31bac3738b3883ab09a45ad850f0a0a13f42858265159904c600081d502622f620eac23504662cfa0a5c00106e20d7c129901309d9050e1458001042901c603881bc81b707e406d4131846e2c9a06dc06900021bb41b8835f06ce1b9c37480db0b7a03bc335848b0d3a1ce42f0828907b2083c2c682550262052c071843b00022fcc5e68c5f0286316a0a5c00115ea2bc45888b0d0287099c3238235149504c660b8af9020310ec07140ef8b7a124432c86410e720a9413f40db80d21bb41b883670dd2082c06d86590b72296206dc00106e201a406d813104160d7c37486e70a0a1bb40778255041e142c26786eb029619ac39b8739092e0d141a58a851eba080c0a1810103aa298485281e883ab056c57a414b80020dc41af82550a1614142678c25162207ac0a5843514bd052e0008bdd046a3262098c0db17ee31fc2da800117a21bb41b8835f0dce1ba4107820b160a306c016805701de31cc2c28235146e1ddc3e181d501f6097c63b8659103d03be2c686610c2e185423c825281b7141428580331f5a052a03acb9b0eed01a609880ef192a01d46418069086a036a0a5c6eb0dd216ec35f413181de3254034814b002601a403a8c8301de325409886ed0dd61ba40fe8cb10b72082c61882050aee249425c86eb0dd2095a102c00117d216442c68c6b09ee32920fec0ef192a01d4641806904164294618413181de325403a8c8300d204c465881fd0fb21e340fc8c0d00c603ec1058c3083fb2eac0a5c1f9181904c60778c9500ea320c03485b90dda1ba40fc8c0d0b6e018c5d587d90f1a075412f865b0c8103be1028075190610cc03486e902a6303413d855b01de1b0c17e83150492253a077c075190604c4658843300022fa42c08a2f186216a403484b917560824077802d163904c603a8c830dd61414374850b0262303478e82048263081421982b881df00045f486ed0dce1f4c3eb8f4b0ffa1fb41fd822d0c86191430b8ca480eb03bc65d850506ce0db4285814b18d601d45df84d3097e0b94606832706122abc21c843b192a112c58e4075829631ac0778cbb00d21b4464a80750876036e1078b1c80eb004c03a80ef19761b4464a8f770b7a01a437686eb03fa15dc098820b092e30c4244849f01b632c448f8647194907f62c786cd196d052e077814b0b7a07f2102c6d1197507f60fe8cba829703bc65d814b03fb1b4464a414b80261bb43758591168a126480141318dd2249448e86ab09de23e4096889281df038c00980ef192a171c37686eb02622c7421d8c6b0b221a7424c8b44826301a4077820f192903be81f8bbf00d203bc58e81f7181a16ac02f80e3087231ac2448181091632c46528b7d0bca191413788a281df40fc5df806900022fa40168055029610fc04287530f86054c0658c0d05fa1fd2034c069189e03bc0198cbb0d9e0f7465b40ef989e1b9c3748c950db204c450a8cb680d3081407781ad03fa320c0418c4f00022fa40348b1d005a163c2c88cb718d6188c3bf87cd088507f600980ef035a01a4627800117d21bb41b886eb06be0db40fe8c950b7e15dc2c785910b1a2d2c0fa8cb711fe3294618825505aa08d452641fd989e00045f48069163a00b421b858103fa2efc1b987551e960c5c0de41fd81de0c6c09840ef85fa313c0008be900d22c741b3836d181a0c7c18e903f19063ff43c58325011101a662783710a0a0d9c1b6850b03fa30c4077806500d201ac0338b7d04fe30346418bbf063a099418086a1197613642608a7487bb1bac373858f0d310c5e0008be90dce0b1c16a861f196d03be0778c0d03f60812077cc4f03fa0c5c5df83dd19061fbc07787851e961b221eec36706da073c18e80cb039e0004282850b09a63ddc1094317989e0c5c81f8684862f313c0fe8c3108021e147a581cf06be0d9c1ee837119061a2418b8cb10502099c36483c914f51b260008be9086610b464a8c6b1f0606045a681bb19491a8600086eb0dd2224440b4689989e1a1636a8cba862f170413d85c1086610b464a831718d510062008c830b6e018c28380fb16fa12346584401a07e32ec2da84010a0e32c42488b7c83fb313c10681fc8cf700f40338161013119a62ad86be8573170413d406d844209441dd8375057200c403685f301be0952333c12115be1c1a06fc01301be0022316c19d03422832313c1050fd118662a1871a8b870ed42e1460986763d522fec5350b05)) (q (ReplayFast.packedGroup 6 0x3352127c15102b6051c66942498ae2158c76f83990c2a0962122cf4f16a908960d681b11fe9088e1d083a311a5085e24484d48323004400f80c3032229da102cda71b49080e42b81fd83362112036c29f00d907be15183f083d705d4373839d1e2106a62b18575063205d42b18011035e00640d8801f026a0dd41ce8fc8830706a40c188f283531a340d441e9916a1a3446541d591161a3444d41c1916a221c07988a0830305d40c041bd913217dc44d41a98d2224d20c7c3570639060e34588ec83030ed41c78f1082fb281435589be82bf1b543668e7a81df2ecc4be89850bea261a062c59f1a110056000837109da094c32980ee8017005400580c482b30edc1528ee48293052438e41558d721acc01b40d5883a2db2054c221016e035405441538a861cb41dc871c8297150c295871d02921c7a050c02d00ae11fc0eb4093848a093c1ba408d8126023401240138142010c00941498b823cd42f480708243014c014807e808f011c090840f0b361c1a009c0131a4d051600982248287004c5a4413580261b92098c013143d045e009863a822b004c317410d80261d62077c01303810376009827c81b7004c2ff40d180260b62044c0130d29020e009822280fb004c38240718026045201bc0130aed0096009802480670fa45ce40058066001401b86dd00e200041b6835f05e21b9c30f4071994222cc61a4037800a045c019c03700e20834019406980d201f452785f514a501f62fd85f7153501a654e8a550bf22a8a019c03700d201c4002803315fa19b400086eb06be0d9c373836d03ea01f458a8a8505a20bc42dd85bd19420c7c10181ee80fb1b6c57e4033806e01c400281f5000201f4019808301122f82019c00117862f241b8836706da10ec21a8bcd17a2122c244859100661e6c5ab828917ba0c7c5f2826f0606234a044c0011786015c5e4850f0a0a13f42858717179a16440449073203e05545f2408980022f0c5e4836706da00cc3cd831f17ca0c0c47c407d806e01c4034800503ea00b403e8083011200cc06e80db1896034460440db811216f436a80da81bb31246038333196500ce1b3836d207e0c7401940db805a19b46248bef00ae09d400985890dda1bac3738f331e963f8451b8c35045a164402f85771882247c2fb8922811300b40448c3917de28640ad8ff2811300b40448c7b17ee0346311877909650226016805901121d543a98f4b1ee6188c2d98c0702aa32ca041c3dd006d01f601b8071000a07d400086eb06be1b9c1b6807d0406020c65082f1150902ce3118059013b05641fe4083805a10d463d8c3917ee188c0af805707f901f601b807100d200140fa866d00021bb41b8835f06ce1b9c374836d0b7a0b441798739200603bc152807d091610ec6318c5f17e62d8c16a826f131501f661a843b15f901c601b8069000a203202fc58d00ab198430b4037800a01a401b835f06ce0f6c0f540378002001402f821701c62c2403880b3006e06b40418c3d176a052402a800117aa00b42cd8c8f07fa188a038cc3d00e240fc03e407180022f54584802d187a1b9c63780590166027409d80850eaa3d2c3118c8f01a2315c2c5807081a30004375835f0dce0db4650859b05e21a6a04ec0b31612027425a40b398de10d4584409d80020d7c1b680b3013a32841798f52813b00045ea8c3d06be0db4178809c816700045ea8c3d06be2004070809d8bc62e5a02fc005013a017c0f9800117aa30f45fd8f71001e00f40208b9718ae04343bb87c31ee602cc09a807d097240fc637842d175502ce5fd836706da0bf418f8ffd207e31ba02fc00117aa001461e835f06ce0db45da80b3058e0bcc1788ca118ae07cc2c58039063a2fec02f81bd0eee1f0c7d187ef1926032c63740b3813a00045ea8005187a02cc1698b97007a026401e8017022102ce04e800503e62ed461e836706da0c745fd8301028a287204ec00500022f5461e835f06da02742448c8b01a202cc17982f1194205840f98c57176a2fec2c580390b6219443b440d180022f5461e82d3172e05845da818f0f8d02ce1af84fd01a205845cb81890166315c25889a881a330f41b3836d176a07cc18e8bfb0602268204ecc6f00022f5461e835f09fa0db404e816105e22e5c0c482d30166315c21684b1152102ce5cb800117aa0dc41af80410302102464384771676096c0be823914590276637800117aa30f41af850506ce0db42858bb509a205b407184bd085a07cc62b831d17f6328418082f3191e0b54544400580d21b9c37480db000a04c40598c6f01a22c2428286e90a16307c0a1809d027605940b38bb509a22e5c06e81f717f60d0c3b586c319250276032800117aa229c04c81f7167601045fd823318ae018c04e87770f8603ec2468c8a82872dac0688b09029605940a1414b983e2dac0688b0900022f541b8835f06ce07dc5fd827f04ca052c03388a71676094c32f414b96d6050e0c78bb4826301a437386e90166001406d806901a22c242458b6b0912322c1b883670dd2307c0c1828103aa2fec09881e9133e263406586ab192504c660f85b1216a2cea068c6e70dd203440598c1e81a30a2c06881531926060c637800117aa00b42f340d180f6050a002c0db000206a4145800501a201ec10a40d181a2036c0d480050286038c03481a9000a0a2c1b883670912) (ReplayFast.packedGroup 6 0x1b9c571407384be06b400881af035617bc12d838d055a11ac00282531f5210ac230847d092206b40d5827d019a2f0c0398bf284fb2f440398c52849b0efc1ba41eb86921d220c8c5710ad60ee47d541818fa22152097c18110ae04bc0fe4181825e21140c0819d10dd06060978733032209f41ae85f307222114373856b035e15d40d8911910fe0664420914d10aa1b043558cb906ea0edc42783af10ea14f453f412f90ea1b9c2b8856b0aea07ac097818107720edc42a887f109e1904312824d10de1ccc3609064849b139c433412f84e6215c79381eb10ea006401182cf0e4a06f41df83bd05a60ae4427824d10aa04bc420829114b90b3e42b8a3d01da07ac1cf887f0a7a067c4208a630572214c4338691059e213c1dd88550d560b94419870c859f21fc42b88750ae215ac12f82910c4a19041678e5885e33b7c43042e586560adc57b42d98c1609620e0c1ad035e07020f7c39b03dd096e1db82a104b50b4e3c98190832f1a440cb42cf8c020aca15cc5630aea298c34f428991ee0ea446a427d835e06ac145827d00be0e6c129427d835e06ac1c88253001109ce43781a310ad08be37d8b6083830efc0e04211873e3c420f4c0af1cf907562a189d881ef0adc07b41c18c6e0a020dec7250699047e0d681af2221034e29983ee80bf215c425829310e9002602f8345035600241ab805f03620bcc2b185750d32084402f80d30ad6158c89081bc80bf00241da805f10a903666ee8e2f046a39ea02fc0d90dde017c00483b7076a0ee42b585630aea1b0434d81c1023e234419786ab1d0a0f3c76b411f8382158c2ba80d90dde047c34d805f001215d41dc83b50ad61b040d686ab1dae175c1e78659158d070600483b910fd047e08f80d90dde017c00483b7076a0ee42b8856b0ac615d432086c10d36070446788e7051e25020e0c5710ac61bbc30b81c1116223842fb83e4838306b40cbc6ab0bad047e06c86ef00be00241da83b90ad6158c2ba86c10d36397c0d68e050032008c18483031b5638bc1a5812e81b300241dc887f00be00241db80d9023e22c40cb88e4823f036400483b5073e21543718853109621043558b2c81b300241da88550aea00241dc83b50ad61b0429e81c1076e006400f80d90dc60e7c1e181ad10a6212c355832f056e1d0441b87ad0fa21c44186830b0c42047c4a285d8838300241db88e50ad6158c0d681ab069644845874197876a0edc46988d1056e0e7c4448119065a065c3d690e2832f0ed41db88d3065a0adc1bf87a505ba03b40798a3d114905fe31085f104d2099c6b5405f80be22d434888c080bf1a0c0c1824b00120edc1da83b906ae065c383853300be05fa0cbc1830aea00241dc83b50ad61b042f9868304960edc1da83b902fe065c1a6805f838214d402f819d1151017e1bf869111ba017c47e41c191ea1a4449c419787720ed41db8683049605fc1cf85710ad606b439883cf0e32070447a89051282239c1bf82b7065e0a3c29b821d1c6237fc7168c1106aa09bc1848773032d070637185350382240c47488d3051e160c1bf821d059e20da0e0c53503561aac767883b0f3207040d688d111e2087414785cd04e50706355837f065e0eb4718822f1bbd05fe49e890111be23bc1bf853d00bf08741d640098ac615d400486e90dce0d7c772869b02fe07041f087370c86060c002842b0dce15c40d681ab17c2301c6148233046a2d1c64e8b3d00be118423e8c8f18c616ac2b441c180120d7c1f0817f1dca158c00486e70ae21cd430b81c1092e07520e0c5630aea1b9c34d8183193905fe77285630aea0024373869b0ae2232c0f48cb702fe1cd430b88c7193a17d424b88bc82ff3b942b1857500121b9c34d81e911961ba44678cb7000a22d446187370a3614d42ef87df158e209419f8ee71fb622e2069c345158d01560ea88cb118e17d445e400980120e4402a834507b5015600481af03620e441ba84ff006217cc38385630aea1a7a004c5630aea0154069800907160e3c34d817e801306bc0d8800881a7034c0d781b103820026004837483830e3c1a58aaa81a7034c2b5856307b6070456381bd071622d4465838f11422b1c0d681af03620f8c7ef872b0cb2230c78688cf0502209429a88b11dce0ec4767870d0e1222e20e0c1c107b507560ea893f0bf224b20eac5fb0bee24aa0e0c05507160e3c2ba8ac7150a05fe00881ab003e030c0c1817e837b114c2f0417f82fe08e411b8dd482ff34f411a8d4481a701540bf81c107c60e3c1c580d2829f398411a8dfc81a7158c00880230aea06ac0698fa50d3606f40f481d5029e364411a8d94829f09f411a814f19d109f60a78d00837b06ac7308dfd037a36820e0c17f07c106f611a81c082ff01540d781b102fe0dd40bf83db02ea004400c80231dca034c19f8fa5155a04bc7b78883113606f4446888b0e562a5444e417f87aa084202ac0311e220e2c1c7837700aa158c00880230aea06ac00f80c3108a214c425834b1f4a210434d818301e634d46c782331b250156008801f07c6030c422887b053620bc3a785271096214c2b885630aea06ac5638055150a09ec0c1817e84f7376c71582331a9505fe7298df505a605fa13acd991b3a0b546c640d3835a06ac06940098022006400f81750186002212dc1af03620e3412c8b5106e9095e0a8815b02ba))) (q (q (ReplayFast.packedGroup 6 0x1ce24d807301c5014602888588353125c0d481ab00a2218c42381af03d621f2108c7350e5a250a0d4c1ab0a7e125c0d4805104222162111c52b0e661542108c6e3092e0f9c1f683eb0a7a1ed43ee886308ce17cc2fa835d10f906a628a855100a206a439988ab0a4a24320d4c1a9115e1494497405180a2125c4314203800a144a0ffc74721e22e220dec52b0379070627480e2837b1cbc2a8405180a206ae24f8876824714f43d9405180a2147c434405180a214f4091887d0dc60f9c1f683eb0f661f6c23480ab1e4e07fa091c3ed07d606aa028c12300a20704039c4e9126d014609181ff00a213a449d4051873a1b9c296817509360f9c1f481bd0e4a014414c87931d26122430c85c70cea1b1403984c883830f9c1f581c083d717d40f541ff8336211a0f5c3e707d610ba0e0c37d0a4607020e8c52d07321db40098188838317d43dc8630835f21640118880835b1b841f383ed07d6148434584b68357148c2fa86ac8353149c29188ac80a30ef4028419787163e52022c22106b20b0412a82cf008a00420c8c60b0e461e4a0c5c52b0e0d04e6031842d0b663fbc09c4183853e09420aac6631e45053e1bd8b80828b146c8568ece82870e745a7412f8732062a08fc3611e25045e2f48a64807700ec0328fa9004a229a08ac26500b60742039c5950bd60052004c00900e5030600480c080270024009408d80120232086c00902a90146004805081bb00240a240db8012050a068c00904b50226004811680fb002408a40718012043202fc00901b5015600480d0806f0024044402580120372011c00900f9007e0048070802b002401b4011804a00260d78191035e008c00a80110e5200241394011801200442b18575049204bc39f81eb0d36060c02f85630ae2185c00880551ca5005600a801f025d00562b18014804706bc011811f032e158c00f80158aea07ac34d80110ae206ac0c18dfd1cc20054116814f04663b346ae84790c39065e004849f0351047e0118011035a06ac08f866b0425047e0d78009004600440d681ab0322007c39d852d023e06240b3866b0429047e1cc83570012064400f834306920ca4008811f0cba08442b585750d82158c34d8011035a214c0e08917121e23540cb88f683832d0418c887a832300240e04023835e002409787390045015624b80548047158c2b88011035e092409786170012008c72b8055092e09ca011c011035e0924004805e803f0e7429980110046158c2ba801f14661a7c4b086c68013158c0088009004615d412481ff068a1a6c11680150322060c73041918ac615d434d801100120f3c0c88183185107fe0088009071a09640d681ab117506be101801100120e340d581af04aa07fc23c8a768423088c14441ff802206bc0d5902f001106a60d4888f033e225a0d8c5f9013506a64478912832305d41cc8f10826b418c29c401989360012008c2a70022006442b83cd07a606c200cc01106520a9c184828b074a21d443d837d07860f2c3de8827040621ec1be863110c23b7c42585f706222bba008c2a710ea0c24145819100221d24101817510ae158c2ba88530d36060c00c83351892084200cc85310f60c340e2852305e2212a008c2a710ea0c2443d819110ae0a2c2b88563002206bc00c801f06ae0d7c0ff861710960acc2fb8203026a214c0d488550742107a0d4c85310ae21ec112841f078a06a40c18e7a83ff06441cc820283230a9c0c883d707a206c643a830910f615c42b58563054a0aac4278617109617dc00381b11e2207fc43f4191854e21d4184887b0dc215c42b58563035a15d418b838b07be06441da83b9076e215443f8b17109e18947108d871d0609ac1c382ab10950c5e1538875061221ec2b885630556185c42585f70ac615d434d81831d990a9e1588317054e213a18cc29710cd0c5e145830910f6080c42b83a306fa0c5c4208339103a1ef4413819310cd0c5e43d81eb061a0c46290886683d70e540f5430d90f6214c0c1829d866a0a72184c12f093e04bc15882728387070c46b42f38a5e1c1a16cc6650df602fa04ac2f9046a0252169c48b05050b3e1518f0e85730e745ae4131877604c2124c0230491024e0008092855b10d42cf427d876a1822118c239046109ae137826a84db1b8437c425b8dce1f2a129c6e304d904c65248130828b04540a241fd86fe2ba20e2c29315e506562c68ae6830316340ca414b8756201a0a4c349038903062a3807387220ee439381490b8901be11080c080a31c940a540158516212c00a8023830204ba00ac051109606b40d7828b00e600541ab838d073244440fe40158022008c145806f109e0054564406f909e01bc0e0c857033e2102037c28b04b217cc306806f05160704139811f0a5a298c1dd8189030603b443d8253078e1bcc42a88251dce447443f4253921623ac47b85231dd901be0d781ab04a6004400f806f04b100561db801504b501ce028884b05160924101884f049201ca0fec1fd11a90146028884a83030e6c16c405180a2060424f8272830309f442b405185160e3412c818104be06b4145805115ae0ab433083cf158d0ab632a817e80a30a2c0284181871a0a2c12c85f3006206c4097824910f6211414d88251dce44c443a818110fd05fe145817f1b0e099471041b1835e06c437483b906e909f61488874819b) (ReplayFast.packedGroup 6 0x157c83742118c4a0874129882483d70e6458f41e99fa2208a0ecc3b9036b0d2c23141af820a05b20c2c103017606120d2c6eb1ead01460288558830f01443f8414fa1e21d1c0c3406f854601ba098c2ab117d04a608485c282331a3414e406d80da0a2c14481190dce04c44e581a303360e944fc896902ea28cc51e8f27073a2a3c4d589ef01da03f41bc83350d22053c42e80250aa609044fd8725079627fc3dd87bd0a7a3b9c3d2870f219e452417286210d4a265c4de812900e20c3a0a7c119051204c44e5819b12d227bc51989ab0d220cd479380ab147a03b40d189f900da0a2c4c0814f13f60d3c2fc81ae829f046414481311396066c4b489ef146626ac34883351e4e02ac51e80ed034627e4036828b0e5e1e4c2f9834e826301b41558119051226040a789f92232453439989ff137a1b0c09886ab092e25a44c089e5019202bc6af414f930204641c8806d0a6e06744b4814f13f604c439383d113fe0a944c08289023228cc4d5837f1e4e02ac0ba86e7132e1e3c2d385f3056a20a411583748263053c4fd8289023228cc4d589ef0d220dfc79380ab147a03b41c8806d19ba1e4c4de85f3056e0cbc16e87a9054a1e543f5899682330a24036828b13fa046409889cb0346066c1d289f912d2298c24f8edf135627ec88989e482630464155806c823327f414489810232272c0d1819b074a27e44b48a63093e06944d5411993fa04644ff8131227a0922098c981023227fc0368969033a27e427a872d0c4206d44fd84a30cae04c20dac81500d906960e289fa82330a240ec81191396068c4fc8a6313560ecc036828b066a084208cc1d9051201b44f781eb13f2298c4d590eb104a3b9c08c8981055e0a840f489fa8233014414481d913de07ac4fc8a63135643ac4128ee7227e0b342d6882b0f4e20c434983831fba03b46d480ab02f604ec1e181a50eea0e3c1d9853d0dc221b408c89bd056e1abc3db82df043e06d43f9411999ba1cd408c89fa83d707641d9853d00da0a2c0f582af05423b7c4fd899713ca189450741eb930201b40f582b113f507ae14481d9071e0cc44128ee70bfa096a0ecc96904e607644fd828912d2066c4e5834104a22604727899703d64522128c9690336272c036825107ae0a240ec89fb0fce2094773914904b73c544cb425192d2066c4e583b503b227ec144806d229626ac78688251dce0a940f4d149132d07664b4819b1396053e158806c8263279406481e882330e0c03685f70f1e0a944cb406d80da092408c911913fd046603681191396066c4b489ef03b226ac3488a3d01da04c44de86ab05ca20cc166413180da096c08c89cb033625a44f781d913561a4419a8a3d01da0e9412889fb06f209240988837107e1e943a882e1029e06cc4c08557004904c612d81191396066c4b4806d147a03f4547825113f6452489f89970c4204c2128c49f0491076608c89cb0492096c531826a80db04644e5824904b60a6453189ab066a27f412d82490532298c4d5852d00da26f415b82a7049227f412d82990232272c24f89fb074a298c4d581c5130101b608c89cb13fa096c12481d913fe0e94374829914c626ac296868d04a227ec0e289811dbe0e644f2818913de148c0768297221e0a4415a8997068601b2128c249053207644ff85430a5a1ca42a841d993fa096c124829914c626ac346811913960cd41d3826d13020764128426d93fa096c124829914c626ac346811913960cd4296837d1dbe0e6401289e5031227bc29180ed21d6443c41582b70f4e26f417081b30aad076629e89fd04b6092414c8a6313561a3408c89cb066a0e9c1be898103b226f488e83ad106e20fc3d2875106a60f2a0ecc98113fa096c124829914c626ac08c89cb074e076420f85fb035d07664c08119139627f412d82490532298c4d58335074e0a344cb83430776076425189e504da181c15a8825063e3b9c3ea42a79dbe0e644f2818913de148c58142998232272c135c19b12d1096e08c89cb033e254a108c29713dd046612481190e5a0f8c1a582490232084412d4119849209ac4fe873307c60d2c124826b13fa1ccc5c383b5137a27fc4a9813302321b0c6e0426b849209ac7ee80ed0512298c2b689ef135626f434985211dd90a264a984eb13dd09ae124896904d61ccc1f181990696254a135c96913fe27f412d826b135642e4139c9bd223a07ae0f5883684d7092478688251dce1dc454a913f137a18841da90a106820d641ad8fdf16ee27ec0679149050a265a12dc9690332254a12cca3d00263c9a128c40513f5011602f8044849327e427389ee845b0ed41f94225a1123c6c7674211871e422a0f5c82720ee27ba0d7c49713c905361de86bb0299052e00a84a7057d0146028814b10e105362a4814c835b12fc74840d39e120b9205ec47701a502e60958f27017202f400841ab8b1e163415c41a9884e2db20a5c4e710d1048e0a587af024500262998008829b1c7439086350e7d00262a4800881a70e74299804701a6012c09f840f0b2e0ae2028c86900a2126c0a684db10d105362748918824720e416640738a82088a028c53f092e06a4296855100a24204111872d01da01cc49789310a7a06b449440739b5202ac39683e707da0fac03986e10a4611a43ed814d024608420a6c3eb07ce148c23487dd07da0dac0a6853d1101)) (q (ReplayFast.packedGroup 6 0x7a62908aa6834705dc14c40e981d20b120afc15f0135023e04780e2825304a44ea4145856240d2094c1a307ca139c09489a903d20cc457582c113ea1f7c4128ee70dc20dfc1d98135028a0b3403689bb0d4a04b42b68341076a0c8415482b507b226520f4c4e7025226a40d183e5071e27cc164861f13ea3e2c2fb834b1e2a265414781e9046202ac73d8f310c350b261f284e703460b2400489f68593139c4f983b3166a0d444ca82c9092a278a1a8c3e522a6068a198c76313ed076e07883228027004c0b940f981f2076a18cc14d0e750afe0968ef481a7034c15f41078bf2041a15fc3a116f50ab62fb8adc851b044c0bb905c84d70afc4f64225868645420edc32f154d04a60d181590251036e1b38a68818b156c2ae80da811f03142be82ad0af50116319804480f3076c0478078833b0c64268412989ba01b40d1826b02520a341c581a1068e25240ce80eb06d60d441f0836b034204144ef80ab071606841a38949033a03ac1a886e3075e0cc411289d486a30ebc4b88989020a277c10e80ab06a10dae0d0834722410a360ce83af03420d1c1c580eb051a0db4519810513be02ac1b58a09140e2614371822486db25b44ac82c912e10a3614681a1068e114407583af071604144ef80ab06d6281c4c286e1044b0874112436b81d60cc40f489d4844b0894303435194160db43708225870e17ec11f4129834609ac0d0819d06a20f9c4b28949068e0e2c519810513c627b44f5836b070e08944dc82bb025a04a21f3c19d16fe42c44a480eb12e20f864ac896f070e259c280822512bd0d460ce83e106a2139c520435194660d421f2c19d05190d464f489eb12ca0dac1a881e887c30674858849512ce1394071433189ce27d2009c01302e107a610e828f03d20cc211fc825105a1ec43ca82b50eae08fa1dec5f7070e0ef21eacb3305a10ea626e806c858b19fc16242cb841a0f8a164c28f0a6a18942fc864c84630dfc1d7823084770adc1d48741214d04960928ac4846308742fb86e104760b2411883d484771b8489782cb148a08ea025c04b08150f7654f8e8685b70de435582db1066433a1cbc3970f55063e1ac818e87b308743d8427384e638c21d6c53d075908f61c2823c87ab0a3c23843d3a16e20ea1e6c2b51d65036e30780da87030e0456143c786923b6a1a8c0ab13bd041e149835081ff03fc0838010826b1a341c18134878b255424d80e309d225421dec6250ac10e6e1a987b6839b073488e437d8d560cbc1be82b721e90df61c083ac86f712042644377873618442c7870683870e6c30881c2853308841dd8298818b15f406241e59f722b14088407d86f60de44ba404583ca0a0a000c001008900de3738545066619dc289803700fa109417a43738bf62b821b8c3b10dc62c8a060c533018108b6158822c86db282c303898885d7117c53342bf92e202bc4c4403b80763f62128c2eb057d06be1a381ae824f0d2412840b9824e02e20cbc3b5032d05562c68154830708840c142458a8a0912150c2a1099508c6370823081a30e74068436b81d625f201bc397006e1c0a1b3ca6b0bea29b2199c54521650116110804486170c2c199435f8b7a133a1aac2ab071a44c21a7ca072292282a19cc1ab0bc105fe0bf85f086330c6426a42c38b6e106a06fc34b043101160f0804501be0dd2022c2c303c60112199c6e90b450cb609682168657163454b4327884216ec26a431f8a8e1a1a18dc55f1e410c6625386c0842f151434386bb042d0c5e26a84a71f610c461ba830b160e134a184c50d06110c3e2ad9078861b143418541e79e72079c26a430b8a162a341ba4309894e2a343b3801485e316f426a40db8a5e036a170c6bb06450a761cd84fb094e1c0c14e8f34849b05c4568816c831b1ba4110824c82070e6400880bb0206063216ec12b024e0b7216fc60303e20ae216ec0bb1e4d04be05d812e859f13ec24742c18a36145c4fa40f18d7a1adc07842bf80022192157c2f516d90a9e2538f3a83b304ac0ec40bb816e02ea14ec6110d3d0a6616080cc85130d3415c860b0e7903ae2a580eb00c2111414483b91e7d0a3627389668513152c0758445071a018478a80eb033a152c0308445051a25bc14c895d068e0a2214cc19d01d60a344b78971076614dc2a5844500c22e0c155834b2242257c4b68ecf0d560adc19788390f5e0c2c0e782990c26173c2e88219012e258a14cc69112cd0a360ce80eb12e2152c222828d12ba0aac2a5844500c20d1c28e838d21423b8c4af836106c63b3c41b8827037e14c43788ee0851b0674075895b12e214742a58061088a0a344b690ad22910a361c682af214205144af428985563b94803836106c60e4a139c8211c5903ae0d0839901d63c540d140dd838603720ecc127002103ae07581a18342139c4a840eb83463b7c1cc854b030a076477c8a33020a0d1c07589df09f613e405b8011011a04ac0b4806b09b204241b08ee3055e12920ecc1a303b228f407e8f27016e0614136d10d002107660ec826b89ce26520ecc26b03463b7c28c84e713ea26a44f987df104a3b9c8a481d913ed09ae0d182af0a2215b427389f713ea26a40a289ba84b7049c07e816c84a702dc5908010811b004404689b68347068c27389c881ef0cb407b42518732189a05dc0bb002109263088603002909061a59128843f) (ReplayFast.packedGroup 6 0x38c48484e913e500de4e284e91391007602a8015150e0d44036853f0a5a154437d8683147a007c0b18329073a3c9c0ba86e700022a3c2378513094e03b40de80d106861b0424b80ab003a00dc1cf807d009a01dc1e5805f0f7e1d2c07185d10dbe13a435589ba80ef3bfc037c4e90341017e4e080d3135d015624d8014809b26244f68a091366041c4fb403792f2273c4e381b113a61aac4da401f802a0e74793852d06a201b40ba853f0dce0004547846f0a26129c3338171011213140474015809a0054012801f041e01da00fc04d002a007c012c35100da28f40b0808703560094330805f057100960d5809700f1005600a80bc803f19ac39f4015802a013400085df004a01ba00ac04d00020d4403681750a663c9c0d58015003e0d3454381f1006e0ce200fc015009a3c9c000801f0572198419c84790819007e0268015150e19ac19c4015809a06ac1ce853306a201b400a834d150e07c400f401586a201b402681ab00aa1cf433085d510520ae400a84a70cea3cea02ac35100da28f402681ab1e4e00042a3872301760ae40468163064e029415c847300a9029615c839d0a66050c81982ea811b0d440368a3d01fa2a3c7938171011a02e412c80a52066299a05dc1f10d3e0434153404d81d602ec026832900022a7c1a180eb135a273403e8983140601144f889bf074a1b844158831052e0adc3d3839a809b013405d8077804a01da026c0eb01760d44036873b009a025c39f861f153e02440a68a8b229e39dc21c8e6b09321022032c12d05c10136075806506a201b405d873f0002187c54f83191516453c6828e77087a39ac3328671009a03644c1406581d60d4403680bb0e761cfc3218001027610ac0b8812d1516187c54f8d0500ca39da01bc3f505ae050c0528036817702ec05ec0e301d613a44f8401f803e0a9c34f40bb86a201b451e8f2701760d44036809701133c9c5478a3d01fa023405285330dce05d40b88487011102ee0b3841d011302f422a408783560d341ce853306a201b40ba8a8703e2007c281833280f30ce479182f080ef03ac30f83dc80df03ac06b89ad1306280450183a50d1a1012032c087064a1ff41fb87131d0216941fd90691bba0134735405f8d3e129c33a905e808f0acc714401d803a031c0518310804b03ac4d6833513990006000835100da011c8868024808f00041a8806d036a0d2c80382ab221a0ee412d80bb1e4e430c3328736808b03ac4d683671405000602f802503d6005c0238071008e088402f835100da14fc2968551004a04ac1cc806f00f2001403281d5054619740228001050601dc0ce406586a201b4095801702ea1ce47758065062101e6095842300f101be023805f06a201b4012812b01a2109c0c18320808f017c24f804680cb04ac10b404780be0d44036853f0a5a154402387390732187c0c480ed004a04ac76f876d093643fc0d4832d03fe1a9438a86b90e2614241868309050e091c1218a990b420ca42e7806507523e2c36f881b0f4a209c1728293138101964d189d1139207a44da404786a201b402f802502560e6429681890eda05d437380d105be43fc0d484a7008e040c55882470315011e1a8806d004a04ac29683991dbe21743b680470352142421390ff093603c40d58fbf050e0194047405f81d6022406a8191135a280c502853d01ba01bc02f89e7137e148c85740dd81d6064406a8a050a7a022450189ad0d1a27341d2833506f228040e289e70a4617d408c85610c9218843098acf137d0356044819107320d4403686a304f23d7c35c86b30cca0372044c0eb01ae26b419a8191031a0a2450286830a7a02240f7805f03660b6c4df408981d606440c68a050a7a0a24341835100da0b7439e8a01053a1e4c06a861113b602242e88613137d06361a8806d032214cc110839902ea0efc0c6868f1ebe0c2c33e86b908ba070c00a419181d6064430f8a9f135a03ac4cc89cd0746280c4f88335052e3b7c0f0882503c61b841bc81eb06a201b40ed873b140a3a1c0e68343137d076e07589e713e226643f08635137e127456a89db0812098c1fc8ea0832303ac4cc80eb135a27c434889cd066a0e8c1bc8a3d01fa3c9c05d80ed05be0d4403682dd0a8a109c0c88289140a2a1c14883cb051606742ab834303ba16740ed429181d61eec77382cd09d21a943ce89da832303ac1bc835100da0b740c88a010522034c4df86bb09a90ea63b680ab1362269c4d789a9086217d441687dd09361e0c4d2400182ea0e643b680b700010e8626d897e838b03ac50083a5038a3b7c4c1436d81d627c21b5c0eb13590d9e87589f0810b10ac0424351823e0cc624d82a989b6137c4eb41e381d626645008291066a0a5c4f841e181d61f7c875852315b1034639280d0834b03ac4cc41a381d6280a08fc0eb09b627c2081c09f16dd03461a687930b2a14cc0ba8543150e07c434f80d10cee120c30c40d781d62732066c0eb140902a60028f4e80bf0e640ba80a90c72000615182210776069415481e30002017c12a4089815214cc110839902ea0eec0d181a5019a040c04481e101ae047a149c9c3086226e20d0c9f3052625fa094c2a5067e448c89840eb825203ac1d4412982520682190c545055e18f40ce42c989b627ca162c5bf06450b061c78cdc85530a8c792429986b22dca118c3f901c5)))) (q (q (q (ReplayFast.packedGroup 6 0x20b43ca8823015e0db42748495229d03b61dc83890dc202e41d58f0d01da3cfc03e413780461bbc370838d07160f5c03e836b008a17dc15b832f0d1a20ac41887b70f4e0d4c540412980c2111403c8341076a04dc12f80eb21720f8c1ed836b06b20e440d1816f0252098209bc445076a01841a0807902ba04dc0118163034605a41ac838b06d6447c0b7c3b506821cac78680cd104a0bec773806d059a04b47594169888a01841a083b500f2057409b802302c6068c37081a500fa08741c283af07be1cac066836d0a7642240368825025a3b9c3d883cd0599058e1c88920826f069403e821d070a0ebc1da8341051e04dc0d18451019a14f42d385830c4a0ad441d879904e2073c18e812d02c504de10e8385075e1b8429383bd0fce033441287b1056a04dc0b1c11f00d905762228b8300c1055e1c0836c8287050c41b414f906e209c83b836c829b0ec41e98710829706940758b588287209c0c9836c8207068c0a1802302062bac03b4103828601dc0818444828704ec0118143028a068c030800911b644820a1c13b028600fa0a2c13b007d050e01187310345035619e80d4826b057400e41278abe19a200ec01d146902be04680af00f1048e2d8905a820f17dc10886f6820728cc00a408989620222020c747081201040b740fd897612f46dc40a58a560dda011c0a5020e0b1c0918957024e008c4b6913d06a2282403689f30212281c30f852115261f7c4e088250ada0d040968ee702e20b3410686a50049008e0918957014a049c08381030046281c0a181348047040c07e806d0246255c0528127229a0e4483e8145130a008c88b899a8047049c052802314121b8c0918957229a27043588107065e08ea0a2c1270246255c0819006826b149c08180fd00da0294083813522762822081c0fd00da049c08380a50e5a1ccc50482fb140d03f60bd812312ae029409381070a7e042450380fd0aa21cb45048a951e1a270441283b5068204b40248ee702e2040c16640fd814a049c09189570212281c08381450e5a3c345048825152a3b9c4e082cd025a03f20a2c107014a049c09189570212281c0a1c9f30a5227a43b790071309049e0918957020e0b1c00a8f78823312a4088410d8e5a3d92084c53f0445041e4d780a5021226bc0528143139e04640868837104e02941258107140d04360868a09135e0e2c88e82cd13821a9415d833b2172263c13e4119939e043450489af0232051416686a50d5627042e1812d024d051605281190a7e1a0c41b8827028a052c4b682231de6281a0a5c0a50a7e172a0a2c837104e1a0c4d780a50e66281c779814392da14b477c812792ae048e27589f282330b24036410d935e04344e780a51476255c89e819912d9043605289af02130f0c0cf8f7914c6255a083d07713e5040e352803d024a09da07ec6a5059d03ae15281a501d60a94039899c81d70aac15280eb12e503de69981571a9503ae07582a5051626544bd882d0e9a17dc484849b132103c62ad8a2281d70ac4152899a81b7036c07585f9055903ae1b98ada81bb03bc1ae808d00fa17e4052400981d6068c1b5838f0012069405c8f15222e01dc39380dc801303ac0d1836b01e201f410e837f01720eb400480cc81e303ac0d1836b01720004882807701bb037406640ed856e03c2075c0eb00ee0e3c1b68521000201f41b583830dc202e415b83ab1526033407680a503fa03c64128f150f6208740d240ed871e0512075c36b017203dc1b640dd8176048a06cc0a5034617d404640d585760d440828395146601b484f8109025a0c8c0f6816881a7071c0a5408988721f143f1808881a30ae41ce85ed1e4d02f607583c4817703ac0be40b981d626fa052c0eb1401023607589e6811303ac279408781d628a203ec0eb130501e6075896a80ef03ac4aa4071867e079202fc025041a05c202ac7391fba1cda026c52d1df2005200fc00106a20d24093810500da0af44ef81eb04a50076145827b046a08dc69c4015802a127c00a8497003a00541a8806d0a7e14b42a88055009a00040a7805f041a083c048808b04b6007c008406f877e18fc037401f8c36187c39c80ef003e057c05a87130e2a01be038869680bf186c30f8f8b01de3afc4598e9a809b005424f804c808f011c071404d802a015400e861f00023e2c24b814f0c3603bc74d81011a49011e71e843b19f900de71786d51cbd00960268046803f187c30d8f8b01de394a00ec015092e005451e801d02ce0584012839d1e4e14b41a8806d02ea14fc3738001151e11bc28984a7037a03440a186c70146007c0818097064213247938a3d015603b401b404787ee39dc36a8ec2806f013401b80e300de011a026c6830d9a0fdc36d8e78808f01f402f84e912fe26a4541897f0bf2278a00fc00106a201b400a853f037a28f400e816102ce050c7938a8f0dce0344012849b008e11bc05580ed006e007c026404785160da405a401f86a201b401b83a7000201f4296853f02ea007c35284c909261884385883f0ea20f2c19a80e309d226a200fc225008d00761a8806d02ea005429f852d0dce00047938a8f08de144c25381bd073a00740d5869f031611e4206849b0671007602a835100da005429f81bd073a00740c580011e4e11e42f9801f065202ac51e80ed01a200dc03e804d074e01dc1e587c10e9a) (ReplayFast.packedGroup 6 0x1a9c0c34033838233ac67b8cff02721b3467a8d0119fa16447c1875f0cd60b4465e8cfb0aca00cc67c807988ea411a019c5b700c6069c2c281bb0bca1ddc3e180330d4e075a03ac2a9002a055403c8ceb19ee33e403185b7017633d47c18cbd00ea06ea03cc5bb0186040471a869d0cd6393202cce490d9a392a015c5bd002a083c0fc802b19d6016467a80390b16122c66380790bc216342c78cf919fa01442448cfa80a3069c2d880b10bca1e143c68051217501e6107866b1a0101668018f8309161d7c3318cbd198e33ec67c81bb1dde02c2015c1f9020200ac03c80591c0101e60fc802b020200540d380590b7a19ac1688e3d0d9a38fc2f0858d1c72157c24581f90382033405e8d6d06920d0c7d88e3b050616c4058826f0bca1e340288a6e80b319ac801402b8202033400a8e411c12400c7c1848b0ebe198c6a38d7102421d543a98f4b0f8606ec0588e50802b021466f80150172030c0808dcf1b9a372c2de80f50d390056015808519be056c00a402b810a337c02980591ac6122c6e64015810a337c0158015088e373a00ac6d71baa1b446eb86dd1b9203447ac8da31bb201e40428cdf017a11046e5802f0afe021c2aa8d8b0eaa0ba4799831301b2374423083050c3e34dc004804306ba0054565811281a3021466f802b9b9a00ac05e408782820222042c08508a6373c84b8085012e02f40fb8dc301a203546c5808508a6373c04386d70da237646ea8dd71f760ba46e983130c8a374206ac085012e054405e4087810a11246e6808705fa114c6e785a903ee370c031904301ad034604284491b9a018c2298dcf089e372c2bf85a901ba046c3fc8d8b0f863dcc7fe80d705fa047425c810b1b45021e25d84bd01aa375a042c0851b9a03046e780bb1b960c1c24c80851b9a03046e78087041e3722043c0851b9a03046e780bb1b96164479186d51bad02160428497093e42fc6e588b31b9e16f42f08085092e42fc6e588b31b9e163c0914085810a021c6e780d109320b44091c20f1baa1b6c6e440d1810e373c07a84a4810f22cc6e584d7212902162de85c71b9e1b446eb40798552138c03c8085012e02f203cc2a90662114c27184db010e021466f80790551021625c8dcf0da21b5c36e8dd71baa37247a48214805700ac06140798056111c6e6402b81a2372c02c841100f604ec2268dcf001216a409480791b1600ac0918084825303446e5844d212a373a068c02f00b204ec06887cf0eb6021206ac3151b4503462218dd5005e016409d80850ea63dcc8058dd71bb2035406885af09724232091c7430ea5047e24f800881eb19ac6ec40ab81ea02aa083c389070e2562082c4970011040e554802281fb070405740f5897a12ec6df40f39c6e02ec72140ed818238d2071ce6b017639ca06ec42b0ba5036621583fe81af10ac20c40d58856105a068c42b0829033627880e2818b138407140c3886a038a060c43301c502ee21680e2817310fc071407d81fa01f205bc5f301b901be31580b6801b003403740b180b6048a022c04516c9012e2c8804a815f259c0cd89c881573ae46da84d5097e01b2046c221071a0edc1ba407d9b6612fc756407988aa128409f407782e6095c05e406581ca039c030c16b011901162958008807f03cc07a8a508043008401f8d3b046a354201fc233046e37b2004c03f0012011406a8060807f0db4032803f00ed01960048061020a13a41e380e2807f05141b68065016200fc39580b900c20eac05781a30dc200241ca8079068e0414858836d00fa03044ef80d9070e25ec10e80ab047d00fe058800900c200fc03b8347039502c606680bb016103060a5800881770db405781a30a7a02e47ed8837104e13ac4bd807700f201f2058c0cd0a7a02bc0d180b901ae050c7ed40af80c214cc0048ef9008b01dc01fc4eb06d900260048061002a00fa004c061001201141168022808b0db4022806589d601da022c061008a033429e864300120ed41c7836b02ea00042b680af00fa03ac058873706fe097c2d38f27056a0dd406881f104550116030811f00da0db400480c1063e011431088250f2e13ac03b80010ada0d04032807d051603ac0e783af156502de7978014815f01841608008811b093c05e40098012018203cc061030a00041a889df00da02dc0ec81ae80c301e42228061025202e405781a302060e440768727019a02ec16688370f4a02340d280eb076e3b8c1ed836b06520adc0ab408d888a02bc0d1807900c204a408180ed0e4e033405d82cd10721ebc29e8643072202e41d5825f0c4a0d2c04683db06c20d8c061807d07260dac197837d04e5030e312825f0c860e1410e828f0b4e053417f8272811b01842228129015e040c05c81a300f203b439380cd069602ec16688370f2214f41c886e705160f44155807d070a08741b8823d0b4e0dac04682b5029203141cb845916e2030a076c643072202e4076825f0696401c1f1845100fa0a2c06680bb070a087429e86250b4e053417f884881db06940758ff8815f04a405c8061088a01e405783890a4e1b841a5900707c601f414580eb0562087401187e7020e20940668ad515fe0daa057c079025202e422280af0e5603340a7911c815f0184222834b088a1bbc39b83b9004601e41c4812901720eac030813707b60a2c07580ed06d6206403e87e7043a)) (q (ReplayFast.packedGroup 6 0x37842cc8777101200840fd8d07108639d424481371d05008670581231d061224246809c803b0bdc7c54001800200242ee872d019a02f400dc04d01f9001e7a78b6880030074010858f0a82163400080070bba000c2c985910abe125c00d8fdd1b520e3c021800b08de031c3d180f5014600dc01f9131008900fe0038005041a0f4406e83751eee027c15f8118806f00842c685930006000400385dd000a163c01b401b8042163400080070bba001400185930b1e006c01bc0bb0089006e0108001000616342c7801b076a011200dc4970042163c12580010006164c2c685db0b9e006c00583db051603ac011864f1022204c7738827069e041c14d863112c9006e24b80210b1e163400080030b260d641eb838d006e00fc00d80458636057a01fc0030b1a163c2ad855f0d7e057a01bc0c9017a04d408780c901ee00fc13a860480430004001858d0b1e176c2ee873d0e72062c1ac835702be049c18d810b00370afc09681fb0639002e155909c800316342c785db0036007424b8001008a06ac0c580a50e6603240058605006e083401080b50db6351201bc4970016181406485910b1e177436d8d4d02023302010c20d03f60152005c35b06ae16442c785db0bba002c10681f50566011c010848b009d002e2ed858f0b260d6c1ab85910bba002c01b80b51e8a0084023c691015d00de00a82d5008d002e2ed858f0b26000c005835706b217740fd867b063a0c6c02a80b5010a0b5401b405586b60d5c02a400b86b60d5c03b820d03f6002c05a805581560a02005cb0b0109000600e84970036000c2c9858d0b1e176c39c800105ee01dc02a8069041a01e403980c900162b2c1c6805880f3024419b80bc8003176c39c801d0002010c03c8739092e03ea03cc49700e70cac05b40018bb61ce400e84970a82006c2ee80030b2616342c7855b0abe03ec3e480b300d2000407280e101ea1204053806d0d7e01e4102400182260444000807281f70aac05b40bb8d02065a00ec58d0b1e176c2ee801c803716342c785db0bba006c00ec7370e7a0e4408e401b81f6000c2c9858d0bb6007439c801b092e01ce2ed80b6803b125c00185930b2216342c785db0bba06ac0c58073014a032400e80bb023604a40808cbe8253119411c897c8237040467040bb9a0639ac0ad80c3017a399415486cd02e201b42668e6c803b0d6c1ab8497041a07ec00e897d0176389c32380b51cd202ae24680aa8177119405d8d4104fe02d2034c73900d2006e155801a8177122c01d80bb1a9103ee2ed8022816701145b08ee50e71027673a8e0b1bc215bc6b940818b1a163c758847b10863492017c02f1cde37a4749802d016500be029802f1086015c73a8df3013a188a01ac0351a5d016e01788431afa39d46f986230ef222da029ce17108633ca01acea510863aea013cd071a5a34bc68a8ce9016200e422b40218042344405d8d1c8043030c0808e8e8007014c01a8027004207e42c68489000609a41328e188007009c24581f90416122414180030bba016c118899480b7002424b899280a7177400181010042014c2cc877f0f9a1dec3cf8235007200d401381f9041e163c2ed85790912008c3238d2b19e212bc1328403052a0f0c08d40538042000c013820f0b26176c2ee8101091204dc6734035800600d42ee8100806b000c013848b004207e410785930b1a33146618ccd0b321ddc40484890246333a001c05b004e122c01081f90b2616442c680031aca35d46b48235036e12246bb400380b6009c01081f90b2616442c680031bca383c016815b010200d2001c05b00a6009c01081f90b2616440ad80fb1b8a12246f385b10006020207dc02d07fa0be202dc027091600840fc820f0b2616442c68ce319da3434664823500b604f42448d0e806b122474c4027804e1644094820f1a1217742c68593004204e47468de3005a0be43bf832500ae083c684815b00fd009e2ee858f0b1a16442c98021025204e410785790282338c6888d0d046a04fc07d87851e9600d451b81b919ae009c1638fb919b6051c05e40fb8b6e018c07d85071a1e1234664413f827e00842c68591041e04a40a08d0d0b26338c11a858f1a22157c2ee813900c60d0c0a18fb1027a343a0a1c6cd1a2505062ee80c2827f04a410785911a2a3a4c2c6859102523a7c09485930b2237a42ee8591004204a409c802d05f21ddc3e1867308b635e42468ea2827307e4706820f018633b209bc647004504a62ee8101004207e410785930b1a157c09b8ce519de34640948598826f177405d41298eee1f0c40481231a36123466581150a0e0bf42da8d1f1f623482091c6470bca099c2d886288243018c16140958c8e025208ec2f3094900862c9820b0bba008208dc5db0bba118425285dd0236177411880ae82370134085c0cd017903d62a7820281e7066c52140ed9a523ad44218e9e81bb037468c80bb1a19037608080c31d19036606b8e94807f00fc4ac40d7916602ec75440d59c8239344218d0081a303cc45980ec81570d5c81240a19a4622cc68a40878c3e0092041cee307aa2d8203cc2d5015501d61a8806c80b3020c12a403384a2044a015c0bb1a25008600a81a70056083c0fc80750066030c0808e4b00b2380c71a858f0b6a3e0c3af8e4d1a86391c33582d10aca01e472280210b0a06ec2f280a10eee) (ReplayFast.packedGroup 6 0x20e00f8765022500860828020802b00541a5801a802b000404b84b90276005426a81610112020c74886d11d15020e45982e6802b0004109809701a200d403888170b92006c04a802307c60564727805d1f16187c00a86c11d1e37bc11a821f01ad006e04b801a8003047c04b80010bc216f40178567041e081c1068071003602540418699016a1b547c580e2816b3e2c75c40899cca39c40448d9681670bb437e40a383e607b40f380a314ad02c60388041005e0d7a057c041005e0bc2055c4cd0049028e06480a31dc100fe15481c101e62af2004c03f001100e601c8008814f03d400440a5a1fa0022026c04d0011027e0848008813b4314004403b8076002204ac2230011023e0e88008810b054c00440819fba002203cca63001101ce27a800880e314fc00440698a820022031c7350011017e399800880bb1cb4004405b8aa2002202cc54f001101562a6800880a714b400440518a52002200cc0190011013e004852d02ea0dea024c48905a5011e004849b0189011622a808e80871db400440418002178201fc53f07a203d401a830d014609b201cc4a9014d00d6004812d06860afc0248091003600fc2a78005006a42842b690b90532044c01c9026806b04b41a18009057e024400d803f000a153c24f8497229a0d5401a804103e60c8c01c8020807f33741f181f3031d006e00d800880731204264836f06c900d61a18001006900de05c81011d2d00d601782c50bc100be0008f22804709040044015802a25e40178008802b00241d0806d002a04244c34015874201b44bf8009006a25dc0868989076614f43458521006e2094773870d0d4a00544ac80230b860664096894680472564004897f006a25dc0868989076614f4290868b006e2094773870d0d4a008c0cc8947025a0d04092824c802b0e84036800912fe00d44bb810d13120ecc29e85210d1600dc4128ee70e1a1a943778da91fba010c00a861f007200fc2b6834100bd00fe0118070807304b47dc40379de61f7c4ac801512e900d601b8989223a3c6c01a40378a42002489e89590332251c51d80f912e9008e004839f07720ed44c489770a7a1aac01187330e1a261c41b882712fe00d600484eb21d641dc4a3897514c62562011c3b9131214f41db8973001214fc4bf81c10b96088c2508959023e261c4be83891652008a017c19b12b201340cf8946805b00043be40278556008630d80ef0005007624d800880170e2c1a28819037e2d8405f800a802b002453180bd09360332001c0d701b2030474640018b1a164c0018001002a04c42c6801d004e00842ed80010b1e164c00180150012125c2ae855b07c62e5407582a50c82002487e80c9005a09ac6ac402d819200b44d786050c4a3552016ce7f05aa37e200ec5db0002000c00e8014804f0004001801507c6176c00a8009092e03ec01085db0002163c00180150b1a17742ae855b07c608340fa80eb054a020470d864109163b141378d808043000400a8b130bb6000c2c8858d0bba007416580ec803b002424b80fb07c5005601085dd0002164c2c8858d0b1e005474f8ecd1bf200e431187770f8600746c2848b091a03b475a8ec9041a07ec72b8dbb1c3d007674f801d1cae009c0768eb503f6387c2db8506804f122476480b11c3e07ec0808d28803b08340fa80ed1c3e12240588ec8802b008400080030b2616442c6858f0bb61774013802d006e005400e80471c9a03543bb805d03f61f0c7b98e091f4600bc731401d802a033c01b85db0002008400484970b1a163c38085dd0b22164c0018027005a007401a805b19d20b541e489a3030203ba00ec015006e176c00080210012125c2c6858f0e0217742c885930006009c01681fb007e099400e8df3095a0f243c38bb30f4100762cc856f0eee3aec3e18115060236dc33d801c807f1c046e38e2505aa0f2407781df134500562ed80230bba000401385db0b1e16342c88593000600840168009092e00dc00a8647007e1e147a585991ace12346fd40158b26164400a8d7101aa00ec19581291a8d00fe01b85db0002008400484970bba163c2c685910b26000c013802d0c8e00fc24680451bf600ec19581291ab500fe00085930bba35f46b388430b3233443bb81fb1ee635ac0318fa3005e362201bc5db000200242c7858d0b22000c0138ea50e02125c07781df1f1500b62458489006e07ec01f8d151c8237a46bc8ea3005a09a404a403f8912008c01f8647020234b201fc1011a0100de141817f007e00dc6e38e091c4a388416a82350c8e292c0ef89ae806f013c02885b1016200dc0e9903f06063622028ce5d1da6361c36781151daa0c0481f8dbc809f1e143c38f4b1016011c2cc81231bf5011e00a8b9f1cc100fe7088e411af23a8c091880f0161009e01080010006164c2c8858f0bba08340fa80271a2a3a947088de9005a188c3bb87c31ee64014753802f1d26122c244903f006e3a8a017c55b0abe3ff47fb8120804f163c2c98591004e014c01a802f19d2348401c862300c600fa022ceb7108634b201fc7770f863dcc7d18ffd024234c417e84b90cf1009e2c785930b22122c244810119a2009c67940378b6202c43b48d60804317742ed80010006164c2c8858d0b1e15e47438de11cde39fc01c80211c6608340fa8d071c16210c73a848b091235cc0288e828043))) (q (q (ReplayFast.packedGroup 5 0x86403082e3079e024a000c00f004a018c02f861b05560c3c245848908da0d5479c8411008202b421480cd017a000406f4005801e0094031805f061e186c2f9800500b2001c1558030801f0094031805f061e0174763861b015a01041aa86c1001e1354036807d116600a2007c02500c602b402f830f00820174763861b06aa1b042f982ab0062016402a8045000a019c0078117054218547e68195048a0594099402581fa0134085400f80b201542f98005004e12140078512802f0104187805f0b7a1d740858587003e0154007858d1e46133c01f400f802e00b42c380410ace0c3c17a805f001e12ac057808f01f9003e00780e700ca03945d7820f02d9005e00b861b00be011407e804d15da3c9a00bc04500b20154012830f00be1bfc0218567008a142424985c1002e12ac26a867b031203f200bc00f002e00aa012c04505b21434002803300ba017c1aa8ec700161b04074808d1f9a0bd458d84ab110a15cc0124033808a00cc021c03b008603f2019c03300da03f40268047017900ce28480550926011402c84a70952092439c871301fa1354033812e8057026400f80fc805300a425d84bd1b6100a60d68dae804f00c414f88cc8047009c337820d0556008c04f80f101ba041407740238556083401385bb010a008c3378069020a0254187806d01ba1aa406d40278ab6082c1068f5b02e5008e01385bb004608340158d1e80470414183804b0045009e2df85bb0202030c70a8e9100ae3e0c6a982011be200a403d815b00fe1d547a581bb013611d47658023841601da00dc31716d90056000800d812e02440828408801301c40ec84c702f20972000c001012e0244038800d041207cc00a84890036025401182ab01d601cc24581050902009c0ba8053014a01e4037825b071e0022013c103019207044f980330c4a009c1358d3e8067186c0778ebc804f186c137862501b635fa00ac00d0002041400d8011812e01c404a8023004d00360008015001a006c04b834b07c61f240b680590151003602784fb094e130c0068071012a016c0b38097006a109400880b30d323c54572401182ce0092006c09100e2013c285850909f60134146805b098612a4286804d0122022c008816102ce025c2448035020a047c212848b001a1ce40198049044e0a140f6822f014500ce10d83c105de034c1148032801b00440068a3903ce020a027c16102ce025c0458035012201c426980cb0902013c053801102ee0222053c097006a058403884d30196013c240816702f2022605383e301f9020e1b180831441005600a81ed0002025c038801b012a008c01087650c3e3e2c74788b31d55) (ReplayFast.packedGroup 3 0x141a5809f001e0f8c00680150822047c0828001000602dc0058086801300141a5809f001e0f8c02e800d002a104408f810500e200240b6801b033a00e401e830f02263b8c1b1801d055e07240104009800a0d2c00783e300b200640488008801f001400a8411020a00340084005869600a40028051004e0272002c17302e204ac01480ff02f2006400e8407001e0012014c17102e6027c082861f003a1d1c0558044804f04140b98171025603fc0bc8019003a003e203804500b23d3a003c5b90081001601b80a080030014007802500c6017c18780411d8e186c2f9848b09120aac1aa846d00623ce4000806b042a)) (q (ReplayFast.packedGroup 2 0x33405e80750002047c00e834b0162143427d80af005e001c00c8105048a000c01d80128007000408f801d01620d2c27d809d020a005c05784c50082008c04f8b33005e430c05b815e8003001400a8411020a00040298081071e029400f86b502c2007401a801b055d00060028001012e00d2000c01d0012) (ReplayFast.packedGroup 0 0x200740124001803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29367 : (runProg 6 (evenMask 217) (s29367,get4 s29367 0) p29367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h44 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s29367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1028 84),(R (R Z4894 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1736,Z6434,Z1736,Z1736⟩,⟨Z2768,Z7568,Z2768,Z2768⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4047 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1196,Z5546,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6598 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2942,Z7727,Z2942,Z2942⟩⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1368,Z5992,Z1368,Z1368⟩,⟨(R u109 Z2318 109),(R Z6828 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3205⟩,⟨⟨Z714,(R (R Z4807 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1506 29),Z6178,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z7164,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z6474,Z1799,Z1799⟩,⟨Z2787,(R Z7629 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1229,Z5645,Z1229,Z1229⟩,⟨(R u104 Z2067 104),Z6683,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2997 u106 106),Z7763,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4576,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,Z6034,Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6855 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z4826 u8 8) u72 72),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1554 29),Z6242,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R Z7291 u64 64),Z2574,Z2574⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3974 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R Z5158 u106 106),Z1124,Z1124⟩,⟨(R u104 Z1845 104),Z6516,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2835,(R Z7651 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z293,(R Z4342 u106 106),Z293,Z293⟩,⟨(R u93 Z1292 93),Z5755,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z6728,Z2209,Z2209⟩,⟨(R Z3047 u124 124),Z7835,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4718,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1445,Z6086,Z1445,Z1445⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6971,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3317⟩,⟨⟨(R u84 Z921 84),(R (R Z4845 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1604 u79 79),Z6350,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2612 113),(R Z7397 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4014 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1149,Z5468,Z1149,Z1149⟩,⟨Z1924,Z6558,Z1924,Z1924⟩,⟨Z2877,(R Z7686 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4406,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5871,Z1333,Z1333⟩,⟨(R u44 Z2251 44),Z6795,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z593,(R (R Z4757 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1489 93),Z6130,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R Z7067 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3375⟩,⟨⟨Z979,(R (R Z4867 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1656 u80 80),Z6392,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2675 u124 124),(R Z7521 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1032 84),(R (R Z4900 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1760 u106 106),Z6444,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2774,(R Z7577 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4066,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1200,Z5592,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6658,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2952,(R Z7732 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z502,Z4516,Z502,Z502⟩,⟨Z1380,Z6008,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨(R Z720 u80 80),(R (R Z4812 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),Z6190,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),(R Z7172 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R Z5037 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z6484,Z1815,Z1815⟩,⟨(R Z2810 u39 39),Z7637,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z244,Z4138,Z244,Z244⟩,⟨Z1236,Z5658,Z1236,Z1236⟩,⟨(R u109 Z2122 109),Z6692,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3005 60),Z7782,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z546,(R Z4595 u106 106),Z546,Z546⟩,⟨Z1413,Z6050,Z1413,Z1413⟩,⟨(R u109 Z2357 109),(R Z6877 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3298⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z6252,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),Z7323,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3980 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5422,Z1133,Z1133⟩,⟨(R u104 Z1851 104),Z6524,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2847,Z7657,Z2847,Z2847⟩⟩,⟨⟨(R Z297 u72 72),Z4356,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1309,(R Z5772 u106 106),Z1309,Z1309⟩,⟨Z2232,Z6738,Z2232,Z2232⟩,⟨Z3051,(R Z7845 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z573,(R (R Z4737 u8 8) u72 72),Z573,Z573⟩,⟨(R u84 Z1453 84),Z6094,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6983,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3328⟩,⟨⟨Z926,(R (R (R Z4852 u8 8) u72 72) u106 106),Z926,Z926⟩,⟨(R u16 Z1623 16),Z6360,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2616 113),Z7501,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z5480,Z1158,Z1158⟩,⟨(R Z1946 u40 40),(R Z6566 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2882 104),Z7693,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,Z5958,Z1349,Z1349⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6805 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z612 u80 80),(R (R Z4762 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z6146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z7097,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨(R u84 Z1016 84),(R (R Z4872 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7530 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1036 84),Z4952,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z6451,Z1765,Z1765⟩,⟨Z2778,(R Z7596 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u84 Z181 84),Z4080,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1210,(R Z5610 u106 106),Z1210,Z1210⟩,⟨(R u103 Z2022 103),Z6666,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2962 60),Z7739,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4528 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1394,Z6016,Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z6845,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237⟩,⟨⟨(R u16 (R u15 Z733 15) 16),(R (R Z4816 u8 8) u72 72),(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u93 Z1530 93),Z6198,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R Z7214 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5097,Z1101,Z1101⟩,⟨Z1822,(R Z6492 u64 64),Z1822,Z1822⟩,⟨(R u103 Z2819 103),Z7641,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z268 u8 8),Z4314,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1245 84),Z5667,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u44 Z2151 44),(R Z6700 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z7788,Z3018,Z3018⟩⟩,⟨⟨(R Z560 u79 79),Z4619,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1420 60),Z6060,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2364 109),(R Z6883 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3305⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4836 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z6260,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z7360,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩⟩,⟨⟨⟨Z88,(R (R Z3996 u8 8) u72 72),Z88,Z88⟩,⟨Z1140,(R Z5436 u106 106),Z1140,Z1140⟩,⟨Z1860,Z6534,Z1860,Z1860⟩,⟨Z2867,Z7678,Z2867,Z2867⟩⟩,⟨⟨(R u15 Z314 15),Z4370,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1318,Z5781,Z1318,Z1318⟩,⟨(R Z2237 u108 108),(R Z6747 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7849,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R (R Z4744 u8 8) u72 72) u106 106),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1474 29),Z6106,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7004,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3339⟩,⟨⟨(R Z957 u20 20),(R (R Z4857 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1641,Z6368,Z1641,Z1641⟩,⟨(R u60 Z2645 60),Z7507,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4031 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,Z5521,Z1170,Z1170⟩,⟨Z1957,Z6582,Z1957,Z1957⟩,⟨(R u104 Z2886 104),Z7699,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z466,Z4454,Z466,Z466⟩,⟨Z1354,Z5976,Z1354,Z1354⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6814,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4767 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z6156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R Z7117 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6410,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,Z7537,Z2731,Z2731⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1040 84),Z4967,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1789,Z6458,Z1789,Z1789⟩,⟨Z2783,Z7623,Z2783,Z2783⟩⟩,⟨⟨(R Z189 u72 72),Z4106,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5616,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6676,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7759,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4567,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z6024,Z1403,Z1403⟩,⟨(R u45 Z2331 45),Z6851,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3246⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z4821 u8 8) u72 72),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1534 93),Z6214,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),Z7243,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5150 u106 106),Z1114,Z1114⟩,⟨(R u44 Z1832 44),Z6500,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u103 Z2823 103),Z7647,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z282,Z4322,Z282,Z282⟩,⟨(R u29 Z1260 29),Z5697,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,(R Z6710 u64 64),Z2189,Z2189⟩,⟨Z3042,Z7794,Z3042,Z3042⟩⟩,⟨⟨(R Z564 u79 79),(R Z4670 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1432 60),Z6078,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2394 45),Z6948,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z905 u20 20),(R (R Z4840 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1583 93),Z6280,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),Z7386,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4007 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,Z5445,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6550,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2871,Z7682,Z2871,Z2871⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4386,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1327,(R Z5797 u106 106),Z1327,Z1327⟩,⟨Z2241,Z6766,Z2241,Z2241⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z582 16),(R (R Z4753 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),Z6118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3357⟩,⟨⟨(R u84 Z967 84),(R (R Z4862 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1650,Z6384,Z1650,Z1650⟩,⟨(R u84 Z2664 84),(R Z7511 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3651⟩⟩,⟨⟨⟨Z139,(R (R Z4036 u8 8) u72 72),Z139,Z139⟩,⟨Z1187,Z5531,Z1187,Z1187⟩,⟨(R u104 Z1966 104),Z6590,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2928 113),Z7721,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4474,Z478,Z478⟩,⟨Z1358,Z5984,Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6824,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4802 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z6164,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z7136 u64 64),Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u84 Z1024 84),(R (R Z4889 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1723,Z6426,Z1723,Z1723⟩,⟨Z2750,(R Z7560 u64 64),Z2750,Z2750⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),(R (R Z4896 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1737,Z6436,Z1737,Z1737⟩,⟨Z2769,Z7569,Z2769,Z2769⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4050,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1197,Z5549,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6600 u64 64),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2946,(R Z7729 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z496,Z4498,Z496,Z496⟩,⟨Z1369,Z5994,Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z6829,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3207⟩,⟨⟨Z715,(R (R Z4808 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1507 29),Z6182,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z7165,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z5002,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z6478,Z1800,Z1800⟩,⟨Z2792,Z7630,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1231,Z5648,Z1231,Z1231⟩,⟨(R u104 Z2070 104),Z6684,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7765 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z536,Z4582,Z536,Z536⟩,⟨Z1410,Z6038,Z1410,Z1410⟩,⟨(R u45 Z2337 45),(R Z6873 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3292⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R (R Z4827 u8 8) u72 72),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1555 29),Z6244,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z7308,Z2575,Z2575⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5172 u106 106),Z1127,Z1127⟩,⟨Z1847,Z6518,Z1847,Z1847⟩,⟨Z2840,Z7654,Z2840,Z2840⟩⟩,⟨⟨(R Z294 u72 72),Z4350,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),Z5757,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,Z6734,Z2229,Z2229⟩,⟨(R Z3048 u124 124),Z7840,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4719,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1447 84),Z6088,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2411 109),Z6973,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3318⟩,⟨⟨(R u84 Z922 84),(R (R Z4847 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z6352,Z1606,Z1606⟩,⟨(R u113 Z2613 113),Z7489,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4015 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1152,Z5469,Z1152,Z1152⟩,⟨Z1931,Z6560,Z1931,Z1931⟩,⟨(R u104 Z2878 104),(R Z7687 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4408,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5915,Z1341,Z1341⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6796,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z594,(R (R Z4758 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1490 93),Z6132,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z7083,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩,⟨⟨Z980,(R (R (R Z4869 u8 8) u72 72) u106 106),Z980,Z980⟩,⟨(R Z1657 u80 80),Z6394,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2681,Z7522,Z2681,Z2681⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1033 84),(R (R Z4903 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1761,(R Z6446 u64 64),Z1761,Z1761⟩,⟨Z2775,(R Z7587 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u84 Z175 84),Z4070,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1201,Z5593,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6660,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z2958 60),Z7735,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z506,Z4518,Z506,Z506⟩,⟨Z1382,Z6010,Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z721 u80 80),(R (R Z4813 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z6192,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z7203,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z5088,Z1091,Z1091⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R Z2811 u39 39),Z7638,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z247,Z4147,Z247,Z247⟩,⟨(R u84 Z1238 84),Z5663,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2133 u106 106),Z6694,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3006 60),Z7784,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z547,Z4606,Z547,Z547⟩,⟨Z1414,Z6052,Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6878,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3299⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4832 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6254,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2579 49),Z7340,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3990 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5427,Z1134,Z1134⟩,⟨Z1854,Z6528,Z1854,Z1854⟩,⟨Z2853,Z7658,Z2853,Z2853⟩⟩,⟨⟨Z298,Z4362,Z298,Z298⟩,⟨Z1311,Z5774,Z1311,Z1311⟩,⟨Z2233,Z6739,Z2233,Z2233⟩,⟨(R u60 Z3054 60),Z7846,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4739 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1456 84),(R Z6098 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2435,Z6987,Z2435,Z2435⟩,Z3333⟩,⟨⟨Z927,(R (R Z4853 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1628 u64 64),Z6362,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2617 113),Z7502,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z5505,Z1160,Z1160⟩,⟨(R Z1947 u40 40),(R Z6568 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2883 104),Z7694,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨Z1350,Z5962,Z1350,Z1350⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6806,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4763 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z6148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R Z7106 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3427⟩,⟨⟨(R u84 Z1017 84),(R (R Z4874 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6402,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2713 113),Z7533,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1037 84),Z4956,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1786 u39 39),Z6452,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2780,Z7599,Z2780,Z2780⟩⟩,⟨⟨Z182,Z4082,Z182,Z182⟩,⟨Z1216,Z5612,Z1216,Z1216⟩,⟨(R u103 Z2029 103),Z6668,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2965,(R Z7740 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u106 106),Z4534,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1395,Z6018,Z1395,Z1395⟩,⟨(R u109 Z2328 109),Z6846,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3242⟩,⟨⟨(R u15 Z741 15),(R (R Z4817 u8 8) u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u93 Z1531 93),Z6200,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z7235,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5117,Z1107,Z1107⟩,⟨(R u44 Z1826 44),Z6494,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2820,(R Z7642 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z269 u8 8),Z4316,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1251 u72 72),Z5668,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2152 44),Z6704,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3037,Z7789,Z3037,Z3037⟩⟩,⟨⟨(R Z561 u79 79),(R Z4656 u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1423 60),Z6062,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2365 109),Z6912,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3306⟩,⟨⟨Z883,(R (R Z4837 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6270,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2589 49),Z7364,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3998 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z5439,Z1142,Z1142⟩,⟨(R u104 Z1863 104),Z6536,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2868,Z7679,Z2868,Z2868⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4374,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1321,Z5782,Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z6748,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3061 60),(R Z7850 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4745 u8 8) u72 72),Z579,Z579⟩,⟨(R u29 Z1477 29),Z6108,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),Z7007,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨(R Z958 u20 20),(R (R Z4858 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1643,Z6378,Z1643,Z1643⟩,⟨(R Z2651 u20 20),Z7508,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4032 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,Z5522,Z1172,Z1172⟩,⟨Z1960,Z6584,Z1960,Z1960⟩,⟨Z2893,Z7702,Z2893,Z2893⟩⟩,⟨⟨Z471,Z4462,Z471,Z471⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨(R u44 Z2264 44),(R Z6817 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4799 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z6158,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),(R Z7127 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6412,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,(R Z7538 u64 64),Z2734,Z2734⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1041 84),Z4968,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1791 u39 39),Z6460,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2784,Z7624,Z2784,Z2784⟩⟩,⟨⟨Z194,Z4114,Z194,Z194⟩,⟨(R (R Z1226 u8 8) u20 20),Z5621,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6678,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2994 u124 124),Z7760,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4568,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,(R Z6026 u64 64),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6852,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3258⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z4822 u8 8) u72 72),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1535 93),Z6218,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),Z7259,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1117,Z5152,Z1117,Z1117⟩,⟨(R u44 Z1833 44),Z6510,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u103 Z2829 103),Z7648,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z290,Z4328,Z290,Z290⟩,⟨(R u93 Z1281 93),Z5716,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),(R Z6712 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,(R Z7795 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z565,(R Z4671 u106 106),Z565,Z565⟩,⟨Z1440,Z6080,Z1440,Z1440⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6950,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4842 u8 8) u72 72) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),Z6284,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),Z7390,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4008 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5464,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z6552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u104 Z2872 104),Z7683,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z406,Z4388,Z406,Z406⟩,⟨Z1329,Z5813,Z1329,Z1329⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6769,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4754 u8 8) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1486 93),Z6120,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z7033 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩,⟨⟨(R u84 Z968 84),(R (R Z4863 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1653 u80 80),Z6386,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u84 Z2667 84),Z7517,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3671⟩⟩,⟨⟨⟨Z141,(R (R Z4042 u8 8) u72 72),Z141,Z141⟩,⟨Z1192,Z5532,Z1192,Z1192⟩,⟨Z1968,Z6592,Z1968,Z1968⟩,⟨(R u113 Z2933 113),Z7724,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z481,Z4476,Z481,Z481⟩,⟨Z1359,Z5986,Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6825,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3195⟩,⟨⟨Z671,(R (R Z4803 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1502 29),(R Z6166 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z7139,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R u84 Z1025 84),(R (R Z4890 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1733,Z6428,Z1733,Z1733⟩,⟨Z2754,(R Z7563 u64 64),Z2754,Z2754⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1030 84),(R (R Z4897 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1754,Z6438,Z1754,Z1754⟩,⟨Z2770,Z7575,Z2770,Z2770⟩⟩,⟨⟨(R Z165 u20 20),Z4052,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1198,Z5550,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6654,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u60 Z2949 60),Z7730,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z497,Z4510,Z497,Z497⟩,⟨Z1370,Z5996,Z1370,Z1370⟩,⟨(R u109 Z2320 109),Z6836,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3208⟩,⟨⟨(R Z718 u80 80),(R (R Z4809 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6184,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R Z7166 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z5012,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z6480,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2796,(R Z7631 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z227 65),Z4134,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1232 84),Z5652,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z6688 u64 64),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2999,(R Z7767 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z541,Z4586,Z541,Z541⟩,⟨Z1411,Z6046,Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6875,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3293⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4828 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6246,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2576 49),Z7311,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5418,Z1128,Z1128⟩,⟨Z1848,Z6520,Z1848,Z1848⟩,⟨Z2841,Z7655,Z2841,Z2841⟩⟩,⟨⟨(R Z295 u72 72),Z4352,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1304,(R Z5769 u106 106),Z1304,Z1304⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨(R Z3049 u124 124),Z7843,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4733 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1450 84),Z6090,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6979,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3319⟩,⟨⟨(R u84 Z923 84),(R (R Z4849 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u16 Z1612 16),Z6354,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2614 113),Z7491,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4016 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R Z5474 u106 106),Z1154,Z1154⟩,⟨Z1943,Z6562,Z1943,Z1943⟩,⟨(R u104 Z2880 104),Z7688,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4414,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5935,Z1347,Z1347⟩,⟨(R u44 Z2253 44),Z6797,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z599,(R (R Z4759 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1491 93),Z6134,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z7085,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨Z981,(R (R Z4870 u8 8) u72 72),Z981,Z981⟩,⟨(R Z1658 u80 80),Z6396,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2682 49),Z7526,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1034 84),Z4906,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1762 u106 106),(R Z6448 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2776,Z7588,Z2776,Z2776⟩⟩,⟨⟨Z176,Z4074,Z176,Z176⟩,⟨Z1203,Z5603,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6662,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u60 Z2959 60),Z7736,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4519,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,Z6012,Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z722,(R (R Z4814 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1528 93),Z6194,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z7210,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R u44 Z1820 44),Z6488,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2812 u39 39),Z7639,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z257,Z4155,Z257,Z257⟩,⟨(R u84 Z1240 84),(R Z5665 u106 106),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u44 Z2138 44),Z6696,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u60 Z3009 60),Z7785,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨Z1416,Z6054,Z1416,Z1416⟩,⟨(R u109 Z2359 109),(R Z6880 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4833 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z6256,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),(R Z7342 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3992 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z5433,Z1137,Z1137⟩,⟨(R u104 Z1856 104),(R Z6530 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7659 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4364,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1315,Z5775,Z1315,Z1315⟩,⟨Z2235,Z6743,Z2235,Z2235⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7847 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4740 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1472 29),(R Z6100 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u104 Z2469 104),Z6998,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3335⟩,⟨⟨Z934,(R (R Z4854 u8 8) u72 72),Z934,Z934⟩,⟨Z1637,Z6364,Z1637,Z1637⟩,⟨Z2626,Z7503,Z2626,Z2626⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4025 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,Z5508,Z1165,Z1165⟩,⟨(R Z1950 u40 40),Z6578,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2884,Z7695,Z2884,Z2884⟩⟩,⟨⟨Z459,(R Z4442 u106 106),Z459,Z459⟩,⟨Z1352,Z5966,Z1352,Z1352⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6808,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4764 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z6150,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z7108,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R u84 Z1018 84),(R (R Z4875 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6404,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2714 113),Z7534,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1038 84),Z4957,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1787 u39 39),Z6454,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2781,Z7603,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z183 84),Z4084,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5613,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6672 u64 64),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2979,Z7754,Z2979,Z2979⟩⟩,⟨⟨(R Z511 u106 106),Z4536,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1396,Z6020,Z1396,Z1396⟩,⟨Z2329,(R Z6847 u64 64),Z2329,Z2329⟩,Z3244⟩,⟨⟨(R u15 Z742 15),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u93 Z1532 93),Z6210,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R Z7237 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5128,Z1108,Z1108⟩,⟨(R u44 Z1827 44),Z6496,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u103 Z2821 103),Z7643,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z270 u8 8),Z4318,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,Z5671,Z1254,Z1254⟩,⟨Z2156,(R Z6706 u64 64),Z2156,Z2156⟩,⟨Z3038,(R Z7790 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z562,(R Z4666 u106 106),Z562,Z562⟩,⟨(R u60 Z1426 60),Z6066,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2385 45),Z6914,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3310⟩,⟨⟨Z901,(R (R Z4838 u8 8) u72 72),Z901,Z901⟩,⟨(R u93 Z1580 93),Z6272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z7367,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4002 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1143,Z5441,Z1143,Z1143⟩,⟨(R Z1868 u108 108),Z6546,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 Z2869 104),Z7680,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u103 Z342 103),Z4378,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z5784,Z1322,Z1322⟩,⟨(R Z2239 u108 108),Z6753,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7851 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4746 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6114,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2491 49),Z7027,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352⟩,⟨⟨(R Z959 u20 20),(R (R Z4859 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1645,Z6380,Z1645,Z1645⟩,⟨Z2660,Z7509,Z2660,Z2660⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4034 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,Z5526,Z1180,Z1180⟩,⟨(R u104 Z1962 104),Z6586,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2921 113),(R Z7704 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,Z4466,Z472,Z472⟩,⟨Z1356,Z5980,Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6819,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4800 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z6160,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z7132,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3470⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6414,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2748,Z7558,Z2748,Z2748⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4979,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z6470,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2785,Z7625,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5623,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6680,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7761,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z522,Z4570,Z522,Z522⟩,⟨Z1407,(R Z6028 u64 64),Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z6853,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3260⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R (R Z4824 u8 8) u72 72),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1536 93),Z6222,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),Z7284,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5155,Z1119,Z1119⟩,⟨Z1834,Z6512,Z1834,Z1834⟩,⟨(R u103 Z2832 103),Z7649,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨(R u93 Z1286 93),(R Z5732 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),Z6719,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3045,Z7833,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z566 16),Z4706,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1442,Z6082,Z1442,Z1442⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6956,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z907 u20 20),(R (R Z4843 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),Z6288,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2604 113),(R Z7394 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4010 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,(R Z5466 u106 106),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6554,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u104 Z2874 104),(R Z7684 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4394 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5816,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6770,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4755 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1487 93),Z6122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z7035 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩,⟨⟨(R u84 Z970 84),(R (R Z4864 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1654,Z6388,Z1654,Z1654⟩,⟨(R u84 Z2670 84),Z7519,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3675⟩⟩,⟨⟨⟨Z150,(R (R Z4043 u8 8) u72 72),Z150,Z150⟩,⟨Z1193,(R Z5544 u106 106),Z1193,Z1193⟩,⟨Z1969,Z6594,Z1969,Z1969⟩,⟨(R u113 Z2934 113),Z7725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,(R Z4486 u106 106),Z486,Z486⟩,⟨Z1360,Z5988,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6826,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3197⟩,⟨⟨(R u16 Z682 16),(R (R Z4804 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1504 29),(R Z6168 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z7144 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u84 Z1026 84),(R (R Z4892 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,⟨Z2757,(R Z7565 u64 64),Z2757,Z2757⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1759 u106 106),Z6440,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2773,Z7576,Z2773,Z2773⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4062,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1199,Z5588,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6656,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z2950 60),(R Z7731 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z499,Z4512,Z499,Z499⟩,⟨Z1375,Z6006,Z1375,Z1375⟩,⟨(R u109 Z2321 109),(R Z6838 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3209⟩,⟨⟨(R Z719 u80 80),(R (R Z4811 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),Z6186,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u93 Z1082 93),Z5019,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z6482,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2805,Z7633,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1234 84),Z5653,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2121 109),Z6690,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3003 60),(R Z7768 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z542,Z4588,Z542,Z542⟩,⟨Z1412,Z6048,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6876,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3294⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4829 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z6248,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),Z7318,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3979 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,Z5420,Z1131,Z1131⟩,⟨(R u104 Z1850 104),Z6522,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2844,Z7656,Z2844,Z2844⟩⟩,⟨⟨(R Z296 u72 72),Z4354,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1307,(R Z5770 u106 106),Z1307,Z1307⟩,⟨Z2231,Z6736,Z2231,Z2231⟩,⟨(R Z3050 u124 124),Z7844,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4736 u8 8) u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1451,Z6092,Z1451,Z1451⟩,⟨(R u109 Z2420 109),(R Z6981 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨(R u84 Z924 84),(R (R Z4850 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1620 16),Z6358,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2615 113),(R Z7500 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5479,Z1155,Z1155⟩,⟨(R Z1945 u40 40),Z6564,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2881,Z7691,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z447 65),Z4418,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5954,Z1348,Z1348⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6802,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z605,(R (R (R Z4761 u8 8) u72 72) u106 106),Z605,Z605⟩,⟨(R u93 Z1492 93),Z6136,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z7094 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3410⟩,⟨⟨Z988,(R (R Z4871 u8 8) u72 72),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6398 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2705,Z7527,Z2705,Z2705⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z4911,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1763 u106 106),Z6450,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2777,Z7592,Z2777,Z2777⟩⟩,⟨⟨(R u84 Z177 84),Z4078,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1205,Z5608,Z1205,Z1205⟩,⟨(R u103 Z2015 103),Z6664,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2961 60),Z7738,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4526 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1388,Z6014,Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6844,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z4815 u8 8) u72 72),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1529 93),Z6196,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z7212,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,Z5093,Z1096,Z1096⟩,⟨Z1821,(R Z6490 u64 64),Z1821,Z1821⟩,⟨(R u103 Z2816 103),Z7640,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z267,Z4183,Z267,Z267⟩,⟨Z1242,Z5666,Z1242,Z1242⟩,⟨(R u44 Z2150 44),(R Z6698 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,(R Z7786 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z559 u79 79),Z4615,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 Z1417 60),Z6058,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),(R Z6882 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3304⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4834 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6258,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2587 49),Z7353,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩⟩,⟨⟨⟨Z87,(R (R Z3994 u8 8) u72 72),Z87,Z87⟩,⟨Z1139,Z5434,Z1139,Z1139⟩,⟨(R u104 Z1857 104),(R Z6532 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7676,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z300,Z4366,Z300,Z300⟩,⟨Z1316,Z5779,Z1316,Z1316⟩,⟨(R Z2236 u108 108),Z6744,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3056 60),(R Z7848 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4741 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1473 29),Z6102,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 Z2475 104),Z7003,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3337⟩,⟨⟨Z936,(R (R Z4855 u8 8) u72 72),Z936,Z936⟩,⟨Z1639,Z6366,Z1639,Z1639⟩,⟨Z2628,Z7506,Z2628,Z2628⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4030 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5514 u106 106),Z1167,Z1167⟩,⟨(R u104 Z1954 104),Z6580,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2885 104),(R Z7696 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z460,Z4450,Z460,Z460⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6809,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3158⟩,⟨⟨(R Z615 u108 108),(R (R Z4766 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1496 93),Z6154,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z7116,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),Z7536,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),Z4961,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1788 u39 39),Z6456,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2782,(R Z7604 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u84 Z187 84),Z4102,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1223 u20 20),Z5615,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6674,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2990,(R Z7758 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨Z1400,Z6022,Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z6850,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3245⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4820 u8 8) u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1533 93),Z6212,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),Z7239,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z5138,Z1111,Z1111⟩,⟨Z1828,Z6498,Z1828,Z1828⟩,⟨Z2822,Z7646,Z2822,Z2822⟩⟩,⟨⟨Z281,Z4319,Z281,Z281⟩,⟨(R u29 Z1255 29),Z5694,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,(R Z6708 u64 64),Z2161,Z2161⟩,⟨Z3041,(R Z7793 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z563 u79 79),(R Z4667 u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1429 60),Z6068,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6947,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z904 u20 20),(R (R Z4839 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),Z6274,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z7369 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4006 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,Z5442,Z1144,Z1144⟩,⟨(R u45 Z1879 45),Z6548,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2870,(R Z7681 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u103 Z345 103),Z4384,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,Z5788,Z1323,Z1323⟩,⟨(R Z2240 u108 108),Z6754,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7852 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4747 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1484 93),Z6116,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),Z7029,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4861 u8 8) u72 72) u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1647,Z6382,Z1647,Z1647⟩,⟨(R u84 Z2661 84),Z7510,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4035 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z5528,Z1186,Z1186⟩,⟨(R u104 Z1963 104),Z6588,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2927 113),Z7720,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z4470,Z475,Z475⟩,⟨Z1357,Z5982,Z1357,Z1357⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6820,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4801 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z6162,Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z7133,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4888 u8 8) u72 72) u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨Z2749,Z7559,Z2749,Z2749⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),Z4981,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1798 103),Z6472,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2786,(R Z7626 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1228 84),(R Z5633 u106 106),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6682,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7762 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4574,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1408,Z6030,Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z6854,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3261⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R (R Z4825 u8 8) u72 72),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1553,Z6238,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z7285,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z5156,Z1120,Z1120⟩,⟨(R u44 Z1838 44),Z6514,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2833 103),Z7650,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z292,Z4336,Z292,Z292⟩,⟨(R u93 Z1287 93),Z5752,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),Z6720,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3046 u124 124),Z7834,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z567,Z4714,Z567,Z567⟩,⟨(R u84 Z1444 84),Z6084,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2409 109),Z6965,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u84 Z920 84),(R (R Z4844 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),(R Z6292 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),Z7395,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4012 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5467,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6556,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u104 Z2876 104),Z7685,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R Z429 u13 13),Z4402,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1332,(R Z5845 u106 106),Z1332,Z1332⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6794,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u44 Z585 44),(R (R Z4756 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1488 93),Z6128,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R Z7036 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩,⟨⟨(R u84 Z972 84),(R (R Z4866 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1655 u80 80),Z6390,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u84 Z2673 84),Z7520,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4046 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1195,Z5545,Z1195,Z1195⟩,⟨Z1975,Z6596,Z1975,Z1975⟩,⟨(R u113 Z2939 113),(R Z7726 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,Z4492,Z488,Z488⟩,⟨Z1362,Z5990,Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6827,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3199⟩,⟨⟨(R Z696 u13 13),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1505 29),Z6170,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z7158,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R u84 Z1027 84),(R (R Z4893 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1735,Z6432,Z1735,Z1735⟩,⟨Z2764,Z7567,Z2764,Z2764⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29367 ok29367)
